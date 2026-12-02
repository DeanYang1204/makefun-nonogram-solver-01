// Nonogram solver for make.fun nonogram-solver-01-run-20261202.
//
// Approach (written from scratch):
//   1. Exact line solving: for each row/column, forward/backward dynamic
//      programs over the clue blocks compute, for every cell, whether it
//      can be filled and whether it can be empty in *some* placement
//      consistent with the cells already known. Cells forced one way are
//      fixed. Repeating over all rows and columns to a fixpoint (with
//      dirty-line tracking, so only lines crossed by a change are
//      re-solved) is the classic line-solving propagation.
//   2. Deterministic backtracking: when propagation stalls with unknown
//      cells left, pick the unknown line with the fewest feasible
//      placements (counted exactly, capped), enumerate its placements in
//      fixed order and recurse with propagation after each. If every line
//      has too many placements, branch on a single unknown cell (filled
//      first, then empty). All branching orders are fixed, so the run is
//      deterministic.
//   3. Work budget, never the clock: a global counter of line-solve calls
//      caps the search. Each puzzle gets a share scaled by its size, and
//      a puzzle's unused share rolls over to the next one. If a puzzle's
//      budget runs out it is answered with its best-effort grid (still
//      well-formed), so every instance is always answered.
//
// No network, no clock reads, no environment reads (except the two
// MAKEFUN_* directory overrides the kit documents for local runs).
// Plain TypeScript, erasable syntax only, Node stdlib only.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';

// ---------------------------------------------------------------------------
// Puzzle parsing
// ---------------------------------------------------------------------------

export type Puzzle = {
  width: number;
  height: number;
  rows: number[][]; // row clues, top to bottom
  cols: number[][]; // column clues, left to right
};

export function parsePuzzle(text: string): Puzzle {
  const lines = text.split('\n');
  const [width, height] = lines[0]!.trim().split(/\s+/).map(Number);
  const clue = (s: string | undefined): number[] => {
    if (s === undefined) return [];
    const t = s.trim();
    if (t === '' || t === '0') return [];
    return t.split(/\s+/).map(Number);
  };
  const rows: number[][] = [];
  for (let r = 0; r < height!; r++) rows.push(clue(lines[1 + r]));
  const cols: number[][] = [];
  for (let c = 0; c < width!; c++) cols.push(clue(lines[1 + height! + c]));
  return { width: width!, height: height!, rows, cols };
}

// ---------------------------------------------------------------------------
// Grid: 0 = unknown, 1 = filled, 2 = empty. Rows are Uint8Array.
// ---------------------------------------------------------------------------

// Global work counter (line-solve calls). The only budget the search uses.
export let workUsed = 0;
let workLimit = 0;

function budgetLeft(): boolean {
  return workUsed < workLimit;
}

// Scratch buffers, allocated once and reused by every line solve, so the
// hot path allocates nothing. MAXN bounds line length, MAXK bounds the
// number of clue blocks in a line (both far above any instance here).
const MAXN = 128;
const MAXK = 128;
const STRIDE = MAXN + 1;
const scratchP = new Uint8Array((MAXK + 1) * STRIDE);
const scratchF = new Uint8Array((MAXK + 1) * STRIDE);
const scratchFs = new Uint8Array((MAXK + 1) * (STRIDE + 1));
const scratchDiff = new Int32Array(STRIDE);
const scratchEmptyPref = new Int32Array(STRIDE);
const countPrev = new Float64Array(STRIDE);
const countCur = new Float64Array(STRIDE);
const colBuf = new Uint8Array(MAXN);
const tmpBuf = new Uint8Array(MAXN);

// ---------------------------------------------------------------------------
// Exact line solver.
//
// Given a line (cells) and its clues, compute for every cell whether it can
// be filled / can be empty in some placement consistent with known cells,
// and fix the forced cells. Returns:
//   0 = no change, 1 = changed, -1 = contradiction (no placement exists).
//
// The DPs are exact. Let F[j][i] = the first j clue blocks can be placed
// inside cells [0, i). Let P[j][i] = the same, with cell i-1 empty (or
// i == 0); P is what a block needs on its left (the mandatory empty gap
// before it). Symmetrically, S[j][i] = the last j blocks can be placed
// inside cells [i, n) with cell i empty (or i == n), and Fs[j][i] = the
// last j blocks inside [i, n) with no requirement on cell i.
//   P[0][i] = no filled cell in [0, i); P[j][i] extends P[j][i-1] with an
//     empty cell, or ends block j-1 at i-2 (cell i-1 empty, block cells not
//     known-empty, P[j-1][i-1-len]).
//   F[j][i] = P[j][i], or block j-1 ends at i-1 (P[j-1][i-len]).
//   Fs[j][i] extends Fs[j][i+1] with an empty cell, or starts block k-j
//     at i (block cells not known-empty, gap cell i+len empty unless at
//     the end, Fs[j-1][i+len+1]).
//   S[j][i] = cell i empty and Fs[j][i+1] (or i == n and j == 0).
// A cell p can be filled iff some block j starts at s <= p < s+len with
// P[j][s], the block consistent, and S[k-j-1][s+len]. It can be empty iff
// some split F[j][p] and Fs[k-j][p+1] holds. The line is feasible iff
// F[k][n]. Every forced cell is fixed; a cell with neither option is a
// contradiction.
// ---------------------------------------------------------------------------

export function solveLine(cells: Uint8Array, clues: number[]): number {
  workUsed++;
  const n = cells.length;
  const k = clues.length;
  const P = scratchP;
  const F = scratchF;
  const Fs = scratchFs;
  const fStride = STRIDE + 1;

  // Prefix sums of known-empty cells, for O(1) block-consistency checks.
  const emptyPref = scratchEmptyPref;
  for (let i = 0; i < n; i++) emptyPref[i + 1] = emptyPref[i] + (cells[i] === 2 ? 1 : 0);
  const blockOk = (s: number, len: number): boolean =>
    emptyPref[s + len] - emptyPref[s] === 0;

  // P[j][i]: first j blocks in [0, i), cell i-1 empty (or i == 0).
  P[0] = 1;
  for (let i = 1; i <= n; i++) P[i] = P[i - 1]! && cells[i - 1] !== 1 ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clues[j - 1]!;
    const base = j * STRIDE;
    const prevBase = (j - 1) * STRIDE;
    for (let i = 1; i <= n; i++) {
      let ok = 0;
      if (P[base + i - 1]! && cells[i - 1] !== 1) ok = 1;
      else if (
        i - 1 >= len &&
        cells[i - 1] !== 1 &&
        blockOk(i - 1 - len, len) &&
        P[prevBase + i - 1 - len]!
      )
        ok = 1;
      P[base + i] = ok;
    }
  }

  // F[j][i]: first j blocks in [0, i) (no requirement on cell i-1).
  for (let i = 0; i <= n; i++) F[i] = P[i]!;
  for (let j = 1; j <= k; j++) {
    const len = clues[j - 1]!;
    const base = j * STRIDE;
    const prevBase = (j - 1) * STRIDE;
    for (let i = 0; i <= n; i++) {
      let ok = P[base + i]!;
      if (!ok && i >= len && blockOk(i - len, len) && P[prevBase + i - len]!) ok = 1;
      F[base + i] = ok;
    }
  }
  if (!F[k * STRIDE + n]) return -1; // no placement at all

  // Fs[j][i]: last j blocks in [i, n), no requirement on cell i.
  Fs[n] = 1;
  Fs[n + 1] = 1;
  for (let i = n - 1; i >= 0; i--) Fs[i] = Fs[i + 1]! && cells[i] !== 1 ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clues[k - j]!;
    const base = j * fStride;
    const prevBase = (j - 1) * fStride;
    // Run i down from n+1 so Fs[j][n+1] is written (0 for j >= 1): the
    // block branch below reads Fs[j-1][n+1] when a block ends at n, and
    // a stale value from a longer line would corrupt the result.
    for (let i = n + 1; i >= 0; i--) {
      let ok = 0;
      if (i < n && Fs[base + i + 1]! && cells[i] !== 1) ok = 1;
      else if (
        i + len <= n &&
        blockOk(i, len) &&
        (i + len === n || cells[i + len] !== 1) &&
        Fs[prevBase + i + len + 1]!
      )
        ok = 1;
      Fs[base + i] = ok;
    }
  }

  // S[j][i]: last j blocks in [i, n), cell i empty (or i == n).
  const sVal = (j: number, i: number): number => {
    if (i >= n) return j === 0 ? 1 : 0;
    return cells[i] !== 1 && Fs[j * fStride + i + 1]! ? 1 : 0;
  };

  // canFill via a difference array over valid block starts.
  const diff = scratchDiff;
  for (let i = 0; i <= n; i++) diff[i] = 0;
  for (let j = 0; j < k; j++) {
    const len = clues[j]!;
    const pBase = j * STRIDE;
    for (let s = 0; s + len <= n; s++) {
      if (P[pBase + s]! && blockOk(s, len) && sVal(k - j - 1, s + len)) {
        diff[s]!++;
        diff[s + len]!--;
      }
    }
  }
  let changed = 0;
  let run = 0;
  for (let p = 0; p < n; p++) {
    run += diff[p]!;
    const canFill = run > 0;
    // canEmpty: some split of the clues around p.
    let canEmpty = false;
    for (let j = 0; j <= k; j++) {
      if (F[j * STRIDE + p]! && Fs[(k - j) * fStride + p + 1]!) {
        canEmpty = true;
        break;
      }
    }
    if (!canFill && !canEmpty) return -1;
    if (cells[p] === 0) {
      if (canFill && !canEmpty) {
        cells[p] = 1;
        changed = 1;
      } else if (!canFill && canEmpty) {
        cells[p] = 2;
        changed = 1;
      }
    }
  }
  return changed;
}

// Count the feasible placements of a line, capped at cap+1 (so a result
// > cap means "more than cap"). Same F-style DP, counting instead of
// boolean-or. Cells known so far are respected, including the mandatory
// empty gap between neighbouring blocks.
export function countPlacements(cells: Uint8Array, clues: number[], cap: number): number {
  workUsed++;
  const n = cells.length;
  const k = clues.length;
  const emptyPref = scratchEmptyPref;
  for (let i = 0; i < n; i++) emptyPref[i + 1] = emptyPref[i] + (cells[i] === 2 ? 1 : 0);
  const blockOk = (s: number, len: number): boolean =>
    emptyPref[s + len] - emptyPref[s] === 0;
  const cap1 = cap + 1;
  // ways[j][i]: placements of first j blocks in [0, i).
  let prev = countPrev;
  let cur = countCur;
  prev[0] = 1;
  for (let i = 1; i <= n; i++) prev[i] = cells[i - 1] !== 1 ? prev[i - 1]! : 0;
  for (let j = 1; j <= k; j++) {
    const len = clues[j - 1]!;
    cur[0] = 0;
    for (let i = 1; i <= n; i++) {
      let v = 0;
      if (cells[i - 1] !== 1) v = cur[i - 1]!; // extend with an empty cell
      if (i >= len && blockOk(i - len, len)) {
        const m = i - len - 1; // prefix length before the gap cell
        let sub = 0;
        if (m < 0) sub = j === 1 ? 1 : 0;
        else if (cells[m] !== 1) sub = prev[m]!;
        v += sub;
      }
      cur[i] = v > cap1 ? cap1 : v;
    }
    const tmp = prev;
    prev = cur;
    cur = tmp;
  }
  return prev[n]! > cap ? cap1 : prev[n]!;
}

// Enumerate all feasible placements of a line (as arrays of 0/1/2 of the
// line length), up to `limit` placements. Assumes the count is small.
export function* enumeratePlacements(
  cells: Uint8Array,
  clues: number[],
  limit: number,
): Generator<Uint8Array> {
  const n = cells.length;
  const k = clues.length;
  const out = new Uint8Array(n);
  for (let i = 0; i < n; i++) out[i] = cells[i] === 1 ? 1 : 2; // start all empty
  let yielded = 0;
  // Recursive placement of block j at or after position pos.
  function* place(j: number, pos: number): Generator<Uint8Array> {
    if (yielded >= limit) return;
    if (j === k) {
      // All blocks placed; every remaining cell must not be known-filled,
      // including the cell right after the last block (pos - 1).
      if (pos > 0 && cells[pos - 1] === 1) return;
      for (let i = pos; i < n; i++) if (cells[i] === 1) return;
      yielded++;
      yield out.slice();
      return;
    }
    const len = clues[j]!;
    // Minimum room needed for this block and the rest.
    let rest = 0;
    for (let t = j + 1; t < k; t++) rest += clues[t]! + 1;
    const lastStart = n - len - rest;
    for (let s = pos; s <= lastStart; s++) {
      // Gap cells before s must not be known-filled.
      let bad = false;
      for (let i = pos; i < s; i++) if (cells[i] === 1) { bad = true; break; }
      if (bad) break; // any later s only extends the filled gap
      // Block cells must not be known-empty.
      for (let i = s; i < s + len; i++) if (cells[i] === 2) { bad = true; break; }
      if (bad) continue;
      // The cell after the block (if any block follows) must not be known-filled.
      if (j + 1 < k && s + len < n && cells[s + len] === 1) continue;
      for (let i = s; i < s + len; i++) out[i] = 1;
      yield* place(j + 1, s + len + 1);
      for (let i = s; i < s + len; i++) out[i] = 2;
      if (yielded >= limit) return;
    }
  }
  yield* place(0, 0);
}

// ---------------------------------------------------------------------------
// Propagation over the whole grid, with dirty-line tracking: only lines
// crossed by a changed cell are re-solved.
// Returns 1 = solved (no unknowns), 0 = stuck (unknowns remain),
// -1 = contradiction.
// ---------------------------------------------------------------------------

export function cloneGrid(grid: Uint8Array[]): Uint8Array[] {
  return grid.map((row) => row.slice());
}

export function gridSolved(grid: Uint8Array[], height: number, width: number): boolean {
  for (let r = 0; r < height; r++) {
    const row = grid[r]!;
    for (let i = 0; i < width; i++) if (row[i] === 0) return false;
  }
  return true;
}

export function propagate(
  puz: Puzzle,
  grid: Uint8Array[],
  rDirty: Uint8Array,
  cDirty: Uint8Array,
): number {
  for (;;) {
    let progress = false;
    for (let r = 0; r < puz.height; r++) {
      if (!rDirty[r]) continue;
      rDirty[r] = 0;
      const row = grid[r]!;
      let unknown = 0;
      for (let i = 0; i < puz.width; i++) {
        tmpBuf[i] = row[i]!;
        if (row[i] === 0) unknown++;
      }
      // A line with no unknown cell can never change again, and it was
      // checked for feasibility when its last cell was fixed.
      if (unknown === 0) continue;
      const s = solveLine(row, puz.rows[r]!);
      if (s === -1) return -1;
      if (s === 1) {
        progress = true;
        for (let c = 0; c < puz.width; c++) if (tmpBuf[c] !== row[c]) cDirty[c] = 1;
      }
    }
    for (let c = 0; c < puz.width; c++) {
      if (!cDirty[c]) continue;
      cDirty[c] = 0;
      let unknown = 0;
      for (let r = 0; r < puz.height; r++) {
        colBuf[r] = grid[r]![c]!;
        if (grid[r]![c] === 0) unknown++;
      }
      if (unknown === 0) continue;
      for (let r = 0; r < puz.height; r++) tmpBuf[r] = colBuf[r]!;
      const s = solveLine(colBuf.subarray(0, puz.height), puz.cols[c]!);
      if (s === -1) return -1;
      if (s === 1) {
        progress = true;
        for (let r = 0; r < puz.height; r++) {
          if (tmpBuf[r] !== colBuf[r]) {
            grid[r]![c] = colBuf[r]!;
            rDirty[r] = 1;
          }
        }
      }
    }
    if (!progress) break;
    if (!budgetLeft()) return 0; // out of work: stop, stay stuck
  }
  // A fully determined grid is only a solution if every line fits its
  // clue: a line whose last cell a crossing line fixed was skipped above,
  // so check directly here instead of trusting "no unknowns left".
  if (!gridSolved(grid, puz.height, puz.width)) return 0;
  return verifyGrid(puz, grid) ? 1 : -1;
}

// Reusable trial grids for probing (two of them: the filled and the empty
// trial must coexist for the agreement step). They are rebuilt whenever
// the puzzle size changes, so their rows are exactly the puzzle's width:
// solveLine and verifyGrid read a row's full length, and a row longer
// than the puzzle would let blocks leak past the line's end.
let trialGridA: Uint8Array[] = [];
let trialGridB: Uint8Array[] = [];
let trialGridW = 0;
let trialGridH = 0;
let trialDirtyR1 = new Uint8Array(0);
let trialDirtyC1 = new Uint8Array(0);
let trialDirtyR2 = new Uint8Array(0);
let trialDirtyC2 = new Uint8Array(0);
function trialGridsFor(puz: Puzzle): void {
  if (trialGridW === puz.width && trialGridH === puz.height) return;
  trialGridA = [];
  trialGridB = [];
  for (let r = 0; r < puz.height; r++) {
    trialGridA.push(new Uint8Array(puz.width));
    trialGridB.push(new Uint8Array(puz.width));
  }
  trialDirtyR1 = new Uint8Array(puz.height);
  trialDirtyC1 = new Uint8Array(puz.width);
  trialDirtyR2 = new Uint8Array(puz.height);
  trialDirtyC2 = new Uint8Array(puz.width);
  trialGridW = puz.width;
  trialGridH = puz.height;
}

function fillTrialGrid(dst: Uint8Array[], src: Uint8Array[], height: number): void {
  for (let r = 0; r < height; r++) dst[r]!.set(src[r]!);
}
//
// For each unknown cell, try it filled and empty (each on a cloned grid,
// propagated to a fixpoint from just that cell's row and column). If one
// value contradicts, the cell must be the other value, and the whole
// propagated grid of that trial is adopted. If neither contradicts, the
// cells both trials agree on are fixed. Repeats until a full pass moves
// nothing. Returns 1 = solved, 0 = stuck, -1 = contradiction.
//
// Every deduction here is sound: a trial's grid holds only cells exact
// line solving forced under that trial's assumption, so adopting a trial
// whose sibling contradicted, or cells both trials agree on, can only fix
// cells that hold in every solution. A trial stopped early by the work
// budget is still sound to adopt for the same reason; it simply fixes
// fewer cells.
// ---------------------------------------------------------------------------

function copyGridInto(dst: Uint8Array[], src: Uint8Array[]): void {
  for (let r = 0; r < dst.length; r++) {
    const d = dst[r]!;
    d.set(src[r]!.subarray(0, d.length));
  }
}

export function probe(puz: Puzzle, grid: Uint8Array[]): number {
  const H = puz.height;
  const W = puz.width;
  trialGridsFor(puz);
  for (let moved = true; moved; ) {
    moved = false;
    for (let r = 0; r < H; r++) {
      for (let c = 0; c < W; c++) {
        if (grid[r]![c] !== 0) continue;
        if (!budgetLeft()) return 0;
        // Trial: cell filled.
        const g1 = trialGridA;
        fillTrialGrid(g1, grid, H);
        g1[r]![c] = 1;
        trialDirtyR1.fill(0);
        trialDirtyC1.fill(0);
        trialDirtyR1[r] = 1;
        trialDirtyC1[c] = 1;
        const s1 = propagate(puz, g1, trialDirtyR1, trialDirtyC1);
        if (s1 === 1) {
          copyGridInto(grid, g1);
          return 1;
        }
        // Trial: cell empty.
        const g2 = trialGridB;
        fillTrialGrid(g2, grid, H);
        g2[r]![c] = 2;
        trialDirtyR2.fill(0);
        trialDirtyC2.fill(0);
        trialDirtyR2[r] = 1;
        trialDirtyC2[c] = 1;
        const s2 = propagate(puz, g2, trialDirtyR2, trialDirtyC2);
        if (s2 === 1) {
          copyGridInto(grid, g2);
          return 1;
        }
        if (s1 === -1 && s2 === -1) return -1;
        if (s1 === -1) {
          copyGridInto(grid, g2);
          moved = true;
        } else if (s2 === -1) {
          copyGridInto(grid, g1);
          moved = true;
        } else {
          // Both trials stuck: fix the cells they agree on, then propagate.
          let changed = false;
          const ar = new Uint8Array(H);
          const ac = new Uint8Array(W);
          for (let rr = 0; rr < H; rr++) {
            for (let cc = 0; cc < W; cc++) {
              if (
                grid[rr]![cc] === 0 &&
                g1[rr]![cc] !== 0 &&
                g1[rr]![cc] === g2[rr]![cc]
              ) {
                grid[rr]![cc] = g1[rr]![cc]!;
                changed = true;
                ar[rr] = 1;
                ac[cc] = 1;
              }
            }
          }
          if (changed) {
            moved = true;
            const s = propagate(puz, grid, ar, ac);
            if (s !== 0) return s;
          }
        }
        if (!budgetLeft()) return 0;
      }
    }
  }
  return 0;
}

// ---------------------------------------------------------------------------
// Search: propagate, probe, then branch on a single cell.
// ---------------------------------------------------------------------------

export function search(puz: Puzzle, grid: Uint8Array[]): Uint8Array[] | null {
  const rDirty = new Uint8Array(puz.height).fill(1);
  const cDirty = new Uint8Array(puz.width).fill(1);
  return searchFrom(puz, grid, rDirty, cDirty);
}

function searchFrom(
  puz: Puzzle,
  grid: Uint8Array[],
  rDirty: Uint8Array,
  cDirty: Uint8Array,
): Uint8Array[] | null {
  let p = propagate(puz, grid, rDirty, cDirty);
  if (p === 1) return grid;
  if (p === -1) return null;
  if (!budgetLeft()) return null;
  p = probe(puz, grid);
  if (p === 1) return grid;
  if (p === -1) return null;
  if (!budgetLeft()) return null;

  // Branch on a single unknown cell: the first unknown cell of the line
  // (row or column) with the fewest unknown cells. Filled first, then empty.
  let pickR = -1;
  let pickC = -1;
  let fewest = Infinity;
  for (let r = 0; r < puz.height; r++) {
    let n = 0;
    let firstC = -1;
    for (let c = 0; c < puz.width; c++) {
      if (grid[r]![c] === 0) {
        n++;
        if (firstC < 0) firstC = c;
      }
    }
    if (n > 0 && n < fewest) {
      fewest = n;
      pickR = r;
      pickC = firstC;
    }
  }
  for (let c = 0; c < puz.width; c++) {
    let n = 0;
    let firstR = -1;
    for (let r = 0; r < puz.height; r++) {
      if (grid[r]![c] === 0) {
        n++;
        if (firstR < 0) firstR = r;
      }
    }
    if (n > 0 && n < fewest) {
      fewest = n;
      pickR = firstR;
      pickC = c;
    }
  }
  if (pickR < 0) return null; // no unknown cells but propagate said stuck
  for (const v of [1, 2]) {
    if (!budgetLeft()) return null;
    const next = cloneGrid(grid);
    next[pickR]![pickC] = v;
    const nrDirty = new Uint8Array(puz.height);
    const ncDirty = new Uint8Array(puz.width);
    nrDirty[pickR] = 1;
    ncDirty[pickC] = 1;
    const found = searchFrom(puz, next, nrDirty, ncDirty);
    if (found) return found;
  }
  return null;
}

// Verify a complete grid against every clue (safety net: propagation is
// exact, but a fully determined grid is only trusted after this check).
export function verifyGrid(puz: Puzzle, grid: Uint8Array[]): boolean {
  const lineClue = (cells: ArrayLike<number>): number[] => {
    const out: number[] = [];
    let run = 0;
    for (let i = 0; i < cells.length; i++) {
      if (cells[i] === 1) run++;
      else if (run > 0) {
        out.push(run);
        run = 0;
      }
    }
    if (run > 0) out.push(run);
    return out;
  };
  const same = (a: number[], b: number[]): boolean =>
    a.length === b.length && a.every((v, i) => v === b[i]);
  for (let r = 0; r < puz.height; r++) {
    if (!same(lineClue(grid[r]!), puz.rows[r]!)) return false;
  }
  for (let c = 0; c < puz.width; c++) {
    for (let r = 0; r < puz.height; r++) colBuf[r] = grid[r]![c]!;
    if (!same(lineClue(colBuf.subarray(0, puz.height)), puz.cols[c]!)) return false;
  }
  return true;
}

// ---------------------------------------------------------------------------
// Solve one puzzle. Returns the grid to write out (always well-formed).
// ---------------------------------------------------------------------------

function solvePuzzle(puz: Puzzle, share: number): { grid: Uint8Array[]; solved: boolean; used: number } {
  const grid: Uint8Array[] = [];
  for (let r = 0; r < puz.height; r++) grid.push(new Uint8Array(puz.width));
  const savedLimit = workLimit;
  workLimit = workUsed + share;
  const before = workUsed;
  const found = search(puz, grid);
  const used = workUsed - before;
  workLimit = savedLimit;
  if (found && verifyGrid(puz, found)) return { grid: found, solved: true, used };
  // Best effort: the propagated partial grid, unknowns written empty.
  // (Always well-formed; it simply may not satisfy every clue.)
  return { grid, solved: false, used };
}

function gridText(grid: Uint8Array[]): string {
  const lines: string[] = [];
  for (const row of grid) {
    let s = '';
    for (let i = 0; i < row.length; i++) s += row[i] === 1 ? '#' : '.';
    lines.push(s);
  }
  return lines.join('\n') + '\n';
}

// ---------------------------------------------------------------------------
// Main: one run over the whole set, budgeted by work, never by the clock.
// ---------------------------------------------------------------------------

const INPUT = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

function main(): void {
  const ids = readdirSync(INPUT).sort();
  const puzzles: { id: string; puz: Puzzle }[] = [];
  for (const id of ids) {
    const text = readFileSync(join(INPUT, id, 'puzzle.txt'), 'utf8');
    puzzles.push({ id, puz: parsePuzzle(text) });
  }
  // Solve smallest first so cheap wins are banked; budget shares scale
  // with puzzle area, and a puzzle's unused share rolls over to the next
  // one, so the whole set is budgeted but nothing is wasted.
  const order = puzzles.map((_, i) => i).sort((a, b) => {
    const pa = puzzles[a]!.puz;
    const pb = puzzles[b]!.puz;
    return pa.width * pa.height - pb.width * pb.height;
  });
  const totalArea = puzzles.reduce((s, p) => s + p.puz.width * p.puz.height, 0);
  const TOTAL_WORK = 600000; // line-solve calls for the whole set
  const results = new Map<string, Uint8Array[]>();
  let rollover = 0;
  for (const idx of order) {
    const { id, puz } = puzzles[idx]!;
    const area = puz.width * puz.height;
    const share = Math.max(20000, Math.floor((TOTAL_WORK * area) / totalArea)) + rollover;
    const res = solvePuzzle(puz, share);
    rollover = share - res.used;
    results.set(id, res.grid);
  }
  for (const { id } of puzzles) {
    mkdirSync(join(OUTPUT, id), { recursive: true });
    writeFileSync(join(OUTPUT, id, 'solution.txt'), gridText(results.get(id)!));
  }
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  main();
}
