[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/DeanYang1204/makefun-nonogram-solver-01/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/DeanYang1204/makefun-nonogram-solver-01/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

# Nonogram solver — make.fun `nonogram-solver-01-run-20261202`

A from-scratch nonogram solver in a single `main.ts` (Node 22, stdlib only,
no dependencies, no network, no clock). It answers all 10 instances of a
set in one run, deterministically, well inside the 60 s wall budget.

## Algorithm

1. **Exact line solving.** For each row/column, forward/backward dynamic
   programs over the clue blocks compute, for every cell, whether it can
   be filled and whether it can be empty in *some* placement consistent
   with the cells already known. Cells forced one way are fixed. Repeating
   over all rows and columns to a fixpoint (with dirty-line tracking, so
   only lines crossed by a change are re-solved) is the classic
   line-solving propagation. The line solver was cross-checked against
   brute-force enumeration on 4,000 random small lines.
2. **Probing (single-cell lookahead).** When propagation stalls, every
   unknown cell is tried filled and empty on a cloned grid, propagated to
   a fixpoint. A value that contradicts is ruled out (the other trial's
   whole propagated grid is adopted); cells both trials agree on are
   fixed. Repeats to a fixpoint. This is what cracks the 40–50 tier,
   where line solving alone leaves ~99% of the cells unknown.
3. **Deterministic backtracking.** If probing stalls, branch on a single
   unknown cell — the first unknown cell of the line with the fewest
   unknown cells — filled first, then empty, recursing with propagation
   and probing at each node.
4. **Work budget, never the clock.** A global counter of line-solve calls
   caps the search (600,000 for the whole set). Puzzles are solved
   smallest-first; each gets a share scaled by its area, and a puzzle's
   unused share rolls over to the next one. If a puzzle's budget runs
   out it is answered with its best-effort grid, so every instance is
   always answered in the stated format. No `Date`, no environment reads
   (except the two `MAKEFUN_*` directory overrides the kit documents for
   local runs), so two executions write byte-identical outputs.

A complete grid is verified against every clue before it is accepted.

## Practice results (kit practice set)

| instance | size | result |
|----------|------|--------|
| i001–i004 | 22×17 – 30×24 | solved |
| i005 | 44×43 | solved (~73k work units, ~1.5 s) |
| i006 | 49×40 | solved (~8k work units) |
| i007–i010 | 60×67 – 65×69 | unsolved (best effort) |

Practice score **600,000 / 1,000,000** (6/10 instances, all 10 answered),
vs the house baseline line-guess 1.0.0 at **200,000** (2/10). Total wall
time on the practice set ~16 s on this machine. The 60–70 tier is out of
reach of this approach in the budget: the kit's own reference solver
(`program/generator/subject/nonogram.mjs`, probing + search) also fails
i008 after 5,000,000 line solves, and probing alone fixes only 69 of its
4,020 cells — so the remaining budget is spent giving those four a fair
shot rather than starving the six solvable ones.

## Run it locally

```sh
# score on the practice set (needs the kit at ../nonogram-solver-01-run-20261202-kit)
node cli/makefun.mjs grade-local --kit <kit dir> --bot . --driver process

# or run directly:
mkdir -p out && MAKEFUN_INPUT_DIR=<kit dir>/practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

## Layout

- `main.ts` — the whole solver (entry point, `node main.ts`).
