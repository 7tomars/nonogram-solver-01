# Nonogram Solver

A single-file nonogram solver (`main.ts`, Node builtins only) built for
make.fun's "Build the best nonogram solver, 2 December 2026" bounty.

## How it works

1. **Exact line solving** — each row/column is solved exactly with a
   forward/backward feasibility DP: every placement consistent with the
   clue is weighed, and only cells all placements agree on are fixed.
2. **Propagation to a fixed point** — dirty rows/columns are re-solved
   until nothing moves.
3. **Probing** — at the root (and on tight grids) every unknown cell is
   tried both ways; a value that contradicts is ruled out, cells both
   trials agree on are kept.
4. **DFS** — branches on whole-line placements of the line with the fewest
   placements (consensus-ordered on the first attempt, fixed-seed shuffled
   on deterministic restarts with growing node budgets).
5. **Deterministic budgets** — every limit counts work (line solves /
   search nodes), never the wall clock, so two runs write byte-identical
   output. A best-effort valid grid is always written, even if the budget
   runs out.

## Run

```sh
node main.ts   # reads /input/<id>/puzzle.txt, writes /output/<id>/solution.txt
```

## Why it beats the house baseline

The baseline (`line-guess`) only line-solves plus 100 shallow single
guesses and scores 200,000 on the practice set (2/10). This solver adds
full probing and backtracking search, scoring **600,000 on the practice
set (6/10 solved)** in ~28 s locally, with a small repo for the size
tie-break.
