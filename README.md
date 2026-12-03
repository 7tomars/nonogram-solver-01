# Nonogram Solver

Single-file solver (`main.ts`, Node builtins only) for make.fun's
"Build the best nonogram solver, 2 December 2026" bounty.

Exact line-DP marginals -> loopy belief propagation -> decimation
(fix confident cells) -> cell-DFS on the residue. Deterministic:
budgets count work, never the clock.
