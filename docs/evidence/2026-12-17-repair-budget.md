# Repair at a rank change

[Commission](https://github.com/barriecooper/computational-representation-theory/issues/326) · [Predictions before testing](https://github.com/barriecooper/computational-representation-theory/issues/326#issuecomment-7801532343) · [Proof guide](../mathematics/incidence/repair-budget.md) · [Statements](../../lean/statements/incidence.md#repair-at-a-rank-change)

Accepted base `1d9d4cb4b73a4ce2f77e70d38daf84db10507642` includes the #327 recovery guidance. The mathematical baseline from #324 is unchanged. The commits below are cumulative on `codex/326-budget`.

| Contribution | Checkpoints | What can be checked |
| --- | --- | --- |
| Infrastructure | `31f5ff3`, `f76af7c` | Attained minima, lower bound from an active gap, recovery at saturation, two-sided punctured limit |
| Explanation | `ac8b910`, `0dc1edc` | Least scaled cost, literal zero versus a right limit, quadratic contact, direction and price criteria |
| Graph transfer | `874fd32`, `0ffd56d` | Orthogonal observation stack, component constants with pushed masses, full quotient and internal rows at finite budget |
| Computational transfer | `6147e93`, `0457a3d`, `4014e30` | Exact cancellation identity, eliminated gain banks, strict separation by changing only the repeated labels |
| Quantitative refinement | `f590ddf`, `59c2759`, `7f40305` | Upper bound with a radius reserve, operator derivative, moving data, sharp universal multiplier, escape for oscillating costs |
| Integration | `01f7a36` | Imports and hypotheses, incremental library build |

The [additional prediction](https://github.com/barriecooper/computational-representation-theory/issues/326#issuecomment-7801851180) tests the difference between the two sharing criteria on the same program. The adjacent tie keeps the downstream ball at radius R, while the free radius is larger and the outer tie loses the entire normal response. The controls resolve the proposed distinction. No search over presentations was performed.

The proof uses the old gap to estimate distance to the kernel directly. Compactness supplies minima on fixed balls. It requires no subsequence selection for moving optimizers. The positive-radius law and both transfers are checked. The rate deduction, discussion of the two singular-value conventions, and proposed higher-order extension are prose. Both cited arXiv downloads failed with HTTP 403 including the retry. There is no claim of independent source verification or priority.

Targeted checks used `scripts/lean-dev exec lake build` followed by each module name. The prepared environment check took 0.369 s. The baseline incremental `scripts/lean-dev exec lake build CRT` took 4.264 s and the integration build took 39.545 s overlapping exposition. Reproduce full verification with `scripts/lean-dev verify`. The [commission thread](https://github.com/barriecooper/computational-representation-theory/issues/326) records the exact final revision, audit and hosted evidence separately.
