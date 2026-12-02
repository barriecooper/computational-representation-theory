# Reciprocal partition certificates

[Issue #102](https://github.com/barriecooper/computational-representation-theory/issues/102) follows accepted PR #101 at baseline `acdaab507cdce6771d98c3bf9ef4bfd94b68f518`. The accepted PR's [CI run 46949067913](https://github.com/barriecooper/computational-representation-theory/actions/runs/46949067913) passed at PR head `a5faf163b01ea1e3f11e03833776c59713ad94d8`. The baseline built under Lean 4.36.0 and the existing pinned Mathlib revision and passed the transitive axiom audit for 2,177 declarations.

The certificates use commutative rings and the independent pairs and reciprocal rows of [PR #91](reciprocal-coarsening-bounds.md). All statements about evaluated derivatives use dual numbers with the original coefficient ring embedded in degree zero. The clock, pair coordinates and their reading are carried by the coordinate projections in the polynomial substitutions. Only active pairs and active groups carry reciprocal equations. An evaluator using a group selector must supply membership of each active pair in its selected group.

| Milestone | Checked in Lean | Remaining research or verification |
| --- | --- | --- |
| M1 · Reconstruction | `Partition`, `forwardPolynomial`, `reversePolynomial`, their evaluation laws and both active-coordinate round trips. The group residual identities give preservation, and the ring-homomorphism laws give naturality. Singleton, empty and nonunit controls are checked. `fiberEquiv` packages the inverse maps over fixed retained pair values. | No comparison with the specialized degree-profile models. The semantic edge fixes a base valuation. The polynomial evaluation laws apply over arbitrary commutative rings. |
| M2 · Residuals and the unit open | The forward and reverse row identities, telescoping ideal membership, corrected representatives and squared-ideal certificates. `Partition.total_product`, `localization_extension` and `Partition.localization_graphs` identify the common determinant localization by its unique lifts, including after imposing the pair rows on the base. `overlap_ideals` checks the three equal ideals in one ambient ring. The row-scale and overlap inverse formulas give both directions with supplied unit pivots. | The localization comparison is stated by its universal property. The ambient overlap row operations are checked by coordinate formulas rather than exported as a single indexed polynomial matrix. |
| M3 · Differential transport | `pairJacobian`, `graphGradient` and `graphJacobian_velocity` assemble the relative pair, pivot and graph derivatives. `endpoint_forward_derivative` and `endpoint_reverse_derivative` identify the reciprocal coordinates of both selected degree-zero maps with dual evaluation of the corrected polynomials. Both maps copy the pair velocities. `compareDiagonalGraphs_degree_one` selects pair rows and inserts zeros. `compareDiagonalGraphs_homotopies` identifies the diagonal reciprocal blocks. `Comparison.trans`, `trans_assoc` and `map_trans` check composition and entrywise change of rings. | The graph maps use the matching point on each fibre. The scalar `dual_graph_discrepancy` gives the uncorrected excess in terms of the raw row derivative. The full uncorrected weighted group formula remains prose. `singleton_inconsistent_velocity` checks that a pure reciprocal velocity can survive the uncorrected map and vanish under the corrected map. |
| M4 · Executable arithmetic | `Orders.forwardRun_eq` and `Orders.reverseRun_at_split` tie the ordered partition schedules to the ring formulas. The forward schedule costs (n) multiplications and reverse reconstruction costs (3n) with supplied inputs. `Orders.batchAll_spec` checks global singleton generation with one inverse for nonempty inputs and (3n) multiplications. `pairProgram_correct` and `Orders.pairProgram_totals` certify an operand-bearing local schedule for pair residuals, single determinants and Jacobian entry preparation. `Orders.applyGraph_correct` and `applyGraph_cost` certify grouped graph-derivative application from prepared weights. `applyPairJacobian_spec` and `runHomotopyRows_spec` check the sparse pair Jacobian and homotopy application counts. | These are safe counts for the implemented schedules. The optimized PR #91 tables for exact prefix/suffix counts, per-group generation, full corrected ambient evaluation and combined velocity/transport preparation remain in prose. |
| M5 · Witnessed budgets | `BasedWitness` retains the pointed semantic equivalence, evaluated chain maps and endpoint homotopies. `partitionWitness_feasible` connects the concrete semantic and evaluated comparison to the ordered forward and reverse reconstruction schedules. `partitionTransportCharge_mul` checks a (4n)-multiplication transport itinerary with supplied determinants and reciprocals. The fixed-witness path filtration is monotone, has a zero-cost identity, and composes using addition. `runSourceHomotopy_eq` evaluates the source homotopy recurrence and `sourceUpdateAdditions_append` checks the additive accumulator-update count. | The concrete budget edge charges the two reciprocal reconstructions. The sparse kernels and path evaluator have separate ledgers. There is no total budget for all residual, presentation and homotopy tasks in one itinerary. |

The batch and complementary-product evaluators share prefix and suffix information through recursion. They take an ordered list and return outputs in that order. The single-register instruction list uses a separate accumulator and explicit initialized inputs. The graph-derivative kernel charges two multiplications and two additions per pair with prepared weights. The pair kernel charges four subtractions and six multiplications per pair for the combined residual, determinant and off-diagonal Jacobian tasks. The batch cost is an arithmetic count of successful runs, with the inverse charged at the oracle boundary.

The larger connected (x^8) holomorphic-circuit example and general sheafification retain their reviewed-prose status from PR #101. This commission does not extend to coupled blocks or general specialization.

## Verification commands

Run from `lean/` with Lean 4.36.0:

```sh
lake build Incidence.ReciprocalPartition
lake build Incidence.ReciprocalResidual
lake build Incidence.ReciprocalDifferential
lake build Incidence.ReciprocalSchedule
lake build Incidence.WitnessBudget
lake build Incidence.ReciprocalBudget
lake build Incidence.ReciprocalLocalization
lake build Incidence.ReciprocalComparison
lake build Incidence.ReciprocalEndpoints
lake build Incidence.PartitionSchedule
lake build Incidence.ReciprocalKernels
lake build Incidence.BasedWitness
lake build Incidence.PartitionWitness
lake build
lake env lean Audit.lean
git diff --exit-code acdaab507cdce6771d98c3bf9ef4bfd94b68f518 -- lean-toolchain lake-manifest.json
git diff --check acdaab507cdce6771d98c3bf9ef4bfd94b68f518
```
