# Reciprocal partition certificates

[Topic overview](README.md)

[Issue #102](https://github.com/barriecooper/computational-representation-theory/issues/102) follows accepted PR #101 at baseline `acdaab507cdce6771d98c3bf9ef4bfd94b68f518`. The accepted PR's [CI run 46949067913](https://github.com/barriecooper/computational-representation-theory/actions/runs/46949067913) passed at PR head `a5faf163b01ea1e3f11e03833776c59713ad94d8`. The baseline built under Lean 4.36.0 and the existing pinned Mathlib revision and passed the transitive axiom audit for 2,177 declarations.

The certificates use commutative rings and the independent pairs and reciprocal rows of [PR #91](reciprocal-coarsening-bounds.md). All statements about evaluated derivatives use dual numbers with the original coefficient ring embedded in degree zero. The clock, pair coordinates and their reading are carried by the coordinate projections in the polynomial substitutions. Only active pairs and active groups carry reciprocal equations. An evaluator using a group selector must supply membership of each active pair in its selected group.

| Milestone | Checked in Lean | Remaining research or verification |
| --- | --- | --- |
| M1 · Reconstruction | `Partition`, `forwardPolynomial`, `reversePolynomial`, their evaluation laws and both active-coordinate round trips. The group residual identities give preservation, and the ring-homomorphism laws give naturality. Singleton, empty and nonunit controls are checked. `fiberEquiv` packages the inverse maps over fixed retained pair values. | No comparison with the specialized degree-profile models. The semantic edge fixes a base valuation. The polynomial evaluation laws apply over arbitrary commutative rings. |
| M2 · Residuals and the unit open | The forward and reverse row identities, telescoping ideal membership, corrected representatives and squared-ideal certificates. `Partition.total_product`, `localization_extension` and `Partition.localization_graphs` identify the common determinant localization by its unique lifts, including after imposing the pair rows on the base. `overlap_ideals` checks the three equal ideals in one ambient ring. The row-scale and overlap inverse formulas give both directions with supplied unit pivots. | The localization comparison is stated by its universal property. The ambient overlap row operations are checked by coordinate formulas rather than exported as a single indexed polynomial matrix. |
| M3 · Differential transport | `pairJacobian`, `graphGradient` and `graphJacobian_velocity` assemble the relative pair, pivot and graph derivatives. `endpoint_forward_derivative` and `endpoint_reverse_derivative` identify the reciprocal coordinates of both selected degree-zero maps with dual evaluation of the corrected polynomials. Both maps copy the pair velocities. `compareDiagonalGraphs_degree_one` selects pair rows and inserts zeros. `compareDiagonalGraphs_homotopies` identifies the diagonal reciprocal blocks. `Comparison.trans`, `trans_assoc` and `map_trans` check composition and entrywise change of rings. | The graph maps use the matching point on each fibre. The scalar `dual_graph_discrepancy` gives the uncorrected excess in terms of the raw row derivative. The full uncorrected weighted group formula remains prose. `singleton_inconsistent_velocity` checks that a pure reciprocal velocity can survive the uncorrected map and vanish under the corrected map. |
| M4 · Executable arithmetic | `Orders.forwardRun_eq` and `Orders.reverseRun_eq` identify every output of the ordered partition programs. `run_productCode` proves agreement of the instruction interpreter with the complementary-product and batch specifications, preserving input and earlier registers. The forward schedule costs $n$ multiplications and reverse reconstruction costs $3n$ with supplied inputs. `Orders.batchAll_spec` checks global singleton generation with one inverse for nonempty inputs and $3n$ multiplications. `Orders.batchAll_succeeds` guarantees execution when the oracle supplies an inverse of the partition total. Empty input executes no instructions and needs no oracle answer. `pairProgram_correct` and `Orders.pairProgram_totals` certify an operand-bearing local schedule for pair residuals, single determinants and Jacobian entry preparation. `Orders.applyGraph_correct` and `applyGraph_cost` certify grouped graph-derivative application from prepared weights. `applyPairJacobian_spec` and `runHomotopyRows_spec` check the sparse pair Jacobian and homotopy application counts. | These are safe counts for the implemented schedules. The optimized PR #91 tables for exact prefix/suffix counts, per-group generation, full corrected ambient evaluation and combined velocity/transport preparation remain in prose. |
| M5 · Witnessed budgets | `BasedWitness` retains the pointed semantic equivalence, evaluated chain maps and endpoint homotopies. `partitionWitness_feasible` connects both programs’ ordered outputs to the actual `fiberEquiv` directions for all inputs on the two fibres. The concrete edge derives each arithmetic coordinate from the compiled programs. `partitionTransportCharge_eq` checks a $4n$-multiplication transport itinerary with supplied determinants and reciprocals. The fixed-witness path filtration is monotone, has a zero-cost identity, and composes using addition. `runSourceHomotopy_eq` evaluates the source homotopy recurrence and `sourceUpdateAdditions_append` checks the additive accumulator-update count. | The concrete budget edge charges the two reciprocal reconstructions. Zero coordinates for representation and preparation indicate that the edge schedules no tasks in those ledgers. The evaluated maps and homotopies have separate certificates. There is no total budget for all residual, presentation and homotopy tasks in one itinerary. |

The compiler generates operand-bearing instruction lists from the arity alone. Separate indexed register families hold inputs, forward prefixes, backward accumulators and outputs. For each group the caller supplies determinants and its group reciprocal. The latter initializes the first forward prefix and the terminal backward register starts at one. Batch inversion initializes the first prefix to one and the single inverse supplies the terminal backward value. Groups use separate register files, and the decoder reads outputs in the supplied member order. The graph-derivative kernel charges two multiplications and two additions per pair with prepared weights. The pair kernel charges four subtractions and six multiplications per pair for the combined residual, determinant and off-diagonal Jacobian tasks. The batch cost is an arithmetic count of successful runs, with the inverse charged at the oracle boundary.

At the Issue #102 baseline, the connected $x^8$ example was reviewed prose. PR #111 later checked it in the specified ranked multiplication–exponential–relational-logarithm class. General sheafification, coupled blocks and general specialization lie outside these reciprocal certificates. [Checked connected gap](../../../lean/statements/incidence.md#connected-multiplication-exponential-logarithm-gap)

## Verification commands

Run from `lean/` with Lean 4.36.0:

```sh
lake build CRT.Transformations.Reciprocal.Partition
lake build CRT.Transformations.Reciprocal.Residual
lake build CRT.Transformations.Reciprocal.Differential
lake build CRT.Transformations.Reciprocal.Schedule
lake build CRT.Transformations.Reciprocal.Compiler
lake build CRT.Representations.Sections.WitnessBudget
lake build CRT.Transformations.Reciprocal.Budget
lake build CRT.Transformations.Reciprocal.Localization
lake build CRT.Transformations.Reciprocal.Comparison
lake build CRT.Transformations.Reciprocal.Endpoints
lake build CRT.Transformations.PartitionSchedule
lake build CRT.Transformations.Reciprocal.Kernels
lake build CRT.Representations.Sections.BasedWitness
lake build CRT.Transformations.PartitionWitness
lake build
lake env lean Audit.lean
git diff --exit-code acdaab507cdce6771d98c3bf9ef4bfd94b68f518 -- lean-toolchain lake-manifest.json
git diff --check acdaab507cdce6771d98c3bf9ef4bfd94b68f518
```
