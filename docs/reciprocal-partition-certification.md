# Reciprocal partition certificates

[Issue #102](https://github.com/barriecooper/computational-representation-theory/issues/102) follows accepted PR #101 at baseline `acdaab507cdce6771d98c3bf9ef4bfd94b68f518`. The accepted PR's [CI run 46949067913](https://github.com/barriecooper/computational-representation-theory/actions/runs/46949067913) passed at PR head `a5faf163b01ea1e3f11e03833776c59713ad94d8`. The baseline built under Lean 4.36.0 and the existing pinned Mathlib revision and passed the transitive axiom audit for 2,177 declarations.

The certificates use commutative rings and the independent pairs and reciprocal rows of [PR #91](reciprocal-coarsening-bounds.md). All statements about evaluated derivatives use dual numbers with the original coefficient ring embedded in degree zero. The clock, pair coordinates and their reading are carried by the coordinate projections in the polynomial substitutions. Only active pairs and active groups carry reciprocal equations. An evaluator using a group selector must supply membership of each active pair in its selected group.

| Milestone | Checked in Lean | Remaining research or verification |
| --- | --- | --- |
| M1 · Reconstruction | `Partition`, `forwardPolynomial`, `reversePolynomial` and their evaluation laws. `Partition.reverse_forward` and `Partition.forward_reverse` give both pointwise round trips on compatible active coordinates. The group residual identities give preservation, and the ring-homomorphism laws give naturality in the reconstructed coordinates. The singleton and empty product controls are explicit. `unit_of_group_reciprocal` gives the obstruction from any nonunit pivot. | The one-group case is covered by the finite-group lemmas. There is no bundled solution functor or comparison with the specialized degree-profile models. |
| M2 · Residual certificates | `forward_rows`, `reverse_rows`, `product_sub_one_mem`, `product_linear_term`, `corrected_forward_residual`, and `corrected_reverse_residual`. The finite-set induction adds the next residual times the product of preceding factors, giving a telescoping ideal-membership certificate. The square-ideal statements apply in the polynomial ring itself. Both corrected polynomials have evaluation and coefficient-map laws. | `unit_product_iff` expresses the unit domain for one group on ring-valued points. The localization (A[y,P^{-1}]), the full three overlap row systems in one common ring and their invertible row-change matrices remain as in PR #91. |
| M3 · Differential transport | `dual_pairRows`, `dual_determinant` and `dual_product` compute the relative pair and pivot derivatives. Both `corrected*Polynomial_derivative` theorems evaluate the actual polynomial over dual numbers. The result depends on pair velocities and kills arbitrary incoming reciprocal-slot velocities at consistent points. `dual_graph_discrepancy` gives the correction in terms of the uncorrected reciprocal row. `graphContraction` uses the existing graph append and invertible row change for arbitrary supplied Jacobian, graph derivative and inverse pivot matrices. | The two endpoint Jacobians, graph derivative matrices and diagonal pivots are not assembled from a partition in Lean. Accordingly the evaluated polynomial derivatives are not identified entrywise with both chosen endpoint chain maps, and the specialized degree-one maps, homotopies and their base change are not certified as a single comparison. |
| M4 · Executable arithmetic | `Instruction`, `run_append`, `cost_append`, `run_accumulate`, and `cost_accumulate` cover explicit register operands and composed instruction lists. `reconstruct_at_split` computes all complementary products times a supplied group reciprocal with a (3k)-multiplication schedule on a list of length (k). `batch_spec` verifies ordered output reciprocals using a single inverse and (3k) multiplications for nonempty input and zero charged arithmetic on empty input. `batch_nonempty_none_iff` identifies failure with the oracle's refusal at the total product. | The list interface takes supplied determinants or supplied reciprocals, depending on the operation. A sound oracle must return an actual inverse whenever it succeeds. Applying the schedules separately to disjoint groups gives the linear sum-of-lengths bound. Compiling the entire partition itinerary into one program and checking the residual, Jacobian, derivative, velocity and homotopy tables from PR #91 remain open. The charging convention counts three multiplication instructions per element, including operations at neutral prefixes, and does not model memory or bit costs. |
| M5 · Witnessed budgets | `Path` has associative append and an empty path. `meaning_append`, `charge_append`, `feasible_mono`, `feasible_id` and `feasible_comp` verify the existential coordinatewise budget filtration for any fixed interpretation category and certified edge family. `product_edge_run` and `product_edge_feasible` give a concrete scheduled register-map edge and its composable budget. | The concrete edge is a forward-product stage. The category of inverse semantic maps with both evaluated chain maps and homotopies, its integrated reciprocal edge, and the shared homotopy evaluator from PR #89 remain open. The filtration makes no assertion of intrinsic optimality. |

The batch and complementary-product evaluators share prefix and suffix information through recursion. They take an ordered list and return outputs in that order. The single-register instruction list uses a separate accumulator and explicit initialized inputs. The batch cost is an arithmetic count of successful runs, with the inverse charged at the oracle boundary.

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
lake build
lake env lean Audit.lean
git diff --exit-code acdaab507cdce6771d98c3bf9ef4bfd94b68f518 -- lean-toolchain lake-manifest.json
git diff --check acdaab507cdce6771d98c3bf9ef4bfd94b68f518
```
