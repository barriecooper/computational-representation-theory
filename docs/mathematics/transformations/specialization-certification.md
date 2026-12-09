# Specialization, observable extension and reciprocal witnesses

[Topic overview](README.md)

[Issue #104](https://github.com/barriecooper/computational-representation-theory/issues/104) starts at accepted PR #103, merge commit `98dbc5defbb0d5822a8ffa06c449e0ba07a1ca99`. The fixed presentations come from the [relative Jacobian](relative-jacobian-complexes.md), [contraction](presentation-contraction-composition.md), [singular-limit](../../research/singular-limits-and-observables.md) and [witnessed budget](witnessed-presentation-equivalence.md) notes.

| Milestone | Lean declarations in module [CRT.Transformations.Specialization](../../../lean/CRT/Transformations/Specialization.lean) |
| --- | --- |
| M1 · Fixed polynomial data | `specialize_reading` and `specialize_residuals` transport actual evaluations. `specialize_jacobian` specializes the explicit partial derivatives and then their evaluations. `specialize_contraction` and `specialize_comparison` use entrywise transport of the existing maps and homotopies. `specialize_reciprocal` transports a supplied inverse equation. |
| M2 · Scaled row | `scaled_unit_fiber` gives the pointwise equivalence over every coefficient homomorphism with a supplied inverse. `scaled_zero_no_retained_map` uses the point $u=1$. `scaled_jacobian`, `divided_jacobian` and `scaled_row_change` compute the differentials and implement the unit row change. `zero_kernel_cokernel` tests the vector $1$ against the zero and identity differentials. `graph_fiber` and `graph_contraction` give the graph append $z=u^2$ for every parameter. |
| M3 · Redundant row | `duplicate_fiber` checks the same zero functor for the duplicate equations. `duplicate_jacobian` computes the rectangular differential. `rowDifference_annihilates` shows that the functional $(1,-1)$ kills its image. `duplicate_no_homotopy_equivalence` rules out the equations for the degree-one reverse composite to be homotopic to the identity. The functional evaluates to $1$ on the first basis row, so it survives over every nontrivial commutative ring. `negated_graph_contraction` composes invertible row negation with the graph append control. |
| M4 · Algebraic section | `unit_open_solution` checks precisely $y=x,z=x^2$ with a supplied reciprocal. `raw_special_fiber` leaves $y$ free with $z=y^2$. `raw_special_reading_differs` evaluates the same reading $z$ at the extra special point $(0,1,1)$. `localized_section_and_reading` identifies the raw reading on the away localization with the restriction of the base reading. `raw_section_obstruction` and `no_localization_extension_at_zero` certify the reciprocal obstruction, and `universal_special_fiber` uses evaluation of the universal coefficient at zero. |
| M5 · Witness feasibility | `square_raw_finite` and `square_raw_empty_at_zero` compare the same reciprocal requirement across parameter values. `square_observable_finite` uses the class allowing the square without that requirement. `square_schedule` and `square_schedule_cost` certify the single multiplication. The reciprocal instruction has one oracle charge and succeeds with a supplied oracle answer. `reciprocal_schedule_at_zero` rules out success under every sound oracle at zero. |

The matrix identities fix bases, rows and internal columns. They use polynomial partial derivatives and ring homomorphisms, with no flatness assumption. Reselecting pivots or SCCs changes the raw data. The redundant-row obstruction belongs to these presentation complexes. It gives no conclusion about an intrinsic cotangent complex.

The algebraic section uses the same ambient valuation coordinates for $x,y,z$ and the reciprocal slot. For every input $a$ over the base ring, the divided equations give the valuation $(a,a,a^2,0)$, with the fourth coordinate ignored. After localization the raw section uses $(a,a,a^2,t^{-1})$ in the corresponding localized coordinates. The same reading $z$ agrees under restriction. Every candidate extension over a nontrivial zero-parameter ring fails the raw reciprocal equation. The projected pair $(y,z)$ and the chosen observable both have algebraic extensions. This example uses a localization and does not assert a holomorphic extension theorem.

The witness cost counts execution of the chosen square schedule. It assumes a supplied reciprocal when required and excludes checking the residuals, generating the supplied inverse and preparing inputs. The separate one-inverse schedule exposes generation at the oracle boundary. The observable class admits a finite witness even at zero, where the reciprocal-required class has none. These are claims about the specified templates and cost convention.

## Verification

The baseline build audited 3,119 Incidence declarations. The focused and full builds for Issue #104 passed, and the explicit transitive audit checked 3,240 declarations using the existing axiom allowlist. The pin and whitespace checks passed.

From `lean/` under the existing Lean 4.36.0 and Mathlib pins:

```sh
lake build CRT.Transformations.Specialization
lake build
lake env lean Audit.lean
git diff --exit-code 98dbc5defbb0d5822a8ffa06c449e0ba07a1ca99 -- lean-toolchain lake-manifest.json
git diff --check 98dbc5defbb0d5822a8ffa06c449e0ba07a1ca99
```
