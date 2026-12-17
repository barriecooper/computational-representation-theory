# Affine tables and parity substitutions

[Commission](https://github.com/barriecooper/computational-representation-theory/issues/339) · [Predictions](https://github.com/barriecooper/computational-representation-theory/issues/339#issuecomment-7818620414) · [Proof guide](../mathematics/incidence/affine-tables.md) · [Statements](../../lean/statements/incidence.md#affine-tables-and-parity-rows) · [Previous evidence](2026-12-17-moments.md)

Starting at `6a29184`, the following checkpoints on `codex/339-affine` test two coordinate systems for the same signed image.

| Revision | Checked result |
| --- | --- |
| `75aa43f` | Exact image and rank by dual extension |
| `a7c485b` | Sign basis and affine frequency comparison, including translation factors |
| `32cb62d` | Local moments, global squarefree expansion relations and rank |
| `77ccc17` | Affine product degree bound in characteristic two |
| `561f498` | Modular singleton rank including mass |
| `35341ff` | Ordered parity substitution bijection, row comparison, both image and rank transfers |
| `8053261` | All-ones kernel vector with more than four solutions in characteristic two |
| `c7a333e` | Local moment bijection and complete row rank from leaf functions and gate products |

Both predicted mechanisms survive. The checked parity comparison concerns all arrows with the specified empty boundary, two bit leaves and one ternary consumer per even triple. The first two operands determine the third. This is why two-bit tables suffice for every consumer. The singleton and seven-line numerical specializations, group algebra explanation, exterior-square formula, annihilator and change-of-origin explanations and numerical degree bound are paper deductions. No efficiency, positive extension or implementation result is claimed.

## Source comparison

Inspected pinned Mathlib [independence of monoid homomorphisms](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/LinearIndependent/Basic.lean), [finite character orthogonality](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/FiniteAbelian/Orthogonality.lean), [linear duality](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Dual/Lemmas.lean), [finite sums and involutions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean) and [characteristic two](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/CharP/Two.lean). Distinct characters over an integral domain are independent. We use this algebraic input over a field, avoiding analytic hypotheses. Duality identifies functional extension with annihilation of the kernel. The checked [order inversion](../../lean/CRT/Representations/Morphisms/EventMoments.lean) supplies Boolean evaluation. Compare the earlier [integer-valued Walsh sums](../../lean/CRT/Boolean/Quadratic/Walsh.lean).

Classical background includes O’Donnell, [Analysis of Boolean Functions](https://arxiv.org/abs/2105.10386), Abbe, Shpilka and Ye, [Reed–Muller Codes: Theory and Algorithms](https://arxiv.org/abs/2002.03317), and Benson, *Representations and Cohomology I*, for modular representation theory. External PDF and [Stacks Project](https://stacks.math.columbia.edu/tag/0CKL) requests returned HTTP 403 including retries. Direct section checks of those external sources remain unavailable. The elementary arguments and pinned sources above supply the inputs. No literature completeness or priority claim is made for the standard transforms or filtration.

## Verification

Lean 4.36.0 with existing artifacts. Baseline `scripts/lean-dev check` took 0.099 s, `scripts/lean-dev exec lake build CRT` 2.098 s. After interruption the same check took 0.105 s and the targeted ParityRows build 1.247 s. On `c7a333e` the check took 0.109 s and `scripts/lean-dev verify` passed in 23.886 s incremental. The strict transitive audit covered 23,155 declarations (3,460 private) across 665 modules. Both benchmarks passed. The five controls rejected omitted source, stale imported artifact, private transitive forbidden axiom, direct forbidden axiom and misplaced tracked source. No local cache acquisition, refresh or cold build. See the linked commission for development and hosted timing and final revision.
