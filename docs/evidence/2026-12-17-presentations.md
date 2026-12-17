# Presentations and port maps, 17 December 2026

[Commission and advance predictions](https://github.com/barriecooper/computational-representation-theory/issues/333) · [Accepted baseline](2026-12-17-probes.md) · [Account](../mathematics/incidence/probe-presentations.md) · [Checked statements](../../lean/statements/incidence.md#presentations-and-port-maps)

Starting at `5900733`, the following development checkpoints distinguish three uses of recovery.

| Revision | Checked result |
| --- | --- |
| `74214bd` | Cokernel descent from probe lifts without a section |
| `236406d` | Faithful ordered pullback, single-arrow criterion, splitting and span obstruction |
| `05820eb` | Explicit balanced coend equivalence with the realized cokernel |
| `dbc82cf` | Nonsplit shear presentation with successful and failed vector reconstruction |
| `f7086ad` | Comparison on the actual simultaneous-action Hom family, including the missing lift |
| `2d4be4d` | Reachable rows and the constant-one criterion |
| `018353d` | Range from probe lifts, injectivity from exactness |

The predictions survived. The same shear quotient recovers maps for arbitrary targets while one realization misses an identity. On two unary edges the linear projector respects all ordered operators and the output. The constant test excludes every linear combination of substitutions. The fold splits in the original category. On fully reachable objects even the boundary-preserving intertwiner endomorphisms are rigid.

**Scope.** These are conditional linear theorems and explicit controls. They do not assert projectivity of the shear block, fullness of arbitrary diagram semantics, or executability of linear combinations. The syzygy interpretation is a paper deduction. No graded, residue existence, cost or bounded repair theorem is inferred. Classical comparisons and direct pinned source links are in the account. No additional external theorem is assumed.

**Verification.** On Lean 4.36.0 with existing artifacts, `scripts/lean-dev check` took 0.099 s and `scripts/lean-dev exec lake build CRT` took 2.225 s at the baseline. At `018353d`, `scripts/lean-dev check` took 0.098 s and `scripts/lean-dev verify` took 25.793 s incremental. The strict audit covered 22,546 declarations (3,443 private) in 635 modules. Both benchmarks passed. Controls rejected omitted source, stale imported artifact, private transitive forbidden axiom, direct forbidden axiom and misplaced tracked source. No environment refresh, cache acquisition or cold build locally.

During development a dependent rewrite in the path step failed. Applying the coordinate function to the endpoint equality avoided rewriting the path index. Explicit linear-map result types resolved quotient elaboration. No change to proof limits, pins or trust. Documentation overlapped local verification. See the commission for the final revision, timings, hosted evidence and independent review status.

**Complementary control.** After the [researcher relayed Dot’s argument](https://github.com/barriecooper/computational-representation-theory/issues/333#issuecomment-7813774191), `7e23a9d` added the general complex involution average and the isolated-pair substitution on any diagram. The formula witnesses affine membership and Lean checks span membership, the boundary and port equations, idempotence and failure of a single lift. Combining the controls on one diagram is a paper deduction. The new local `scripts/lean-dev check` took 0.086 s and `scripts/lean-dev verify` passed in 21.839 s including 22,564 declarations (3,443 private) across 636 modules, both benchmarks and all five negative controls.
