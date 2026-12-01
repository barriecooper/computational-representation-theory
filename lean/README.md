# Finite typed incidence quotient pilot

Issue [#14](https://github.com/barriecooper/computational-representation-theory/issues/14)
commissions this pilot against baseline `292c231529505d93fa18b5e7b791ce3988b20933`.

| Declarations | Baseline and classification |
| --- | --- |
| `Signature`, `Diagram`, `Presentation`, `Hom` | Encoding of [Presentations and maps](https://github.com/barriecooper/computational-representation-theory/blob/292c231529505d93fa18b5e7b791ce3988b20933/docs/presentations-and-gluing.md#presentations-and-maps). Ports use ordered `Fin` positions and each vertex and occurrence type carries its own finiteness proof. |
| `Model`, `Assignment`, `Assignment.restrict_id`, `Assignment.restrict_comp` | Encoding of the set-valued instance of [Representation and finite colimits](https://github.com/barriecooper/computational-representation-theory/blob/292c231529505d93fa18b5e7b791ce3988b20933/docs/presentations-and-gluing.md#representation-and-finite-colimits). The same diagram shape describes arbitrary semantic types independently of finite syntax. Assignments preserve every port, with no monicity assumption on witnesses. |
| `kernelPair`, `first`, `second`, `kernelPair_commutes`, `existsUnique_factor` | Encoding of the first paragraph of [Folding and finite unfolding](https://github.com/barriecooper/computational-representation-theory/blob/292c231529505d93fa18b5e7b791ce3988b20933/docs/folding-and-sections.md#folding-and-finite-unfolding). Each kernel-pair component consists of pairs with equal image. The factorisation theorem accepts any type-valued target diagram, including any finite presentation. |
| `equalizes_iff`, `restrictionEquiv` | Encoding of the equaliser statement in [Folding and finite unfolding](https://github.com/barriecooper/computational-representation-theory/blob/292c231529505d93fa18b5e7b791ce3988b20933/docs/folding-and-sections.md#folding-and-finite-unfolding) for assignments in types. The forward function is restriction, and the inverse uses existence and uniqueness. |
| `Examples` | Concrete refinements of the empty-presentation and duplicate-witness examples in the representation note. The example fold has two ordered ports on one vertex and collapses two Boolean-indexed occurrences. The independent image calculation constructs the descended assignment directly. The identity assignment on the source has vertex coherence but gives distinct witnesses over the same tuple, so it cannot descend. |

The factor proof uses classical choice only to select preimages in each
surjective component. Coherence makes the result independent of those
selections. The finiteness fields require neither decidable equality nor
computable enumeration. This pilot verifies the concrete coequaliser and
restriction equivalence. The general categorical, analytic and cost
statements in the baseline are outside its scope.

## Reproduce the verification

With Elan available, run from this directory. Elan reads the toolchain pin
and Lake materialises Mathlib and its dependencies from the committed
manifest.

```sh
lean --version
lake exe cache get Mathlib.Basic.Finite.Prod
lake build
lake env lean Audit.lean
git diff --exit-code -- lean-toolchain lake-manifest.json
```

For a Codex Cloud workspace with a read-only home, place the Lean v4.36.0
release under a writable workspace directory, add its `bin` directory to
`PATH`, and set `MATHLIB_CACHE_DIR` to a writable directory. The same
commands then work with the release binaries directly. The cache command
only fetches the imported Mathlib module and its dependencies.

The CI job has a ten-minute limit and runs the same build and audit. The
audit checks all declarations belonging to the imported `Incidence`
modules, including generated declarations, and rejects any transitive
axiom other than `propext`, `Classical.choice` or `Quot.sound`.
