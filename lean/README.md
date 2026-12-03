# Lean statements and verification

The statement references describe the accepted scope at [the post-PR #128 baseline](https://github.com/barriecooper/computational-representation-theory/commit/1bf2363a34ed8c1101c9b4eb9e980af6cf5ccfff). Checked claims retain their model hypotheses. Conditional checked claims also take an explicit external premise. Use the [mathematical reading paths](../docs/paper-outlines.md) for examples and the [evidence record](../docs/evidence.md) for review and source provenance.

- [Incidence, gluing and extension](statements/incidence.md)
- [Domain-dependent EML complexity](statements/eml.md)
- [Quantitative transformations](statements/transformations.md)
- [Boolean circuits and bounded-interface SAT](statements/boolean-sat.md)
- [Certified observers and bounded TM0](statements/execution.md)

## Reproduce the verification

The accepted baseline pins Lean to `leanprover/lean4:v4.36.0` and Mathlib to
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. See the [toolchain file](lean-toolchain)
and [manifest](lake-manifest.json). With Elan available, run from this directory. Elan reads the toolchain pin
and Lake materialises Mathlib and its dependencies from the committed
manifest.

```sh
lean --version
lake build
lake env lean Audit.lean
git diff --exit-code -- lean-toolchain lake-manifest.json
```

For a Codex Cloud workspace with a read-only home, place the Lean v4.36.0
release under a writable workspace directory, add its `bin` directory to
`PATH`, and set `MATHLIB_CACHE_DIR` to a writable directory. The same
commands then work with the release binaries directly. For a cold checkout, use the cache command in the [Lean workflow](../.github/workflows/lean.yml) before building. Its module list is the maintained list of pinned Mathlib cache entry points.

Record toolchain setup and cache retrieval, cold compilation, incremental checks, audit and proof development separately. The CI job has a ten-minute limit and runs the same build and audit. The
audit checks all declarations belonging to the imported `Incidence`
modules, including generated declarations, and rejects any transitive
axiom other than `propext`, `Classical.choice` or `Quot.sound`.

## Links from the earlier theorem map

The original section links resolve here. Each points to the corresponding detailed reference.

## Incidence quotient and coherence

[Read the statements](statements/incidence.md#incidence-quotient-and-coherence).

## Concrete pushouts and assignment gluing

[Read the statements](statements/incidence.md#concrete-pushouts-and-assignment-gluing).

## Compositional representation and charged gluing

[Read the statements](statements/incidence.md#compositional-representation-and-charged-gluing).

## Weighted stored cost

[Read the statements](statements/incidence.md#weighted-stored-cost).

## Ordered operand DAGs and unfolding counts

[Read the statements](statements/incidence.md#ordered-operand-dags-and-unfolding-counts).

## Incidence unfolding and assignment descent

[Read the statements](statements/incidence.md#incidence-unfolding-and-assignment-descent).

## Principal EML evaluation

[Read the statements](statements/eml.md#principal-eml-evaluation).

## Principal EML fragments

[Read the statements](statements/eml.md#principal-eml-fragments).

## Principal EML arithmetic and scaling

[Read the statements](statements/eml.md#principal-eml-arithmetic-and-scaling).

## Closed constant-one scalars

[Read the statements](statements/eml.md#closed-constant-one-scalars).

## Principal EML scale data

[Read the statements](statements/eml.md#principal-eml-scale-data).

## Principal EML disk powers

[Read the statements](statements/eml.md#principal-eml-disk-powers).

## Principal EML periodicity and the sharp radius

[Read the statements](statements/eml.md#principal-eml-periodicity-and-the-sharp-radius).

## Polynomial ODE for compatible holomorphic EML lifts

[Read the statements](statements/eml.md#polynomial-ode-for-compatible-holomorphic-eml-lifts).

## Conditional multiplicity lower bound

[Read the statements](statements/eml.md#conditional-multiplicity-lower-bound).

### Logarithmic disk-power bounds

[Read the statements](statements/eml.md#logarithmic-disk-power-bounds).

### Radius-one boundary growth

[Read the statements](statements/eml.md#radius-one-boundary-growth).

## Finite principal EML tables and concentric exhaustion

[Read the statements](statements/eml.md#finite-principal-eml-tables-and-concentric-exhaustion).

## Algebraic polynomial lifts

[Read the statements](statements/transformations.md#algebraic-polynomial-lifts).

## Ordered block polynomial lifts

[Read the statements](statements/transformations.md#ordered-block-polynomial-lifts).

## Based presentation contractions

[Read the statements](statements/transformations.md#based-presentation-contractions).

## Sections and intrinsic local–global cost

[Read the statements](statements/incidence.md#sections-and-intrinsic-localglobal-cost).

## Connected multiplication-exponential-logarithm gap

[Read the statements](statements/incidence.md#connected-multiplication-exponential-logarithm-gap).

## Reciprocal partition transport

[Read the statements](statements/transformations.md#reciprocal-partition-transport).

## Specialization and reciprocal obstructions

[Read the statements](statements/transformations.md#specialization-and-reciprocal-obstructions).

## Boolean circuits and Tseitin CNF

[Read the statements](statements/boolean-sat.md#boolean-circuits-and-tseitin-cnf).

## Bounded-interface SAT and semantic summaries

[Read the statements](statements/boolean-sat.md#bounded-interface-sat-and-semantic-summaries).

## Certified event observers and execution

[Read the statements](statements/execution.md#certified-event-observers-and-execution).

## Bounded Mathlib TM0

[Read the statements](statements/execution.md#bounded-mathlib-tm0).
