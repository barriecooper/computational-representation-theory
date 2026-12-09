# Use and verify the Lean library

For the mathematical reading route, see the [introduction](../docs/mathematics/introduction.md) and [mathematical topic directory](../docs/mathematics/README.md). This guide covers verification and use of the Lean package.

## Reproduce the verification

Install [Elan](https://github.com/leanprover/elan) and make its `lean` and `lake` shims available on your shell path. With GitHub access to this repository, start from a fresh checkout. Elan selects Lean 4.36.0 from the [toolchain file](lean-toolchain). Lake resolves Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and its dependencies from the [committed manifest](lake-manifest.json).

```sh
git clone https://github.com/barriecooper/computational-representation-theory.git
cd computational-representation-theory/lean
lean --version
lake exe cache get \
  Mathlib.Basic.Finite.Prod \
  Mathlib.Basic.Finite.Sum \
  Mathlib.Basic.Finite.Sigma \
  Mathlib.SetTheory.Cardinal.Finite \
  Mathlib.Algebra.Order.BigOperators.Group.Finset \
  Mathlib.Algebra.BigOperators.Fin \
  Mathlib.Analysis.SpecialFunctions.Complex.Analytic \
  Mathlib.Analysis.Complex.Schwarz \
  Mathlib.Analysis.Complex.HasPrimitives \
  Mathlib.Computability.TuringMachine.PostTuringMachine \
  Mathlib.Logic.Equiv.Fin.Basic \
  Mathlib.Data.ZMod.Basic \
  Mathlib.LinearAlgebra.Quotient.Basic \
  Mathlib.Tactic.Abel \
  Mathlib.Algebra.DualNumber \
  Mathlib.CategoryTheory.Category.Basic \
  Mathlib.Algebra.Order.Pi \
  Mathlib.RingTheory.Localization.Away.Basic \
  Mathlib.Algebra.MvPolynomial.PDeriv \
  Mathlib.LinearAlgebra.Matrix.Adjugate \
  Mathlib.LinearAlgebra.Matrix.NonsingularInverse \
  Mathlib.Algebra.MvPolynomial.NoZeroDivisors \
  Mathlib.Data.Matrix.Block \
  Mathlib.Algebra.MvPolynomial.Funext \
  Mathlib.Algebra.Polynomial.Expand
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true SATBenchmark.lean
lake env lean -DwarningAsError=true EventErasureBenchmark.lean
git diff --exit-code -- lean-toolchain lake-manifest.json
```

For an exact historical reproduction, check out the commit being reviewed before running the commands in `lean/`. The [CI workflow](../.github/workflows/lean.yml) uses the same cache roots and checks the exact PR head. Lake treats warnings as errors and runs Native Post controls as it compiles their modules. The audit compares the current CRT source inventory with the imported module graph and checks transitive axioms for declarations by defining module, including private and generated declarations, allowing `propext`, `Classical.choice` and `Quot.sound`. The cache fetch is separate from the source build. Record setup and cache acquisition separately from compilation, incremental checks and proof development.

The MEL extension proof uses the same-pin `Mathlib.Analysis.Complex.HasPrimitives` cache root for the entire primitive of the logarithmic derivative. The multivariate checkpoint uses `Mathlib.Algebra.MvPolynomial.Funext` for injectivity of polynomial evaluation. The weighted chart proof uses `Mathlib.Algebra.Polynomial.Expand` to track coefficients under transverse power substitution.

## Run a small example

Save this as `ObserverDemo.lean` and run `lake env lean ObserverDemo.lean` from the directory containing your Lake project. This small core-only smoke test uses Euclid’s algorithm. Both runs use the same divisions. One returns the greatest common divisor and the division count, and the other reads the quotients in chronological order.

```lean
import CRT.Examples.Execution.EventExecutionExamples

open Incidence.Instrumentation

#eval euclidCount 21 13
#guard euclidCount 21 13 == (1, 6)
#eval (runEuclid quotientObserver 21 13).2.reverse
#guard (runEuclid quotientObserver 21 13).2.reverse == [1, 1, 1, 1, 1, 2]
```

Explore the [Euclid proof and controls](CRT/Examples/Execution/EventExecutionExamples.lean), the [selected and erased countdown](CRT/Examples/Execution/EventErasureExamples.lean) or the [Boolean circuit examples](CRT/Examples/Boolean/Circuits.lean). The [erasure benchmark](../docs/mathematics/execution/event-erasure.md#native-comparison) and [SAT benchmark](../docs/mathematics/boolean-sat/bounded-interface-sat.md#benchmark) describe source tariffs and measured native runs.

## Use a module from another Lean project

Use a checkout at the revision you want to depend on. Copy its `lean/lean-toolchain` into a separate consumer directory and create this `lakefile.toml`, substituting the absolute path to the producer’s `lean/` directory.

```toml
name = "observer_consumer"

[[require]]
name = "crt"
path = "/absolute/path/to/computational-representation-theory/lean"
```

From the consumer, run the following and save the example above there. The consumer and producer must agree on the dependency pins. The Lake commands can acquire missing dependencies or build missing modules.

```sh
lake update
lake build CRT.Examples.Execution.EventExecutionExamples
lake env lean ObserverDemo.lean
```

The example was tested in a new consumer project with the matching dependencies and build cache already available, using `MATHLIB_NO_CACHE_ON_UPDATE=1 lake update` to skip Mathlib’s automatic cache download. For a read-only home, point `MATHLIB_CACHE_DIR` at a writable cache directory when fetching.

This is same-pin source reuse through a local Lake dependency. An `import` selects a module once Lake can resolve its package. Reusing distributed prebuilt modules and installing independently replayable certificates require the separate [downstream release checks](../docs/contributing/release-readiness.md#downstream-reuse).

## Statement reference

Browse [thematic source references](statements/README.md) for direct module and example links. The Lean source paths follow the public `CRT.*` import names.

The statement references describe the accepted scope at [the post-PR #128 baseline](https://github.com/barriecooper/computational-representation-theory/commit/1bf2363a34ed8c1101c9b4eb9e980af6cf5ccfff). Checked claims retain their model hypotheses. Conditional checked claims also take an explicit external premise. Use the [mathematical reading paths](../docs/mathematics/README.md) for examples and the [evidence record](../docs/evidence/README.md) for review and source provenance.

- [Incidence, gluing and extension](statements/incidence.md)
- [Domain-dependent EML complexity](statements/eml.md)
- [Quantitative transformations](statements/transformations.md)
- [Boolean circuits and bounded-interface SAT](statements/boolean-sat.md)
- [Certified observers and bounded TM0](statements/execution.md)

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

## Native bounded Post circuits and charged construction

[Read the statements](statements/execution.md#native-bounded-post-construction).

## Bounded Mathlib TM0

[Read the statements](statements/execution.md#bounded-mathlib-tm0).
