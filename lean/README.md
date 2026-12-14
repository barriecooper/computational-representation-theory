# Use and verify the Lean library

Build the library below, then [run Euclid’s algorithm](#run-a-small-example) or [apply a theorem about multiplication](#use-the-algebra-results). For the mathematical questions, start with the [introduction](../docs/mathematics/introduction.md).

## Reproduce the verification

Start with Git and the [environment requirements](../docs/contributing/development-environment.md). In a shell, clone the project and record the exact revision. For an earlier result, check out its tag or full commit before setup.

```sh
git clone https://github.com/barriecooper/computational-representation-theory.git
cd computational-representation-theory
git rev-parse HEAD
scripts/lean-dev setup
scripts/lean-dev verify
```

Setup checks the toolchain and fetches missing Mathlib cache entries. Verification builds the library and runs the audit and regression checks. Use the [development environment guide](../docs/contributing/development-environment.md) for requirements, state paths, Codex and historical reproduction. Setup and CI read the same [Mathlib cache roots](../scripts/mathlib-cache-roots.txt). The [toolchain](lean-toolchain) and [manifest](lake-manifest.json) pin Lean and the Lake dependencies.

The [CI workflow](../.github/workflows/lean.yml) checks the exact PR head with the same `scripts/lean-dev verify` command. The [coverage inventory](../docs/contributing/README.md#lean-assurance-coverage) describes the CRT transitive audit, standalone benchmarks, and isolated regression fixtures. Run `scripts/lean-dev audit-tests` to check the fixtures alone. Record setup and cache acquisition separately from compilation, incremental checks and proof development.

## Run a small example

For the commands below, use Elan’s `lake` on your PATH. From the repository root, run `cd lean`. Save this as `ObserverDemo.lean` there and run `lake env lean ObserverDemo.lean` from that directory. This small core-only smoke test uses Euclid’s algorithm. Both runs use the same divisions. One returns the greatest common divisor and the division count, and the other reads the quotients in chronological order.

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

Keep the producer checkout at your chosen revision. Run the following Lake commands in a new directory outside the checkout. Copy its `lean/lean-toolchain` into a separate consumer directory and create this `lakefile.toml`, substituting the absolute path to the producer’s `lean/` directory.

```toml
name = "observer_consumer"

[[require]]
name = "crt"
path = "/absolute/path/to/computational-representation-theory/lean"
```

Copy `ObserverDemo.lean` into the consumer directory before running the commands below. The consumer and producer must agree on the dependency pins. The Lake commands can acquire missing dependencies or build missing modules.

```sh
lake update
lake build CRT.Examples.Execution.EventExecutionExamples
lake env lean ObserverDemo.lean
```

The example was tested in a new consumer project with the matching dependencies and build cache already available, using `MATHLIB_NO_CACHE_ON_UPDATE=1 lake update` to skip Mathlib’s automatic cache download. For a read-only home, point `MATHLIB_CACHE_DIR` at a writable cache directory when fetching.

This is same-pin source reuse through a local Lake dependency. An `import` selects a module once Lake can resolve its package. Reusing distributed prebuilt modules and installing independently replayable certificates require the separate [downstream release checks](../docs/contributing/release-readiness.md#downstream-reuse).

## Use the algebra results

What happens to the best approximation to truncated multiplication as the allowed coefficient size grows? The [mathematical argument](../docs/mathematics/milestone.md#truncated-products-and-the-price-of-approximation) predicts a precise limit. Here we apply its Lean theorem for every fixed length at least two. The last three lines show the types of the pencil, splitting and joint action results.

Use the [consumer configuration above](#use-a-module-from-another-lean-project). Save this as `Use.lean` in that consumer directory.

```lean
import CRT.Algebraic.Deformation.Lifting.FourierLimit
import CRT.Algebraic.Deformation.Lifting.PencilTransport
import CRT.Algebraic.Deformation.Lifting.ModuleReflection
import CRT.Algebraic.Deformation.Lifting.PairedFrames

open Incidence.BilinearTensor Filter Topology

example (n : ℕ) (hn : 2 ≤ n) :
    Tendsto (fun M : ℕ => (M:ℝ)^(3*(n:ℝ)/(n-1 : ℝ)) * fullError n M)
      atTop (𝓝 ((n:ℝ)^(-((n:ℝ)/(n-1 : ℝ))))) :=
  full_error_limit n hn

#check regular_border_pencil_iff
#check module_reflection
#check border_iff_frame_limit
```

Run `lake update` in the consumer directory if you have not already done so. Check that the upstream revisions in your Lake manifest match the producer’s. Then run

```sh
lake build CRT.Algebraic.Deformation.Lifting.FourierLimit \
  CRT.Algebraic.Deformation.Lifting.PencilTransport \
  CRT.Algebraic.Deformation.Lifting.ModuleReflection \
  CRT.Algebraic.Deformation.Lifting.PairedFrames
lake env lean -DwarningAsError=true Use.lean
```

The example application type-checks silently. The three `#check` commands print the theorem statements. This uses a local path
dependency. Keep the checkout pinned separately from the consumer.

## Statement reference

Browse [thematic source references](statements/README.md) for direct module and example links. The Lean source paths follow the public `CRT.*` import names.

Use the statements from the same checkout as your imports. The [version notes](../docs/releases/v0.2.0.md) describe changes and the [verification history](../docs/evidence/2026-12-14-release-preparation.md#review-history) ties checks to revisions. Checked claims retain their model hypotheses. Conditional checked claims also take an explicit external premise. Use the [mathematical reading paths](../docs/mathematics/README.md) for examples and the [evidence record](../docs/evidence/README.md) for review and source provenance.

- [Incidence, gluing and extension](statements/incidence.md)
- [Domain-dependent EML complexity](statements/eml.md)
- [Quantitative transformations](statements/transformations.md)
- [Boolean circuits and bounded-interface SAT](statements/boolean-sat.md)
- [Certified observers and bounded TM0](statements/execution.md)

## Links from the earlier theorem map

<details>
<summary>Earlier section names and their current references</summary>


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

</details>
