# Use and verify the Lean library

Build the library below, then [run Euclid’s algorithm](#run-a-small-example) or [apply a theorem about multiplication](#use-the-algebra-results). For the mathematical questions, start with the [introduction](../docs/mathematics/introduction.md).

## Find a selective import

Start with the [question index](statements/README.md#find-a-result-by-question). For [replay work and storage](statements/incidence.md#work-and-storage-for-replay), try “pebbling” or “recomputation”. For [which sensor can I afford?](statements/incidence.md#stopped-innovations-and-expected-reads), distinguish expected reads from the worst path. For [SAT on a supplied tree decomposition](statements/boolean-sat.md#bounded-interface-sat-and-semantic-summaries), check how bag size relates to treewidth.

For [equal traces](statements/incidence.md#equal-traces-and-different-budgets), [product budgets](statements/incidence.md#truncated-multiplication) or [repair costs](statements/incidence.md#quadratic-overlap-energy-and-relation-limits), [try changing the inputs](../docs/research/reuse/second-pass.md).

In the [reference](https://barriecooper.github.io/computational-representation-theory/) search by question or qualified name. Copy the defining import into a fresh client, then use `#check` with the full name. A guide may recommend another entry that also supplies examples or notation. Match the reference revision to the package you use. [Reproduce the client checks](../docs/research/reuse/README.md).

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

## Use the algebra results

What happens to the best approximation to truncated multiplication as the allowed coefficient size grows? The [mathematical argument](../docs/mathematics/incidence/regular-pencils.md#sharp-full-coefficient-error) predicts a precise limit. Here we apply its Lean theorem for every fixed length at least two. The last three lines show the types of the pencil, splitting and joint action results.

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

Use the [thematic source references](statements/README.md) from the same checkout as your imports. Each `CRT.*` import corresponds to a Lean source path. Check the hypotheses of the declaration, including any external premises. See the [evidence index](../docs/evidence/README.md) for verification by revision.

<a name="links-from-the-earlier-theorem-map"></a>
<details>
<summary>Links from the earlier theorem map</summary>

- <a name="incidence-quotient-and-coherence"></a>[Incidence quotient and coherence](statements/incidence.md#incidence-quotient-and-coherence)
- <a name="concrete-pushouts-and-assignment-gluing"></a>[Concrete pushouts and assignment gluing](statements/incidence.md#concrete-pushouts-and-assignment-gluing)
- <a name="compositional-representation-and-charged-gluing"></a>[Compositional representation and charged gluing](statements/incidence.md#compositional-representation-and-charged-gluing)
- <a name="weighted-stored-cost"></a>[Weighted stored cost](statements/incidence.md#weighted-stored-cost)
- <a name="ordered-operand-dags-and-unfolding-counts"></a>[Ordered operand DAGs and unfolding counts](statements/incidence.md#ordered-operand-dags-and-unfolding-counts)
- <a name="incidence-unfolding-and-assignment-descent"></a>[Incidence unfolding and assignment descent](statements/incidence.md#incidence-unfolding-and-assignment-descent)
- <a name="principal-eml-evaluation"></a>[Principal EML evaluation](statements/eml.md#principal-eml-evaluation)
- <a name="principal-eml-fragments"></a>[Principal EML fragments](statements/eml.md#principal-eml-fragments)
- <a name="principal-eml-arithmetic-and-scaling"></a>[Principal EML arithmetic and scaling](statements/eml.md#principal-eml-arithmetic-and-scaling)
- <a name="closed-constant-one-scalars"></a>[Closed constant-one scalars](statements/eml.md#closed-constant-one-scalars)
- <a name="principal-eml-scale-data"></a>[Principal EML scale data](statements/eml.md#principal-eml-scale-data)
- <a name="principal-eml-disk-powers"></a>[Principal EML disk powers](statements/eml.md#principal-eml-disk-powers)
- <a name="principal-eml-periodicity-and-the-sharp-radius"></a>[Principal EML periodicity and the sharp radius](statements/eml.md#principal-eml-periodicity-and-the-sharp-radius)
- <a name="polynomial-ode-for-compatible-holomorphic-eml-lifts"></a>[Polynomial ODE for compatible holomorphic EML lifts](statements/eml.md#polynomial-ode-for-compatible-holomorphic-eml-lifts)
- <a name="conditional-multiplicity-lower-bound"></a>[Conditional multiplicity lower bound](statements/eml.md#conditional-multiplicity-lower-bound)
- <a name="logarithmic-disk-power-bounds"></a>[Logarithmic disk-power bounds](statements/eml.md#logarithmic-disk-power-bounds)
- <a name="radius-one-boundary-growth"></a>[Radius-one boundary growth](statements/eml.md#radius-one-boundary-growth)
- <a name="finite-principal-eml-tables-and-concentric-exhaustion"></a>[Finite principal EML tables and concentric exhaustion](statements/eml.md#finite-principal-eml-tables-and-concentric-exhaustion)
- <a name="algebraic-polynomial-lifts"></a>[Algebraic polynomial lifts](statements/transformations.md#algebraic-polynomial-lifts)
- <a name="ordered-block-polynomial-lifts"></a>[Ordered block polynomial lifts](statements/transformations.md#ordered-block-polynomial-lifts)
- <a name="based-presentation-contractions"></a>[Based presentation contractions](statements/transformations.md#based-presentation-contractions)
- <a name="sections-and-intrinsic-localglobal-cost"></a>[Sections and intrinsic local–global cost](statements/incidence.md#sections-and-intrinsic-localglobal-cost)
- <a name="connected-multiplication-exponential-logarithm-gap"></a>[Connected multiplication-exponential-logarithm gap](statements/incidence.md#connected-multiplication-exponential-logarithm-gap)
- <a name="reciprocal-partition-transport"></a>[Reciprocal partition transport](statements/transformations.md#reciprocal-partition-transport)
- <a name="specialization-and-reciprocal-obstructions"></a>[Specialization and reciprocal obstructions](statements/transformations.md#specialization-and-reciprocal-obstructions)
- <a name="boolean-circuits-and-tseitin-cnf"></a>[Boolean circuits and Tseitin CNF](statements/boolean-sat.md#boolean-circuits-and-tseitin-cnf)
- <a name="bounded-interface-sat-and-semantic-summaries"></a>[Bounded-interface SAT and semantic summaries](statements/boolean-sat.md#bounded-interface-sat-and-semantic-summaries)
- <a name="certified-event-observers-and-execution"></a>[Certified event observers and execution](statements/execution.md#certified-event-observers-and-execution)
- <a name="native-bounded-post-circuits-and-charged-construction"></a>[Native bounded Post circuits and charged construction](statements/execution.md#native-bounded-post-construction)
- <a name="bounded-mathlib-tm0"></a>[Bounded Mathlib TM0](statements/execution.md#bounded-mathlib-tm0)

</details>
