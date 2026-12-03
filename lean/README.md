# Theorem map and Lean statements

The checked statements below use the pinned Lean and Mathlib environment. “Checked” here means within the stated hypotheses and without an additional external theorem premise. “Conditional” marks an explicit external premise. The [evidence index](../docs/evidence.md) records reviewed prose, exploratory work and blocked dependencies, with provenance.

| Mathematical question | Main results and dependencies |
| --- | --- |
| How does syntax compose? | Finite typed presentations glue by componentwise pushout. In any fixed type-valued model, [`assignmentEquiv`](Incidence/Pushout.lean#L116) identifies assignments with pairs agreeing on interface vertices and occurrence witnesses. With one componentwise injective leg, [`storedCost_add`](Incidence/Cost.lean#L134) gives the exact weighted interface discount. [Incidence and cost](#concrete-pushouts-and-assignment-gluing) |
| When do sections extend? | Boundary-span transport commutes with restriction. [`glue_holomorphic_sections`](Incidence/HolomorphicSections.lean#L86) glues internally compatible sections on open covers. Local logarithms on the punctured plane read out the identity via exp, but [`no_global_log_section`](Incidence/HolomorphicSections.lean#L38) rules out a global internal logarithm. [Sections and fold descent](#sections-and-intrinsic-localglobal-cost) |
| When does local cost control global cost? | [`intrinsic_le_iff`](Incidence/IntrinsicCost.lean#L44) identifies budget cuts for a fixed class with domain-independent witness costs. The total polynomial DAG degree bound gives exact squaring costs and disconnected controls. The connected two-template class has local cost two and global cost three. In the larger multiplication, exponential and multivalued-logarithm class, the connected $x^8$ result remains reviewed prose. [Witness classes and declarations](#sections-and-intrinsic-localglobal-cost) |
| How does the domain affect principal EML powers? | For constant-one ranked principal EML and positive iteration depth, the sharp open-disk threshold for $z^{2^n}$ about one is $\pi$. There are logarithmic upper bounds below radius one, and at radius one for inverse powers. Fixed-budget exhaustion uses finite syntax and deterministic partial evaluation. The [logarithmic lower bound](Incidence/HolomorphicEMLLogBound.lean#L68) near zero is conditional on `PolynomialMultiplicityEstimate`, using the checked holomorphic EML-to-ODE encoding. [Radius](#principal-eml-periodicity-and-the-sharp-radius) · [Logarithmic bounds](#logarithmic-disk-power-bounds) · [Exhaustion](#finite-principal-eml-tables-and-concentric-exhaustion) |
| What survives transformation and specialization? | Fixed polynomial lifts yield algebraic consistency and degree bounds. Independent-pair reciprocal reconstructions compare fibres and selected evaluated differentials on the determinant-unit open, and charge $4n$ multiplications for the two reconstructions with supplied inputs. Specialization checks fixed polynomial rows and columns, and shows loss of the reciprocal-required witness at zero in a fixed class even though the square reading extends. [Lifts](#algebraic-polynomial-lifts) · [Reciprocal transport](#reciprocal-partition-transport) · [Specialization](#specialization-and-reciprocal-obstructions) |

## Incidence quotient and coherence

Issue [#14](https://github.com/barriecooper/computational-representation-theory/issues/14)
commissioned this pilot against baseline `292c231529505d93fa18b5e7b791ce3988b20933`.
The researcher accepted the pilot in [PR #17](https://github.com/barriecooper/computational-representation-theory/pull/17).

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

## Concrete pushouts and assignment gluing

[Issue #19](https://github.com/barriecooper/computational-representation-theory/issues/19)
commissions the following Lean results against the accepted pilot at
`228ecd6a35a657d0a993fe5a668bdc1ac2964902`. The proof scope is finite
presentations and arbitrary type-valued targets.

| Checked declarations | Prose statement and classification |
| --- | --- |
| [`SpanIdentification`, `Pushout.presentation`, `left`, `right`, `commutes`, `existsUnique_glue`](Incidence/Pushout.lean) | Encoding of the componentwise pushout in the second paragraph of [Presentations and maps](https://github.com/barriecooper/computational-representation-theory/blob/228ecd6a35a657d0a993fe5a668bdc1ac2964902/docs/presentations-and-gluing.md#presentations-and-maps). Each component uses Lean's quotient of the disjoint sum by the equivalence generated by the interface pairs. Port preservation of the two legs makes each port descend. The legs may identify vertices or occurrences. |
| [`Pushout.assignmentEquiv`](Incidence/Pushout.lean) | Set-valued instance of the pushout comparison in the proof of [Representation and finite colimits](https://github.com/barriecooper/computational-representation-theory/blob/228ecd6a35a657d0a993fe5a668bdc1ac2964902/docs/presentations-and-gluing.md#representation-and-finite-colimits). Restriction to the two factors gives the forward map. Quotient descent gives its inverse. Compatibility compares both vertices and occurrence witnesses on the interface. |
| [`pushout_fold_identifies`, `pushout_repeated_ports`, `pushout_empty_keeps_occurrences_distinct`, `pushout_witness_incompatible`](Incidence/PushoutExamples.lean) | Concrete refinements of the gluing and witness examples in those two sections. A noninjective leg forces two right-hand occurrences to coincide, repeated ports retain their common vertex, the two summands remain distinguishable over an empty interface, and equal vertex values can coexist with incompatible witnesses. |

The directed-cycle example and the general categorical comparison remain in the prose note.

## Compositional representation and charged gluing

| Declarations | Content |
| --- | --- |
| [`Composition`](Incidence/Composition.lean) | `Assignment.pullback_id` and `pullback_comp` use whole incidence maps. `Pushout.SpanMap.induced` acts on the pushout, and `pullbackPair` acts on compatible pairs. `assignmentEquiv_natural` and `assignmentEquiv_symm_natural` compare both directions. |
| [`Composition`](Incidence/Composition.lean) | `Pushout.sectionEquiv` uses the same domain and boundary input on both sides, with paired readouts. `sectionEquiv_restrict` and `sectionEquiv_observe` specify restriction and observation. |
| [`CompositionCost`](Incidence/CompositionCost.lean) | `Pushout.composed_within` constructs a fixed-template witness from internally compatible sections. `composed_budget` uses the general weighted sum bound and the exact interface discount when one leg is injective on both components. |
| [`CompositionExample`](Incidence/CompositionExample.lean) | The shared prefix computes $y=x^2$ once. The outputs are $(y^2,y+y)$. The operand-indexed schedules execute the shared and duplicated readouts with respectively two and three multiplications, and one addition each. `sharedOccurrence_bijective` and `duplicatedOccurrence_bijective` match the instructions to the respective pushout occurrences. The instruction witness theorems check the operand value, operation selection and tag. The operation cost theorems identify the schedule totals with stored costs, and `shared_intrinsic` gives the finite cut. `no_glued_tag_mismatch` rules out gluing a specified pair whose occurrence tags differ despite matching vertices and readouts. |
| [`CompositionCost`](Incidence/CompositionCost.lean) | `polynomial_intrinsic_union_of_overlap` reuses the left total polynomial circuit at the same budget when the overlap is nonempty and open. `holomorphic_readout_gluing` uses compatible differentiable lifts over an open cover. `log_readout_obstruction` and `log_uniform_budget_obstruction` give the punctured-plane controls in the fixed logarithm model. |

The arithmetic count charges one addition or multiplication per occurrence in this serial arithmetic model. The analytic result concerns gluing the same observable across input domains. Its polynomial hypothesis supplies an actual reusable template. The logarithm gap applies to the class with two admitted templates and the direct wire disabled.

## Weighted stored cost

The commission uses the baseline that includes the accepted pushout and
global recursion revisions. [Issue #24](https://github.com/barriecooper/computational-representation-theory/issues/24)
· [Baseline `8a9bf09`](https://github.com/barriecooper/computational-representation-theory/commit/8a9bf0936bc09bb6b7ce806245a75c990707c0ef)
· [PR #22](https://github.com/barriecooper/computational-representation-theory/pull/22)
· [Pushout merge `7ef956a`](https://github.com/barriecooper/computational-representation-theory/commit/7ef956ac558ac92d97be66cf4bc446789620957f)
· [PR #23](https://github.com/barriecooper/computational-representation-theory/pull/23)

- `Weights` and `storedCost` specialize the stored cost definition to
  natural-number weights and sum over the finite vertex sorts and occurrence
  labels. Each occurrence contributes once even when its ordered ports
  repeat a vertex. [Lean](Incidence/Cost.lean) · [Stored cost under gluing](https://github.com/barriecooper/computational-representation-theory/blob/8a9bf0936bc09bb6b7ce806245a75c990707c0ef/docs/presentations-and-gluing.md#stored-cost-under-gluing)
- `storedCost_le_of_surjective` verifies the quotient cost inequality.
  [Lean](Incidence/Cost.lean) · [Folding and finite unfolding](https://github.com/barriecooper/computational-representation-theory/blob/8a9bf0936bc09bb6b7ce806245a75c990707c0ef/docs/folding-and-sections.md#folding-and-finite-unfolding)
- `Pushout.storedCost_le` uses the surjective quotient map from each
  disjoint sum. `Pushout.storedCost_add` gives the exact additive identity
  from separate vertex and occurrence cardinality formulas. An injective
  right leg suffices because each right interface image has a unique left
  representative, even if several right representatives map to the same
  left element. [Lean](Incidence/Cost.lean) · [Stored cost under gluing](https://github.com/barriecooper/computational-representation-theory/blob/8a9bf0936bc09bb6b7ce806245a75c990707c0ef/docs/presentations-and-gluing.md#stored-cost-under-gluing)
- The examples check zero vertex weight, empty components, strict decreases
  for a fold and a noninjective pushout, and exact costs for a pushout with
  injective legs. Two folding legs give a counterexample to the exact
  discount. The pushout counts come from explicit equivalences for these
  spans. [Lean examples](Incidence/CostExamples.lean)

These results concern stored incidence counts. They give no executable
quotient construction or runtime estimate.

## Ordered operand DAGs and unfolding counts

[Issue #28](https://github.com/barriecooper/computational-representation-theory/issues/28)
uses main at `7f020178b777fb1605cac6da72ac4c94d56e6b66`, the PR #27 merge,
which includes the PR #26 merge `84d854caceabccecf2550ff361f7978a6c3cdcfb`.

| Declarations in `Incidence.OperandDAG` | Scope |
| --- | --- |
| [`OperandNode`, `OperandDAG`, `Path`, `Reachable`, `finitePath`](Incidence/OperandDAG.lean) | A finite vertex type, a bounded rank decreasing along operands, ordered ports, and indexed outputs. Inputs and named scalars have no operands. Gates of arity zero are still gates. The reachable cone consists of vertices with an output-rooted path. |
| [`pathEquiv`, `multiplicity_recurrence`, `multiplicity_recurrence_ports`, `multiplicity_eq_zero_iff`](Incidence/OperandDAG.lean) | A path is either a root at a designated output occurrence or an extension by its final consumer port. Grouping the sum by consumer multiplies each consumer's multiplicity by the number of its ports targeting the vertex. Multiplicity vanishes exactly outside the cone. |
| [`GateOccurrence`, `unfoldedGateCount_eq`, `unfoldedGateCost_eq`](Incidence/OperandDAG.lean) | One copy per path ending at a gate. The weighted sum can include both the producing occurrence and its result vertex. Shared leaves, scalar constraints and boundary data have separate costs. |
| [`Examples.repeatedSquaring_stored`, `Examples.repeatedSquaring_multiplicity`, `Examples.repeatedSquaring_unfolded`, `Examples.sharedExample_counts`, `Examples.nullaryExample_multiplicity`](Incidence/OperandDAGExamples.lean) | The doubling chain has `n` stored multiplication gates and `2^n - 1` gate copies, including `n = 0`. An independent graph checks repeated ports, a shared gate, distinct and repeated output selections, an unused gate and an unused scalar. A second graph checks two copies of a nullary gate. |

The count follows the baseline [exact unfolding counts](https://github.com/barriecooper/computational-representation-theory/blob/7f020178b777fb1605cac6da72ac4c94d56e6b66/docs/quantitative-composition.md#exact-unfolding-counts)
and the path indexing in [finite unfolding](https://github.com/barriecooper/computational-representation-theory/blob/7f020178b777fb1605cac6da72ac4c94d56e6b66/docs/folding-and-sections.md#folding-and-finite-unfolding).
It uses the same ordered `Fin` positions as incidence syntax and adds DAG-specific
hypotheses at the graph level. The upstream binary, single-output
[`DAG.unfoldAt`, `DAG.fold_unfoldAt` and `DAG.occurrenceTags_unfoldAt`](https://github.com/barriecooper/eml-theory/blob/ef17fcf2b2177ddc542d16a4a453faa1a0a774bc/lean/Formalisation/Circuit.lean)
and [`DAG.evalPointed_unfold`](https://github.com/barriecooper/eml-theory/blob/ef17fcf2b2177ddc542d16a4a453faa1a0a774bc/lean/Formalisation/PointedEvaluation.lean)
provide tree and semantic comparisons. The ordered path counts use classical cardinalities.

## Incidence unfolding and assignment descent

[PR #35](https://github.com/barriecooper/computational-representation-theory/pull/35)
adds the stored, reachable and unfolded incidence presentations in
[Unfolding.lean](Incidence/Unfolding.lean). The fold lands in the reachable
presentation. Its inclusion into stored syntax, port and output equations,
cardinality and weighted cost identities, and value and witness coherence
are documented in the [claim dependencies](../docs/evidence.md#claim-dependencies).
The [examples](Incidence/UnfoldingExamples.lean) include a witness
incompatibility even when vertex assignments coincide.

The claim dependencies link the accepted head, review and CI. The
[analytic plan](../docs/formalisation-readiness.md) proposes a separate
domain semantics and leaves changes to pins and audit coverage for explicit
approval.

## Principal EML evaluation

The [principal semantics](Incidence/PrincipalEML.lean) interprets a one-output
binary DAG with one complex coordinate and fixed complex values for its scalar
labels. `eval_eq_of_reachable` characterizes the partial output by the equations
on the reachable cone. `isOpen_defined`, `analyticOnNhd_output`, and
`eval_eq_some_of_safe` give an analytic complex-valued extension on the safe
locus. `real_on_reachable` applies when all scalar labels have value one, the
input is real, and the output is defined. The [reflection and controls](Incidence/PrincipalEMLExamples.lean)
give the two-gate count, exact principal definedness, the strip identity
`exp 1 - x`, and the excluded cases.

The binary syntax carries no logarithm branch data. In general semantics a
reachable gate can have an operand-domain branch or a holomorphic lift on the
input domain that satisfies `exp (ell_g x) = v_g x`. Such a lift need not factor
through a logarithm on the operand image. Distinct occurrences can have
different lifts, with one coherent lift at each shared gate. A future
principal-to-existential inclusion can use the principal log of each reachable
right operand where the principal evaluator is defined. See [Issue #38](https://github.com/barriecooper/computational-representation-theory/issues/38).

## Principal EML fragments

[Issue #41](https://github.com/barriecooper/computational-representation-theory/issues/41)
extends a base DAG with [ranked gate fragments](Incidence/PrincipalEMLFragments.lean).
Each original vertex is embedded once, with its node, ordered operand edges and
partial evaluation preserved. New gate operands select existing wires or
earlier new gates. This permits repeated operands and shared constants without
duplicating their producers. The stored gate count increases by exactly the
number of appended vertices.

| Fragment | Added stored gates | Hypotheses throughout the domain |
| --- | ---: | --- |
| Real shift by `b - a` | 4 | The operand is in the open strip `abs (im w) < π`. Supplied wires give `Log a`, `Log b`, and one, with `a, b > 0` real. |
| Principal logarithm | 3 | The operand lies in the slit plane. A supplied wire gives one. |
| Subtraction | 5 | The minuend has positive real part and the subtrahend is in the open strip. A supplied wire gives one. The three-gate logarithm is included. |
| Subtraction from zero | 9 | The subtrahend is in the open strip. Supplied wires give a real `r > 0`, `Log (r + 1)`, zero, and one. |

The circuit and scalar valuation are fixed throughout the domain. Each
representation theorem implies uniform definedness via `Represents.definedOn`.
The counts start above the supplied wires, whose existing producers belong to
the base circuit. Closed synthesis from one is outside this result. The
certificates use principal logarithms on the slit plane. General holomorphic
lifts require their own witnesses and can use different values.

The [controls](Incidence/PrincipalEMLExamples.lean) check a nonzero real shift,
rejection at both strip boundaries, rejection of zero as the input of the
logarithm fragment, subtraction from zero using `r = exp 1 - 1`, and subtraction
with a shared operand wire.

## Reproduce the verification

The accepted baseline pins Lean to `leanprover/lean4:v4.36.0` and Mathlib to
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. See the [toolchain file](lean-toolchain)
and [manifest](lake-manifest.json). With Elan available, run from this directory. Elan reads the toolchain pin
and Lake materialises Mathlib and its dependencies from the committed
manifest.

```sh
lean --version
lake exe cache get Mathlib.Basic.Finite.Prod Mathlib.Basic.Finite.Sum Mathlib.Basic.Finite.Sigma Mathlib.SetTheory.Cardinal.Finite Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Algebra.BigOperators.Fin Mathlib.Analysis.SpecialFunctions.Complex.Analytic Mathlib.Algebra.MvPolynomial.PDeriv Mathlib.LinearAlgebra.Matrix.Adjugate Mathlib.LinearAlgebra.Matrix.NonsingularInverse Mathlib.Algebra.MvPolynomial.NoZeroDivisors Mathlib.Data.Matrix.Block
lake build
lake env lean Audit.lean
git diff --exit-code -- lean-toolchain lake-manifest.json
```

For a Codex Cloud workspace with a read-only home, place the Lean v4.36.0
release under a writable workspace directory, add its `bin` directory to
`PATH`, and set `MATHLIB_CACHE_DIR` to a writable directory. The same
commands then work with the release binaries directly. The cache command
fetches the imported Mathlib modules and their dependencies.

The CI job has a ten-minute limit and runs the same build and audit. The
audit checks all declarations belonging to the imported `Incidence`
modules, including generated declarations, and rejects any transitive
axiom other than `propext`, `Classical.choice` or `Quot.sound`.

## Principal EML arithmetic and scaling

[`PrincipalEMLArithmetic.lean`](Incidence/PrincipalEMLArithmetic.lean) reuses
the ranked fragments with the original wires embedded in each extension.
`WireValue` gives the supplied wire values throughout the input domain under
one fixed scalar valuation. Each `Represents` theorem gives uniform principal
definedness via `Represents.definedOn`.

| Circuit | Added stored gates | Required supplied wires besides operands |
| --- | ---: | --- |
| Small subtraction | 13 | Zero, `Log 3`, one |
| Small addition | 22 | Two, zero, `Log 3`, one |
| Small multiplication | 68 | Two, zero, `Log 2`, `Log 3`, one |
| Positive scaling on the right half-plane | 8 | `Log p`, `Log q`, one, with `p,q > 0` and `q - p = log c` |
| Positive scaling of a small wire | 17 | Zero, `Log 2`, `Log p`, `Log q`, `c`, one, with the same relation |

Small operands have norm strictly less than one half. Shifting the minuend
by two makes its real part positive. Subtracting the second operand, or its
negation for addition, leaves the imaginary part strictly below one in
magnitude before the downward shift. For scaling, any `c > 0` admits the
required shift data, for example `p = 1 + max 0 (-log c)` and
`q = 1 + max 0 (log c)`. The principal logarithm of the right-half-plane
input has imaginary part strictly below `π/2` in magnitude. For small
scaling, the initial real shift by one makes the input's real part greater
than one half. The scaled intermediate still has positive real part, and
the final subtrahend is the supplied real scale. The scaled result has no
strip or magnitude bound.

The costs are increments above the supplied circuit. Producing any supplied
wire, including the scale-dependent logarithms, is outside these increments.
The results concern principal evaluation. Closed synthesis from one and
general holomorphic lifts require separate evidence. The examples exercise
shared input wires on the whole small disk and scaling `i/4` by `100` to
`25i`, whose imaginary part exceeds `π`. The multiplication controls cover zero, opposite signs, a nonreal
product and a square that uses the same input wire twice.

Multiplication forms `A = u + 1` and `B = v + 1`, both with real part
greater than one half and argument magnitude less than `π/4`. The general
shifted addition applies to `Q = Log A` and `R = Log B` because
`Re Q > -log 2 > -2` and the imaginary part of their sum has magnitude
less than `π/2`. Exponentiating gives `AB` with positive real part.
The final subtraction uses the separately constructed `u + v + 1`,
whose imaginary part has magnitude less than one. The gate count includes
22 for the original sum, 4 to shift that sum, 14 for the two shifted logs,
22 for their sum, 1 for exponentiation and 5 for the final subtraction.

## Closed constant-one scalars

[Issue #46](https://github.com/barriecooper/computational-representation-theory/issues/46)
commissions [scalar synthesis](Incidence/PrincipalEMLScalars.lean) with
one scalar leaf under `scalarOne`, accepted in [PR #47](https://github.com/barriecooper/computational-representation-theory/pull/47). The `Closed` predicate rules out
coordinate vertices throughout the stored graph. Each representation
theorem uses the same valuation for every complex input.

The bootstrap computes `e = E(1,1)`, `0 = E(1,E(e,1))`,
`t = E(1,e) = e-1`, and the three-gate principal logarithm of `t`.
Then `d = E(Log t,e) = e-2` and `2 = E(1,E(d,1))`.
The log of two and zero supply the two log wires for the shift by one.
The shift gives three, followed by its principal log. Every right operand
is one, a positive real, or the exponential of a real, so all branch
checks use the positive real axis. The bootstrap stores exactly 20 gates.

`positiveIntegers n` supplies all integers from one through `n+1`, using
the existing one, two and three wires. Each successor above three adds
four gates and embeds every old vertex once, preserving its ordered
operand edges and evaluation. `positiveInteger n` selects the last wire
as output at no added gate cost, for a total of `20 + 4 * (n - 2)`.

`positiveRational m n` selects the positive numerator `m+1` and denominator
`n+1` from a single bank. Two three-gate logarithms, a 13-gate shifted
subtraction and a one-gate exponential implement
`exp(Log(m+1) - Log(n+1))`. Both logs are real and the first is
nonnegative, which gives the shifted subtraction's half-plane and strip
hypotheses. The total is `40 + 4 * (max m n - 2)`. `positiveReciprocal n`
uses numerator one for a total of `40 + 4 * (n - 2)`. These are stored
counts with natural-number subtraction. The
[controls](Incidence/PrincipalEMLScalarExamples.lean) also check five,
one quarter and five thirds.

## Principal EML scale data

[Issue #48](https://github.com/barriecooper/computational-representation-theory/issues/48)
uses the [scale data module](Incidence/PrincipalEMLScaleData.lean) above
an existing circuit with wires for one, zero, $\log 2$, $\log 3$, and a
positive real base $B \ge 1$. The circuit and valuation are fixed throughout
the domain. The three-gate principal logarithm computes the real
$t = \log B \ge 0$, and one exponential of the supplied log of two gives
the shared wire for two.

| Construction | Output scale $c$ | Shift parameters $(p,q)$ | Added stored gates |
| --- | --- | --- | ---: |
| Normalization | $B^{-1}$ | $(1+t,1)$ | $21$ |
| Restoration after $k$ doublings | $B^{2^k}$ | $(1,1+2^k t)$ | $12 + 22k$ |

Each certificate supplies wires for both shift parameters and their
principal logarithms, and proves $q-p = \log c$. Both constructions
reuse zero as the principal logarithm of one. A four-gate shift followed
by a three-gate logarithm produces the other parameter and its log.
Normalization uses the same $t$ for the shift and for the nine-gate
negation followed by a single exponential. At each restoration step
`shiftedAddition` selects the same prior log wire at both operands and
adds exactly 22 gates. The iteration type records the value
$2^k t$, its nonnegativity, and the exact accumulated count for every $k$.
One final exponential computes the restoration scale.

Each inclusion preserves every stored vertex, its node, its ordered operands,
and its partial evaluation at any input and valuation. The resulting
scale output and auxiliary logs can be used by `positiveScaling` on the
right half-plane and `smallScaling` on the small disk. The
[controls](Incidence/PrincipalEMLScaleExamples.lean) use both scaling
theorems on a circuit with a coordinate input and check the earlier
wire values. They also check base one, base two with zero and two
doublings, and reciprocal values.

The closed instances use one `IntegerBank` for base $B=n+1$ and the
constant-one valuation on all complex inputs. The total stored counts are
$41 + 4\max(n-2,0)$ for normalization and
$32 + 4\max(n-2,0) + 22k$ for restoration. The integer bank cost is
linear in the base magnitude, and the restoration increment is linear
in $k$. The scale-data module certifies the auxiliary wires and their
counts for the disk-power construction below. Arbitrary real synthesis
and in-circuit sign testing remain outside the certified scope.

## Principal EML disk powers

[Issue #50](https://github.com/barriecooper/computational-representation-theory/issues/50)
commissions the [disk-power construction](Incidence/PrincipalEMLDiskPower.lean).
For every real $0<r\le\pi$ and natural $n$, `diskPower` constructs one
finite principal EML DAG with fixed valuation `scalarOne`. Its output
is defined throughout the open disk $\|z-1\|<r$ and equals $z^{2^n}$ there.
The constructed circuit has exactly $90n+126$ stored gates.

The construction takes $C=5$ and $B=11$ for all radii, using $\pi\le 4$.
It shifts the coordinate by five with the synthesized log of six and
zero as the log of one. Even at $r=\pi$, the open disk implies
$|\operatorname{Im}z|<\pi$, which is sufficient for the shift.
The shifted coordinate has positive real part and can be scaled by
$1/11$. The same normalization data scale the synthesized five to
$5/11$. Direct subtraction gives $w=z/11$, with $\|w\|<1/2$ by the
triangle inequality. Each squaring selects the same wire at both
operands of the certified small multiplication and preserves that
norm bound. The original scale log is doubled $n$ times and restored
with its shift data. Small scaling multiplies the final small wire by
$11^{2^n}$.

| Stored producers | Gates |
| --- | ---: |
| One integer bank through eleven, with a coordinate leaf | 52 |
| Scale seed and reciprocal data | 21 |
| Log of six and coordinate shift | 7 |
| Scaling the shifted coordinate and five, then subtracting | 21 |
| Small multiplication and logarithm doubling | $68n + 22n$ |
| Final scale data and small scaling | 25 |

The count includes all stored producers, including the reciprocal output
that is unused by positive scaling. The [controls](Incidence/PrincipalEMLDiskPowerExamples.lean)
cover $r=\pi$, $r=1$, evaluation at zero when $r>1$, and zero, one and
two squarings. This is an upper bound on minimum stored cost.

## Principal EML periodicity and the sharp radius

[Issue #52](https://github.com/barriecooper/computational-representation-theory/issues/52)
uses safety at zero to exclude a coordinate leaf at the right port of every
reachable gate. Rank induction gives equality of reachable non-coordinate
values at inputs with the same exponential. For a coordinate at a left
port, the gate only uses its exponential. Repeated ports select the same
operand independently, and safety is propagated only along reachable paths.
The partial evaluations agree when both inputs belong to the defined domain.

The [sharp-radius module](Incidence/PrincipalEMLPeriodicity.lean) proves that
for $r>0$ and $n>0$, a single finite principal EML circuit with a fixed
complex scalar valuation represents $z^{2^n}$ throughout the open disk
about one exactly when $r\le\pi$. The same criterion holds with all scalar
values fixed to one. For $r>\pi$ the overlap with the period translate is
open and contains $1-\pi i$. Two points above that midpoint and its
translate have different moduli, so their positive powers differ.
A scalar output would have to agree at zero and one. A coordinate
output disagrees at minus one since the exponent is even. The general
polynomial consequence remains in the prose proof.

The [controls](Incidence/PrincipalEMLPeriodicityExamples.lean) use the
coordinate output for $n=0$ at every radius, with an unreachable repeated-port
gate that is unsafe at zero. They also check reflection periodicity, coordinate nonperiodicity, and
the open endpoint $r=\pi$ for positive $n$.

## Polynomial ODE for compatible holomorphic EML lifts

[Issue #54](https://github.com/barriecooper/computational-representation-theory/issues/54)
uses [compatible assignments](Incidence/HolomorphicEMLODE.lean) on an open set
containing the chosen basepoint. At each reachable gate with ordered operands
`u, v`, a holomorphic lift `ell` satisfies `exp ell = v` and
`g = exp u - ell`. A shared producer has one assigned value and one lift.
Principal-safe evaluation supplies such an assignment on its open safe locus.

The state has the input coordinate and, for each distinct reachable gate,
the three coordinates `g, H = exp u, R = 1/v`. Each gate's derivative
polynomial references its producers in their ordered ports. The field uses
`x' = 1`, `g' = H u' - R v'`, `H' = H u'` and `R' = -R² v'`.
These are equations for the holomorphic trajectory, and the first component
makes the field nonsingular. An output projection recovers a gate or input
output. A scalar output uses a constant polynomial.

With `s` distinct reachable gates, the dimension is exactly `3s+1` because
fixed scalars are complex coefficients, including in the constant-one case.
The construction makes no claim about computing arbitrary scalar values.
The degree induction counts reachable gates at or below each rank. For
every gate, its own membership witnesses a strict increase in the count
from either producer. The field has degree at most `s+1` and the output
has degree at most one. With zero reachable gates the sole field component
is the constant one. The dimensions and degree bound are for the original
DAG and do not use an unfolded tree or count expanded monomials.

## Conditional multiplicity lower bound

[Issue #56](https://github.com/barriecooper/computational-representation-theory/issues/56)
uses Gal Binyamini’s *Multiplicity Estimates: A Morse-Theoretic Approach*,
arXiv:1406.1858v2 (13 August 2015), §1.3, Corollary 1, equation (4).
The title in the issue differs from the title on this version. In the
paper’s notation, equation (1) uses component degrees at most δ and
polynomial degree at most d. Corollary 1 assumes d ≥ N−1, a nonsingular
point and finite multiplicity along its local complex trajectory. The
Lean proposition `PolynomialMultiplicityEstimate` uses upper bounds
`p, q` corresponding to d, δ, with q ≥ 1, and labels the complex
coordinates by a nonempty finite type of cardinality N. The analytic
solution is parameterized by complex time with basepoint at time zero.
Finite analytic order expresses that the restriction has a nonzero germ.
[Source](https://arxiv.org/pdf/1406.1858v2#page=4)

The ODE, dimension, degree and reachable gate count are proved in Lean.
The numerical bound takes the external estimate as an explicit theorem
parameter. For n > 0, a coordinate or scalar leaf cannot have order
2ⁿ at zero, so the count s of distinct reachable gates is positive.
With N = 3s+1, p = 3s and q = s+1, the estimate gives
`2^n ≤ 2^(3s+2) * (3s(s+1))^(3s+1)`.
The principal representation supplies a compatible assignment on
its open safe locus. A representation on any neighbourhood of zero
supplies the required germ equality there. The bound increases with
positive s and thus also holds with the stored gate count. It applies
for any fixed scalar valuation, including constant one, on open disks
about one with 1 < r ≤ π. At r = 1 zero lies on the boundary.

The logarithmic consequence is checked in `HolomorphicEMLLogBound.lean`. If s < n,
then 3s+2 ≤ 5s, 3s+1 ≤ 4s and 3s(s+1) ≤ (n+2)³. Taking natural
logarithms gives n log 2 ≤ 17s log(n+2). If s ≥ n, the same inequality
follows from log(n+2) ≥ log 2. Hence s ≥ (log 2 / 17) n / log(n+2),
uniformly even when the neighbourhood and scalar valuation vary with n.
The stored count satisfies the same lower bound.

Future work can assess what the DAG-to-dynamics construction contributes
to feedback models and deformation arguments. Those connections remain
exploratory.

### Logarithmic disk-power bounds

[`exists_diskPower_log_upper`](Incidence/PrincipalEMLLogDiskPower.lean#L139) constructs a ranked principal EML circuit for
`z ^ (2 ^ n)` on the whole disk `oneDisk r` when `0 < r < 1`. It uses
`scalarOne` and at most `A + 44 * (1 + Nat.log 2 (n + 1))` stored gates,
where `A` depends only on the radius. The `n = 0` circuit has one coordinate
vertex and zero gates. For positive `n`, a binary accumulator builds
`n * Real.log 2` by recursively halving the index, then doubling the shared
prefix and adding the shared log-two wire if the low bit is set. The exact
increment `binaryLogCost n` includes its seed. The construction synthesizes
the positive integer shift, scales both the shifted logarithm and the shift
using shared data, subtracts, and exponentiates.

[`exists_diskInversePower_log_upper`](Incidence/PrincipalEMLLogDiskPower.lean#L183)
constructs a ranked principal EML circuit for `(z ^ (2 ^ n))⁻¹` on all of
`oneDisk 1` with `scalarOne` and at most
`40 + 44 * (1 + Nat.log 2 (n + 1))` stored gates. The circuit forms
`1 - log z` by principal-safe reflection, shares the binary scale data for
the shifted log and the constant one, subtracts the scaled constant, and
exponentiates. Strict positivity of the shifted log's real part follows from
`‖z‖ < 2`; the argument needs no uniform lower bound on `‖z‖`. The checked
specializations at `n = 0, 1, 9` give `z⁻¹`, `(z ^ 2)⁻¹`, and
`(z ^ 512)⁻¹`. [Issue #94](https://github.com/barriecooper/computational-representation-theory/issues/94)

[`Represents.reachable_power_log_bound`](Incidence/HolomorphicEMLLogBound.lean#L61) and
[`Represents.reachable_power_lower_bound`](Incidence/HolomorphicEMLLogBound.lean#L68) give the logarithmic inequality and
quotient bound for the distinct reachable gate count, respectively. They
retain the explicit `PolynomialMultiplicityEstimate` hypothesis, an
arbitrary fixed scalar valuation, `0 < n` and a neighbourhood of zero. The
stored-count and disk corollaries follow. The disk versions apply for every
`r > 1`, including `1 < r ≤ Real.pi`. [Issue #76](https://github.com/barriecooper/computational-representation-theory/issues/76)


### Radius-one boundary growth

[`DefinedOn.differentiableOn_reachable`](Incidence/PrincipalEMLBoundary.lean#L104),
[`DefinedOn.reachable_value_im_eq_zero`](Incidence/PrincipalEMLBoundary.lean#L115),
[`DefinedOn.mapsTo_right_slitPlane`](Incidence/PrincipalEMLBoundary.lean#L109) and
[`DefinedOn.right_re_pos`](Incidence/PrincipalEMLBoundary.lean#L121)
use output definedness to get holomorphicity and real-valuedness of reachable
wires and positivity of the logarithm operands on the real interval.
[`slitPlane_boundary_bounds`](Incidence/PrincipalEMLBoundary.lean#L28)
uses Mathlib's Schwarz lemma to bound a positive real restriction of a
holomorphic slit-plane map between the two squared ratios in the
[boundary argument](../docs/principal-power-domains.md#a-boundary-bound-for-reachable-logarithm-operands).

[`DefinedOn.exp_re_ge_boundary`](Incidence/PrincipalEMLBoundary.lean#L131)
gives a wire-dependent constant `c > 0` with `c * x ^ 2 ≤ exp (Re Y(x))`
for `0 < x < 1`. [`not_represents_power_final_exp`](Incidence/PrincipalEMLBoundary.lean#L360)
rules out `z ^ m` for natural `m > 2` on the full disk when the output is a
gate whose right wire has value one throughout the disk.
[`DefinedOn.not_reachable_mul_log`](Incidence/PrincipalEMLBoundary.lean#L379)
rules out agreement of a reachable wire with `m * Log z` even on the
positive radius alone. [`exists_inverse_square_boundary_control`](Incidence/PrincipalEMLBoundary.lean#L498)
checks the sharp growth exponent using the inverse-square construction.
The original shifted inverse-square recipe for the positive square is a prose argument. [Issue #96](https://github.com/barriecooper/computational-representation-theory/issues/96)


[Issue #112](https://github.com/barriecooper/computational-representation-theory/issues/112)
adds the following radius-one checks in [PrincipalEMLBoundary.lean](Incidence/PrincipalEMLBoundary.lean).

| Declaration | Checked statement |
| --- | --- |
| `Represents.power_output_gate` | The coordinate and literal-one leaves cannot represent `z ^ m` for `m ≥ 2`. |
| `Represents.final_power_boundary_bounds`, `Represents.final_power_exp_le_log` | On `0 < x < 1`, both final operands are real, the right operand is positive, and the represented power gives the real exponential-minus-log identity. The left exponential lies between `c * x ^ 2` and `1 + log (4 * V(1)) + 2 * log (1/x)`. A constant multiple of `log (1/x)` bounds it on `0 < x ≤ exp (-1)`. |
| `Represents.final_power_relative_error`, `Represents.final_power_ratio_tendsto` | The ratio `log(V)/exp(Y)` has positive error from one at most `(1/c) * x ^ (m-2)` for `m ≥ 2`. For `m > 2` the ratio tends to one from below and the right operand is eventually greater than one. |
| `exists_square_final_exp` | Degree two is attained by a final pure-exponential gate. The checked square, its principal log and the exponential fragment give the witness. |
| `slit_growth_allows_scaled_power` | Slit-plane holomorphic data and the real-axis growth estimates allow residuals of arbitrarily high nonzero order, given by `(z/2)^m`. The data carry no stored-syntax hypothesis. |

## Finite principal EML tables and concentric exhaustion

[Bounded tables are finite](Incidence/PrincipalEMLExhaustion.lean#L38). Each
table has a coordinate leaf, a literal-one leaf, ordered binary gates with
earlier references, and a designated output. Normalization orders gates by
rank with a finite tie-breaker, identifies duplicate leaves, and retains the
exact stored gate count. [`normalize_eval`](Incidence/PrincipalEMLExhaustion.lean#L276)
preserves the partial result at every complex input, including undefinedness.
[`realize_storedGateCount`](Incidence/PrincipalEMLExhaustion.lean#L132) and
[`realize_eval`](Incidence/PrincipalEMLExhaustion.lean#L152) show that the
realized circuit has exactly the table's count and the same partial evaluation.

[`hasBoundedPrincipalEML_oneDisk_iff`](Incidence/PrincipalEMLExhaustion.lean#L397)
gives the exact stored-budget equivalence for an arbitrary fixed observable.
A single circuit on the full open disk restricts to every smaller concentric
disk. Conversely, if every table failed somewhere on the full disk, one
smaller concentric disk would contain a counterexample for each table, which
would contradict its circuit witness at the same budget. The
[controls](Incidence/PrincipalEMLExhaustion.lean#L476) cover both zero-budget
leaf outputs and an unused undefined gate with repeated operands.
[Issue #98](https://github.com/barriecooper/computational-representation-theory/issues/98)

The [finite counting declarations](Incidence/PrincipalEMLExhaustion.lean) in
[Issue #112](https://github.com/barriecooper/computational-representation-theory/issues/112)
use `EMLTable.pad_eval` to preserve partial evaluation under padding and
`EMLTable.card_le` to count the padded tables by their ordered operands and
output. `card_boundedPowerIndices_le` injects budget-feasible indices into
these tables by evaluation at a point in `(0,1)`. The disk corollary works at
every positive radius about one. `most_powerIndices_beyond_budget` certifies
the finite threshold and the [boundary note](../docs/principal-power-domains.md#exhaustion-and-gate-counts)
derives the most-index asymptotic in prose.

## Algebraic polynomial lifts

[PolynomialLift.lean](Incidence/PolynomialLift.lean) fixes a square residual
$F$ over $\mathbb C$ with variables $x,y_1,\ldots,y_m$. The Jacobian $J=D_yF$,
determinant $\Delta=\det J$ and partial $F_x$ are formed in the base ring.
The two ambient rings rename the base variables and adjoin independent
coordinates $R$ or $B_{ij}$. The derivation sends each generator to its
field component and agrees with $D_U P=\sum_i U_i\partial_i P$.

| Lift | Field and defect | Checked ambient identities |
| --- | --- | --- |
| Reciprocal | $V=-R\operatorname{adj}(J)F_x$, $H=\Delta_x+D_y\Delta\,V$, $U=(1,V,-R^2H)$, $C=R\Delta-1$ | $D_U C=-RHC$, $D_U F=-CF_x$ |
| Inverse matrix | $V=-BF_x$, $K=D_U J$ computed from $(1,V)$, $U=(1,V,-BKB)$, $E=BJ-I$ | $D_U E=-BKE$, $D_U F=(I-JB)F_x$ |

The inverse-locus theorem evaluates the polynomials at an ambient point
and uses $BJ=I$ to obtain $JB=I$ over $\mathbb C$, so $D_U F=0$ there.
Analytic germ correspondence is covered by the
[reviewed mathematical argument](../docs/regular-implicit-differential-presentations.md#local-correspondence).

[PolynomialLiftDegree.lean](Incidence/PolynomialLiftDegree.lean) bounds
total degree componentwise. For $m\ge1$ and $\deg F_i\le d$ with $d\ge2$,
put $a=m(d-1)$. The determinant and adjugate bounds are $a$ and
$(m-1)(d-1)$, respectively. The reciprocal velocity and slope bounds are
$a+1$ and $2a$. The inverse velocity and slope bounds are $d$ and $2d-2$.
The resulting dimension and degree profiles are $(m+2,2a+2)$ and
$(1+m+m^2,2d)$. A profile lists the exact ambient coordinate count and
the upper bound for the degree of every field component.

The partial-derivative bound uses truncated natural subtraction and
includes zero and constant polynomials. The determinant proof starts
with the empty determinant, which also covers the $1\times1$ adjugate
minor. For affine residuals, both slopes vanish and each full field has
degree at most one. General constant-pivot reductions remain deferred.

## Ordered block polynomial lifts

[BlockPolynomialLift.lean](Incidence/BlockPolynomialLift.lean) fixes finitely
many blocks in a supplied topological order. Coordinates are tagged by block, and
the input and auxiliary coordinates embed by the two injections into a sum.
The support condition on each residual permits the input, its own block and
its declared parents. `jacobian_zero` and `jacobian_zero_above` prove the
corresponding zero blocks. `velocity_eq` gives the forward recursion with the
two branch formulas `reciprocal_velocity` and `inverse_velocity`.

The `reciprocal_residual` and `inverse_residual` identities use the forcing
term with all parent velocities. The `reciprocal_defect` and `inverse_defect`
identities use the full ambient derivation, including auxiliary directions.
The two `eval_…_residual` theorems show that the evaluated residual
derivative vanishes wherever the corresponding evaluated defect vanishes.

[BlockPolynomialLiftDegree.lean](Incidence/BlockPolynomialLiftDegree.lean)
checks the exact raw coordinate count in `card_ambient`. `degree_velocity`
bounds each velocity by `bound`, with weights $s_iq_i+1$ or $q_i+1$ and
parent maximum including zero. Here block $i$ has $s_i$ coordinates and
residual degrees at most $q_i+1$. `degree_delta` gives the determinant bound.
The update theorems give the bounds $\delta_i+1+L_i$ for a determinant of
positive degree $\delta_i$ and $q_i+1+L_i$ for inverse updates when $q_i>0$.
All auxiliary coordinates are retained in this construction. Omitting a
constant pivot requires a separate invariant substitution proof.

[IndependentPairProfiles.lean](Incidence/IndependentPairProfiles.lean) checks
the six-pair counts and nondominance in the mixed group model with the reviewed
degree labels $4g+1$ and $3$ for reciprocal and inverse groups of $g$ pairs.
The label comparison quantifies over all lists of nonempty groups covering
six pairs. Its scope is the stated construction family.

[IndependentPairDegree.lean](Incidence/IndependentPairDegree.lean) proves
exact degree $4g+1$ for the expanded reciprocal update when $g>0$.
Specializing one $v$ to zero and all other variables to a single variable
leaves one term of strictly highest degree. The proof also bounds every
monomial in the unspecialized update. The link from the expanded expression
to the recursively assembled field and the exact inverse-group degree
remain reviewed mathematical calculations.
[Reviewed block and coarsening calculations](../docs/admissible-block-coarsenings.md) ·
[Issue #82](https://github.com/barriecooper/computational-representation-theory/issues/82)


## Based presentation contractions

[`Contraction`](Incidence/PresentationContraction.lean#L20) packages maps
in both directions, the two split identities and an endpoint homotopy for
rectangular matrices over a commutative ring. [`Contraction.trans_assoc`](Incidence/PresentationContraction.lean#L87)
and [`Contraction.map_trans`](Incidence/PresentationContraction.lean#L116)
check composition and entrywise base change. The constructors are
[`rowChange`](Incidence/PresentationContraction.lean#L125),
[`schur`](Incidence/PresentationContraction.lean#L193) and
[`append`](Incidence/PresentationContraction.lean#L209), with supplied
inverses where required. [`ChargedOperation.counts_append`](Incidence/PresentationContraction.lean#L291)
and [`counts_output_sum`](Incidence/PresentationContraction.lean#L299) concern
operand-erased operation lists. The nonlinear graph comparison and full
schedules are reviewed prose. [Mathematical scope](../docs/presentation-contraction-composition.md) · [Acceptance](https://github.com/barriecooper/computational-representation-theory/issues/86#issuecomment-7344599900)

## Sections and intrinsic local–global cost

| Declaration | Checked statement |
| --- | --- |
| [Sections](Incidence/Sections.lean) | Sections over input maps, observation, restriction and boundary-preserving transport. Pullback over the domain preserves the observation. Fold descent requires both vertex and occurrence-witness coherence. |
| [Unfolding control](Incidence/UnfoldingExamples.lean) | The unfolded nullary assignment has a folded witness for the same vertex observation, but its chosen occurrence witnesses cannot descend. |
| [Holomorphic sections](Incidence/HolomorphicSections.lean) | Complex-coordinate sections restrict and transport under differentiability hypotheses and glue on compatible open covers and directed unions. The exponential span has local logarithm lifts on the punctured plane, but a global lift would give $2\pi i=0$ by the fundamental theorem of calculus on the unit circle. The identity span represents the observable globally. The lifts use existential branches. |
| [Intrinsic cost](Incidence/IntrinsicCost.lean) | Fixed admissible witnesses with domain-independent natural costs give a restriction-monotone extended-natural minimum, finite-budget cuts and a pointwise neighbourhood minimum. The supremum of point costs is at most the global minimum on an open domain. Its finite cuts express uniform local bounds, with a maximum-budget bound on finite covers. [Principal EML table adapter](Incidence/PrincipalEMLExhaustion.lean) |
| [Total polynomial DAGs](Incidence/PolynomialCircuit.lean) | One input and one output, free complex scalars, and binary addition, subtraction and multiplication. For $s$ stored operation gates, output degree is at most $2^s$. The bound counts unused gates and handles repeated ports and cancellation. The chain of $n$ squarings has exactly $n$ gates and output $X^{2^n}$. |
| [Polynomial local–global controls](Incidence/PolynomialLocalGlobal.lean) | Two disjoint open disks with input and zero pieces have local cost zero and global cost infinity. The radius $1/4$ disks centred at integers $j\ge 1$ with pieces $x^{2^j}$ have exact point cost $j$ and no uniform finite local budget. A finite global cost equals local cost on every nonempty open domain. Local polynomial circuit realizability gives a global circuit on a nonempty connected open. |
| [Connected template gap](Incidence/HolomorphicSections.lean) | On the punctured plane the log–exp and three-identity templates give local cost two and global cost three. Admitting the direct identity wire gives cost zero. |

General sheafification remains prose. The full-class connected $x^8$ gap
is certified at the scope below.
[Section notes](../docs/folding-and-sections.md) · [Larger circuit class](../docs/deformation-and-obstruction.md#a-connected-domain-gap-with-finite-global-cost) · [Issue #100](https://github.com/barriecooper/computational-representation-theory/issues/100)

## Connected multiplication–exponential–logarithm gap

[Issue #110](https://github.com/barriecooper/computational-representation-theory/issues/110) checks the [connected finite-cost gap](../docs/deformation-and-obstruction.md#a-connected-domain-gap-with-finite-global-cost) in the full ranked DAG class.

| Declarations | Role |
| --- | --- |
| `MELCircuit`, `MELCircuit.Assignment`, `melClass` | Ordered DAG ports and free nonzero scaling. Holomorphic witnesses for the reachable cone, with stored gate count over the entire DAG. Restriction and observable congruence hold on every domain. |
| `MELCircuit.reachable_gate_count_le_stored`, `MELCircuit.layer_le_stored`, `MELCircuit.operand_layer_lt`, `MELCircuit.operand_leaf_of_layer_le_one` | Coverage for arbitrary DAGs, using decreasing counts of stored gates along operand edges. |
| `log_monomial_deriv`, `log_monomial_exponent_zero`, `log_scaled_exponential_affine` | Logarithmic derivative, the punctured-plane obstruction by circle integration, and the affine form of a logarithm of a scaled exponential of a linear function. |
| `MELCircuit.first_layer_form`, `MELCircuit.second_layer_form` | Symbolic first-layer form and the global zero-order bound for all reachable second-layer values. |
| `mel_power8_local_lower`, `mel_power8_global_lower` | Exclude budgets one on any nonempty punctured open and two on the whole punctured plane. |
| `mel_power8_local_upper`, `mel_power8_global_upper`, `mel_power8_connected_gap` | Actual DAG witnesses for the local logarithm construction and global squaring chain, and exact costs on the connected open domain. |
| `mel_identity_cost`, `polynomial_power8_comparison` | Zero-cost direct readout and the separate polynomial class comparison. |

## Reciprocal partition transport

For a fixed independent-pair partition over a commutative ring with the
specified determinant units, [`fiberEquiv`](Incidence/PartitionWitness.lean#L23)
keeps retained pair values fixed. The common localization, corrected
polynomial representatives and selected evaluated chain maps and homotopies
have separate certificates. [`partitionTransportCharge_eq`](Incidence/PartitionWitness.lean#L133)
charges $4n$ multiplications for the two ordered reconstructions with
supplied determinants and reciprocals. Preparation, inverse generation,
Jacobian and homotopy application have separate schedules and costs.
[Definitions, dependencies and scope](../docs/reciprocal-partition-certification.md)

## Specialization and reciprocal obstructions

[Incidence.Specialization](Incidence/Specialization.lean) checks coefficient
specialization of polynomial readings, residuals and evaluated Jacobians.
The scaled-row example gives extra solutions at zero and the duplicated row
has a cokernel obstruction despite identical solutions. The graph append
contracts in every fibre. The localized reciprocal section loses its witness
at zero while its square reading extends algebraically. The
[declaration index](../docs/specialization-certification.md) gives the
explicit witness classes and schedule assumptions.

## Boolean circuits and Tseitin CNF

| Statement | Checked declarations |
| --- | --- |
| Full fixed-basis ranked DAG adapter and ordered ports | `Circuit.ofOperandDAG`, `decodeRow_operands`, `Node.operands_map` |
| Whole-assignment existence and uniqueness, incidence equivalence, section | `Circuit.existsUnique_equations`, `Circuit.incidenceEquiv`, `Circuit.incidence_occurrence`, `Circuit.evaluationSection_observe`, `Examples.sharing_restriction` |
| All-row schedule and stored gate budget | `Circuit.order_perm`, `Circuit.execute_correct`, `Circuit.charged_execution_count`, `Examples.sharing_cost`, `Examples.sharing_within` |
| Tseitin clauses, fixed inputs and existential projection | `Node.clauses_correct`, `Circuit.cnf_correct`, `Circuit.fixedInput_correct`, `Circuit.fixedInput_exists`, `Circuit.fixedInput_unique`, `Circuit.equisatisfiable` |
| Declared variable universe, clause and literal bounds, controls | `Circuit.variable_count`, `Circuit.emitted_bounds`, `Examples.sharing_satisfiable`, `Examples.constantLeaf_unused_gate`, `Examples.constantLeaf_false_unsat`, `Examples.contradiction_unsat` |

The declarations are under `Incidence.BooleanCircuit`. The model, binary serialization bound and cost distinctions are in the [Boolean circuit notes](../docs/boolean-circuits.md).

## Bounded-interface SAT and semantic summaries

- `BoundedSAT.Tree.validCheck_iff`, `extends_fork` and `extends_fork_pullback` certify the decomposition checks and the semantic join on shared positions.
- `BoundedSAT.Tree.rows_distinct`, `mem_table` and `decideSAT_correct` certify candidate filtering and root nonemptiness. `BoundedSAT.Examples.tseitinTree_correct` connects the solver to circuit satisfiability.
- `BoundedSAT.Tree.runWithObserver_rows` and `runWithObserver_independent` certify the ordered result for arbitrary observers. `observedCounts_eq` identifies each additive counter with the accepted `countedTable` specification. `observedCounts_work`, `observedCounts_width` and `observedCounts_logarithmic_width` transport the six bounds. The storage readouts still use `countedTable`.
- `Instrumentation.EventObserver.fold_product`, `fold_project` and `fold_trace` give the generic stream interpretation laws. See the [observer source and benchmark record](../docs/certified-event-observers.md).
- `SATSummary.eval_compile`, `pinned_query`, `card_relations` and `summary_bits` certify the pinning lower bound. `equality_clause_count`, `equality_clauses_binary`, `eval_equality` and `rectangle_count` certify the compact equality control.

See the [representation, costs and benchmark](../docs/bounded-interface-sat.md).

## Certified event observers and execution

Import `Incidence.EventObserver`, `Incidence.EventExecution`, `Incidence.EventScan`,
`Incidence.EventResources` and `Incidence.EventStaging` as needed for the generic
laws. These modules build against Lean core. The Euclid example and the actual
SAT instantiation are separate modules. The [module and theorem map](../docs/event-observer-laws.md)
also records the runner boundary convention, source provenance and benchmark.

## Bounded Mathlib TM0

`Incidence.BoundedTM0` provides the finite table adapter, Post-step
correspondence (`next_relative_iff`), bounded acceptance (`accepts_iff`),
chronological trace certificate (`observed_legal`), observer specialisation
(`compiled_agrees`, `compiled_count`, `compiled_add`), operational charges
(`runFullCosted_result`, `runFullCosted_charge`, `runCompiledCosted_eq`,
`compiled_transitions_eq_trace_length`, `compiled_transitions_le_fuel`,
`compiled_transitions_independent`, `compiled_probe_bound`,
`compiled_lookup_tape_bound`) and
finite window (`Legal.window`, `window_at_horizon`, `window_width`).
`Incidence.BoundedTM0Examples` checks fuel boundaries, tape extension and
observer variants. [Model and tariff](../docs/bounded-tm0.md)
