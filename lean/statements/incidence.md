# Incidence, gluing and extension

[Statement index and pinned verification](../README.md) · [Topic exposition](../../docs/mathematics/incidence/README.md)

## Affine tables and parity rows

[Account](../../docs/mathematics/incidence/affine-tables.md) · [Evidence](../../docs/evidence/2026-12-17-affine-tables.md)

The first six modules use `Incidence.Tables.Affine`. The four adapters use `Incidence.RootedPorts.Parity`.

| Declarations | Scope |
| --- | --- |
| [`test_image, test_rank`](../CRT/Representations/Morphisms/TableDual.lean) | Extend a functional on pulled-back test functions. |
| [`independent_signs, walsh_bijective`](../CRT/Representations/Morphisms/SignBasis.lean) | Finite bit spaces over coefficient fields with two nonzero. |
| [`sign_push, sign_image, sign_rank`](../CRT/Representations/Morphisms/AffineSigns.lean) | Adjust for offsets and compare identical restricted frequencies. |
| [`polynomial, basis_eval, square, local_bijective, moment_image, moment_rank`](../CRT/Representations/Morphisms/SquarefreeTests.lean) | Invertible cube evaluation, relations among expansions and their rank. |
| [`affine_degree, mul_degree, product_degree`](../CRT/Representations/Morphisms/AffineDegree.lean) | Degree filtration for affine bit products in characteristic two. |
| [`singleton_rank`](../CRT/Representations/Morphisms/SingletonRank.lean) | One mass plus the dimension of the span of the linear parts for nonempty singleton families. |
| [`correspondence`](../CRT/Representations/Morphisms/ParityPorts.lean) | All genuine substitutions and the linear parity space. |
| [`row_image, sign_rows, sign_row_rank, moment_rows, moment_row_rank`](../CRT/Representations/Morphisms/ParityRows.lean) | Shape, all rows and the earlier cokernel. |
| [`all_ones`](../CRT/Representations/Morphisms/ParityKernel.lean) | All-ones cancellation above four solutions in characteristic two. |
| [`product_set, exact_rank`](../CRT/Representations/Morphisms/ParityProducts.lean) | Constant, leaf bits and gate products for nonempty finite leaves. |

## Cyclic Boolean moments

[Account](../../docs/mathematics/incidence/boolean-moments.md) · [Evidence](../../docs/evidence/2026-12-17-moments.md)

The first six modules use `Incidence.Tables`. The final two use `Incidence.RootedPorts.BinaryPorts`.

| Declarations | Scope |
| --- | --- |
| [`lower_inj, lower_onto, independent, event_image`](../CRT/Representations/Morphisms/EventMoments.lean) | One coordinate per nonempty observed event under the witness hypothesis. |
| [`closed_events, marginal_image, marginal_rank`](../CRT/Representations/Morphisms/MomentImage.lean) | Subset restrictions for intersection-closed families and general exposed charts. |
| [`prime_event, reduced_le, median_exposed`](../CRT/Representations/Morphisms/BinaryEvents.lean) | Majority with a zero base gives witnesses and unique reduced conjunctions. |
| [`Chart.reduce, Chart.image, Chart.rank`](../CRT/Representations/Morphisms/MedianImage.lean) | Exact support and reduced-key comparisons for charts admitting subcollections. |
| [`Binary.vote, Binary.changed, Binary.criterion, Binary.rank`](../CRT/Representations/Morphisms/BooleanChart.lean) | Full solution set, original tables and reoriented tests. |
| [`Binary.identified, Binary.four, Binary.unsatisfiable`](../CRT/Representations/Morphisms/PairKeys.lean) | Complementary literals, full pairs and zero image. |
| [`assign_decode, decode_assign, cyclic_image, row_rank`](../CRT/Representations/Morphisms/BinaryPorts.lean) | All two-layer substitutions for one shared hard relation. |
| [`contrast, detects`](../CRT/Representations/Morphisms/BinaryDefect.lean) | Moment differences detect the class of every individually supported row family. |

## Wire quotients

[Guide and checked client](../../docs/mathematics/incidence/wire-quotients.md) · [Independent controls](../../docs/evidence/README.md#wire-quotients)

Open `Incidence.Diagrams`. Import `CRT.Representations.Diagrams.Completeness` for the main theorem. Start with [`contextual`](../CRT/Representations/Diagrams/Completeness.lean#L71), [`killed`](../CRT/Representations/Diagrams/Completeness.lean#L79), [`largest`](../CRT/Representations/Diagrams/Completeness.lean#L85). For a finite-dimensional wire over a field, supply all states and symmetric bilinear tests. Optional unary readings are allowed. Compression removes exactly what every closing context misses, and its kernel contains every proper tensor ideal of generated maps.

* **Syntax and descent.** [`Port`](../CRT/Representations/Diagrams/Syntax.lean#L18), [`Term`](../CRT/Representations/Diagrams/Syntax.lean#L22), [`Model.run`](../CRT/Representations/Diagrams/Syntax.lean#L64), [`Respects`](../CRT/Representations/Diagrams/Syntax.lean#L88) keep expressions distinct from linear maps. [`Respects.square`](../CRT/Representations/Diagrams/Descent.lean#L20), [`wires_onto`](../CRT/Representations/Diagrams/Descent.lean#L66), [`Respects.unique`](../CRT/Representations/Diagrams/Descent.lean#L85) propagate a compatible change of wire through all arities. [`rad`](../CRT/Representations/Diagrams/Radical.lean#L23), [`descends`](../CRT/Representations/Diagrams/Radical.lean#L67), [`separated`](../CRT/Representations/Diagrams/Radical.lean#L78) give the coarsest quotient.
* **Closing a diagram.** [`Around`](../CRT/Representations/Diagrams/Closing.lean#L21), [`Same`](../CRT/Representations/Diagrams/Closing.lean#L47), [`Respects.sound`](../CRT/Representations/Diagrams/Closing.lean#L52), [`state_iff`](../CRT/Representations/Diagrams/Closing.lean#L70) cover ancillary wires and constants. [`prepare`](../CRT/Representations/Diagrams/Separation.lean#L26), [`full`](../CRT/Representations/Diagrams/Separation.lean#L60), [`observe`](../CRT/Representations/Diagrams/Separation.lean#L83) construct preparations and dual tests. [`Respects.complete`](../CRT/Representations/Diagrams/Completeness.lean#L44) applies to any compatible target with these hypotheses. [`Family`](../CRT/Representations/Diagrams/Ideal.lean#L22), [`Respects.kernel`](../CRT/Representations/Diagrams/Ideal.lean#L45), [`Respects.proper`](../CRT/Representations/Diagrams/Ideal.lean#L71), [`Respects.state_kernel`](../CRT/Representations/Diagrams/Ideal.lean#L77), [`Family.vanish`](../CRT/Representations/Diagrams/Ideal.lean#L96) give closure, properness and the scalar obstruction.
* **Changes of experiment.** Import `Gate` and `Enlargement` under the same module prefix. [`gate`](../CRT/Representations/Diagrams/Gate.lean#L24), [`Respects.invariant`](../CRT/Representations/Diagrams/Gate.lean#L45), [`exposed`](../CRT/Representations/Diagrams/Gate.lean#L53) distinguish new operations and changes of coordinates. [`reveal`](../CRT/Representations/Diagrams/Ambient.lean#L64), [`intersection`](../CRT/Representations/Diagrams/Ambient.lean#L54), [`ker_reveal`](../CRT/Representations/Diagrams/Ambient.lean#L80), [`recovered`](../CRT/Representations/Diagrams/Ambient.lean#L92) compute the response image. [`retains`](../CRT/Representations/Diagrams/Enlargement.lean#L35), [`enlarged`](../CRT/Representations/Diagrams/Enlargement.lean#L43), [`ambient_kernel`](../CRT/Representations/Diagrams/Enlargement.lean#L48), [`service`](../CRT/Representations/Diagrams/Enlargement.lean#L55) relate it to changes of the state kernel.
* **Installation costs.** [`exposure`](../CRT/Representations/Diagrams/Installation.lean#L68), [`serves_iff`](../CRT/Representations/Diagrams/Installation.lean#L32), [`decode`](../CRT/Representations/Diagrams/Installation.lean#L56), [`thin`](../CRT/Representations/Diagrams/Installation.lean#L82), [`optimum`](../CRT/Representations/Diagrams/Installation.lean#L95) price single detection and simultaneous linear recovery. Import `TwoReadings` for [`implemented`](../CRT/Representations/Diagrams/TwoReadings.lean#L68), [`single`](../CRT/Representations/Diagrams/TwoReadings.lean#L73), [`joint`](../CRT/Representations/Diagrams/TwoReadings.lean#L107), [`separate`](../CRT/Representations/Diagrams/TwoReadings.lean#L128). Calls after installation are free.
* **Moving states.** Import `Moving`. [`lift_iff`](../CRT/Representations/Diagrams/Jet.lean#L30), [`freedom`](../CRT/Representations/Diagrams/Jet.lean#L41), [`transport`](../CRT/Representations/Diagrams/Jet.lean#L50), [`removable`](../CRT/Representations/Diagrams/Jet.lean#L63), [`paired`](../CRT/Representations/Diagrams/Jet.lean#L81) check the cokernel test, coordinate change and both moving inputs. [`pairing_test`](../CRT/Representations/Diagrams/Moving.lean#L23), [`Jet.contexts`](../CRT/Representations/Diagrams/Moving.lean#L32) pass to all closing contexts over a ring.
* **Cubic application.** Import `Specialization`. [`bank`](../CRT/Representations/Diagrams/Cubic.lean#L117), [`bank_polars`](../CRT/Representations/Diagrams/Cubic.lean#L122), [`generic`](../CRT/Representations/Diagrams/Cubic.lean#L88), [`special`](../CRT/Representations/Diagrams/Cubic.lean#L100) connect the parameters to the binary bank. [`evaluate`](../CRT/Representations/Diagrams/CubicLift.lean#L32), [`coefficient`](../CRT/Representations/Diagrams/CubicLift.lean#L56), [`obstruction`](../CRT/Representations/Diagrams/CubicLift.lean#L63), [`persistent`](../CRT/Representations/Diagrams/CubicLift.lean#L73) test all corrections. [`readPin_value`](../CRT/Representations/Diagrams/Specialization.lean#L23), [`faithful`](../CRT/Representations/Diagrams/Specialization.lean#L32), [`special_states`](../CRT/Representations/Diagrams/Specialization.lean#L40), [`nontrivial`](../CRT/Representations/Diagrams/Specialization.lean#L48), [`liftable`](../CRT/Representations/Diagrams/Specialization.lean#L62) give the concrete ideal and first-order decisions.

## Signed gluing of port rows

`import CRT.Representations.Morphisms.PortImage` and use `Incidence.RootedPorts.image_iff`. For diagrams with equal output counts and a join tree on the source bags, check that rows use only extendable assignments and that every joint gap on a tree edge vanishes. This decides membership in the linear span over the field. A signed combination need not be one substitution.

[Image criterion](../../docs/mathematics/incidence/port-rows.md) · [Evidence](../../docs/evidence/2026-12-17-port-rows.md)

The first two modules use `Incidence.Tables`. The adapters use `Incidence.RootedPorts`. The field is arbitrary through the defect test.

| Source | Declarations and scope |
| --- | --- |
| [SignedJoin](../CRT/Representations/Morphisms/SignedJoin.lean) | `couple_iff` gives exact two-table conditions including support on both sides. |
| [JoinTree](../CRT/Representations/Morphisms/JoinTree.lean) | `Tree.attach` records running intersection. `Cover.induction_step` proves individual surjectivity together with joint realization. `Cover.criterion` uses mutual availability. |
| [PortRows](../CRT/Representations/Morphisms/PortRows.lean) | `operator_rows`, `entry`, `operator_onto`, `span_iff`, `span_port`, `rows_extend`, `rows_arity`, `rows_output` and `boundary_iff` compare coefficients, operators and outputs. |
| [PortBags](../CRT/Representations/Morphisms/PortBags.lean) | `Local`, `force_eq`, `Ready` and `gap_zero` implement bag choices and necessary joint equations. |
| [PortImage](../CRT/Representations/Morphisms/PortImage.lean) | `whole_local`, `recover`, `greatest`, `local_test` and `image_iff` transfer gluing to actual substitutions for equal counts. |
| [PortPrune](../CRT/Representations/Morphisms/PortPrune.lean) | `stops`, `final_stage` and `finite_test` replace enumeration by finite pruning on a supplied tree. |
| [PortBoundary](../CRT/Representations/Morphisms/PortBoundary.lean) | `affine_iff`, `empty_image`, `no_outputs` and `boundary_test` isolate the fixed boundary constraints. |
| [PortSingleton](../CRT/Representations/Morphisms/PortSingleton.lean) | `marginal`, `small_gap` and `singleton_iff` reduce small intersections to mass, port equations and extendable support. |
| [PortDefect](../CRT/Representations/Morphisms/PortDefect.lean) | `separator_apply`, `detected` and `exact_on_tree` compare the cokernel with joint differences. |
| [PortPair](../CRT/Representations/Morphisms/PortPair.lean) | `SharedPair.tree`, `passes`, `constants`, `overlap`, `detects` and `exact_failure` exhibit and separate two different joint distributions over the complex numbers. |
| [PortProbeImage](../CRT/Representations/Morphisms/PortProbeImage.lean) | `observed_span_iff`, `probe_test` and `SharedPair.not_observed` compare recovered arrows with linear combinations of observed substitutions. |

## Presentations and port maps

[Account](../../docs/mathematics/incidence/probe-presentations.md) · [Evidence](../../docs/evidence/2026-12-17-presentations.md)

| Declarations | Scope |
| --- | --- |
| [`presented`](../CRT/Representations/Summands/ProbePresentation.lean) | Unique recovery for arbitrary targets from resolved terms, a cokernel and probe lifts. |
| [`comparison, evaluation_iff, evaluation_range, injective_iff`](../CRT/Representations/Summands/ProbeCokernel.lean) | Pointwise presentation computes the coend. Lifts and a resolved middle suffice for the range. |
| [`presents_line, exact_line, maps_from_line, no_resolution, forget_bijective, not_onto`](../CRT/Representations/Summands/ShearPresentation.lean) | Nonsplit control and two realizations. |
| [`pull_comp, pull_port, faithful, lift_iff`](../CRT/Representations/Morphisms/PortAction.lean) | Contravariant pullback and image test over any field. |
| [`fixed_reachable, rigid, reflects_idempotent, split`](../CRT/Representations/Morphisms/PortSplitting.lean) | Rigidity and actual splitting through fixed vertices. |
| [`constant_rows, Twin.commutes, Twin.projector, Twin.nontrivial, Twin.outside, Twin.fold_splits`](../CRT/Representations/Morphisms/PortProjector.lean) | A genuine projector outside the span and a splitting fold. |
| [`determined, row_or_zero, reachable_lift, imageRanking, observed_iff, Twin.recovered_without_lift`](../CRT/Representations/Morphisms/PortRecovery.lean) | Reachable coordinates, ranking and comparison with full action probes. |
| [`average_span, average_boundary, average_port, average_projector, average_no_lift, isolated_control`](../CRT/Representations/Morphisms/PortAverage.lean) | Dot’s isolated swap gives an affine projector with no single lift. |

## Probe reconstruction

[Account](../../docs/mathematics/incidence/probe-recovery.md) · [Evidence](../../docs/evidence/2026-12-17-probes.md)

| Declarations | Scope |
| --- | --- |
| [`fullyFaithful`](../CRT/Representations/Summands/Probes.lean) | A resolved source suffices for recovery against any target. |
| [`fixed_range, descent, columns, matrix`](../CRT/Representations/Summands/ProbeImage.lean) | Image and splitting test for resolved source and candidate. |
| [`expand_apply, independent`](../CRT/Representations/Summands/ProbeDensity.lean) | Balanced expansion is independent of the resolution. |
| [`descend, on_generators`](../CRT/Representations/Summands/ProbeCoend.lean) | Tensor quotient by every slide. |
| [`natural, reconstruction, inverse_natural`](../CRT/Representations/Summands/Reconstruction.lean) | Evaluation and its natural inverse. |
| [`Blocks.reconstruct`](../CRT/Representations/Summands/ActionProbes.lean) | All simultaneous intertwiners. |
| [`brickCoend, from_density`](../CRT/Representations/Summands/BrickRecovery.lean) | Recover orthogonal brick evaluation. |
| [`invisible, cover, missed, fails_to_lift, restored, relation_needed`](../CRT/Representations/Summands/ShearProbes.lean) | Loss of probes, relations and projector lift. |
| [`Point.action_class, Point.identity, Point.compose`](../CRT/Representations/Summands/ResidueProbe.lean) | Right division spaces via tests. |
| [`Point.zero_iff, kernel`](../CRT/Representations/Summands/ProbeRadical.lean) | Categorical radical detected by resolved sources. |
| [`full, matrix_kernel`](../CRT/Representations/Summands/ProbeMatrices.lean) | Lift matrices under separation. Kernel needs no separation. |
| [`same_matrices, finite_space, unsupported`](../CRT/Representations/Summands/ProbeSupport.lean) | Equality modulo radical and finite support. |
| [`localPoint, agree, descend_id, descend_comp, top_count, lost_shift`](../CRT/Representations/Summands/ActionResidue.lean) | Complex quotient and the forgotten shear shift. |
| [`coverage, permitted, all_permitted`](../CRT/Representations/Summands/ProbePolicy.lean) | Joint subspace and ordered corrections. |

### Character bounds and permitted measurements

`import CRT.Algebraic.Observation.SimpleColumns` for `Incidence.Spectrum.multiplicity`. For finite-dimensional complex representations of a finite group, average the target character at each group element times the test character at its inverse. This gives the dimension of the intertwiner space. An irreducible test turns that dimension into a copy count. For [general operators](#summands-and-ordered-repairs), why expect an intertwiner to split?

[Worked calculation](../../docs/mathematics/incidence/probe-recovery.md#choosing-six-measurements-by-character) · Search under `Incidence.Spectrum` and `Incidence.Three`.

| Declarations | Scope |
| --- | --- |
| [`multiplicity`, `independent`](../CRT/Algebraic/Observation/SimpleColumns.lean) | Complex character pairing and independent simple columns. |
| [`bound`, `exact_nullity`](../CRT/Algebraic/Observation/CharacterBound.lean) | Partial-family deficit and exact block formula under source exhaustion. |
| [`prescribed`, `sharp`](../CRT/Algebraic/Observation/Sharp.lean) | Realise arbitrary blocks and attain the bound for a full source. |
| [`standard`](../CRT/Algebraic/Observation/Three.lean), [`capacities`](../CRT/Algebraic/Observation/ThreeCharacters.lean), [`limits`, `blind`](../CRT/Algebraic/Observation/ThreeBound.lean) | Six-element actions, character counts and compulsory sign loss. |
| [`reading`](../CRT/Algebraic/Observation/CubicProgram.lean), [`orbit`, `triples`](../CRT/Algebraic/Observation/OrbitProbe.lean) | Actual differential and equivariant evaluations. |
| [`detects`, `selection`, `two`](../CRT/Algebraic/Observation/OrbitSelection.lean), [`ranks`, `batch_rank`, `six_rank`, `enlarged_limits`](../CRT/Algebraic/Observation/OrbitRanks.lean) | Seed criteria, sharp orbit count and six-slot rank comparison. |
| [`invisible`, `sample_nullity`](../CRT/Algebraic/Observation/SeedStack.lean), [`capacity`, `marginal`](../CRT/Algebraic/Observation/SeedGain.lean) | Complete scalar orbit blocks, fixed covectors and marginal rank. |
| [`formula`](../CRT/Algebraic/Observation/PlaneFeatures.lean), [`observed`, `rows`, `select`](../CRT/Algebraic/Observation/PlaneRows.lean) | Actual marked differential, orbit kernel and free-seed criterion. |
| [`four`, `success`, `interpolate`, `two_scales`](../CRT/Algebraic/Observation/PlaneDesign.lean), [`loss`, `budget`, `mixed`, `triple_rank`](../CRT/Algebraic/Observation/PlaneBudget.lean) | Repeated standard copies, interpolation and reduced point budgets. |
| [`insert_rank`, `submodular`, `weighted`](../CRT/Algebraic/Observation/BatchRank.lean), [`exchange`, `complete`, `cheapest`](../CRT/Algebraic/Observation/BatchGreedy.lean) | Labelled batch rank and unit-rank increasing-price certificates. |
| [`triple_units`](../CRT/Algebraic/Observation/TripleOffers.lean), [`three_halves`](../CRT/Algebraic/Observation/DensityCover.lean), [`doubled`, `density_bound`](../CRT/Algebraic/Observation/PlaneDensity.lean) | Scalar transfer for triples and the two-row density guarantee. |
| [`certificate`, `affordable`, `union_price`](../CRT/Algebraic/Observation/OrbitCertificate.lean), [`table`, `density`, `additive_optimum`, `shared_optimum`](../CRT/Algebraic/Observation/OrbitTariffs.lean) | Exact pair and triple selection, greedy failure and shared calibration prices. |

### Equal traces and different budgets

`import CRT.Algebraic.Deformation.Lifting.PrimarySeparation`. For every t ≥ 5, `Incidence.BilinearTensor.Parity.separation` supplies two faithful actions in dimension 2t with square-zero radical. Their joint algebras are isomorphic and every input has matching trace and characteristic polynomial. One needs exactly t mixed products in closure, the other more than t. This [family](../../docs/mathematics/incidence/regular-pencils.md#a-positive-family-with-the-same-character) concerns algebra actions outside the finite-group character argument. It gives no exact price for the second action. [Check t = 6](../../docs/research/reuse/Character.lean.in).

## Summands and ordered repairs

`import CRT.Representations.Summands.Multiplicity` for `Incidence.Summands.count`. Given a decomposition into indecomposable blocks, the rank of the composition pairing for an indecomposable test object counts the isomorphic blocks. Counting all maps into the object can overestimate this number. The [shear example](../CRT/Algebraic/Deformation/ShearSummands.lean#L71) admits a nonzero map but has multiplicity zero.

[Mathematical account](../../docs/mathematics/incidence/summands.md) · [Evidence](../../docs/evidence/2026-12-17-summands.md)

The neutral layer uses `Incidence.Summands`, finite-dimensional complex vector spaces with arbitrary indexed operators, and all simultaneous intertwiners.

* [Blocks](../CRT/Representations/Summands/Blocks.lean) gives `idempotents` for nonzero objects and unconditional `decompose`. [Residue](../CRT/Representations/Summands/Residue.lean) proves `fitting`, `res_mul` and `radical`. [Local](../CRT/Representations/Summands/Local.lean) identifies the commutant's `local_ring`, `scalarQuotient` and `categorical` kernel test.
* [Multiplicity](../CRT/Representations/Summands/Multiplicity.lean) proves `count`, `extract`, `quotient_dim` and `matrix_rank`. [Unique](../CRT/Representations/Summands/Unique.lean) proves `uniqueness` of the multiset and `invariant` under isomorphism. [Lift](../CRT/Representations/Summands/Lift.lean) turns a scalar left inverse into exact splitting maps by `lift_matrix`.
* [Evaluation](../CRT/Representations/Summands/Evaluation.lean) proves `canonical`, `natural` and `equivariant` for tensor evaluation, with `present` for repeated types. [ShearSummands](../CRT/Algebraic/Deformation/ShearSummands.lean) checks `atom`, `nonscalar` and `hom_without_copy` for the shift.
* [Diagram](../CRT/Representations/Summands/Diagram.lean) gives the vertex-square equivalence and composition formula. [Diamond adapter](../CRT/Homological/Quivers/Results/Diamond/Summands.lean) proves `ambient_hom`, `atom`, `evaluate_diamonds`, `repetitions` and `arrow_rank`. The last takes bases of the two arrow solution spaces for an arbitrary ambient diagram.
* [Cells](../CRT/Representations/Summands/Cells.lean) constructs `coordinates` and `classEquiv`. [SectionBlocks](../CRT/Algebraic/Deformation/SectionBlocks.lean) proves `independent_blocks`, `indecomposable_test`, `repeated`, `local_residual`, `simultaneous_minima`, `additive_price` and `orthogonal_residual`. Only the two endpoints require finite dimension for the decomposition. Each metric target is finite-dimensional.

## Repair at a rank change

[Mathematical account](../../docs/mathematics/incidence/repair-budget.md) · [Evidence and scope](../../docs/evidence/2026-12-17-repair-budget.md)

The following declarations use real inner product spaces, fixed observation coordinates and the inherited input norm. Time tends to zero through either sign.

* [BudgetBall](../CRT/Algebraic/Deformation/Lifting/BudgetBall.lean) defines the attained minimum `value` at nonnegative radius and proves `threshold`. [BudgetLaw](../CRT/Algebraic/Deformation/Lifting/BudgetLaw.lean) proves `law` at positive scaled radius. [BudgetLower](../CRT/Algebraic/Deformation/Lifting/BudgetLower.lean), [BudgetRecovery](../CRT/Algebraic/Deformation/Lifting/BudgetRecovery.lean) and [BudgetEstimate](../CRT/Algebraic/Deformation/Lifting/BudgetEstimate.lean) give `lower`, `recover` and `upper`.
* [BudgetThreshold](../CRT/Algebraic/Deformation/Lifting/BudgetThreshold.lean) proves `minimum_cost`, `excluded`, `escape`, `small_budget` and `quadratic`. [BudgetTransport](../CRT/Algebraic/Deformation/Lifting/BudgetTransport.lean) gives `derivative`, `moving` and `fixed_policy`.
* [BudgetSharing](../CRT/Algebraic/Deformation/Lifting/BudgetSharing.lean) proves `premium`, `directions_iff` and `prices_iff`. [BudgetInflation](../CRT/Algebraic/Deformation/Lifting/BudgetInflation.lean) gives `curve_inflation` for a fixed policy retaining the old image.
* [WeakRows](../CRT/Algebraic/Deformation/Lifting/WeakRows.lean) and [WeakPrice](../CRT/Algebraic/Deformation/Lifting/WeakPrice.lean) split the orthogonal stack. [WeakGraph](../CRT/Algebraic/Affine/WeakGraph.lean) proves `component_kernel`, `quotient_value`, `component_limit` and `deleted_price` with positive masses and reference weights.
* [GainBanks](../CRT/Algebraic/Deformation/GainBanks.lean) proves label equality and the cancellation identity. [GainBudget](../CRT/Algebraic/Deformation/GainBudget.lean) gives `calibration` and the free and outer limits. [GainPremium](../CRT/Algebraic/Deformation/GainPremium.lean) proves `adjacent_limit`. The [actual forest program](../CRT/Examples/Representations/Unfolding/GainBudget.lean) has `semantics`, `base_image`, `proper_kernel` given a nonzero slot vector, `comparison` and `adjacent_comparison`.

## Relative Hodge comparison

[Explanation and hypotheses](../../docs/mathematics/incidence/relative-hodge.md) · [Evidence](../../docs/evidence/2026-12-17-relative-hodge.md)

In [Lifting](../CRT/Algebraic/Deformation/Lifting/RelativeSequence.lean), see the following modules.

* `RelativeSequence` proves `mono`, `middle`, `onto` and `policy` over a commutative ring. `RelativeHodge` realizes the quotient and proves `nested`, `price` and `preserved` in finite-dimensional inner product spaces. `RelativeMaps` separates `natural` and `split_natural`.
* `RestrictedComplex` gives `relax_apply`, `split_harmonic`, `minimum` on cocycles and `cut_laplacian`. `CommutingRepair` proves `best`, `commuting_iff` and `repair_bound`.
* `PlaneDistance` supports `MovingBoundary.movement` (module and theorem), with positive active bounds. See also `rank_loss`. `RankEscape.variation` bounds punctured rank from below and `FrameMotion` proves `lift_velocity`, `gauge`, `frame` and `higher_contact`.

In [Affine](../CRT/Algebraic/Affine/BlockIncidence.lean), `BlockPlane` and `BlockIncidence` give weighted projection, `new_count` under fibre connectivity in the ambient graph and `block_laplacian`. `SilentRows` and `ContractedHodge` give `discardEquiv`, `balance` and `penalty_plane`. [GainHodge](../CRT/Examples/Representations/Unfolding/GainHodge.lean) proves `equality_bank`, `count`, `insensitive` and `variance` for actual gain slots.

## Common sections

[Model and paper comparison](../../docs/mathematics/incidence/common-sections.md) · [Issue #320](https://github.com/barriecooper/computational-representation-theory/issues/320)

* [Correction](../CRT/Algebraic/Deformation/Correction.lean) gives family exactness and the two-row difference. [DiagonalCorrection](../CRT/Algebraic/Deformation/DiagonalCorrection.lean) restricts to common values and [CorrectionGap](../CRT/Boolean/Quadratic/CorrectionGap.lean) computes the binary comparison on representatives.
* [SharedCorrection](../CRT/Algebraic/Deformation/SharedCorrection.lean) locates the section class. [CorrectionTransport](../CRT/Algebraic/Deformation/CorrectionTransport.lean) transports it, [OrbitCorrection](../CRT/Algebraic/Deformation/OrbitCorrection.lean) evaluates it and [CorrectionAlgebra](../CRT/Algebraic/Deformation/CorrectionAlgebra.lean) separates generator and algebra tests.
* [CommonSection](../CRT/Algebraic/Deformation/CommonSection.lean) proves independence, vanishing and closure under algebra generation. [SectionCocycle](../CRT/Algebraic/Deformation/SectionCocycle.lean) gives the represented product rule, naturality and the complex finite-kernel reflection criterion for separate lifts.
* [SectionTransport](../CRT/Algebraic/Deformation/SectionTransport.lean) transports the tests and constructs the filtered sequence. [SectionPencil](../CRT/Algebraic/Deformation/SectionPencil.lean) proves separate splitting and certifies joint failure.
* [SignalChart](../CRT/Algebraic/Deformation/SignalChart.lean) gives reachable rigidity and the slot comparison. [OrbitSignals](../CRT/Algebraic/Deformation/OrbitSignals.lean) computes actual translated gain responses. [OrbitExtension](../CRT/Algebraic/Deformation/OrbitExtension.lean) compares unrestricted and tied gains and proves `prediction` via [MeasuredElimination](../CRT/Algebraic/Deformation/MeasuredElimination.lean).
* [SectionPrice](../CRT/Algebraic/Deformation/SectionPrice.lean) proves attainment, Pythagoras, the faithful zero criterion and the sharp weighted minimum.

## Interface exactness and symmetry

[Issue #318](https://github.com/barriecooper/computational-representation-theory/issues/318) · [Model and scope](../../docs/mathematics/incidence/interface-defect.md) · [Analytic application](eml.md#shared-analytic-corrections)

* [Gluing](../CRT/Algebraic/Deformation/Gluing.lean) proves `mono`, `exact_left`, `exact_middle`, `exact_right` and `onto` with the attainable signal space. [SequenceSquares](../CRT/Algebraic/Deformation/SequenceSquares.lean) proves naturality. [EliminatedDefect](../CRT/Algebraic/Deformation/EliminatedDefect.lean) compares the full port Jacobian with its eliminated response.
* [StagedObstruction](../CRT/Algebraic/Deformation/StagedObstruction.lean) identifies the second-stage kernel and the injectivity test for separate checking. [StagedAction](../CRT/Algebraic/Deformation/StagedAction.lean) gives the finite-source reflection criterion for one complex endomorphism. [EquivariantSection](../CRT/Algebraic/Deformation/EquivariantSection.lean) gives a common section for finite groups of invertible order.
* [InterfaceMetric](../CRT/Algebraic/Deformation/InterfaceMetric.lean) computes least mismatch and [SplitPrice](../CRT/Algebraic/Deformation/SplitPrice.lean) requires metric orthogonality for independent component optimization. These statements concern specified linear spaces.

## Incidence quotient and coherence

Ports are ordered and each vertex and occurrence sort is finite.
Pilot [#14](https://github.com/barriecooper/computational-representation-theory/issues/14) · Baseline `292c231529505d93fa18b5e7b791ce3988b20933` · [Acceptance in PR #17](https://github.com/barriecooper/computational-representation-theory/pull/17)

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

These results apply to finite presentations and arbitrary type-valued targets.
[Issue #19](https://github.com/barriecooper/computational-representation-theory/issues/19) · Pilot baseline `228ecd6a35a657d0a993fe5a668bdc1ac2964902`

| Checked declarations | Prose statement and classification |
| --- | --- |
| [`SpanIdentification`, `Pushout.presentation`, `left`, `right`, `commutes`, `existsUnique_glue`](../CRT/Foundations/Presentations/Pushout.lean) | Encoding of the componentwise pushout in the second paragraph of [Presentations and maps](https://github.com/barriecooper/computational-representation-theory/blob/228ecd6a35a657d0a993fe5a668bdc1ac2964902/docs/presentations-and-gluing.md#presentations-and-maps). Each component uses Lean's quotient of the disjoint sum by the equivalence generated by the interface pairs. Port preservation of the two legs makes each port descend. The legs may identify vertices or occurrences. |
| [`Pushout.assignmentEquiv`](../CRT/Foundations/Presentations/Pushout.lean) | Set-valued instance of the pushout comparison in the proof of [Representation and finite colimits](https://github.com/barriecooper/computational-representation-theory/blob/228ecd6a35a657d0a993fe5a668bdc1ac2964902/docs/presentations-and-gluing.md#representation-and-finite-colimits). Restriction to the two factors gives the forward map. Quotient descent gives its inverse. Compatibility compares both vertices and occurrence witnesses on the interface. |
| [`pushout_fold_identifies`, `pushout_repeated_ports`, `pushout_empty_keeps_occurrences_distinct`, `pushout_witness_incompatible`](../CRT/Examples/Foundations/Presentations/PushoutExamples.lean) | Concrete refinements of the gluing and witness examples in those two sections. A noninjective leg forces two right-hand occurrences to coincide, repeated ports retain their common vertex, the two summands remain distinguishable over an empty interface, and equal vertex values can coexist with incompatible witnesses. |

The directed-cycle example and the general categorical comparison remain in the prose note.

## Compositional representation and charged gluing

| Declarations | Content |
| --- | --- |
| [`Composition`](../CRT/Representations/Gluing/Composition.lean) | `Assignment.pullback_id` and `pullback_comp` use whole incidence maps. `Pushout.SpanMap.induced` acts on the pushout, and `pullbackPair` acts on compatible pairs. `assignmentEquiv_natural` and `assignmentEquiv_symm_natural` compare both directions. |
| [`Composition`](../CRT/Representations/Gluing/Composition.lean) | `Pushout.sectionEquiv` uses the same domain and boundary input on both sides, with paired readouts. `sectionEquiv_restrict` and `sectionEquiv_observe` specify restriction and observation. |
| [`Budget`](../CRT/Representations/Gluing/Budget.lean) | `Pushout.composed_within` constructs a fixed-template witness from internally compatible sections. `composed_budget` uses the general weighted sum bound and the exact interface discount when one leg is injective on both components. |
| [`CompositionExample`](../CRT/Examples/Foundations/Presentations/CompositionExample.lean) | The shared prefix computes $y=x^2$ once. The outputs are $(y^2,y+y)$. The operand-indexed schedules execute the shared and duplicated readouts with respectively two and three multiplications, and one addition each. `sharedOccurrence_bijective` and `duplicatedOccurrence_bijective` match the instructions to the respective pushout occurrences. The instruction witness theorems check the operand value, operation selection and tag. The operation cost theorems identify the schedule totals with stored costs, and `shared_intrinsic` gives the finite cut. `no_glued_tag_mismatch` rules out gluing a specified pair whose occurrence tags differ despite matching vertices and readouts. |
| [`PolynomialGluing`](../CRT/Representations/Sections/PolynomialGluing.lean) | `polynomial_intrinsic_union_of_overlap` reuses the left total polynomial circuit at the same budget when the overlap is nonempty and open. |
| [Holomorphic readouts](../CRT/Analytic/Sections/ReadoutGluing.lean) | `holomorphic_readout_gluing` uses compatible differentiable lifts over an open cover. |
| [Logarithm obstruction](../CRT/Analytic/Sections/Results/LogReadout.lean) | `log_readout_obstruction` and `log_uniform_budget_obstruction` give the punctured-plane results in the fixed logarithm model. |

The arithmetic count charges one addition or multiplication per occurrence in this serial arithmetic model. The analytic result concerns gluing the same observable across input domains. Its polynomial hypothesis supplies an actual reusable template. The logarithm gap applies to the class with two admitted templates and the direct wire disabled.

## Weighted stored cost

Each occurrence is charged once, even when several ports refer to one vertex.
The baseline includes the pushout and global recursion results. [Issue #24](https://github.com/barriecooper/computational-representation-theory/issues/24)
· [Baseline `8a9bf09`](https://github.com/barriecooper/computational-representation-theory/commit/8a9bf0936bc09bb6b7ce806245a75c990707c0ef)
· [PR #22](https://github.com/barriecooper/computational-representation-theory/pull/22)
· [Pushout merge `7ef956a`](https://github.com/barriecooper/computational-representation-theory/commit/7ef956ac558ac92d97be66cf4bc446789620957f)
· [PR #23](https://github.com/barriecooper/computational-representation-theory/pull/23)

- `Weights` and `storedCost` specialize the stored cost definition to
  natural-number weights and sum over the finite vertex sorts and occurrence
  labels. [Lean](../CRT/Foundations/Presentations/Cost.lean) · [Stored cost under gluing](https://github.com/barriecooper/computational-representation-theory/blob/8a9bf0936bc09bb6b7ce806245a75c990707c0ef/docs/presentations-and-gluing.md#stored-cost-under-gluing)
- `storedCost_le_of_surjective` verifies the quotient cost inequality.
  [Lean](../CRT/Foundations/Presentations/Cost.lean) · [Folding and finite unfolding](https://github.com/barriecooper/computational-representation-theory/blob/8a9bf0936bc09bb6b7ce806245a75c990707c0ef/docs/folding-and-sections.md#folding-and-finite-unfolding)
- `Pushout.storedCost_le` uses the surjective quotient map from each
  disjoint sum. `Pushout.storedCost_add` gives the exact additive identity
  from separate vertex and occurrence cardinality formulas. An injective
  right leg suffices because each right interface image has a unique left
  representative, even if several right representatives map to the same
  left element. [Lean](../CRT/Foundations/Presentations/Cost.lean) · [Stored cost under gluing](https://github.com/barriecooper/computational-representation-theory/blob/8a9bf0936bc09bb6b7ce806245a75c990707c0ef/docs/presentations-and-gluing.md#stored-cost-under-gluing)
- The examples check zero vertex weight, empty components, strict decreases
  for a fold and a noninjective pushout, and exact costs for a pushout with
  injective legs. Two folding legs give a counterexample to the exact
  discount. The pushout counts come from explicit equivalences for these
  spans. [Lean examples](../CRT/Examples/Foundations/Presentations/CostExamples.lean)

These results concern stored incidence counts. They give no executable
quotient construction or runtime estimate.

## Ordered operand DAGs and unfolding counts

[Forest repair](../../docs/mathematics/incidence/forest-repair.md) indexes eliminated responses, higher coefficients, weighted bounds and both replay simulations. [FoldPrices](../CRT/Examples/Representations/Unfolding/FoldPrices.lean) checks the nested example.

[Issue #312 statement guide](../../docs/mathematics/incidence/semantic-descent.md) links witnessed descent, forced polynomial responses, boundary cokernels, weighted obstruction transport and replay. [Replay certificates](../CRT/Examples/Representations/Unfolding/ReplayChecks.lean) compare a legal seven-step plan with every once-only schedule.

[Unrestricted graphs](../CRT/Foundations/DAG/Multigraph.lean) and [ordered walks](../CRT/Foundations/DAG/Walks.lean) compare incoming fibres with port graphs. [Transport](../CRT/Foundations/DAG/Transport.lean) covers vertex renaming, solution equivalences and evaluator uniqueness. [Cone finiteness](../CRT/Foundations/DAG/Cone.lean) allows unreachable cycles. [Full forest descent](../CRT/Representations/Unfolding/FullForest.lean) retains model witnesses.

[Schedule search](../CRT/Execution/Observers/Frontier.lean) and [optimal execution](../CRT/Execution/Observers/Optimize.lean) apply to the allocate-before-release policy. [Compression](../CRT/Algebraic/Affine/FoldCompression.lean) concerns endpoint operators. [Shared residuals](../CRT/Algebraic/Deformation/SharedResidual.lean) concern linearized gate equations. [Time windows](../CRT/Representations/Feedback/GraphWindows.lean) preserve specified initial banks.

[Intrinsic incidence](../CRT/Foundations/DAG/Intrinsic.lean) proves finite ranking equivalences and transports paths and counts. [Six vertices](../CRT/Examples/Representations/Unfolding/SixVertices.lean) checks the multiplicities and two observer traces. [Operand graph](../CRT/Algebraic/Affine/OperandGraph.lean) proves energy transport with conductance aggregation. [Assumptions and migration](../../docs/mathematics/incidence/operand-incidence.md)

[Issue #28](https://github.com/barriecooper/computational-representation-theory/issues/28)
uses main at `7f020178b777fb1605cac6da72ac4c94d56e6b66`, the PR #27 merge,
which includes the PR #26 merge `84d854caceabccecf2550ff361f7978a6c3cdcfb`.

| Declarations in `Incidence.OperandDAG` | Scope |
| --- | --- |
| [`OperandNode`, `OperandDAG`, `Path`, `Reachable`, `finitePath`](../CRT/Foundations/DAG/Syntax.lean) | A finite vertex type, a bounded rank decreasing along operands, ordered ports, and indexed outputs. Inputs and named scalars have no operands. Gates of arity zero are still gates. The reachable cone consists of vertices with an output-rooted path. |
| [`pathEquiv`, `multiplicity_recurrence`, `multiplicity_recurrence_ports`, `multiplicity_eq_zero_iff`](../CRT/Foundations/DAG/Syntax.lean) | A path is either a root at a designated output occurrence or an extension by its final consumer port. Grouping the sum by consumer multiplies each consumer's multiplicity by the number of its ports targeting the vertex. Multiplicity vanishes exactly outside the cone. |
| [`GateOccurrence`, `unfoldedGateCount_eq`, `unfoldedGateCost_eq`](../CRT/Foundations/DAG/Syntax.lean) | One copy per path ending at a gate. The weighted sum can include both the producing occurrence and its result vertex. Shared leaves, scalar constraints and boundary data have separate costs. |
| [`Examples.repeatedSquaring_stored`, `Examples.repeatedSquaring_multiplicity`, `Examples.repeatedSquaring_unfolded`, `Examples.sharedExample_counts`, `Examples.nullaryExample_multiplicity`](../CRT/Examples/Representations/Unfolding/OperandDAGExamples.lean) | The doubling chain has `n` stored multiplication gates and `2^n - 1` gate copies, including `n = 0`. An independent graph checks repeated ports, a shared gate, distinct and repeated output selections, an unused gate and an unused scalar. A second graph checks two copies of a nullary gate. |

The count follows the baseline [exact unfolding counts](https://github.com/barriecooper/computational-representation-theory/blob/7f020178b777fb1605cac6da72ac4c94d56e6b66/docs/quantitative-composition.md#exact-unfolding-counts)
and the path indexing in [finite unfolding](https://github.com/barriecooper/computational-representation-theory/blob/7f020178b777fb1605cac6da72ac4c94d56e6b66/docs/folding-and-sections.md#folding-and-finite-unfolding).
It uses the same ordered `Fin` positions as incidence syntax and adds DAG-specific
hypotheses at the graph level. The ordered path counts use classical cardinalities.

## Work and storage for replay

How much does recomputation cost? In this pebbling model each instruction allocates one value and can then discard values. The peak counts the allocation **before** deletion. Supply a rooted port network with decidable vertex equality, allowed vertices and a [valid plan](../CRT/Execution/Observers/Recompute.lean) between exact initial and final banks. Work counts instructions. The initial bank is prepaid.

`import CRT.Execution.Observers.ReplayBounds` gives two lower bounds for **every** such plan.

- [`Incidence.RootedPorts.Replay.first_use`](../CRT/Execution/Observers/ReplayBounds.lean#L19-L25) applies to a final vertex absent initially. Any subset of its distinct parents must fit alongside the new vertex. Their count plus one also bounds initial size plus work from below. Two ports reading one parent only need one slot for it.
- [`Incidence.RootedPorts.Replay.volume`](../CRT/Execution/Observers/ReplayBounds.lean#L47-L51) bounds final size by initial size plus work and by the larger of initial size and peak. An empty plan may keep the entire initial bank.

The [two-port client](../../docs/research/reuse/Bounds.lean.in) attains both work bounds with one prepaid parent and one instruction. Checking a proposed plan proves feasibility. For minimum length start empty, supply a finite allowed set, linearly ordered vertices, exact target and peak cap, and import `CRT.Execution.Observers.ReplaySearch`. [`Incidence.RootedPorts.Replay.shortest_spec`](../CRT/Execution/Observers/ReplaySearch.lean#L254-L266) certifies either impossibility or a feasible plan of least length. Peak among ties can vary.

For the [six-vertex frontier](../CRT/Examples/Representations/Unfolding/ReplayFrontier.lean#L184-L191) and [star family](../CRT/Examples/Representations/Unfolding/ReplayFrontier.lean#L124-L157), the old `CRT.Examples.Representations.Unfolding.ReplayFrontier` import still supplies the bounds and search. [Work and peak pairs](../../docs/mathematics/incidence/forest-repair.md#replay-and-simulation) · [Search run and its limits](../../docs/evidence/2026-12-16-forest-jets.md)

## Incidence unfolding and assignment descent

[PR #35](https://github.com/barriecooper/computational-representation-theory/pull/35)
adds the stored, reachable and unfolded incidence presentations in
[Unfolding.lean](../CRT/Representations/Unfolding/Unfolding.lean). The fold lands in the reachable
presentation. Its inclusion into stored syntax, port and output equations,
cardinality and weighted cost identities, and value and witness coherence
are documented in the [claim dependencies](../../docs/evidence/README.md#claim-dependencies).
The [examples](../CRT/Examples/Representations/Unfolding/UnfoldingExamples.lean) include a witness
incompatibility even when vertex assignments coincide.

For the proposed domain semantics see the historical [analytic plan](../../docs/research/formalisation-readiness.md).

## Sections and intrinsic local–global cost

| Declaration | Checked statement |
| --- | --- |
| [Sections](../CRT/Representations/Sections/Core.lean) | Sections over input maps, observation, restriction and boundary-preserving transport. Pullback over the domain preserves the observation. Fold descent requires both vertex and occurrence-witness coherence. |
| [Unfolding control](../CRT/Examples/Representations/Unfolding/UnfoldingExamples.lean) | The unfolded nullary assignment has a folded witness for the same vertex observation, but its chosen occurrence witnesses cannot descend. |
| [Holomorphic sections](../CRT/Analytic/Sections.lean) | Complex-coordinate sections restrict and transport under differentiability hypotheses and glue on compatible open covers and directed unions. The exponential span has local logarithm lifts on the punctured plane, but a global lift would give $2\pi i=0$ by the fundamental theorem of calculus on the unit circle. The identity span represents the observable globally. The lifts use existential branches. |
| [Intrinsic cost](../CRT/Representations/Sections/IntrinsicCost.lean) | Fixed admissible witnesses with domain-independent natural costs give a restriction-monotone extended-natural minimum, finite-budget cuts and a pointwise neighbourhood minimum. The supremum of point costs is at most the global minimum on an open domain. Its finite cuts express uniform local bounds, with a maximum-budget bound on finite covers. [Principal EML table adapter](../CRT/Analytic/EML/Exhaustion.lean) |
| [Total polynomial DAGs](../CRT/Representations/Sections/PolynomialCircuit.lean) | One input and one output, free complex scalars, and binary addition, subtraction and multiplication. For $s$ stored operation gates, output degree is at most $2^s$. The bound counts unused gates and handles repeated ports and cancellation. The chain of $n$ squarings has exactly $n$ gates and output $X^{2^n}$. |
| [Polynomial local–global controls](../CRT/Representations/Sections/PolynomialLocalGlobal.lean) | Two disjoint open disks with input and zero pieces have local cost zero and global cost infinity. The radius $1/4$ disks centred at integers $j\ge 1$ with pieces $x^{2^j}$ have exact point cost $j$ and no uniform finite local budget. A finite global cost equals local cost on every nonempty open domain. Local polynomial circuit realizability gives a global circuit on a nonempty connected open. |
| [Connected template gap](../CRT/Analytic/Sections/Results/LogIdentity.lean) | On the punctured plane the log–exp and three-identity templates give local cost two and global cost three. Admitting the direct identity wire gives cost zero. |

General sheafification remains prose. The full-class connected $x^8$ gap
is certified at the scope below.
[Section notes](../../docs/mathematics/incidence/folding-and-sections.md) · [Larger circuit class](../../docs/mathematics/incidence/deformation-and-obstruction.md#a-connected-domain-gap-with-finite-global-cost) · [Issue #100](https://github.com/barriecooper/computational-representation-theory/issues/100)

## Connected multiplication-exponential-logarithm gap

[Issue #110](https://github.com/barriecooper/computational-representation-theory/issues/110) checks the [connected finite-cost gap](../../docs/mathematics/incidence/deformation-and-obstruction.md#a-connected-domain-gap-with-finite-global-cost) in the full ranked DAG class.

| Declarations | Role |
| --- | --- |
| `MELCircuit`, `MELCircuit.Assignment`, `melClass` | Ordered DAG ports and free nonzero scaling. Holomorphic witnesses for the reachable cone, with stored gate count over the entire DAG. Restriction and observable congruence hold on every domain. |
| `MELCircuit.reachable_gate_count_le_stored`, `MELCircuit.layer_le_stored`, `MELCircuit.operand_layer_lt`, `MELCircuit.operand_leaf_of_layer_le_one` | Coverage for arbitrary DAGs, using decreasing counts of stored gates along operand edges. |
| `log_monomial_deriv`, `log_monomial_exponent_zero`, `log_scaled_exponential_affine` | Logarithmic derivative, the punctured-plane obstruction by circle integration, and the affine form of a logarithm of a scaled exponential of a linear function. |
| `MELCircuit.first_layer_form`, `MELCircuit.second_layer_form` | Symbolic first-layer form and the global zero-order bound for all reachable second-layer values. |
| `mel_power8_local_lower`, `mel_power8_global_lower` | Exclude budgets one on any nonempty punctured open and two on the whole punctured plane. |
| `mel_power8_local_upper`, `mel_power8_global_upper`, `mel_power8_connected_gap` | Actual DAG witnesses for the local logarithm construction and global squaring chain, and exact costs on the connected open domain. |
| `mel_identity_cost`, `polynomial_power8_comparison` | Zero-cost direct readout and the separate polynomial class comparison. |



## Maximal MEL power domains

`mel_power_within_two_iff_log` and `mel_power_two_cost_iff_log` give the two-gate classification for powers of degree greater than four on connected open subsets of the punctured plane. `no_log_section_of_circle` rules out a coordinate log on any open containing a whole centered circle of positive radius. `mel_power_within_two_slitPlane` and `mel_power_slitPlane_maximal_two` show admissibility and maximality of the principal slit at budget two. `mel_power8_cost_of_circle` gives exact stored cost three in the circle case. These results are unconditional. [Lean declarations](../CRT/Analytic/MEL/MaximalDomains.lean) · [Proofs and scope](../../docs/mathematics/eml/maximal-mel-domains.md)

The continuation in `MELMaximalExtensions` checks `normalized_log_of_within_two`, `normalized_logs_restrict` and `directed_union_within_two`. The two explicit rotated slits are admissible and maximal at budget two by `rotatedSlit_within_two` and `rotatedSlit_maximal_two`. `cut_union`, `cuts_incomparable` and `cuts_no_common_upper` record their order. `cut_assignments_agree` and `cut_assignments_disagree` work with the actual fixed circuit assignments and distinguish common seed agreement from log-wire agreement on the entire overlap. [Lean declarations](../CRT/Analytic/MEL/MaximalExtensions.lean)

`MELAnnulusControl.assignment_no_entire_extension` checks nonextension of the actual output log of a three-gate chain on an annulus containing a centered circle. [Annulus control](../CRT/Analytic/MEL/Results/AnnulusControl.lean)

`MELCircuit.extend_of_output_layer_le_three` and `extend_polynomial_of_stored_le_three` unconditionally extend the same assignment on a connected punctured open without a coordinate log. `polynomial_degree_le_eight_of_stored_le_three`, `extract_product_program_of_stored_le_three` and `mel_power16_domain_cost` use the named univariate independence premise. `MELAnnulusControl.polynomial_assignment_no_entire_extension` checks the four-gate affine-readout counterexample. [Lean rigidity](../CRT/Analytic/MEL/Results/ThreeGateRigidity.lean) · [Annulus control](../CRT/Analytic/MEL/Results/AnnulusControl.lean)

`shiftedPowerAssignment` realizes $(z-a)^m$ on the annulus for every positive $m$ with four stored gates and zero reachable multiplications. `shiftedPowerAssignment_no_entire_extension` and `shiftedPower_extraction_obstruction` check the specified-wire and arithmetic obstructions. With the univariate independence premise, `shiftedPower_annulus_cost`, `shiftedIteratedSquare_global_cost_bounds` and `shiftedIteratedSquare_gap` give exact annulus cost above degree eight, the finite punctured-plane cost interval, and an unbounded additive gap. [Lean declarations](../CRT/Analytic/MEL/Results/ShiftedPowers.lean)

## Global MEL degree filtration

- `extend_punctured_log` and `MELCircuit.extend_reachable` extend the specified holomorphic logarithm and the actual reachable wire assignment across zero.
- `PolynomialExponentialIndependence` is the explicit classical premise in `MELFiltration.evaluate_unique`, `log_mem` and `polynomial_degree`. The finite representation algebra precedes that premise.
- `MELCircuit.polynomial_degree_bound` bounds the natural degree by two raised to the number of distinct reachable multiplication vertices. `polynomial_degree_le_stored` uses the existing stored gate metric.
- `mel_iterated_square_global_cost` and `mel_iterated_square_connected_gap` give exact global costs and the unbounded gap under the same premise. `mel_power_point_cost` and `mel_power_local_cost` are unconditional for exponents above two. `mel_square_local_and_global_cost` checks the one-squaring endpoint. `mel_power16_connected_gap` is a conditional control alongside the unconditional `mel_power8_connected_gap`.

[Proof, premise and scope](../../docs/mathematics/eml/global-mel-degree-filtration.md)

## Arithmetic extraction from MEL

`MELFiltration.Augments` relates an entire represented function to the sum of its normalized polynomial coefficients. Its sum, scalar, product and exponential rules are unconditional. `Augments.unique` uses the explicit independence proposition. `MELCircuit.extract_product_program` produces an indexed program of affine-form products with at most the reachable multiplication count and an output form equal to the specified polynomial. `reachable_mul_lower_of_product_lower` transfers lower bounds in that exact model. `Program.slots_with_output` and `Program.gates_with_output` check the dense expansion counts. [Arithmetic extraction evidence](../../docs/mathematics/eml/global-mel-arithmetic-extraction.md)

## Multivariate MEL independence and extension

`MELMultivariate.independence_of_univariate` derives `MultivariatePolynomialExponentialIndependence r` for jointly entire exponents and `MvPolynomial (Fin r) ℂ` coefficients. `MELMultivariate.extend_log_from_coordinateDomain` checks extension of a specified joint holomorphic branch from any product with selected punctured coordinates. `MELMultivariate.no_coordinate_log` rules out whole-torus logarithms of input coordinates. `MELMultivariateCircuit.extend_polynomial` preserves the actual reachable wire values on the original domain and extends the polynomial assignment to all of `MELCoordinates r`. The extension theorems are unconditional.

`MELMultivariateFiltration.Represents` tracks normalized finite exponential-polynomial coefficients in a given exponent span and augments by their sum. `Represents.unique` and `Represents.log_mem` use the explicit univariate premise. `MELMultivariateCircuit.extract_entire_product_program` and `extract_product_program` return a shared `MELMultivariateArithmetic.Program` in all coordinates, with at most as many products as distinct reachable MEL multiplication vertices. The stored count, matched lower-bound transfer, and total degree bound follow under the same premise. `Program.slots_with_output` and `Program.gates_with_output` check the dense tariff formulas, and `Program.output_degree_le` checks the program degree bound unconditionally. [Proof and certification boundary](../../docs/mathematics/eml/multivariate-mel-arithmetic.md)

## Projective product programs

`ProjectiveProductPrograms.TupleProgram` adds finite affine readouts to one shared register block. `linear_factor_coordinate_tuple_exact` gives an attaining program with `r` products and a matching lower bound for `(H Xᵢ)`. `coordinate_tuple_zero_products` gives the reduced cost. `tuple_nonzero_iff` checks the pointwise common-zero formula. `cancel_coordinate_of_fixed_quotients` replays a coordinate-factor cancellation within the original budget under the stated substitution invariance.

`replay_components` constructs a shared block of `t * ((d+1)*(d+2)/2)` products for all homogeneous components through degree `d` of the original affine span. `cancel_supplied_factor` constructs an exact tuple program of `(t+d+q) * ((d+1)*(d+2)/2)` products for `q` quotients of degree at most `d`. It takes the nonzero divisor in the original program span and the pointwise polynomial factorization identities. The sharper homogeneous count is a paper proof. [Proofs and projective examples](../../docs/mathematics/incidence/projective-product-cancellation.md)

## Polynomial transport and blow-up charts

`ProjectiveProductPrograms.replay_substitution` appends the actual target products to a source block containing the coordinate images, preserving the source span and transporting the whole target span. `substitute_tuple` supplies simultaneous exact readouts at the sum of the two budgets, across arbitrary finite source and target arities.

`PlaneBlowup.direction_eq_iff_scale` checks the quotient by nonzero scalar multiplication. `fibre_off_origin` and `exceptionalFibre` identify the fibres. `chart_cover`, the chart injections and `chart_transition` check the two charts and their overlap. `graph_closureX` and `graph_closureY` characterize the punctured graph closures by polynomial vanishing in their affine charts. `no_continuous_extension` checks the two-axis obstruction. `projectionX_exact` and `projectionY_exact` give one-product projection costs, and `pullbackX` and `pullbackY` give the `t+1` shared budgets. The polynomial obstructions rule out both inverse direction coordinates and the reciprocal transition on their full domains.

`KleinianA1.invariant_surjective` and `invariant_fibres` check the complex-point quotient by sign. `monomial_sign_invariant_iff` and `invariant_monomial_factors` check parity and generation for monomials. `invariant_polynomial_generation` checks formal recovery of every sign-invariant polynomial from the three generators. `chart_cover`, `chart_transition`, `exceptionalFibre` and `fibre_unique` give the corresponding incidence controls. `invariant_chartX` and `invariant_chartY` identify the actual direction-preserving lift in both charts by squaring the transverse coordinate. The exact product costs are two for each chart projection and three for the invariant tuple. [Proofs, literature and scope](../../docs/mathematics/incidence/blowup-product-transport.md)

## Weighted charts and exceptional order

`ProjectiveProductPrograms.card_le_products_sub_prefix` bounds the rank of linear readout images when the projection vanishes on degrees through `2^k`. `rank_degree_lower` gives the homogeneous bound `q + (Nat.clog 2 d - 1)` for a nonempty independent tuple of degree `d > 1`. `cubic_rank_lower` gives `q+2` when the number of independent cubic readouts exceeds the number of inputs.

`WeightedChart.firstProjection_exact` and `secondProjection_exact` give exact cost `n` for the two specified weighted chart tuples. `veronese_lower` gives `n + Nat.clog 2 n` for `n ≥ 2`, `veronese_upper` gives a shared `4*n` upper bound, and `veronese_cubic_exact` gives exact cost six.

`chart_transition` and its inverse check the weighted overlap with projective direction. `order_transverse` checks multiplication of exceptional order under the transverse power substitution, and `coefficient_on_overlap` and `order_on_overlap` check its chart compatibility. `leading_coefficient_lower` gives `q + (Nat.clog 2 (n*k) - 1)` for an independent coefficient family of size `q` at transverse exponent `k` before substitution by an `n`th power, when `n*k > 1`. [Proofs and scope](../../docs/mathematics/incidence/weighted-chart-product-cost.md)

## Filtered readout spans and bounded extension

`FilteredProductSpans.Attainable` means support by the span of one actual program within the budget. `attainable_finrank`, `attainable_degree` and `attainable_projected_finrank` check the dimension, degree and projected-prefix ceilings. `directed_attainable_stabilizes` and `directed_attainable_union` identify the union with a family member at the same budget. `exists_maximal_attainable` and `maximal_is_program_span` give maximal extensions over attainable seeds. `directed_prefix_stabilizes` concerns the separate order generated by actual pushes.

`attainable_transport` and `attainable_sup` charge the supplied coordinate block or the sum of the programs. `replay_suffix` retains the actual source prefix and charges only stages past the supplied prefix of the second program. `square_maximal`, `square_overlap` and `square_join_exact` give incomparable maximal one-product spans with affine intersection and an exact two-product joint budget.

`WeightedChart.firstProjection_lifted_power_exact` checks exact cost `2^m+m` for the lifted full tuple. `transverse_coefficient_space` identifies coefficient spaces after scaling the transverse exponent, and `transverse_span_budget` converts their dimensions into support bounds. [Proofs and scope](../../docs/mathematics/incidence/filtered-product-spans.md)

## Semantic overlap and graded support

`SemanticSupportOverlap.intersection_eq` and `join_eq` compute the actual meet and join. `U_exact`, `V_exact`, `I_exact` and `J_exact` give support thresholds of two, two, two and three. `Q_not_one_product` uses polarization on arbitrary affine operands and readouts. `support_not_submodular` refutes subtraction of the semantic meet cost. `U_maximal` and `V_maximal` check maximality at budget two, and `no_full_intersection_prefix` excludes the witness needed for a full two-stage prefix discount.

`GradedChartSupport.compatible_iff_rows` checks the coefficient-degree criterion, and `compatible_row_reflect` checks padded reversal at the prescribed weight. `mem_chartSpan_iff` identifies the compatible truncated span, and `chartSpan_mul` checks that products add truncation degrees. `chartSpan_finrank` and `size_formula` give its dimension. `chartSpan_exact` gives cost `N-2` in truncated natural subtraction. `lifted_chartSpan_exact` gives cost `N-2+m` through positive transverse degree after the `2^m` lift. `no_finite_support_for_union` rules out a common finite budget for the increasing graded spaces. [Proofs and scope](../../docs/mathematics/incidence/semantic-overlap-and-graded-support.md)

## Witness coefficient tangents

`import CRT.Algebraic.Deformation.Tangent` and use `Incidence.ProductWitnessTangent.J_eq_dual`. For the supplied tuple program, coefficient direction and output index, the first variation is the second component of dual evaluation. This fixes the witness. It neither optimizes over equivalent programs nor prices noise at a [finite step](#finite-network-design).

[Two-product classification](../../docs/mathematics/incidence/two-product-jets.md) gives the exact and limiting images. [UnivariateBorder](../CRT/Algebraic/Deformation/UnivariateBorder.lean) proves the joint gap. [FourthTangent](../CRT/Algebraic/Deformation/FourthTangent.lean) proves the common obstruction line.

Import `CRT.Algebraic.Deformation` for the generic slot, differential, transport and replay interfaces. Add the topic-local result modules for named zero-product or square witnesses. [Deformation import map](../../docs/research/issue-210/deformation.md#reading-paths)

`ProductWitnessTangent.dualRegisters_fst` and `dualOutput_fst` identify the baseline parts with the actual program. `registerDerivative_eq_dual` and `J_eq_dual` identify the linear parts with the coefficient differential. `obstruction_zero_iff` checks liftability and `liftFibreEquiv` describes the kernel translation. `J_selectReadouts` and `selectObstruction_apply` give the square and residual transport for actual readout selection.

`zeroZero_image` and `xZero_image` determine the one-product images with variable readout coefficients. `scalarImage_zeroZero_finrank` and `scalarImage_xZero_finrank` give dimensions three and five. `PolynomialFamily.output_coeff_one` identifies the derivative of any based polynomial coefficient path. `no_polynomial_xy_lift_at_zeroZero`, `polynomial_ramified_lift` and `polynomial_unramified_lift` check the contrasting paths. `binaryWitness_output`, `binaryWitness_same_span` and `binaryWitness_minimum` check the matched nonzero witnesses, and `binaryWitness_obstructed` and `binaryWitness_lifts` distinguish their first-order images. [Mathematical scope](../../docs/mathematics/incidence/witness-coefficient-tangents.md)

`binaryWitness_mixed_path` and `binaryWitness_no_exact_linear_path` give the exact polynomial path comparison. `binaryWitness_exact_ramified_path` and `binaryWitness_mixed_ramified_path` lift the pulled-back target through both. `binaryParameterWitness_minimum` checks the two-product minimum at every scalar specialization. `binaryWitness_rank` and `binaryWitness_kernel_finrank` give ranks 13 and 14 and kernel dimensions 11 and 10. `J_degree_le`, `boundedJ_mem_range_iff` and `binaryWitness_bounded_cokernel_finrank` give the uniform degree ceiling, preserved liftability and the bounded cokernel dimensions.

`J_mixReadouts` checks the readout matrix square, and `mixKernelEquiv` and `mixObstructionEquiv` check the two equivalences for an invertible matrix. `AffineCoordinates.dualOutput_pull`, `J_pull_square` and `pullObstruction_apply` check actual fixed affine replay and the induced residual map. `binaryWitness_obstruction_killed_by_specialization` shows that a noninvertible coordinate map can kill a nonzero class. [Continuation evidence](../../docs/mathematics/incidence/witness-coefficient-tangents.md#exact-parameter-paths-at-the-minimal-witnesses)

## Register quivers and coefficient response

`ProductWitnessQuiver.chronological_cons_castSucc` checks chronological indexing across a push. `register_equation` and `readout_equation` recover the two parts of the actual derivative. `propagation_pow_eq_zero`, `pathWeight_eq_pow` and the two inverse identities give the finite weighted transfer. `stateContraction` contracts the homogeneous register residual to the empty complex. `J_eq_transfer` states it as a complex-linear map, `obstruction_zero_iff_transfer` gives the resulting lift criterion, and `numericalResponse_transfer` checks its compatibility with point evaluation.

`binary_same_propagation_different_ranks` and `binary_numericalResponse_rank_origin` give the two information-loss checks. `scaledSquare_arrow`, `scaledSquare_upstream_response`, `scaledSquare_direct_response_at_zero` and `scaledSquare_path_kernel_at_one` check the repeated-port and specialization control. `diamond_length_two_cancellation` and `diamond_transfer_first_to_last` check that two nonzero path weights can cancel in a full transfer entry. [Mathematical note](../../docs/mathematics/incidence/register-quiver-transfer.md)

## Diamond quiver invariants

`diamondFamily_full_propagation` and `diamondFamily_transfer_first_to_last` identify the actual weights and transfer. `DiamondRepresentation.fullCommutes_iff` checks the omitted zero arrows. `isomorphic_iff_pathRatio` classifies the nonzero labeled stratum, and `actual_isomorphic_iff` includes zero in the actual family.

`actual_hom_finrank` and `actual_cokernel_finrank` give the Hom complex dimensions. `actual_indecomposable`, `square_idempotents`, and `square_zero_splits` give the decomposition controls. `coordinates_mul` checks path concatenation in the realized algebra. `actual_annihilator_line`, `actual_annihilator_at_zero`, and `pathRelationQuotient_finrank` describe the two-sided relation ideal and quotient dimensions. `annihilator_preserved` and `actual_annihilator_distinguishes` give preservation and separation. [Mathematical note](../../docs/mathematics/incidence/diamond-quiver-invariants.md)

## Affine constraints and interface obstructions

`AffineGraph.Graph.solutionEquivAssignment` identifies prescribed binary edge differences with incidence assignments, including ordered occurrence tuples. For an interface consisting of common vertices and no common edges, `incidence_existsUnique` proves the pushout property of the actual labelled union. The mismatch quotient removes changes of local solutions by homogeneous shifts. `obstruction_zero_iff_incidence` characterizes existence of compatible assignments, and `interfaceEquivLocallyTrivial` identifies the quotient with the kernel of restriction of global classes to the two pieces. [Scope and controls](../../docs/mathematics/incidence/affine-interface.md)

## Polynomial diamond and base change

[Issue #196](https://github.com/barriecooper/computational-representation-theory/issues/196) continues from merge `6dccaafc130ee900ab7ece9079cb513bf88dc551`. All declarations below are in `Incidence.DiamondRepresentation`. [Mathematical scope](../../docs/mathematics/incidence/diamond-specialization.md)

| Declarations | Checked scope |
| --- | --- |
| `fixedPathAlgebra`, `fixed_complex_eq`, `fixedPathAction`, `universalStages_specialize` | Faithful ten-path algebra and multiplicative weighted action over a commutative ring, with the complex algebra and the full specialized operand array matched to the accepted construction. |
| `fixed_polynomial_action_kernel`, `familyBasis`, `polynomialImageBasis`, `polynomialQuotientEquiv`, `familyLinear_mul` | Kernel generated as a module by $tp+q$, genuine quotient and image algebras, explicit bases and the checked normalized product. |
| `specialize_surjective`, `specialize_zero_iff`, `evaluationQuotientEquiv`, `specialization_square`, `comparisonEquiv`, `comparison_at_zero_kernel`, `terminal_torsion`, `terminal_class_ne_zero` | Explicit evaluation quotient, commuting comparison to numerical matrices, isomorphism away from zero, exact terminal-arrow kernel at zero, and precise ambient cokernel torsion. |
| `image_is_actual`, `image_support_iff`, `image_nonzero_eq`, `image_corner_exists_iff`, `zeroImage_finrank`, `homogeneous_mul`, `positive_cube_zero`, `diagonal_surjective` | Exact support and image algebra comparison, rank at zero, and algebraic laws of the path-length decomposition. |
| `regular_columns`, `source_column_mul`, `middle_columns_mul`, `sink_column_mul`, `sourceDifferential_right_mul`, `relationDifferential_right_mul`, `relationDifferential_exact`, `sourceDifferential_exact`, `zeroSourceDifferential_exact` | Column actions, right multiplication descriptions, and exact source sequences in coordinates. The source head is surjective, the family relation map is injective, and the shorter zero-image differential is injective. |

The tensor and Tor interpretation, projective-module and Ext conclusions, radical identification, and ordinary Koszul and quadratic-dual comparisons are paper arguments.

## Diamond projective columns and quotient homology

[Issue #198](https://github.com/barriecooper/computational-representation-theory/issues/198) starts from the accepted merge `c27dd7417e10df9040b038e1bd624cef40caaa19`. The declarations are in `Incidence.DiamondRepresentation`. [Mathematical note](../../docs/mathematics/incidence/diamond-column-homology.md)

| Declarations | Checked scope |
| --- | --- |
| `regularColumn`, `regularProjection_split`, `regularColumn_projective`, `familyVertex_mul`, `familyVertices_sum`, `familySimple_isSimple`, `imageSimple_isSimple` | Actual regular left columns, orthogonal vertex idempotents summing to the unit, projectivity, and simplicity of the diagonal modules. |
| `familyRelation_exact`, `familyMiddle_exact`, `imageMiddle_exact`, `familyLeft_resolution`, `familyRight_resolution`, `imageLeft_resolution`, `sourceDifferential_degree`, `relationDifferential_degree` | Bundled linear maps over the actual algebras, exact simple resolutions, and degree compatibility in the shifted column coordinates. Endpoint conditions and projective single-column cases are checked separately. |
| `compareColumn_kernel`, `compareColumn_universal`, `compareRight_eq_iff`, `comparison_kernel_product_zero`, `imageMiddle_comparison`, `imageMiddle_unique`, `compareSimple_universal`, `quotientHead_commutes`, `extendedRelation_unique` | The exceptional comparison, its square-zero ideal, universal quotient on actual columns and simples, and commuting induced maps. |
| `extended_degree_two`, `extendedDegreeTwo`, `extended_degree_one`, `extendedDegreeZero` | All degree-two cycles survive as the sink simple with zero boundaries, degree one is exact, and the degree-zero quotient is the source simple. |
| `columnHomValues`, `familyColumnHom_values`, `imageColumnHom_values`, `familyHom_middle_zero`, `familyHom_relation_zero`, `imageHom_middle_zero` | Actual Hom-to-simple values and vanishing source differentials after precomposition. |
| `diamond_orthogonal_relation`, `polynomial_hilbert_diamond`, `polynomial_hilbert_tree` | Reversed-path pairing and the vertex-indexed polynomial Hilbert matrix identities. |

The balanced tensor and Tor interpretation, Ext, the quadratic dual algebra construction, and the ordinary Koszul criterion are paper arguments.

## Polynomial replay and coherent copy transport

[Issue #200](https://github.com/barriecooper/computational-representation-theory/issues/200) starts from accepted main `244ba7084f4151352f4da467bca72282f2cf6b7a`. [Mathematical note](../../docs/mathematics/incidence/replay-and-fold-transport.md)

| Declarations | Checked scope |
| --- | --- |
| `replayProgram`, `replay_prefix`, `replay_span`, `replay_registers`, `replay_output` | Actual replay from supplied affine readouts of the prefix, a syntactic prefix and $k+t$ products, and exact baseline substitution for stored registers and outputs. |
| `replayDirection`, `replay_dualOutput`, `replay_J_square`, `replayObstruction_apply`, `replay_restricted_liftable_iff` | Frozen-prefix dual-number comparison, linear transport of all target coefficient slots, induced obstruction map, and restricted converse when substitution is injective. |
| `replaySquare_output`, `replaySquare_direction`, `replayZero_kills_direction`, `varying_square_prefix`, `frozen_square_prefix_excludes_linear` | Non-affine square substitution, a vanishing response under the zero substitution, and a response available only when the prefix is allowed to vary in the identity control. |
| `pathSum_intertwines`, `framed_J`, `squareFold_transfer`, `squareFold_injection`, `squareFold_readoutInjection`, `squareFold_J`, `squareFoldObstruction` | Rectangular transfer intertwiner and actual shared-to-duplicated coefficient comparison on every mapped direction. |
| `square_state_decomposition`, `squareAverage_difference`, `squareDifference_output_blind`, `squareDifference_transfer`, `squareIndependent_J` | Explicit coherent and anti-diagonal splitting of the duplicated state, and its output-blind transfer. |
| `log_copy_difference`, `log_copy_coherent_iff` | Constant integral shift on a connected open between holomorphic logarithm sections and the criterion for coherence. |

## Joint replay and relative obstructions

[Issue #202](https://github.com/barriecooper/computational-representation-theory/issues/202) starts from accepted main `6137fbdbd8aa6e03e6099c7452e8577d2795662c`. [Mathematical note](../../docs/mathematics/incidence/joint-replay-obstructions.md)

| Declarations | Checked scope |
| --- | --- |
| `inputJacobian`, `inputJet_snd`, `movingSubstitution`, `movingReplay_inputs` | Formal input derivative evaluated by dual numbers, and moving substitution on dual polynomials. |
| `jointFormDirection`, `jointDirection`, `joint_dualRegisters`, `joint_dualOutput`, `joint_J_square`, `jointDirection_frozen` | Actual joint direction map, register and output transport, coefficient-response sum, and recovery of the frozen-prefix map. |
| `jointImage_eq`, `jointImage_le_full`, `joint_response_zero_iff`, `forgetFrozen_kernel`, `forgetJoint_kernel`, `relativePrefixEquiv` | Exact joint image, cancellation criterion, quotient comparisons and their relative kernels. |
| `square_target_image_iff`, `square_prefix_image_iff`, `square_joint_image_iff`, `square_overlap_iff`, `square_full_image_iff`, `square_joint_image_strict`, `identity_target_image_iff`, `identity_joint_eq_full` | Response forms for the two marked square-prefix controls, including the strict gain of the full two-square replay. |
| `transverse_substitution_injective`, `power_chart_supplied_exact`, `transverse_inputJacobian_exceptional`, `transverse_liftable_iff`, `transverseObstructionEquiv`, `chart_constant_witness_vs_input` | Actual powered chart tariff, injective substitution, exceptional derivative, truncated geometric lift quotient and separate coefficient lift. |


## Powered chart obstruction gluing

The checked weighted chart equations and reciprocal dual-number identity give the tangent square in `transition_tangent_square`. The Laurent coefficient comparison `polynomial_obstruction_compatibility_iff` identifies the Čech kernel condition for chart polynomials, using the local transverse quotients. The kernel is zero and `cechQuotientEquiv` gives the precise missing powers and their total dimension. [Transition source](../CRT/Algebraic/Geometry/Results/PoweredChartTransition.lean) · [Overlap source](../CRT/Algebraic/Geometry/Results/ChartObstructionGluing.lean) · [Exactness and dimension](../CRT/Algebraic/Geometry/Results/ChartObstructionCech.lean) · [Mathematical scope](../../docs/mathematics/incidence/powered-chart-obstruction-gluing.md)


## Feedback and finite dynamics

`import CRT.Execution.Feedback.Delayed` for `Incidence.Delayed.Step.equilibrium_iff_one_tick`. Fix the input and a proposed state. The state is an equilibrium exactly when a delayed tick returns it. This gives no guarantee of existence or convergence. Try [negation](../../Explorations/Feedback.md).

| Checked declaration | Scope |
| --- | --- |
| [`Feedback.assignmentEquiv`](../CRT/Foundations/Presentations/Feedback.lean) | Agreement of both typed boundary restrictions, including occurrence witnesses. |
| [`Interface.acyclic_iff`](../CRT/Foundations/DAG/InterfacePaths.lean) | Acyclic pieces joined along a common interface, with positive paths as interface arrows. |
| [`Safety.indefinite`, `selected`, `sharp`](../CRT/Representations/Feedback/Safety.lean) | Finite safety game with current input first. Actual winning response and first failure rank against causal rules. |
| [`Safety.repair`, `lift_service`](../CRT/Representations/Feedback/SafetyMap.lean) and [`Monitor.coarsest`](../CRT/Examples/Feedback/ToggleSafety.lean) | Labelled response lifting and the least splitting of the visible partition satisfying that condition. |
| [`trace_iff`](../CRT/Examples/Feedback/ToggleMonitor.lean), [`plans_iff`](../CRT/Examples/Feedback/TogglePolicy.lean) and [`exact_depth`, `positive`](../CRT/Examples/Feedback/ToggleService.lean) | Prefix completion for shared tagged commitments and actual selected service from a winning continuation. |
| [`Request.recover_cut`, `realization`](../CRT/Representations/Feedback/History.lean) | Complete expanded windows, free final bank, matching charts and parent-independent restriction. |
| [`envelope`, `threshold`, `chart_compact`](../CRT/Representations/Feedback/HistoryBudget.lean) and [`causal_iff`](../CRT/Representations/Feedback/HistoryPolicy.lean) | Finite licensed branching for histories. Causal policy trees additionally share assignments across continuations over a finite inhabited alphabet. |
| [`paid_minimax`](../CRT/Examples/Feedback/Preview.lean) and [`separation`, `no_causal`](../CRT/Examples/Feedback/PreviewStream.lean) | Free preview and replay with one installed default. A single adverse tail defeats a horizon-independent selector. |
| [`Slice.expandedListEquiv`, `Slice.observe_of_trajectory`](../CRT/Representations/Feedback/SliceTrajectory.lean) | Complete witnesses with prescribed banks and ordered readouts, and agreement with the online runner given a valid transition map. |
| [`Slice.prefix_frame`, `Slice.expanded_cost`](../CRT/Representations/Feedback/TimeExpansion.lean) and [`Slice.expandedSignal_acyclic`](../CRT/Representations/Feedback/SliceSignal.lean) | Prefix restriction, weighted incidence counts and acyclicity under the explicit forward port convention. |
| [`forcingClass_eq_zero_iff`, `constant_readout_iff`](../CRT/Algebraic/Feedback/Singular.lean) and [`transportCokernel`](../CRT/Algebraic/Feedback/Framed.lean) | Solvability, visibility of kernel displacements on nonempty fibres and framed transport of obstruction classes. |
| [`state_mul_resolvent`, `resolvent_mul_state`, `ranked_readout_finiteTransfer`](../CRT/Algebraic/Feedback/Resolvent.lean) | Two-sided formal inverse and specialization of the finite coefficient sum to the existing ranked coefficient response. |
| [`residual_expansion`, `critical_value`](../CRT/Algebraic/Feedback/Quadratic.lean) | Exact quadratic expansion and critical value. |
| [`Slice.splitEquiv`, `Slice.split_cost`, `Slice.split_trajectory_outputs`](../CRT/Representations/Feedback/TemporalSplit.lean) | Actual prefix and suffix restrictions, gluing over the middle bank, and compatible ordered output splits. |
| [`Slice.splitFramedEquiv`, `Slice.splitFramed_commutes`, `Slice.splitFramed_delayed`](../CRT/Representations/Feedback/TemporalSplit.lean) | Inverse gluing and commuting indexed and delayed-list splits on complete framed witnesses, with ordered inputs and outputs. |
| [`Trajectory.mapWitness_split`](../CRT/Execution/Feedback/Delayed.lean) | Tickwise forward and supplied reverse realization maps commute with splitting at the same middle state. |
| [`critical_series_normal_form`, `critical_order`, `no_cubic_series_lift`](../CRT/Algebraic/Feedback/RamifiedLift.lean) | Exact ramified lifting, order doubling, and a higher-order obstruction after first-order vanishing. |
| [`no_continuous_equilibrium_branch`, `slit_branches_disagree`, `glue_branches_with_readout_iff`](../CRT/Analytic/Feedback/QuadraticBranches.lean) | Punctured-plane obstruction, explicit local branches, and actual state descent with fixed observation. |
| [`scalar_converges`, `quadratic_converges_on_ball`](../CRT/Analytic/Feedback/ScalarDynamics.lean) | Affine norm convergence and local quadratic attraction under explicit bounds. |

The [mathematical account](../../docs/mathematics/incidence/feedback.md) records the hypotheses, controls and remaining witness comparisons.


## Framed lifting and coefficient geometry

| Checked declaration | Scope |
| --- | --- |
| [`System.lift_iff`, `System.response_eq`, `System.Map.obstruction_natural`](../CRT/Algebraic/Deformation/Lifting/Framed.lean) | Solvability, admissible response modulo readout ambiguity, and transport of forcing classes. |
| [`System.series_attains`, `System.Iso.liftEquiv`, `System.Iso.relation_iff`](../CRT/Algebraic/Deformation/Lifting/Framed.lean) | Actual series composition with an existential shared value, and fibre equivalence and reflection over transported parameters. |
| [`System.seriesAssoc`, `System.seriesLiftEliminate`](../CRT/Algebraic/Deformation/Lifting/Framed.lean), [`rankedSeriesLift`](../CRT/Algebraic/Deformation/Lifting/Ranked.lean) | Actual reassociation of state and residual tuples and elimination of invertible upstream state, with a ranked differential as the shared readout. |
| [`quadratic_exact_iff_rank`, `quadratic_minimum_budget`, `quadratic_minimum_border_budget`](../CRT/Algebraic/Deformation/Lifting/QuadraticRank.lean) | Exact and border minimum for every complex output of degree at most two, and closure equalities in the common coefficient box. |
| [`marked_equationTangent`, `zero_marked_tangent_strict`, `PolynomialArcDirection.secantTangentCone`](../CRT/Algebraic/Deformation/Lifting/EquationTangent.lean) | Fixed-box first-jet equation tangent, strictness against a marked program, and a secant-cone comparison for regular arcs. |
| [`mem_costImage_iff_restricted`, `W_exact_minimum`, `W_border_minimum`](../CRT/Algebraic/Deformation/Lifting/BilinearTensor.lean) | Tensor decomposition and actual separated bilinear witnesses, and certified W cost three versus border two. |
| [`ranked_joint_registerWitness`](../CRT/Algebraic/Deformation/Lifting/Ranked.lean) | Joint replay's actual ranked state lift as the assembled chronological dual register tangents. |
| [`secantTangentCone_equationTangent`, `quadratic_equationTangent_zero_iff`, `quadratic_secant_strict`](../CRT/Algebraic/Deformation/Lifting/EquationTangent.lean) | Jointly continuous divided differences and strict inclusion at the zero quadratic output for positive budget and input dimension above twice that budget. |
| [`splitRankedReplayIso`, `restrictedRankedReplayMap`, `splitRankedWitness_readout`](../CRT/Algebraic/Deformation/Lifting/Ranked.lean) | Whole replay isomorphism over the joint parameter space, map to unrestricted replay and actual witness response. |
| [`instructionRankedReplay_eq`, `splitInstructionReplayIso`, `instructionRankedReplay_lift_iff`](../CRT/Algebraic/Deformation/Lifting/Ranked.lean) | Independent instruction assembly equals the restricted replay, gives the split frame comparison and checks the exact prefix and downstream lift equations. |
| [`instructionRankedWitness_registers`, `instructionRankedWitness_readout`](../CRT/Algebraic/Deformation/Lifting/Ranked.lean) | The assembled lift retains the actual dual-register components and observed response. |
| [`isSeparated_iff_slots`, `separated_output_recovery`, `W_full_coefficient_minima`](../CRT/Algebraic/Deformation/Lifting/BilinearTensor.lean) | Intrinsic slot equations, full polynomial reconstruction and exact/border cost in full coefficient coordinates. |
| [`quadraticPolarization_rank_le`, `quadratic_output_iff_factors`, `diagonalQuadratic_even_optimal`, `quadraticMinor_vanishes_on_closure`](../CRT/Algebraic/Deformation/Lifting/QuadraticRank.lean) | Sequential rank bound, exact factorization criterion, sharp even-dimensional diagonal family and fixed-box degree-two minor equations. |
| [`laurent_kernel_square`, `laurent_connecting_constant`, `laurent_truncated_gap`](../CRT/Algebraic/Geometry/Results/ActualChartDescent.lean) | Actual Laurent kernel difference, constant-target connecting class and comparison with the weight-two truncated gap. |
| [`rankedSystem_eliminate`, `ranked_replay_combines_responses`](../CRT/Algebraic/Deformation/Lifting/Ranked.lean) | Actual register and joint replay comparison with the existing coefficient differential. |
| [`TwoChart.glues_iff`](../CRT/Algebraic/Deformation/Lifting/Descent.lean), [`regular_chart_lifts_match`](../CRT/Algebraic/Geometry/Results/ActualChartDescent.lean) | Chosen lift independence modulo kernel corrections and matching of actual polynomial lifts under full overlap compatibility. |
| [`output_coefficient_polynomial`, `PolynomialFamily.specialize_output`](../CRT/Algebraic/Deformation/Lifting/CoefficientGeometry.lean) | Polynomial coordinates in the actual slots and specialization of polynomial families. |
| [`quadratic_Q_two_products`, `quadratic_Q_not_zariski_border_one`](../CRT/Examples/Lifting/CoefficientControls.lean) | Exact two-product attainment and exclusion from the one-product Zariski closure. |

## Complexity filtrations and escape loci

| Checked declaration | Scope |
| --- | --- |
| [`closedTail_antitone`, `open_subset_compl_closedTail_iff`, `mem_locus_iff`](../CRT/Complexity/Escape.lean) | Nested closed tails, the largest open sublevel region, and the neighbourhood characterization for arbitrary observation maps. |
| [`locus_nonempty_iff_of_isCompact`, `locus_eq_empty_iff_bounded`, `locally_bounded_iff_bounded`](../CRT/Complexity/Escape.lean) | Compactness promotes local bounds to a global bound. Compactness of the first closed tail suffices for the unboundedness comparison. |
| [`Controls.comp`, `image_closedTail_subset`, `image_locus_eq`](../CRT/Complexity/Escape.lean) | Compositional threshold controls, continuous transport and equality with additional coverage and separation hypotheses. |
| [`filtrationLocus_eq_locus`, `filtrationLocus_eq_empty_iff_uniform_budget`](../CRT/Complexity/Escape.lean) | Least-budget representation under exhaustion and compactness for general monotone budget filtrations. |
| [`nat_onePoint_escape`, `collapse_fails_with_zero_rank`, `zeroWitness_escape`, `zero_output_least_budget`](../CRT/Examples/Complexity/Escape.lean) | Faithful compactification, rank-forgetting negative control, and actual stored product counts versus intrinsic zero cost. |
| [`controls_iff_monotone_majorant`, `Controls.majorant_comp_le`, `PolynomialControl.comp`](../CRT/Complexity/QuantitativeEscape.lean) | Least control on inverse sublevels and composition of supplied quantitative bounds. |
| [`localRank_le_iff`, `upperSemicontinuous_localRank`, `localRank_closedEmbedding`, `localRank_target_le_of_fibre`](../CRT/Complexity/QuantitativeEscape.lean) | Extended local profile, its topology, and directional finite-bound comparisons. |
| [`CountedTuple.replay_controls`, `CountedTuple.pad_closedTail`, `AttainableOutput.minimum_replay_le`, `AttainableOutput.exists_counted_iff`](../CRT/Complexity/ProductBudgets.lean) | Actual charged transformations, intrinsic minima, and the stored-count range of each attainable fibre. |
| [`diagonalArrayExtension_closedEmbedding`, `diagonal_array_intrinsic_escape`, `no_polynomial_control_exponential_square`](../CRT/Examples/Complexity/Growth.lean) | Intrinsic escape in actual padded coefficient arrays and quantitative losses at equal escape. |
| [`diagonal_charge_polynomial_controls`, `one_tick_no_rank_reflection`](../CRT/Examples/Complexity/ObservedBudgets.lean) | Quantitative controls and rank loss under the matched occurrence compiler. |
| [`budgetRegion_restrict`, `pointCost_restrict_open`, `compact_budget_cover`](../CRT/Complexity/SectionProfiles.lean) | Open restriction and finite covers by actual within-budget witnesses. |

## Budgeted gluing and matching

| Checked declaration | Scope |
| --- | --- |
| [`coverEquiv`, `assemble_refine`, `composed_within_iff_cover`](../CRT/Representations/Sections/Cover.lean) | Actual section assembly and refinement, one fixed template charge, and compatibility on full internal states. |
| [`holomorphicCoverEquiv`, `mel8_two_cut_wire_comparison`, `mel8_two_cut_budget_gap`](../CRT/Analytic/Sections/BudgetedCover.lean) | Open holomorphic cover comparison and actual MEL local/global gap. |
| [`heterogeneous_cover_intrinsic`, `repeated_patch_tag_obstruction`](../CRT/Examples/Foundations/Presentations/CoverBudget.lean) | Charged interface composition and equal-observable incompatible witnesses. |
| [`correctable_iff_class_zero`, `budgetClass_change_mark_iff`, `correctionCost_eq_nat_iff`](../CRT/Algebraic/Deformation/Lifting/BudgetedDescent.lean) | Actual corrected lifts, exact finite cost and change-of-mark comparison. |
| [`weighted_connecting`, `marked_zero_gap_cost`, `projectBudgetClass_commutes`, `projected_gap_cost_controls`](../CRT/Algebraic/Geometry/Results/BudgetedLaurent.lean) | Weighted Laurent obstruction, sharp degree budget and selective transport across the actual chart maps. |

## Computational atlases and charged dispatch

`import CRT.Execution.Atlases.Dispatch`. For an ordered list with a failing prefix and a successful next test, `Incidence.AtlasDispatch.dispatch_hit_cost` adds the failed tests, the successful test and its evaluation. The suffix costs nothing. This [scan](../CRT/Execution/Atlases/Dispatch.lean) does not choose the cheapest ordering.

| Lean declarations | Scope and source |
| --- | --- |
| `Atlas.restrict`, `Atlas.refine`, `Atlas.refineBy`, `Atlas.storage_le` | Actual inherited witnesses and finite storage inequality. [Atlas](../CRT/Representations/Sections/Atlas.lean) |
| `openAtlasCost_eq_localCost`, `finiteOpenAtlasCost_eq_localCost`, `relative_atlas_of_compact`, `finiteOpenAtlasCost_attains`, `finiteOpenAtlasCost_eq_top_iff` | Open atlas, compact-domain and relative-compact results and exact finite thresholds. [Atlas](../CRT/Representations/Sections/Atlas.lean) |
| `ObservableFamily.total_patch`, `ObservableFamily.total_unique`, `ObservableFamily.refine_total`, `CoverFamily.observe_assemble_eq_total` | Unique patching after readout and comparison with sections that descend internally. [Atlas](../CRT/Representations/Sections/Atlas.lean) |
| `Implements.total`, `Implements.outside`, `Implements.refine`, `Implements.perm`, `dispatch_hit_cost`, `observe_charge` | Actual finite scan, certified hits and misses, tested-prefix charges and event observer comparison. [Dispatch](../CRT/Execution/Atlases/Dispatch.lean) |
| `selected_readout`, `wireFamily_no_internal_descent`, `atlas_accounting`, `calibration` | Actual MEL two-cut assignments, classical selector, wire obstruction and exact cost comparison. [MEL calibration](../CRT/Analytic/Sections/AtlasCalibration.lean) |
| `single_minimum`, `finite_minimum`, `infinite_cover_gap`, `executable_control`, `padded_dispatch` | Degree optimum, noncompact finite-cover failure, concrete evaluation and selection overhead. [Discrete controls](../CRT/Examples/Complexity/AtlasDispatch.lean) |
| `atlas_filtrationLocus_subset`, `escape_comparison`, `padded_escape` | Same-task inclusions and exact escape under index observation. [Atlas](../CRT/Representations/Sections/Atlas.lean) · [Discrete controls](../CRT/Examples/Complexity/AtlasDispatch.lean) |

## Compositional atlases, accuracy and stable comparison

| Lean declarations | Scope and source |
| --- | --- |
| `Atlas.refineBy_count`, `Atlas.refineBy_storage`, `Atlas.refineBy_max`, `Atlas.pruneEmpty_count_le` | Product refinement and actual pruning. [Atlas](../CRT/Representations/Sections/Atlas.lean) |
| `series_hit`, `series_second_miss`, `series_cost_le`, `flatten_series_output`, `flatten_cost_le`, `Table.run_eq` | Nested and flattened source tariffs, bounded references and lookup trace. [Composition](../CRT/Execution/Atlases/Composition.lean) |
| `approximate_zero_iff`, `approximate_compact_threshold`, `approximate_relative_atlas`, `approximate_finite_attains`, `approximate_transport` | Actual approximate witnesses, metric separation and controlled compiler transfer. [Accuracy](../CRT/Representations/Sections/Approximation.lean) |
| `ApproximateReadouts.overlap`, `ApproximateReadouts.blend_error`, `dispatch_approximate` | Approximate overlap, convex blend on active charts and certified scan. [Accuracy](../CRT/Representations/Sections/Approximation.lean) · [Composition](../CRT/Execution/Atlases/Composition.lean) |
| `weight_three_row_projection`, `weight_three_row_error`, `weight_three_stability`, `scalarFrame_error`, `sensitivity_unbounded` | Stable actual Laurent projection and singular scalar reconstruction. [Stable Laurent](../CRT/Algebraic/Geometry/Results/StableLaurent.lean) |
| `arbitrarily_accurate_iff_closure`, `approximate_escape_subset`, `half_threshold`, `half_escape`, `grid_accounting`, `positive_accuracy_no_exact` | Fixed-budget closure, actual escape comparison and finite grid. [Accuracy](../CRT/Representations/Sections/Approximation.lean) · [Controls](../CRT/Examples/Complexity/ApproximateAtlases.lean) |

## Precision-sensitive execution and residual budgets

| Lean declarations | Scope and source |
| --- | --- |
| `Request.decode_encode`, `Request.encode_size`, `floor_error_formula`, `runDigits_output`, `digitLoop_emissions`, `runDigits_charge` | Admissible encoded ratios, actual floor output, long-division events and width tariff. [Dyadic interpreter](../CRT/Execution/Atlases/Dyadic.lean) |
| `Envelope.then_assoc`, `gain_product`, `defect_sum`, `series_error`, `run_error`, `fork_error`, `fork_unfold` | Compositional error and executed trace bounds. [Propagation](../CRT/Execution/Atlases/ErrorPropagation.lean) |
| `pipeline_correct`, `boundary_control`, `fork_control`, `contracting_run`, `expanding_run` | Domain margin, actual miss, repeated-prefix charge and iteration controls. [Pipeline](../CRT/Examples/Complexity/PrecisionAtlases.lean) · [Iteration](../CRT/Examples/Complexity/ErrorIteration.lean) |
| `cutoff_lifts`, `cutoff_pointwise_optimal`, `residual_iff_off_window`, `residualCost_attained`, `residualCost_top_iff`, `residualCost_zero`, `projected_residual` | Actual Laurent corrections, sharp residuals, minimum and stable transport. [Residual budgets](../CRT/Algebraic/Geometry/Results/ApproximateLaurent.lean) |
| `chartLift`, `chart_readout`, `chart_residual_to_state` | Scalar framed systems and a uniform bound after representation choice. [Stable charts](../CRT/Algebraic/Deformation/Lifting/StableScalarCharts.lean) |
| `precision_payload`, `scheduled_accuracy`, `precision_escape`, `marked_repair_escape`, `bounded_closure_iff`, `unbounded_domain_border` | Tightening accuracy across tasks, repair thresholds and bounded uniform closure. [Examples](../CRT/Examples/Complexity/PrecisionAtlases.lean) · [Closure](../CRT/Representations/Sections/BoundedApproximation.lean) |

## Higher-overlap descent and cycle repair

| Lean declarations | Source |
| --- | --- |
| `restrict_comp`, `triple_difference`, `corrected_sections`, `connecting_zero_iff`, `comparison_connecting` | [Actual restrictions](../CRT/Representations/Sections/OverlapCochains.lean) · [Higher descent](../CRT/Algebraic/Deformation/Lifting/HigherDescent.lean) · [Two-chart comparison](../CRT/Algebraic/Deformation/Lifting/TwoChartComparison.lean) |
| `triangle_obstruction`, `filled_cycle_actual`, `uniform_repair_iff`, `marked_cycle_residual` | [Actual graph covers](../CRT/Examples/Foundations/Presentations/OverlapGraph.lean) · [Sharp residual](../CRT/Algebraic/Affine/CycleCorrection.lean) |
| `residualBudget_attains`, `mark_residual`, `Hom.residual_transport`, `Hom.h1_homotopic` | [Quantitative overlap](../CRT/Algebraic/Deformation/Lifting/QuantitativeOverlap.lean) · [Cochain maps](../CRT/Algebraic/Deformation/Lifting/OverlapMaps.lean) |
| `subdivision_h1`, `homotopy_degree₀`, `homotopy_degree₁`, `section_repair` | [Cycle subdivision](../CRT/Algebraic/Affine/CycleSubdivision.lean) |
| `triangle_class_nonzero`, `normalized_residual`, `accumulation_escape`, `fork_joint_readout` | [Controls](../CRT/Examples/Foundations/Presentations/OverlapControls.lean) |

## Restricted overlap and weighted subdivision

`import CRT.Algebraic.Affine.WeightedRepair`. For real edge data on a cycle with positive lengths, `Incidence.AffineGraph.Cycle.weighted_repair_iff` says a vertex correction meets a uniform rate precisely when that rate covers the absolute total defect divided by total length. See the [attaining potential](#importing-weighted-repair). For a sum of squares use the [energy calculation](#quadratic-overlap-energy-and-relation-limits).

| Lean declarations | Source |
| --- | --- |
| `actual_mark_values`, `edgeCoordinates`, `expand_cocycle`, `connecting_mark`, `restricted_glues` | [Patches](../CRT/Algebraic/Affine/GraphPatch.lean) · [Restricted matching](../CRT/Algebraic/Affine/RestrictedMatching.lean) |
| `many_homotopy₀`, `many_homotopy₁`, `many_h1`, `collapseMany_sup`, `collapseMany_unit` | [Repeated subdivision](../CRT/Algebraic/Affine/RepeatedSubdivision.lean) |
| `classTotal`, `repairInf_eq`, `classResidual_rep`, `normalized_transport`, `normalized_homotopy_bound` | [Weighted repair](../CRT/Algebraic/Affine/WeightedRepair.lean) · [Class comparison](../CRT/Algebraic/Affine/CycleMatching.lean) · [Balanced maps](../CRT/Algebraic/Affine/BalancedSubdivision.lean) |
| `Control.comp`, `Control.residual`, `residual_with_defect`, `projection_h1` | [Controlled maps](../CRT/Algebraic/Deformation/Lifting/ControlledOverlap.lean) · [Laurent map](../CRT/Algebraic/Geometry/Results/LaurentOverlapMap.lean) |
| `restricted_triangle_nonzero`, `collapse_escape`, `normalized_class_and_bounds`, `solveRational_residual` | [Cycle controls](../CRT/Examples/Foundations/Presentations/CycleComparison.lean) |

## Quadratic overlap energy and relation limits

`import CRT.Algebraic.Affine.CycleHarmonic` and use `Incidence.AffineGraph.Cycle.harmonic_energy`. With positive edge lengths, the harmonic residual spreads the defect in proportion to length. Its energy is squared defect divided by total length. This evaluation alone does not compare every competitor. The [unequal lengths client](../../docs/research/reuse/Repair.lean.in) gives energy 20 and uniform rate 2 for defect 10.

| Lean declarations | Source |
| --- | --- |
| `pairing_self_zero`, `adjoint_pairing`, `laplacian_kernel`, `oneEdge_laplacian`, `oneEdge_coercive` | [Weighted graph operators](../CRT/Algebraic/Affine/GraphEnergy.lean) |
| `energy_decomposition`, `unique_energy_minimum`, `weighted_inf_attained_by_harmonic`, `connecting_harmonic` | [Cycle harmonic minimizer](../CRT/Algebraic/Affine/CycleHarmonic.lean) |
| `faceAdjoint_pair`, `edgeLaplacian_kernel`, `cycle_harmonic_kernel`, `filled_laplacian_kernel`, `harmonicClassEquiv` | [Cycle Laplacians](../CRT/Algebraic/Affine/CycleHarmonic.lean) |
| `balanced_adjoint`, `balanced_isometry`, `collapse_pythagoras`, `collapse_nonexpansive` | [Refinement energy](../CRT/Algebraic/Affine/RefinementEnergy.lean) |
| `pushMass_pairing`, `contract_laplacian_pairing`, `deletion_limit`, `contraction_limit`, `path_elimination`, `path_minimum`, `sqrt_coercive_bound` | [Graph deformation and elimination](../CRT/Algebraic/Affine/GraphDeformation.lean) |
| `projection_idempotent`, `symmetric_pairing`, `graph_lagrangian`, `vertical_lagrangian`, `lift_graph`, `lift_readout`, `relative_graph`, `horizontal_limit`, `vertical_limit_atTop`, `vertical_limit`, `projection_escape_locus` | [Framed scalar relations and escape](../CRT/Algebraic/Deformation/Lifting/ScalarRelation.lean) |

## Hodge, elimination and penalty relations

`import CRT.Algebraic.Deformation.Lifting.OrthogonalReconstruction`. If the map expands every vector orthogonal to its kernel by at least a factor c > 0, `Incidence.Linearized.reconstruction_stable` bounds the change of the reconstructed vector by the change of data divided by c. Can it recover a hidden kernel component? The [reconstruction](../CRT/Algebraic/Deformation/Lifting/OrthogonalReconstruction.lean) picks the orthogonal representative.

| Lean declarations | Source |
| --- | --- |
| `hodge_energy`, `hodge_kernel`, `harmonicEquiv`, `class_minimum`, `degree_one_decomposition`, `harmonicMap_bound`, `harmonicMap_comp` | [Overlap Hodge theory](../CRT/Algebraic/Deformation/Lifting/OverlapHodge.lean) |
| `weightedCoordinates_inner`, `euclidean_adjoint`, `euclidean_hodge_laplacian`, `connecting_parallel_harmonic`, `copyMark_kills_class` | [Weighted coordinates](../CRT/Algebraic/Affine/WeightedEuclidean.lean) · [Cycle comparison](../CRT/Algebraic/Affine/CycleHodgeComparison.lean) · [Parallel comparison](../CRT/Algebraic/Affine/ParallelHodge.lean) |
| `rangeEquiv`, `reconstruction_pythagoras`, `reconstruction_minimum_norm`, `positive_gap`, `reconstruction_stable`, `marked_threshold_mono` | [Orthogonal reconstruction](../CRT/Algebraic/Deformation/Lifting/OrthogonalReconstruction.lean) |
| `split_adjoint`, `split_isometry`, `split_homotopy₀`, `split_homotopy₁`, `split_harmonic`, `split_moves_closing_support` | [Weighted binary refinement](../CRT/Algebraic/Affine/SplitRefinement.lean) |
| `attains_iff`, `complete_square`, `minimum_energy`, `nonnegative_attains_unique`, `path_attained_force`, `threeEdgePath_minimum`, `pathExtension_attains` | [Schur energy](../CRT/Algebraic/Deformation/Lifting/SchurEnergy.lean) · [Path boundary forces](../CRT/Algebraic/Affine/PathBoundary.lean) · [Series elimination](../CRT/Algebraic/Affine/SeriesElimination.lean) · [Weighted paths](../CRT/Algebraic/Affine/WeightedPath.lean) |
| `correction_projection_bound`, `correction_operator_bound`, `graph_lagrangian`, `reaction_attains`, `graph_starProjection`, `penalty_operator_bound`, `penalty_escape_locus`, `penalty_force_diverges` | [Operator relations](../CRT/Algebraic/Deformation/Lifting/OperatorRelation.lean) · [Penalty projections](../CRT/Algebraic/Deformation/Lifting/PenaltyRelation.lean) |
| `equalEndpoint_iff_pullback`, `graph_constrained_compression`, `deletion_operator_limit`, `graph_rayleigh_penalty_minimum`, `slow_converges`, `slowMode_converges`, `fast_diverges` | [Endpoint penalty](../CRT/Algebraic/Affine/PenaltyOperator.lean) · [Graph relation and limits](../CRT/Algebraic/Affine/GraphPenaltyRelation.lean) · [Path spectrum](../CRT/Algebraic/Affine/PathSpectrum.lean) |

## Hermitian deformation and boundary relations

| Lean declarations | Source |
| --- | --- |
| `hodge_energy`, `harmonicEquiv`, `degree_one_decomposition`, `reconstructLinear`, `reconstruction_minimum_norm` | [Hodge theory over real or complex spaces](../CRT/Algebraic/Deformation/Lifting/OverlapHodge.lean) · [Reconstruction](../CRT/Algebraic/Deformation/Lifting/OrthogonalReconstruction.lean) |
| `actual_window_range`, `same_actual_minimizer`, `windowToLaurent_surjective`, `finite_budget_class_disappears`, `windowProjection_on_full_quotient`, `harmonic_projection_nonexpansive`, `gapWindowHarmonic_projection` | [Laurent window and comparison](../CRT/Algebraic/Geometry/Results/LaurentWindowHodge.lean) |
| `basedChartResidual_jet`, `evaluatedChartResidual_fderiv`, `ramified_based_zero_set`, `chart_inverse_escapes`, `chart_projection_specialization`, `chart_reconstruct_transport` | [Powered chart metric](../CRT/Algebraic/Deformation/PoweredChartMetric.lean) · [Strict derivative](../CRT/Algebraic/Deformation/PoweredChartDerivative.lean) · [Transport](../CRT/Algebraic/Deformation/PoweredChartMetricTransport.lean) |
| `block_rank`, `quadratic_arc_first_order`, `locally_constant_rank_tangent` | [Rank block chart](../CRT/Algebraic/Deformation/RankBlockChart.lean) · [Tangent condition](../CRT/Algebraic/Deformation/RankBlockTangent.lean) |
| `relationMetric_actual`, `relation_projection`, `sinkClass_harmonic`, `family_middle_harmonic_zero`, `image_middle_harmonic_zero` | [Actual diamond column complexes](../CRT/Homological/Quivers/Results/Diamond/MetricDefect.lean) |
| `imageMetric_rank`, `imageMetric_projection`, `exceptional_terminal_projection`, `terminal_preimage_escapes`, `specialization_projection_escape` | [Diamond image specialization](../CRT/Homological/Quivers/Results/Diamond/MetricSpecialization.lean) |
| `singular_attains_iff`, `singular_extension_minimum_norm`, `shared_attains`, `shared_energy`, `joint_attained_force`, `staged_order_independent`, `branch_attains_formula` | [Singular Schur](../CRT/Algebraic/Deformation/Lifting/SingularSchur.lean) · [Shared boundary](../CRT/Algebraic/Deformation/Lifting/SharedBoundary.lean) · [Staged elimination](../CRT/Algebraic/Deformation/Lifting/StagedSchur.lean) · [Branch](../CRT/Algebraic/Affine/BranchedBoundary.lean) · [Selected-state control](../CRT/Examples/Foundations/Presentations/SingularSelection.lean) |
| `kernelPenalty_operator_bound`, `multiple_edge_graph_operator_limit`, `multiple_edge_compression`, `delete_operator_actual`, `endpoint_projection_distance` | [Kernel penalty](../CRT/Algebraic/Deformation/Lifting/KernelPenalty.lean) · [Graph constraints](../CRT/Algebraic/Affine/MultipleEdgePenalty.lean) · [Deletion](../CRT/Algebraic/Affine/DeletionMetric.lean) |

## Observable geometry and realization resources

| Checked declarations | Source and scope |
| --- | --- |
| `polarizedArc_specialize`, `polarizedArc_marked`, `movingSquare_rank`, `movingSquare_uncorrected_rank`, `rankOne_polynomial_normal_zero`, `squareBase_marked_normal_zero`, `squareNormal_pattern_controls` | Actual polarized program jets, the constant-pivot rank-one path, and marked exclusion in a symmetric coordinate pattern. [Program rank arc](../CRT/Algebraic/Deformation/Lifting/ProgramRankArc.lean) |
| `jointQuadratic_rank_le`, `actual_mixedCoefficient_decomposition`, `actual_mixedCoefficient_separated`, `mixedQuadratic_rank_le`, `jointQuadratic_border_minor`, `projectedW_exact_minimum` | Common generators at actual product count, mixed coefficient extraction, fixed-box minors and the sharp projected $W$ cost. [Joint resources](../CRT/Algebraic/Deformation/Lifting/JointQuadraticResources.lean) |
| `isCompact_boundedSlotImage`, `border_nonattainment_eventually_exceeds_slots`, `border_mem_slotEscape` | Compact actual slot boxes, eventual height growth and closed tails at fixed product count. [Slot chart](../CRT/Algebraic/Deformation/Lifting/JointQuadraticResources.lean) |
| `fullW_not_two`, `fullW_exact_minimum`, `fullW_border_minimum`, `fullW_slotEscape` | Full unrestricted bilinear tuple, exact minimum three and Euclidean border minimum two, with actual slot-height escape at the two-product budget. [Full W resources](../CRT/Algebraic/Deformation/Lifting/FullWResources.lean) |
| `glue_assoc`, `glue_wire`, `wire_glue`, `swap_glue`, `glueSubmodule`, `glue_exposed_iff`, `glue_isLagrangian`, `shared_isLagrangian`, `joint_selection_iff`, `singular_glue` | Outward-force composition, actual Schur graph, linear self-annihilation and joint kernel criterion. [Boundary composition](../CRT/Algebraic/Deformation/Lifting/BoundaryComposition.lean) |
| `parallelImageEquiv`, `parallel_action_specializes`, `parallel_specialized_rank`, `parallel_terminal_cokernel`, `parallel_common_terminal_cokernel`, `parallel_terminal_specialization` | Componentwise actual path action, image algebra and two specialization defects. [Parallel diamonds](../CRT/Homological/Quivers/Results/Diamond/ParallelSpecialization.lean) |

[Mathematical exposition](../../docs/mathematics/incidence/observable-geometry-and-resources.md) · [Rational dispatch statements](execution.md#conditioned-rational-dispatch)

### Bounded height, shared quadratic forms and slice equations

`import CRT.Algebraic.Deformation.Lifting.QuadraticRank`. For complex outputs of degree at most two, `Incidence.ProductWitnessTangent.quadratic_tuple_iff_shared_factors` tests a common budget of t products. The quadratic parts must lie in the span of the same t products of homogeneous linear forms. Each output can choose its own coefficients and affine part. Separate short schedules do not prove this joint condition. For two regular slices see the [pencil test](#regular-pencils-and-sharp-approximation).

* `boundedSlotError_attained`, `boundedSlotError_le_iff`,
  `mem_border_iff_boundedSlotError` and `exactCoordinates_mem_slotEscape`
  distinguish required height from unbounded families of exact witnesses.
* `quadratic_tuple_iff_shared_factors` characterizes shared degree-two
  output resources in the actual product program. `quadratic_projection_attainable`
  and `quadratic_pencil_iff_rank_two_basis` give the projection and pencil results.
* `fullW_boundedSlotError_pos` and `fullW_boundedSlotError_le` bound
  the full coefficient error for the centered two-product degeneration.
* `actual_border_mixed_adjugate` and `noncommutingSlices_not_actual_border`
  check the square slice equation and its three-product obstruction.
  `noncommutingSlices_not_mixed_border` works directly in the mixed image,
  and `noncommutingSlices_flattening_ranks` checks the ranks $3,6,6$.
* `affine_fibre_minimizer_iff` transports the squared objective through
  orthogonal reconstruction of a compatible fibre. `affine_lift_squared_objective`
  expands the induced metric, and `induced_objective_restores_joint` checks
  it against the existing singular selection example.

### Quantitative W and paired mixed geometry

* `fullW_witness_error_lower_fourteen` and `fullW_boundedSlotError_lower_fourteen`
  give the universal $M^{-14}/165888$ estimate. `fullW_pencil_kernel_stability`,
  `twoProduct_readout_determinant` and `twoProduct_cubic_output` check the
  kernel perturbation, readout determinant and cubic extraction.
* `quadratic_tuple_iff_shared_budget` and
  `sharedQuadraticBudget_dimension_iff` give the generator-space criterion.
  `diagonalQuadraticPencil_minimum` and `diagonalQuadraticPencil_scalar_minimum`
  check joint cost three and individual cost two.
* `truncateTwo_attainable`, `lowDegree_tuple_border_iff`,
  `programBox_border_mix_iff` and `slotEscape_eq_border` check the
  coefficient projections and their border and escape consequences.
* `actual_mixed_iff_rank_two` compiles the common-weight matrix
  characterization in both directions. `diagonalMixedPencil_not_border_two`,
  `diagonalMixedPencil_three` and `diagonalMixedPencil_separated_four` check
  the separation.
* `affine_objective_existsUnique` checks existence and uniqueness of
  the induced minimizer on affine translates.

### Truncated multiplication

`import CRT.Algebraic.Deformation.Lifting.TruncatedMultiplication` for both prices of the first m coefficients of a product, with m = n + 1. `Incidence.BilinearTensor.truncated_exact_minimum` needs exactly 2m − 1 products for polynomial equality. `Incidence.BilinearTensor.truncated_border_minimum` needs m in the closure of the coefficient image when the ambient degree bound is at least two. Closure gives no coefficient height bound at a prescribed tolerance. [Four products reach only the limit for four coefficients](../../docs/research/reuse/Products.lean.in).

[Mathematical explanation](../../docs/mathematics/incidence/observable-geometry-and-resources.md#truncated-multiplication) · [Worked Lean application](../README.md#use-the-algebra-results)

* [`truncated_exact_minimum`](../CRT/Algebraic/Deformation/Lifting/TruncatedMultiplication.lean#L553)
  uses polynomial equality. For a $t$-product competitor,
  [`truncated_box_exact_lower`](../CRT/Algebraic/Deformation/Lifting/TruncatedMultiplication.lean#L811)
  requires both $2\le 2^{\mathrm{ambient}}$ and $2^t\le 2^{\mathrm{ambient}}$
  so the box contains the whole support.
* [`truncated_border_minimum`](../CRT/Algebraic/Deformation/Lifting/TruncatedMultiplication.lean#L228)
  needs only $2\le 2^{\mathrm{ambient}}$ for closure in the box.
  `truncated_two_is_W` identifies the dual-number case.
* `truncated_mixed_lower`, `truncated_three_mixed_minimum`,
  `truncated_four_mixed_minimum` and [`truncated_mixed_border_minimum`](../CRT/Algebraic/Deformation/Lifting/TruncatedMultiplication.lean#L888)
  cover the actual mixed projection.
* `truncated_balanced_parallel` checks the actual slot height and coefficient
  error for the separated wrapped family.
  [Source](../CRT/Algebraic/Deformation/Lifting/TruncatedMultiplication.lean)

### Sharp height and paired border directions

* `fullW_boundedSlotError_sharp` gives the two-sided unrestricted W law.
  `fullW_readout_direction_bounds` and `W_factor_wedge_bound` check the
  determinant and the newest factor separation. `exists_boxProduct_norm_lower`
  supplies the coefficient product minimum.
  [Sharp W](../CRT/Algebraic/Deformation/Lifting/SharpWHeight.lean)
* `truncatedHankel_last_weight` checks the normalized direction estimate.
  `truncated_parallel_height_lower` and `truncated_parallel_height_upper`
  give matching powers at the parallel border budget with actual slots
  and integer height.
  [Parallel multiplication](../CRT/Algebraic/Deformation/Lifting/ParallelMultiplication.lean)
* `mixedBorder_has_unit_contraction` and `mixedBorder_budget_ge_outputs` give
  closed necessary conditions for mixed border witnesses.
  `threeSliceDiagonal_not_border_three` and `threeSliceDiagonal_separated_six`
  give the comparison control.
  [Paired border directions](../CRT/Algebraic/Deformation/Lifting/PairedBorderDirections.lean)

* `truncated_five_mixed_lower` and `truncated_five_mixed_upper` bracket the
  mixed exact cost of length five.
  [Truncated multiplication](../CRT/Algebraic/Deformation/Lifting/TruncatedMultiplication.lean)
* `boundaryPrice_glue` and `pricedGlue_assoc` compose prices over actual
  private lifts and single ownership of seam costs. `pricedGlue_exposed` and
  `pricedGlue_exposed_lt_top_iff` check the Schur force relation.
  `coupled_objective_not_additive` is the cross-term control.
  [Priced boundary](../CRT/Algebraic/Deformation/Lifting/PricedBoundary.lean)

### Contraction flags, transported metrics and interacting branches

* `mixedBorder_contractionFlag` and `fullBorder_contractionFlag` give the
  compact necessary conditions. `flagTest_passes_points_and_plane` and
  `flagTest_not_mixedBorder` verify strictness.
  [Flags](../CRT/Algebraic/Deformation/Lifting/ContractionFlags.lean)
* `coupledQuadratic_complete_square`, `quadraticAffine_existsUnique`,
  `coupledQuadratic_existsUnique`, `coupledQuadratic_order_independent` and
  `conditionalState_attains_iff` check transport, uniqueness and actual
  force balance. `exposedSeam_existsUnique_minimum` covers feasible
  singular seams.
  [Transport](../CRT/Algebraic/Deformation/Lifting/TransportedQuadratic.lean)
* `sharedImageCoordinates`, `sharedTerminal_polynomial_rank`,
  `sharedTerminal_specialized_rank`, `shared_terminal_quotient` and
  `shared_terminal_kernel_specialization_strict` check the interacting
  diamond. `mapSharedImage_surjective` checks coefficient change.
  [Shared terminal](../CRT/Homological/Quivers/Results/Diamond/SharedTerminal.lean)
* `fullW_exists_amplified_power_lower` and `fullW_amplification_rigidity`
  check the conditional stronger error lower bound and its consequence.
  [W height](../CRT/Algebraic/Deformation/Lifting/SharpWHeight.lean)

### Specialization, intrinsic flags and constrained elimination

* [TerminalResolution](../CRT/Homological/Quivers/Results/Diamond/TerminalResolution.lean)
  contains `exact_resolution`, `shared_exact`, `compare_exact`,
  `homologyEquiv` and `zeroHomology`. For the full action,
  `comparison_square`, `obstruction_zero`, `action_defect` and
  `cokernelEquiv` compare evaluation, liftability and quotients.
* [ContractionFlags](../CRT/Algebraic/Deformation/Lifting/ContractionFlags.lean)
  proves `flag_iff_intrinsic`, `flag_in_image` under injectivity,
  `flag_mix_iff`, `flag_inputs_iff`, `flag_restrict` and
  `mixed_images_invariant` for exact and border mixed readouts.
* [AffineElimination](../CRT/Algebraic/Deformation/Lifting/AffineElimination.lean)
  proves `affine_optimum`, `equation_minimum` and `weighted_seam`.
  `affineElimination` supplies an exact step under a fibre description.
  `Elimination.comp` and `Elimination.order_independent` retain
  feasibility, attained cost and reconstruction under joint uniqueness.

### Sequential weights and derived specialization

* [SequentialWeights](../CRT/Algebraic/Deformation/Lifting/SequentialWeights.lean)
  proves `register_recurrence`, `transfer_inverse`, `feedback_bound` and
  `effectiveReadout_bound`. [ParallelMultiplication](../CRT/Algebraic/Deformation/Lifting/ParallelMultiplication.lean)
  applies `truncated_weighted_lower` in `truncated_sequential_height_lower`.
* [ReflectedPairs](../CRT/Algebraic/Deformation/Lifting/ReflectedPairs.lean)
  gives `truncated_mixed_minimum` and `truncated_five_mixed_minimum`.
  [InputTransport](../CRT/Algebraic/Deformation/Lifting/InputTransport.lean)
  proves `pull_polarization`, `input_compiler` and `input_images_invariant`.
* [DiagonalSpecialization](../CRT/Homological/Quivers/Results/Diamond/DiagonalSpecialization.lean)
  gives `defectEquiv`, `defect_dimension` and `polynomialCokernel`.
  [PresentedTor](../CRT/Homological/Quivers/Results/Diamond/PresentedTor.lean)
  constructs `terminalTor`, `freeTor` and `diagonalTor`.
  [ActionTor](../CRT/Homological/Quivers/Results/Diamond/ActionTor.lean)
  identifies the full defect in `actionTor`.
* [ProjectedElimination](../CRT/Algebraic/Deformation/Lifting/ProjectedElimination.lean)
  proves `Elimination.assoc`, `Elimination.same_lift`, `project_affine`,
  `Elimination.attained_price` and `seam_price_gap`.

### Sharp sequential height and finite jets

* [GateCoordinates](../CRT/Algebraic/Deformation/Lifting/GateCoordinates.lean)
  records the padded slots in `gateData` and proves `gate_equations`.
  [CubicEstimate](../CRT/Algebraic/Deformation/Lifting/CubicEstimate.lean)
  proves `cubic_recovery` and `residual_bound`.
  [CubicReadout](../CRT/Algebraic/Deformation/Lifting/CubicReadout.lean)
  proves `third_mul`, `raw_invertible`, `errors` and `observe_rank`.
* [SharpSequential](../CRT/Algebraic/Deformation/Lifting/SharpSequential.lean)
  combines `gate_rigidity` and `inverse_last` in `truncated_sharp_lower`.
  `truncated_error_sharp` and `truncated_height_sharp` give the matching
  fixed-length rates and integer upper budget.
* [SharedFactors](../CRT/Algebraic/Deformation/Lifting/SharedFactors.lean)
  proves `paired_compression`, `paired_minors`, `border_shared_factor`,
  `border_determinantal_ideal` and `root_unique`.
  [PencilControls](../CRT/Algebraic/Deformation/Lifting/PencilControls.lean)
  contains `control_inputs`, `control_independent`, `split_flag`, `jordan_flag`,
  `split_nonsquare`, `jordan_minor`, `split_excluded` and `jordan_excluded`.
* [JetTor](../CRT/Homological/Quivers/Results/Diamond/JetTor.lean)
  gives `powerKernel`, `jetTor`, `kernel_dimension` and `diagonalJetTor`.
  [JetAction](../CRT/Homological/Quivers/Results/Diamond/JetAction.lean)
  proves `base_square`, `relationTor`, `poweredActionTor`,
  `jet_action_dimension` and `jet_lift_iff`.
* [ShiftedPivots](../CRT/Examples/Complexity/ShiftedPivots.lean)
  proves `overlap`, `implements`, `total`, `budget`, `stored` and `controls`
  for exact rational readings in two coordinates.


## Regular pencils and sharp approximation

`import CRT.Algebraic.Deformation.Lifting.PencilTransport` for `Incidence.BilinearTensor.regular_exact_pencil`. Take two complex slices of size 2t, an invertible mixing of the outputs and an invertible first mixed slice. Multiply the second on the left by the inverse of the first. Exact mixed cost t is feasible precisely when the result is similar to a diagonal with entries repeated in pairs. A square characteristic polynomial alone misses the diagonalizability test. Compare the closure criterion below.

[Proof guide and scope](../../docs/mathematics/incidence/regular-pencils.md)

### Mixed coefficient cost

* [`regular_budget_lower`](../CRT/Algebraic/Deformation/Lifting/ExactPencil.lean#L110), [`exact_regular_iff`](../CRT/Algebraic/Deformation/Lifting/ExactPencil.lean#L63)
* [`complete_direction`](../CRT/Algebraic/Deformation/Lifting/PencilTransport.lean#L16), [`regular_exact_pencil`](../CRT/Algebraic/Deformation/Lifting/PencilTransport.lean#L61), [`regular_border_pencil_iff`](../CRT/Algebraic/Deformation/Lifting/PencilTransport.lean#L87)
* [`border_regular_pencil`](../CRT/Algebraic/Deformation/Lifting/BorderPencil.lean#L52)
* [`adjugate_criterion`](../CRT/Algebraic/Deformation/Lifting/RegularPencil.lean#L49)
* [`pencilPresentation`](../CRT/Algebraic/Deformation/Lifting/PencilPresentation.lean#L115), [`pencilConst_action`](../CRT/Algebraic/Deformation/Lifting/PencilPresentation.lean#L43), [`pencil_annihilator`](../CRT/Algebraic/Deformation/Lifting/PencilPresentation.lean#L134)
* [`eigenplane`](../CRT/Algebraic/Deformation/Lifting/PlaneSelection.lean#L61)
* [`plane_quotient`](../CRT/Algebraic/Deformation/Lifting/PlaneQuotient.lean#L72)
* [`extend_border`](../CRT/Algebraic/Deformation/Lifting/PlaneDegeneration.lean#L102), [`border_of_annihilator`](../CRT/Algebraic/Deformation/Lifting/PlaneDegeneration.lean#L134)
* [`four_border_iff`](../CRT/Algebraic/Deformation/Lifting/FourPencil.lean#L68), [`square_zero_gap`](../CRT/Algebraic/Deformation/Lifting/FourPencil.lean#L102)

### Joint tests

* [`joint_border_identity`](../CRT/Algebraic/Deformation/Lifting/JointPencil.lean#L13), [`chain_exact_lower`](../CRT/Algebraic/Deformation/Lifting/JointPencil.lean#L132), [`chain_exact_five`](../CRT/Algebraic/Deformation/Lifting/JointPencil.lean#L168), [`chain_border_four`](../CRT/Algebraic/Deformation/Lifting/JointPencil.lean#L184)
* [`chain_border_lower`](../CRT/Algebraic/Deformation/Lifting/ChainControls.lean#L123), [`chainSlices_flattening_ranks`](../CRT/Algebraic/Deformation/Lifting/ChainControls.lean#L13), [`chain_flag`](../CRT/Algebraic/Deformation/Lifting/ChainControls.lean#L54), [`chain_common_divisor`](../CRT/Algebraic/Deformation/Lifting/ChainControls.lean#L103)
* [`chain_pair_border`](../CRT/Algebraic/Deformation/Lifting/ChainRestrictions.lean#L64)

### Full coefficients and conditional moment rigidity

* [`truncated_fourier_bound`](../CRT/Algebraic/Deformation/Lifting/FourierBound.lean#L13), [`truncated_unrestricted_fourier_bound`](../CRT/Algebraic/Deformation/Lifting/FourierBound.lean#L41)
* [`mixed_wedge_bound`](../CRT/Algebraic/Deformation/Lifting/SharpMinor.lean#L24)
* [`sharp_row`](../CRT/Algebraic/Deformation/Lifting/SharpRow.lean#L173)
* [`finite_sharp_lower`](../CRT/Algebraic/Deformation/Lifting/SharpConstant.lean#L109)
* [`full_error_limit`](../CRT/Algebraic/Deformation/Lifting/FourierLimit.lean#L133), [`parallel_error_limit`](../CRT/Algebraic/Deformation/Lifting/FourierLimit.lean#L153)
* [`compile_quadratic`](../CRT/Algebraic/Deformation/Lifting/QuadraticCompiler.lean#L75)
* [`controlled_quadratic`](../CRT/Algebraic/Deformation/Lifting/ControlledReadout.lean#L100)
* [`fourier_moment_rigidity`](../CRT/Algebraic/Deformation/Lifting/FourierMoments.lean#L99)

### Presented modules and compatible chain lifts

* [`away_kernel`](../CRT/Homological/Quivers/Results/Diamond/JetProfile.lean#L17), [`pencilJetTor`](../CRT/Homological/Quivers/Results/Diamond/JetProfile.lean#L72), [`jetProfile_dimension`](../CRT/Homological/Quivers/Results/Diamond/JetProfile.lean#L28), [`profile_recovers_blocks`](../CRT/Homological/Quivers/Results/Diamond/JetProfile.lean#L45), [`pencil_saturation`](../CRT/Homological/Quivers/Results/Diamond/JetProfile.lean#L94), [`four_profiles`](../CRT/Homological/Quivers/Results/Diamond/JetProfile.lean#L112)
* [`torCycles_natural`](../CRT/Homological/Quivers/Results/Diamond/TorComparison.lean#L41)

## Intrinsic jets and optimal programs

[Issue #289](https://github.com/barriecooper/computational-representation-theory/issues/289) · [Presentation guide](../../docs/mathematics/incidence/diamond-specialization.md#intrinsic-cycles-and-liftability) · [Pencil and approximation guide](../../docs/mathematics/incidence/regular-pencils.md#testing-all-centers)

### Principal reductions and liftability

`import CRT.Homological.Quivers.Results.Diamond.JetLifts` for `Incidence.DiamondRepresentation.Terminal.Presentation.lifts_iff`. Use an injective presentation into a torsion-free module over a commutative domain and a nonzero parameter u. A cycle modulo u lifts modulo u^(m+1) exactly when its class under `cycleEquiv` is divisible by u^m in the presented module. A test at one depth does not supply compatible lifts at every depth.

* [`cycleEquiv`](../CRT/Homological/Quivers/Results/Diamond/PrincipalCycles.lean#L76), [`cycleEquiv_apply`](../CRT/Homological/Quivers/Results/Diamond/PrincipalCycles.lean#L115), [`cycleEquiv_symm`](../CRT/Homological/Quivers/Results/Diamond/PrincipalCycles.lean#L119), [`cycle_natural`](../CRT/Homological/Quivers/Results/Diamond/PrincipalCycles.lean#L152)
* [`transition_apply`](../CRT/Homological/Quivers/Results/Diamond/PrincipalCycles.lean#L193), [`jet_down`](../CRT/Homological/Quivers/Results/Diamond/PrincipalCycles.lean#L202), [`jet_up`](../CRT/Homological/Quivers/Results/Diamond/PrincipalCycles.lean#L209)
* [`free_reduction`](../CRT/Homological/Quivers/Results/Diamond/SquareTor.lean#L29), [`squareLift`](../CRT/Homological/Quivers/Results/Diamond/SquareTor.lean#L16), [`torReduced_natural`](../CRT/Homological/Quivers/Results/Diamond/SquareTor.lean#L83), [`torAnn`](../CRT/Homological/Quivers/Results/Diamond/SquareTor.lean#L109), [`torAnn_natural`](../CRT/Homological/Quivers/Results/Diamond/SquareTor.lean#L114)
* [`truncate_natural`](../CRT/Homological/Quivers/Results/Diamond/JetLifts.lean#L20), [`lifts_iff`](../CRT/Homological/Quivers/Results/Diamond/JetLifts.lean#L39), [`mapped_lifts_iff`](../CRT/Homological/Quivers/Results/Diamond/JetLifts.lean#L57), [`lifts_reflect`](../CRT/Homological/Quivers/Results/Diamond/JetLifts.lean#L64)
* [`socle_injective`](../CRT/Homological/Quivers/Results/Diamond/JetLifts.lean#L86), [`socle_lift_change`](../CRT/Homological/Quivers/Results/Diamond/JetLifts.lean#L100)

### All centers and joint slices

* [`pencil_injective`](../CRT/Algebraic/Deformation/Lifting/PrimaryJets.lean#L18), [`pencil_primary_action`](../CRT/Algebraic/Deformation/Lifting/PrimaryJets.lean#L23), [`primaryAnn`](../CRT/Algebraic/Deformation/Lifting/PrimaryJets.lean#L29), [`pencilCycleEquiv`](../CRT/Algebraic/Deformation/Lifting/PrimaryJets.lean#L43)
* [`primary_independent`](../CRT/Algebraic/Deformation/Lifting/PrimaryJets.lean#L48), [`pencil_cycle_bound`](../CRT/Algebraic/Deformation/Lifting/PrimaryJets.lean#L51), [`pencil_saturation`](../CRT/Algebraic/Deformation/Lifting/PrimaryJets.lean#L78), [`square_jet_bound`](../CRT/Algebraic/Deformation/Lifting/PrimaryJets.lean#L104), [`regular_jet_minimum`](../CRT/Algebraic/Deformation/Lifting/PrimaryJets.lean#L112)
* [`paired_of_simple_jets`](../CRT/Algebraic/Deformation/Lifting/ExactJets.lean#L47), [`regular_exact_jets`](../CRT/Algebraic/Deformation/Lifting/ExactJets.lean#L118)
* [`jetLayer_dimension`](../CRT/Algebraic/Deformation/Lifting/JetFiltration.lean#L36), [`jet_increments`](../CRT/Algebraic/Deformation/Lifting/JetFiltration.lean#L63), [`jetNullity_profile`](../CRT/Algebraic/Deformation/Lifting/JetFiltration.lean#L75), [`jet_block_count`](../CRT/Algebraic/Deformation/Lifting/JetFiltration.lean#L83)
* [`intrinsicPencilTor`](../CRT/Algebraic/Deformation/Lifting/PencilLifts.lean#L16), [`pencil_lifts_iff`](../CRT/Algebraic/Deformation/Lifting/PencilLifts.lean#L24)
* [`four_matrix_profiles`](../CRT/Algebraic/Deformation/Lifting/JetExamples.lean#L43), [`mixed_matrix_profiles`](../CRT/Algebraic/Deformation/Lifting/JetExamples.lean#L53)
* [`scalar_on_separated`](../CRT/Algebraic/Deformation/Lifting/SeparatingSlice.lean#L114)
* [`Separates`](../CRT/Algebraic/Deformation/Lifting/JointSeparation.lean#L17), [`PairTest`](../CRT/Algebraic/Deformation/Lifting/JointSeparation.lean#L22), [`joint_pair_tests`](../CRT/Algebraic/Deformation/Lifting/JointSeparation.lean#L91), [`separated_joint_iff`](../CRT/Algebraic/Deformation/Lifting/JointSeparation.lean#L103), [`separated_border_exact`](../CRT/Algebraic/Deformation/Lifting/JointSeparation.lean#L130)
* [`commute`](../CRT/Algebraic/Deformation/Lifting/CommutingFork.lean#L52), [`pair_border`](../CRT/Algebraic/Deformation/Lifting/CommutingFork.lean#L116), [`minimum`](../CRT/Algebraic/Deformation/Lifting/CommutingFork.lean#L75)

### Subsequential Fourier rigidity

* [`sharp_row_profile`](../CRT/Algebraic/Deformation/Lifting/SharpRow.lean#L84)
* [`gate_profile`](../CRT/Algebraic/Deformation/Lifting/SharpConstant.lean#L21)
* [`Frame`](../CRT/Algebraic/Deformation/Lifting/FourierFrame.lean#L61), [`Realizes`](../CRT/Algebraic/Deformation/Lifting/FourierFrame.lean#L73), [`finite_frame`](../CRT/Algebraic/Deformation/Lifting/FourierFrame.lean#L79)
* [`Optimal`](../CRT/Algebraic/Deformation/Lifting/FourierScale.lean#L15), [`scale`](../CRT/Algebraic/Deformation/Lifting/FourierScale.lean#L46), [`positive`](../CRT/Algebraic/Deformation/Lifting/FourierScale.lean#L62), [`cubic`](../CRT/Algebraic/Deformation/Lifting/FourierScale.lean#L89), [`exists_correction`](../CRT/Algebraic/Deformation/Lifting/FourierScale.lean#L118)
* [`envelope`](../CRT/Algebraic/Deformation/Lifting/FourierCluster.lean#L33), [`Cluster`](../CRT/Algebraic/Deformation/Lifting/FourierCluster.lean#L43), [`extract`](../CRT/Algebraic/Deformation/Lifting/FourierCluster.lean#L48), [`moment_identity`](../CRT/Algebraic/Deformation/Lifting/FourierCluster.lean#L64)
* [`readout`](../CRT/Algebraic/Deformation/Lifting/FourierCluster.lean#L99), [`moments`](../CRT/Algebraic/Deformation/Lifting/FourierCluster.lean#L111), [`rigidity`](../CRT/Algebraic/Deformation/Lifting/FourierCluster.lean#L142), [`pivot_limit`](../CRT/Algebraic/Deformation/Lifting/FourierCluster.lean#L152)
* [`raw_error`](../CRT/Algebraic/Deformation/Lifting/FourierInverse.lean#L53), [`rows`](../CRT/Algebraic/Deformation/Lifting/FourierInverse.lean#L80), [`inverses`](../CRT/Algebraic/Deformation/Lifting/FourierInverse.lean#L86)
* [`attained`](../CRT/Algebraic/Deformation/Lifting/OptimalFourier.lean#L18), [`asymptotic_fourier`](../CRT/Algebraic/Deformation/Lifting/OptimalFourier.lean#L30)

## Generated algebras and lift reflection

[Issue #291](https://github.com/barriecooper/computational-representation-theory/issues/291) · [Joint costs](../../docs/mathematics/incidence/regular-pencils.md#the-generated-algebra) · [Splitting](../../docs/mathematics/incidence/diamond-specialization.md#reflection-detects-splitting) · [Rational readings](../../docs/mathematics/incidence/observable-geometry-and-resources.md#finite-rational-pivot-covers)

### Normalized tuples and the regular action

* [`chart`](../CRT/Algebraic/Deformation/Lifting/JointAlgebra.lean#L22), [`joint`](../CRT/Algebraic/Deformation/Lifting/JointAlgebra.lean#L26), [`joint_words`](../CRT/Algebraic/Deformation/Lifting/JointAlgebra.lean#L28), [`joint_section`](../CRT/Algebraic/Deformation/Lifting/JointAlgebra.lean#L51), [`border_chart`](../CRT/Algebraic/Deformation/Lifting/JointAlgebra.lean#L123)
* [`PairedChart.factor`](../CRT/Algebraic/Deformation/Lifting/PairedAction.lean#L32), [`PairedChart.dimension`](../CRT/Algebraic/Deformation/Lifting/PairedAction.lean#L52), [`Doubled`](../CRT/Algebraic/Deformation/Lifting/PairedAction.lean#L62), [`PairedChart.doubled`](../CRT/Algebraic/Deformation/Lifting/PairedAction.lean#L65)
* [`doubled_closed`](../CRT/Algebraic/Deformation/Lifting/BorderAction.lean#L14), [`frame_nearby`](../CRT/Algebraic/Deformation/Lifting/BorderAction.lean#L33), [`frame_doubled`](../CRT/Algebraic/Deformation/Lifting/BorderAction.lean#L55), [`border_joint_bound`](../CRT/Algebraic/Deformation/Lifting/BorderAction.lean#L93), [`border_regular_action`](../CRT/Algebraic/Deformation/Lifting/BorderAction.lean#L102)
* [`joint_directions`](../CRT/Algebraic/Deformation/Lifting/WordCoordinates.lean#L21), [`word_basis`](../CRT/Algebraic/Deformation/Lifting/WordCoordinates.lean#L59), [`coordinate_minor`](../CRT/Algebraic/Deformation/Lifting/WordCoordinates.lean#L81), [`word_minor`](../CRT/Algebraic/Deformation/Lifting/WordCoordinates.lean#L102)
* [`actionMatrix_continuous`](../CRT/Algebraic/Deformation/Lifting/WordCoordinates.lean#L115), [`actionMatrix_column`](../CRT/Algebraic/Deformation/Lifting/WordCoordinates.lean#L127), [`paired_words_span`](../CRT/Algebraic/Deformation/Lifting/WordCoordinates.lean#L148), [`stable_word_action`](../CRT/Algebraic/Deformation/Lifting/WordCoordinates.lean#L165)
* [`pairedFrames_span`](../CRT/Algebraic/Deformation/Lifting/PairedFrames.lean#L37), [`paired_basis_limit`](../CRT/Algebraic/Deformation/Lifting/PairedFrames.lean#L47), [`reconstruct_exact`](../CRT/Algebraic/Deformation/Lifting/PairedFrames.lean#L64), [`reconstruct_border`](../CRT/Algebraic/Deformation/Lifting/PairedFrames.lean#L77), [`border_iff_frame_limit`](../CRT/Algebraic/Deformation/Lifting/PairedFrames.lean#L91)
* [`projection_rank`](../CRT/Algebraic/Deformation/Lifting/JointIdempotents.lean#L28), [`chart_commutes`](../CRT/Algebraic/Deformation/Lifting/JointIdempotents.lean#L35), [`invariant_image`](../CRT/Algebraic/Deformation/Lifting/JointIdempotents.lean#L50), [`border_idempotent`](../CRT/Algebraic/Deformation/Lifting/JointIdempotents.lean#L59)

### Local budgets

[Restriction and recombination](../../docs/mathematics/incidence/regular-pencils.md#restriction-and-recombination-at-minimum-cost)
uses `budget false` for exact mixed programs and `budget true` for
closure. The inputs to the local test are normalized. The last row
uses namespace `PaddedFork`.

* [`cubic_step`](../CRT/Algebraic/Deformation/Lifting/LocalCorrection.lean#L22), [`cubic_defect`](../CRT/Algebraic/Deformation/Lifting/LocalCorrection.lean#L27), [`correct_near`](../CRT/Algebraic/Deformation/Lifting/LocalCorrection.lean#L38), [`nearby_projection_rank`](../CRT/Algebraic/Deformation/Lifting/LocalCorrection.lean#L99), [`lift_projection`](../CRT/Algebraic/Deformation/Lifting/LocalCorrection.lean#L117)
* [`compile_pairs`](../CRT/Algebraic/Deformation/Lifting/LocalPairs.lean#L21), [`PairedChart.projector`](../CRT/Algebraic/Deformation/Lifting/LocalPairs.lean#L47), [`local_pairs`](../CRT/Algebraic/Deformation/Lifting/LocalPairs.lean#L93)
* [`budget`](../CRT/Algebraic/Deformation/Lifting/BlockPrograms.lean#L18), [`transport_budget`](../CRT/Algebraic/Deformation/Lifting/BlockPrograms.lean#L28-L31), [`sum_budget`](../CRT/Algebraic/Deformation/Lifting/BlockPrograms.lean#L70), [`Block`](../CRT/Algebraic/Deformation/Lifting/BlockPrograms.lean#L86), [`block_exists`](../CRT/Algebraic/Deformation/Lifting/BlockPrograms.lean#L94), [`Block.restrict`](../CRT/Algebraic/Deformation/Lifting/BlockPrograms.lean#L135)
* [`Block.unit`](../CRT/Algebraic/Deformation/Lifting/LocalBudget.lean#L32), [`LocalBudget`](../CRT/Algebraic/Deformation/Lifting/LocalBudget.lean#L41), [`local_of_one_block`](../CRT/Algebraic/Deformation/Lifting/LocalBudget.lean#L46), [`local_minimum`](../CRT/Algebraic/Deformation/Lifting/LocalBudget.lean#L58), [`restrict_budget`](../CRT/Algebraic/Deformation/Lifting/LocalBudget.lean#L81), [`budget_iff_blocks`](../CRT/Algebraic/Deformation/Lifting/LocalBudget.lean#L113), [`budget_iff_invariant_blocks`](../CRT/Algebraic/Deformation/Lifting/LocalBudget.lean#L144)
* [`Block.generated`](../CRT/Algebraic/Deformation/Lifting/JointCorner.lean#L24), [`cornerEquiv`](../CRT/Algebraic/Deformation/Lifting/JointCorner.lean#L62), [`border_corner_bound`](../CRT/Algebraic/Deformation/Lifting/JointCorner.lean#L107)
* [`exact_iff_primary`](../CRT/Algebraic/Deformation/Lifting/PrimaryBudget.lean#L51)
* [`collision_gap`](../CRT/Algebraic/Deformation/Lifting/BlockCollision.lean#L58)
* [`slices`](../CRT/Algebraic/Deformation/Lifting/PaddedFork.lean#L48), [`normalized`](../CRT/Algebraic/Deformation/Lifting/PaddedFork.lean#L64), [`independent`](../CRT/Algebraic/Deformation/Lifting/PaddedFork.lean#L165), [`dimension`](../CRT/Algebraic/Deformation/Lifting/PaddedFork.lean#L161), [`first_rank`](../CRT/Algebraic/Deformation/Lifting/PaddedFork.lean#L175), [`corner_dimension`](../CRT/Algebraic/Deformation/Lifting/PaddedFork.lean#L184), [`not_border_five`](../CRT/Algebraic/Deformation/Lifting/PaddedFork.lean#L215), [`one_direction_gap`](../CRT/Algebraic/Deformation/Lifting/PaddedFork.lean#L226)

### From lines to limits

[Guide](../../docs/mathematics/incidence/regular-pencils.md#from-marked-minors-to-minimum-cost) · [Replay](../../docs/mathematics/incidence/branch-check.py). Search under `Incidence.BilinearTensor.Branch`. All files below are in `Lifting`.

* [BranchAction](../CRT/Algebraic/Deformation/Lifting/BranchAction.lean) gives `Diagram`, `rep`, `twice` and `dimension`. Apply [RadicalAction](../CRT/Algebraic/Deformation/Lifting/RadicalAction.lean) for products and characters. [BranchCommute](../CRT/Algebraic/Deformation/Lifting/BranchCommute.lean) proves `indecomposable` for the connected single action via commuting idempotents.
* [BranchCuts](../CRT/Algebraic/Deformation/Lifting/BranchCuts.lean) supplies the star and forest tests. [BranchMinors](../CRT/Algebraic/Deformation/Lifting/BranchMinors.lean) gives `pickValue`, `locus`, `flatIff` and `lineIff`. Only the unrestricted support conclusion needs square exclusion. [BranchHilbert](../CRT/Algebraic/Deformation/Lifting/BranchHilbert.lean) gives `starBound` for any injection of supported words of degree three plus k. [BranchLine](../CRT/Algebraic/Deformation/Lifting/BranchLine.lean) specializes to `lineBound`.
* [BranchPotential](../CRT/Algebraic/Deformation/Lifting/BranchPotential.lean) proves `balancedIff`, `primitive` and `allIff`. [BranchShear](../CRT/Algebraic/Deformation/Lifting/BranchShear.lean) supplies `diagonalForm`. [BranchBudget](../CRT/Algebraic/Deformation/Lifting/BranchBudget.lean) compiles `frames` and proves `minimum` and `forestMinimum`. [BranchTable](../CRT/Algebraic/Deformation/Lifting/BranchTable.lean) connects `Peel` to `tableMinimum`. [BranchFold](../CRT/Algebraic/Deformation/Lifting/BranchFold.lean) gives `Fold.minimumOfFold` with a supplied forest and vertex retraction.
* [The matched control](../../docs/mathematics/incidence/regular-pencils.md#can-the-separate-edge-survive) is decided by [Matched.pathMinimum and Matched.cycleMinimum](../CRT/Algebraic/Deformation/Lifting/BranchMatched.lean). Both full lists cost eight. The same file proves `noFold` and `nine`. [Port.coupled and moving](../CRT/Algebraic/Deformation/Lifting/BranchCoupling.lean) track the auxiliary pulse and outer limit. [forestDeletion, restore and Fold.active](../CRT/Algebraic/Deformation/Lifting/BranchDeletion.lean) give the fallback and its marked limitation. [grow and sproutMinimum](../CRT/Algebraic/Deformation/Lifting/BranchLeaf.lean) attach a leaf to a doubled list and specialize to full folded presentations. The peeling and component counts are paper deductions.
* The image and kernel description, graph reconstruction without labels, converse peeling argument, exact counts, cycle presentation of the linear relations and spanning tree recipe for folds are paper arguments. The reader check below returns `[2, 3, 5, 7, 11]` for the branching example.

```lean
import CRT.Algebraic.Deformation.Lifting.BranchTable
import CRT.Algebraic.Deformation.Lifting.BranchMatched
import CRT.Algebraic.Deformation.Lifting.BranchLeaf
import CRT.Algebraic.Deformation.Lifting.BranchLine
open Incidence.BilinearTensor.Branch

#check lineIff
#check tableMinimum
#check forestMinimum
#check Fold.minimumOfFold
#check Matched.cycleMinimum
#check sproutMinimum
#check starBound

-- Read the five differences back from the displayed primitive.
#eval let x : Int := 2
      let p := ![0, -x, -3, -5, 7-x, 11-x]
      [(0,1),(0,2),(0,3),(4,1),(5,1)].map
        (fun e : Fin 6 × Fin 6 => p e.1 - p e.2)
```

### Graded primary tests

[Guide](../../docs/mathematics/incidence/regular-pencils.md#a-graded-test-for-one-primary-block) · [Evidence](../../docs/evidence/README.md#primary-actions-and-graded-minors). Search under `Incidence.BilinearTensor`. All budgets here measure mixed output coefficients.

| Source | Scope |
| --- | --- |
| [`Graded.minor, relations, H`](../CRT/Algebraic/Deformation/Lifting/MinorForms.lean) | Degree index counts the multiplier. Add three for total degree. |
| [`points, actual`](../CRT/Algebraic/Deformation/Lifting/MinorEvaluation.lean) | Interpolation and actual mixed generators. |
| [`nearby, border`](../CRT/Algebraic/Deformation/Lifting/MinorLimit.lean) | Persistence of decoded columns and arbitrary mixed closure. |
| [`saturated, corner`](../CRT/Algebraic/Deformation/Lifting/MinorTransfer.lean) | Any ordered algebra basis at saturation, also on a generated image. |
| [`divides, axis`](../CRT/Algebraic/Deformation/Lifting/MinorCover.lean) | One-axis monomial certificate from twice the variable count. |
| [`product, coordinates, compare, character, unique`](../CRT/Algebraic/Deformation/Lifting/RadicalAction.lean) | Square-zero law, faithful coordinates and common character values. |
| [`Ten.bad, faithful, thin`](../CRT/Algebraic/Deformation/Lifting/TenAction.lean) | Original size-ten action and exceptional direction. |
| [`Ten.hilbert, excluded, lower`](../CRT/Algebraic/Deformation/Lifting/TenMinors.lean) | Ordered signs and border lower bound six. |
| [`regular, residual, diagonalize`](../CRT/Algebraic/Deformation/Lifting/RegularShear.lean) | Unit column and explicit inverse shear. |
| [`paired, approximate`](../CRT/Algebraic/Deformation/Lifting/DoubleShear.lean) | Compile every fixed list including zero radical. |
| [`joint_budget, corner_test, RegularShear.blocks, Ten.contrast`](../CRT/Algebraic/Deformation/Lifting/PrimaryTest.lean) | Transport generated lists and compare attainable budgets. |
| [`Parity.cubes`](../CRT/Algebraic/Deformation/Lifting/ParityCubics.lean) | Two moment equations eliminate repeated factors. |
| [`Checks.action, faithful`](../CRT/Algebraic/Deformation/Lifting/ParityAction.lean) | Encoded columns in an upper right block. |
| [`Checks.triple, cube, mixed`](../CRT/Algebraic/Deformation/Lifting/ParityMinors.lean) | Vandermonde and pivot determinants. |
| [`Checks.hilbert, Parity.separation`](../CRT/Algebraic/Deformation/Lifting/PrimarySeparation.lean) | Faithful matched actions with different minimum tests for every even input size from ten. |

### Eight-dimensional commuting example

* [`block`](../CRT/Algebraic/Deformation/Lifting/ForkBlocks.lean#L16), [`pad_exact`](../CRT/Algebraic/Deformation/Lifting/ForkBlocks.lean#L64), [`pad_border`](../CRT/Algebraic/Deformation/Lifting/ForkBlocks.lean#L97)
* [`slices`](../CRT/Algebraic/Deformation/Lifting/ForkTuple.lean#L17), [`normalized`](../CRT/Algebraic/Deformation/Lifting/ForkTuple.lean#L33), [`commute`](../CRT/Algebraic/Deformation/Lifting/ForkTuple.lean#L41), [`pair_border`](../CRT/Algebraic/Deformation/Lifting/ForkTuple.lean#L46), [`border_five`](../CRT/Algebraic/Deformation/Lifting/ForkTuple.lean#L63), [`exact_six`](../CRT/Algebraic/Deformation/Lifting/ForkTuple.lean#L67)
* [`multiplication`](../CRT/Algebraic/Deformation/Lifting/ForkObstruction.lean#L36), [`span_all`](../CRT/Algebraic/Deformation/Lifting/ForkObstruction.lean#L66), [`dimension`](../CRT/Algebraic/Deformation/Lifting/ForkObstruction.lean#L86), [`second_action`](../CRT/Algebraic/Deformation/Lifting/ForkObstruction.lean#L97), [`minimum`](../CRT/Algebraic/Deformation/Lifting/ForkObstruction.lean#L127)
* [`two_pivot_lower`](../CRT/Algebraic/Deformation/Lifting/JointPencil.lean#L81)
* [`exact_minimum`](../CRT/Algebraic/Deformation/Lifting/ForkMinimum.lean#L54), [`first_bound`](../CRT/Algebraic/Deformation/Lifting/ForkMinimum.lean#L57), [`nil_bound`](../CRT/Algebraic/Deformation/Lifting/ForkMinimum.lean#L61), [`flag`](../CRT/Algebraic/Deformation/Lifting/ForkMinimum.lean#L75)
* [`flattenings`](../CRT/Algebraic/Deformation/Lifting/ForkControls.lean#L16), [`specialization`](../CRT/Algebraic/Deformation/Lifting/ForkControls.lean#L62), [`square`](../CRT/Algebraic/Deformation/Lifting/ForkControls.lean#L81), [`common_divisor`](../CRT/Algebraic/Deformation/Lifting/ForkControls.lean#L92)

### Retractions and extensions

* [`ReflectsDepth`](../CRT/Algebraic/Deformation/Lifting/LiftSplitting.lean#L16), [`HasRetraction`](../CRT/Algebraic/Deformation/Lifting/LiftSplitting.lean#L22), [`depth_ceiling`](../CRT/Algebraic/Deformation/Lifting/LiftSplitting.lean#L69), [`terminal_correction`](../CRT/Algebraic/Deformation/Lifting/LiftSplitting.lean#L78), [`reflectsDepth_iff`](../CRT/Algebraic/Deformation/Lifting/LiftSplitting.lean#L119), [`reflects_all_iff`](../CRT/Algebraic/Deformation/Lifting/LiftSplitting.lean#L161)
* [`ReflectsDepth.compose`](../CRT/Algebraic/Deformation/Lifting/LayerReflection.lean#L19), [`ReflectsDepth.cancel`](../CRT/Algebraic/Deformation/Lifting/LayerReflection.lean#L27), [`finite_reflection`](../CRT/Algebraic/Deformation/Lifting/LayerReflection.lean#L36), [`extension_section_iff`](../CRT/Algebraic/Deformation/Lifting/LayerReflection.lean#L52)
* [`jetLayer_iff`](../CRT/Algebraic/Deformation/Lifting/LayerReflection.lean#L89), [`jetLayer_reflection_iff`](../CRT/Algebraic/Deformation/Lifting/LayerReflection.lean#L98), [`socle_controls`](../CRT/Algebraic/Deformation/Lifting/LayerReflection.lean#L113)
* [`centers_finite`](../CRT/Algebraic/Deformation/Lifting/ModuleReflection.lean#L17), [`extendIntertwiner`](../CRT/Algebraic/Deformation/Lifting/ModuleReflection.lean#L33), [`module_reflection`](../CRT/Algebraic/Deformation/Lifting/ModuleReflection.lean#L50), [`square_reflection`](../CRT/Algebraic/Deformation/Lifting/ModuleReflection.lean#L84)

### Finite pivot covers

* [`domain`](../CRT/Examples/Complexity/FinitePivots.lean#L23), [`prepare`](../CRT/Examples/Complexity/FinitePivots.lean#L33), [`validation`](../CRT/Examples/Complexity/FinitePivots.lean#L51), [`hit`](../CRT/Examples/Complexity/FinitePivots.lean#L62), [`accepted`](../CRT/Examples/Complexity/FinitePivots.lean#L81), [`overlap`](../CRT/Examples/Complexity/FinitePivots.lean#L92), [`total`](../CRT/Examples/Complexity/FinitePivots.lean#L97)
* [`shared`](../CRT/Examples/Complexity/FinitePivots.lean#L123), [`charged`](../CRT/Examples/Complexity/FinitePivots.lean#L125), [`budget`](../CRT/Examples/Complexity/FinitePivots.lean#L127), [`stored`](../CRT/Examples/Complexity/FinitePivots.lean#L138)
* [`local_solves`](../CRT/Examples/Complexity/PivotCover.lean#L20), [`covers_iff`](../CRT/Examples/Complexity/PivotCover.lean#L33), [`least_cover`](../CRT/Examples/Complexity/PivotCover.lean#L55), [`no_single`](../CRT/Examples/Complexity/PivotCover.lean#L60), [`forced_misses`](../CRT/Examples/Complexity/PivotCover.lean#L126)
* [`same_output`](../CRT/Examples/Complexity/PivotCover.lean#L82), [`attained`](../CRT/Examples/Complexity/PivotCover.lean#L138), [`global_upper`](../CRT/Examples/Complexity/PivotCover.lean#L171), [`success_cost`](../CRT/Examples/Complexity/PivotCover.lean#L175), [`controls`](../CRT/Examples/Complexity/PivotCover.lean#L115)

## Conditioning and recovery

[Proof guide and decisions](../../docs/mathematics/incidence/probe-recovery.md#which-full-rank-measurement-survives-noise) · [Independent replay](../../docs/mathematics/incidence/conditioning-check.py)

Import `CRT` and use `#check Incidence.Spectrum.stackEnergy` or search by declaration in the generated reference. The following names are relative to `Incidence`.

- [Spectrum.dagger, scalarEnergy, gramPair, stackEnergy](../CRT/Algebraic/Observation/GramBlocks.lean) give the invariant adjoint, pairing and seed factor. [Spectrum.synth_energy, synth_onto, gain_interval, gram_multiplicity](../CRT/Algebraic/Observation/MetricColumns.lean) distinguish partial from complete families.
- [Recovery.sharp, upper, lower, singleton](../CRT/Algebraic/Observation/SharpRecovery.lean) treat absolute Euclidean risk. [Budget.level_zero, level_minmax, first_level, second_level](../CRT/Algebraic/Observation/SingularOrder.lean) use real singular values indexed from the source null end.
- [Three.Design.ray_energy](../CRT/Algebraic/Observation/PlaneEnergy.lean) feeds [reduction, squeeze, rate, decision](../CRT/Algebraic/Observation/PlaneRates.lean). [coincident, separated, gap, secant_continuous, projected, normal_energy](../CRT/Algebraic/Observation/PlaneVelocity.lean) check the rank and first variation.
- [ProductWitnessTangent.square_response, mixed_response, diagnostic, residual, estimation, unavoidable](../CRT/Algebraic/Observation/NetworkStencil.lean) concern the first output and affine nuisance.

## Arbitrary node recovery

[Placement guide](../../docs/mathematics/incidence/regular-pencils.md#can-other-nodes-beat-the-fourier-grid) · [Independent checks](../../docs/evidence/README.md#arbitrary-node-recovery)

Open `Incidence.BilinearTensor.Noisy`. Start with optimalList for equality, buy for an accuracy decision, or the exact counterexample below.

| Question | Status and route |
|---|---|
| Why do separate row tests suffice? | Lean [boxSharp and ballSharp](../CRT/Algebraic/Deformation/Lifting/SharpSupport.lean), [squareDecision, inverseRisk and necessaryUnit](../CRT/Algebraic/Deformation/Lifting/SquareRecovery.lean). Each independent block supplies a real support point for the row. |
| Are those actual products? | Lean [realise, splitEval and nodeUnit](../CRT/Algebraic/Deformation/Lifting/NodeData.lean), [factors](../CRT/Algebraic/Deformation/Lifting/ProductExperiment.lean), [productRisk](../CRT/Algebraic/Deformation/Lifting/PlacementDecision.lean), [bridge, distinct, nodeBox, nodeBall, pairRows and gridRows](../CRT/Algebraic/Deformation/Lifting/NodeDecision.lean). The product class uses a common tail cap. The abstract system also allows anisotropy. |
| What is priced? | Lean [nodeRegisters, nodeCompensate, nodeSlots and nodeFloor](../CRT/Algebraic/Deformation/Lifting/NodeSlots.lean) for the separated implementation. Dense scalar operation counts are paper estimates. |
| Can a common circle improve? | Lean [diskWrap and circleBound](../CRT/Algebraic/Deformation/Lifting/HiddenShift.lean), [quadrature and lastRigid](../CRT/Algebraic/Deformation/Lifting/RowRigidity.lean), [regularSlots and regularDecision](../CRT/Algebraic/Deformation/Lifting/RegularReadout.lean). The disk bound alone need not be sharp. |
| Who ties? | Lean [shiftEquation and slackZero](../CRT/Algebraic/Deformation/Lifting/SaturatedRow.lean), [sparseRegular](../CRT/Algebraic/Deformation/Lifting/SparseCircle.lean), [circleRigid](../CRT/Algebraic/Deformation/Lifting/CircleEquality.lean) and [optimalList](../CRT/Algebraic/Deformation/Lifting/PlacementDecision.lean) from dimension three. See [exactPairTie](../CRT/Algebraic/Deformation/Lifting/TwoNodes.lean) for the exception. |
| How does the cubic check work? | Lean [triangleColumns and rowFloor](../CRT/Algebraic/Deformation/Lifting/TriangleRows.lean), [slopeSum and triangleRigid](../CRT/Algebraic/Deformation/Lifting/TriangleChoice.lean) in original scale. The normalised rewrite is algebra in the guide. |
| Can adaptive policies or unequal radii help? | Lean [transcript, replay, freeze and policyDecision](../CRT/Algebraic/Deformation/Lifting/ZeroPath.lean), [regularAlias, gridPlaced, market and buy](../CRT/Algebraic/Deformation/Lifting/CircleMarket.lean), [unequalDecision and circlePenalty](../CRT/Algebraic/Deformation/Lifting/UnequalPair.lean). Only the zero path needs the list constraint. No randomised or circuit-wide conclusion. |

Run from the repository root in Bash. Expect 1/4 for the asymmetric pair and 13/50 for the common-circle floor at the same height. The final two statements certify the comparison. The separate Python controls check interpolation and signed products.

```sh
scripts/lean-dev exec lake build CRT.Algebraic.Deformation.Lifting.{PlacementDecision,UnequalPair}
cat >/tmp/reader421.lean <<'LEAN'
import CRT.Algebraic.Deformation.Lifting.PlacementDecision
import CRT.Algebraic.Deformation.Lifting.UnequalPair
open Incidence.BilinearTensor.Noisy
#eval (max ((6:Rat)/25+1/100) (1/5+2/100), (1:Rat)/4+1/100)
#check productRisk
#check nodeBox
#check optimalList
#check buy
#check unequalDecision
#check circlePenalty
LEAN
scripts/lean-dev exec lake env lean /tmp/reader421.lean
python3 docs/mathematics/incidence/node-check.py
```

## Noisy Fourier design

[Experiment and design rule](../../docs/mathematics/incidence/regular-pencils.md#which-fourier-radius-survives-noise) · [Controls](../../docs/evidence/README.md#noisy-fourier-design)

In `Incidence.BilinearTensor.Noisy`, the estimator sees only the labelled complex vector.

- [Allowed, factors, Risk, hidden](../CRT/Algebraic/Deformation/Lifting/ProductExperiment.lean) encode the tail cap, exact factor class, low target and arbitrary estimators.
- [residual](../CRT/Algebraic/Deformation/Lifting/NoisyGrid.lean) and [registers, compensate, slots](../CRT/Algebraic/Deformation/Lifting/GridSlots.lean) connect the inverse rows to actual product registers.
- [upper, minimax](../CRT/Algebraic/Deformation/Lifting/GridRisk.lean) give the decoder and exact information threshold. [aggregate and scaledBox](../CRT/Algebraic/Deformation/Lifting/GridNoise.lean) change the noise budget.
- [turning](../CRT/Algebraic/Deformation/Lifting/RadiusSlope.lean), [crossing and strictChoice](../CRT/Algebraic/Deformation/Lifting/RadiusChoice.lean) give the positive-data rule. [design, binds, exactStrict and unitStrict](../CRT/Algebraic/Deformation/Lifting/RadiusBudget.lean) give the inclusive test, floor transition and strict endpoint comparisons.
- [lineUpper, pairMinimax, exactPairTie, noisyPairTie and gridPair](../CRT/Algebraic/Deformation/Lifting/TwoNodes.lean) give the exact distinct-pair threshold on a common circle, both equality regimes and the grid specialisation. For repeated nodes see coincident. The earlier chordLoss omits the quadratic slope term and remains a lower bound.

From the repository root in Bash, verify the simple audit radius 1/10000 by clearing the height denominator and evaluating both error branches. Expect true and 10001/1000000000000. The Python command also brackets the optimum.

```sh
scripts/lean-dev exec lake build CRT.Algebraic.Deformation.Lifting.{RadiusBudget,GridNoise,TwoNodes}
cat >/tmp/reader419.lean <<'LEAN'
import CRT.Algebraic.Deformation.Lifting.RadiusBudget
import CRT.Algebraic.Deformation.Lifting.GridNoise
import CRT.Algebraic.Deformation.Lifting.TwoNodes
open Incidence.BilinearTensor.Noisy
#eval (2*1000^3 >= 10000 : Bool)
#eval max ((1:Rat)/10000^2 + 1/10^12) (10000/10^12)
#check minimax
#check design
#check aggregate
#check angular
#check pairMinimax
#check exactPairTie
#check gridPair
LEAN
scripts/lean-dev exec lake env lean /tmp/reader419.lean
python3 docs/mathematics/incidence/radius-check.py
```

## Robust observation prices

[Worked example, costs and assumptions](../../docs/mathematics/incidence/probe-recovery.md#what-does-robust-recovery-cost) · [Raw replay](../../docs/mathematics/incidence/robust-check.py)

Names below are relative to Incidence.

- [Recovery.feasible, noiseless, perfect](../CRT/Algebraic/Observation/FixedRisk.lean) and [decision, leastPrice](../CRT/Algebraic/Observation/RobustMarket.lean) fix the entire signal space under one total noise ball. [repeatBox](../CRT/Algebraic/Observation/RepeatNoise.lean) contrasts coordinatewise bounds.
- [Spectrum.necessaryBlock, blockDecision, unitBlocks](../CRT/Algebraic/Observation/PurchaseBlocks.lean) identify the multiplicity inequalities. [Recovery.dual, exclude, efficient, certify](../CRT/Algebraic/Observation/FramePrice.lean) turn tests into price certificates.
- [Three.Design.robust and batches_clear](../CRT/Algebraic/Observation/PlaneRisk.lean) connect the signal metric to [primal](../CRT/Algebraic/Observation/RayPrimal.lean), [necessary_batches](../CRT/Algebraic/Observation/RayDual.lean), [allocation](../CRT/Algebraic/Observation/RayEquality.lean) and [batchPrice](../CRT/Algebraic/Observation/RayPrice.lean).
- [radial](../CRT/Algebraic/Observation/RealProbe.lean), [scalarPrice](../CRT/Algebraic/Observation/ScalarPrice.lean) and [radialCounts](../CRT/Algebraic/Observation/ScalarEquality.lean) allow arbitrary fixed bounded real probes.

From the repository root, compare the integer certificate totals and inspect the theorem quantifiers.

```sh
scripts/lean-dev exec lake build CRT.Algebraic.Observation.{ScalarEquality,PurchaseBlocks,RepeatNoise}
cat >/tmp/reader417.lean <<'LEAN'
import CRT.Algebraic.Observation.ScalarEquality
import CRT.Algebraic.Observation.PurchaseBlocks
open Incidence Incidence.Three.Design
#eval (98+13, 6*(98+13), 111*96 == 288*37, 666*16 == 288*37)
#check Spectrum.unitBlocks
#check batchPrice
#check scalarPrice
#check radialCounts
LEAN
scripts/lean-dev exec lake env lean /tmp/reader417.lean
python3 docs/mathematics/incidence/robust-check.py
```

Expect `(111, 666, true, true)`. The arithmetic checks the two dual totals. The imported proofs supply the bounds and attainability.

## Pricing the entire cone

[Issue #456](https://github.com/barriecooper/computational-representation-theory/issues/456) · [Proof and decisions](../../docs/mathematics/incidence/near-silent-directions.md#can-redesign-replace-tighter-calibration) · [Independent checks](../../docs/mathematics/incidence/guard-check.py)

Start at `Incidence.Pure.Monitor.threeSlot`. The quantifier over programs is implicit. Supply the polar identity, then a purported all-field contract, to derive a contradiction.

| Checked step | Source and hypotheses |
| --- | --- |
| Scalar separation | [ConeDual](../CRT/Algebraic/Observation/ConeDual.lean) `Guard.multiplier` assumes two continuous homogeneous forms with the pair rotation law and a strict negative constraint value. `form` supplies squared linear readings minus a squared-norm charge. |
| Dual test | [DualLift](../CRT/Algebraic/Observation/DualLift.lean) `dualLift` solves the regularized system for a dominated reading with two positive weights on a finite real inner product space. |
| One nonzero kernel vector | [KernelPartner](../CRT/Algebraic/Observation/KernelPartner.lean) `Partner.range`, `tilted`, `partnerEq` and `partnerSq` retain the error pairings. [PartnerPrice](../CRT/Algebraic/Observation/PartnerPrice.lean) `price` bounds the joint budget. [GuardGap](../CRT/Algebraic/Observation/GuardGap.lean) `gap` checks the five rational intervals. |
| Installed complex metric | [WirePartner](../CRT/Algebraic/Observation/WirePartner.lean) `reflect_norm`, `costly_sq`, `wirePartner` on [Wires](../CRT/Algebraic/Observation/WireTrace.lean). The rotation commutes with conjugation and both pure blocks have transpose symmetry. |
| Exact field reduction | [FieldCone](../CRT/Algebraic/Observation/FieldCone.lean) `moveToCut` constructs a field for each test. `fieldIff` uses rank room and nonnegative error at most the cutoff with [Near and Contract](../CRT/Algebraic/Observation/PolarCut.lean). |
| Any saving program | [FixedGap](../CRT/Algebraic/Observation/FixedGap.lean) `fixedGap`, `threeSlot` use [ofProgram](../CRT/Algebraic/Observation/PureCaps.lean) and the [quarter turn](../CRT/Algebraic/Observation/MonitorEnergy.lean). Retention need not be inferred to reject. |
| Separate sensor choice | [WitnessGuard](../CRT/Algebraic/Observation/WitnessGuard.lean) `editedSample`, `witnessCertificate`, `witnessSafe`, `witnessMiss` on explicit finite edits of the formula from [Minimal](../CRT/Algebraic/Deformation/Results/Minimal.lean). The safe result consumes a scalar drift bound. |

The zero-slack dual boundary without strict feasibility, sharp price within the equal-correction family, extra retention test by singular values, identification of the three selected slots with the edited formula, rectangular drift reduction, application costs and tighter numerical enclosure are outside these Lean statements. No synthesis optimum is asserted. Save this block as a scratch file and run `scripts/lean-dev exec lake env lean /tmp/reader456.lean` if using that path.

```lean
import CRT.Algebraic.Observation.FixedGap
import CRT.Algebraic.Observation.WitnessGuard

open Incidence.Pure Incidence.Pure.Monitor Incidence.ProjectiveProductPrograms
open Incidence.ProductWitnessTangent

#check Incidence.Guard.multiplier
#check Incidence.Guard.Partner.price
#check fieldIff
#check fixedGap
#check witnessCertificate

example {p : TupleProgram 8 3 Unit} {A D : Sq 4} (h : polar 4 p = block A 1 D)
    (ok : ∀ W, Near (polar 4 p) W (1/8) → Contract W (quarter 2) 2 5 1 (1/2) 3) :
    False := threeSlot h ok

example (u v w : ℂ) (unit : slotMass u v w = 1) (obs : ℝ)
    (e : Real.sqrt (readMass 1 2 u v w) ≤ obs + 1/40) (q : obs ≤ 1/10) :
    ‖u‖^2 ≤ 1/8 := by
  have h := witnessSafe u v w obs (by simpa [unit] using e) (by simpa [unit] using q)
  rwa [unit] at h

#check witnessMiss
```

## Near-silent directions

[Derivation and accounts](../../docs/mathematics/incidence/near-silent-directions.md#which-near-silent-directions-are-safe) · [Issue #454](https://github.com/barriecooper/computational-representation-theory/issues/454) · [Independent controls](../../docs/mathematics/incidence/quiet-check.py)

Start at `Incidence.Pure.Monitor.Decision.buy` for the four-wire purchase. The general transfer lemmas live in `Incidence.Quiet`. Every row below denotes checked Lean results at the stated hypotheses. In the band interface the parameter is a **squared** cutoff. `Contract` uses the gain itself. The whole-cone test plus an injected plane makes retention explicit.

| Claim | Source and scope |
| --- | --- |
| Gain and measurement | [QuietTransfer](../CRT/Algebraic/Observation/QuietTransfer.lean) `shift`, `distance`, `transfer`, `lost`. Kernel and active bounds are premises. Uses [RelativeHodge](../CRT/Algebraic/Deformation/Lifting/RelativeHodge.lean) for nested loss. |
| Closed spectral band | [QuietBand](../CRT/Algebraic/Observation/QuietBand.lean) `bandBound`, `retained` give simultaneous bounds and the dimension comparison. [BandTrace](../CRT/Algebraic/Observation/BandTrace.lean) `traceBarrier` takes a balanced trace and a bounded reading. |
| Test on physical ports | [PolarCut](../CRT/Algebraic/Observation/PolarCut.lean) `Plane`, `Contract`, `Near.chain`, `Plane.shift`. Arbitrary additive response errors. |
| Selected-plane margin | [MonitorPairs](../CRT/Algebraic/Observation/MonitorPairs.lean) `paired`, [SkewTest](../CRT/Algebraic/Observation/SkewTest.lean) `skewUpper`, `cross` and [PlaneMargin](../CRT/Algebraic/Observation/PlaneMargin.lean) `fixedMargin` cover all programs when the plane exceeds half a port. [PlaneEquality](../CRT/Algebraic/Observation/PlaneEquality.lean) `sharpPlane` realizes the boundary with a whole port of slots using [MonitorAdapter](../CRT/Algebraic/Observation/MonitorAdapter.lean) `adapterIso`. |
| All cutoffs | [WireTrace](../CRT/Algebraic/Observation/WireTrace.lean) `wireBalance` discharges the trace premise. [FullRetention](../CRT/Algebraic/Observation/FullRetention.lean) `bandBarrier`, `fullBarrier`, `fixedAll` rule out a full cheap band and a full cheap contract at exact identity wiring, independent of budget. |
| Exact cone price | [KernelPhase](../CRT/Algebraic/Observation/KernelPhase.lean) `twist`, `phaseLower` and [ConePrice](../CRT/Algebraic/Observation/ConePrice.lean) `savingLower` cover isometric mixed tables, every saving budget, through squared threshold two. `conePrice` proves the minimum at half a port of slots and full retention. |
| Signed assembly | [TurnedGuard](../CRT/Algebraic/Observation/TurnedGuard.lean) `turnedLoss`, `turnedGuard`, `turnedProgram` give an actual uniform witness, including the radius and retention. |
| Raw data | [PhaseReadout](../CRT/Algebraic/Observation/PhaseReadout.lean) `rayRead`, `weightError` and [PolarSurvey](../CRT/Algebraic/Observation/PolarSurvey.lean) `entries`, `surveyError` propagate raw pulse errors for arbitrary register outputs below the phase degree limit. |
| Decision | [MonitorDecision](../CRT/Algebraic/Observation/MonitorDecision.lean) `buy`, `reject`, `resolution`, `measuredPass`, `measuredFail`. The measured tests require the stated observed distances, with no rank condition on the estimate. |
| Conserved return | [KernelReturn](../CRT/Algebraic/Observation/KernelReturn.lean) `roundTrip` and [ReturnGain](../CRT/Algebraic/Observation/ReturnGain.lean) `graphResidual`, `eliminateBound`, `returnGain`. Identity pins for the quantitative bounds. The lower singular gain of the return residual is a premise. |

**Paper results.** The guide derives the angular and moving-band estimates, exact adversarial inflation, the intermediate adapter calculation, fixed-wire infimum and attainment refinements, reduced-retention redesign, general elimination, shear purchase, limit tests and operation counts. The replay checks finite instances and runs seeded numerical stress tests. Optimization over every reduced-retention completion beyond the stated intervals remains open.

**Reader.** In a scratch file under the pinned project, compare the signed robust cap with the rejection of any three-slot identity bank. Then give the measured certificate its two independent inputs, raw errors and observed distance. The code uses the full eight-input program.

```lean
import CRT.Algebraic.Observation.MonitorDecision
import CRT.Algebraic.Observation.FullRetention
import CRT.Algebraic.Observation.ConePrice

open Incidence.Pure Incidence.Pure.Monitor
open Incidence.ProjectiveProductPrograms

#check conePrice
#check fixedAll
#check Decision.measuredPass
#check Decision.measuredFail

example : ∃ p : TupleProgram 8 2 Unit, polar 4 p = block 1 Decision.J 1 ∧
    ∀ W, Near (polar 4 p) W (1/8) → Contract W Decision.J 4 5 1 (1/2) (89/32) :=
  turnedProgram (quarterRotation 2) (by norm_num) (by decide) (by norm_num) (by norm_num)

example {A D : Sq 4} {p : TupleProgram 8 3 Unit}
    (e : polar 4 p = block A 1 D) :
    ¬ Contract (polar 4 p) Decision.J 4 5 1 (1/2) 3 :=
  fixedAll (n := 2) (by decide) e (by norm_num) (by norm_num) (by norm_num)

example {p : TupleProgram 8 3 Unit} {y : (Fin 8 → ℂ) → Fin 9 → ℂ}
    (h : Raw p y (1/512))
    (obs : Near (block 1 Decision.J 1) (estimate 4 y) (1/16)) :
    Contract (polar 4 p) Decision.J 4 5 1 (1/2) 3 :=
  Decision.measuredPass (by decide) h obs
```

## Variational prices

[Proof, cost and design](../../docs/mathematics/incidence/monitor-coupling.md#when-does-an-optimal-coupling-buy-a-program) · [Issue #452](https://github.com/barriecooper/computational-representation-theory/issues/452) · [Replay](../../docs/mathematics/incidence/variational-check.py)

Start at `Incidence.Pure.Kernel.rectangularPrice`. For finite positive $p$ set $q=p/2$. The checked minimum is the product of the two sums of singular values to power $p$, which is the norm product raised to $p$ when $p\ge1$. The theorem uses the active list of the actual mixed matrix. Only the first row below uses independent arbitrary port predicates.

| Result | Source and status |
| --- | --- |
| Common kernel plane | [KernelPlane](../CRT/Algebraic/Observation/KernelPlane.lean) `rectangular`, `frameCriterion`, `purchase`. Unconditional for arbitrary internal degrees, independent caps and rectangular tables. Uses [quadratic rank](../CRT/Algebraic/Deformation/Lifting/QuadraticRank.lean). |
| Extension and frame changes | [KernelExtension](../CRT/Algebraic/Observation/KernelExtension.lean) `symmetricExtension`, `basisFrame`, `basisExtension`. [GraphLift](../CRT/Algebraic/Observation/GraphLift.lean) `graphLift` checks kernel containment for injected projections, without pure tariffs. |
| Conservation | [KernelReturn](../CRT/Algebraic/Observation/KernelReturn.lean) `fixedEquiv`, `rankFixed`, `forcedDimension`, `conjugate`, `portTransport`, `compressedDimension`. Invertibility is required at the chosen compression. |
| Coupling optimization | [Coupling](../CRT/Algebraic/Observation/Coupling.lean) `partialBottleneck` and `partialOpposite` check both objectives at unit capacities and mass at least the tail length. [CouplingAssembly](../CRT/Algebraic/Observation/CouplingAssembly.lean) `balancedFits`, `balancedEnergy` give synthesis using [reversal](../CRT/Algebraic/Observation/PairedAssembly.lean). |
| Independent frame proof | [KernelFrames](../CRT/Algebraic/Observation/KernelFrames.lean) `graphData`, `graphFrames`, [FrameMoment](../CRT/Algebraic/Observation/FrameMoment.lean) `momentFrame`, [FrameCoupling](../CRT/Algebraic/Observation/FrameCoupling.lean) `frameCoupling`, `momentLower` and [SchattenPrice](../CRT/Algebraic/Observation/SchattenPrice.lean) `schattenPrice` are unconditional on active diagonal data for $2\le p\le4$. `attainMoment` covers every positive exponent. |
| All-exponent obstruction | [TwoFlags](../CRT/Algebraic/Observation/TwoFlags.lean) `select` imposes two flag constraints on one plane. [PlaneVolume](../CRT/Algebraic/Observation/PlaneVolume.lean) `singularTest`, `volumePair`, [FlagBounds](../CRT/Algebraic/Observation/FlagBounds.lean) `coordinatePlane`, `mixedVolume` and [SubsetProduct](../CRT/Algebraic/Observation/SubsetProduct.lean) `subsetProduct` prove the multiplicative obstruction. |
| Analytic premise discharged | [SpectralTransfer](../CRT/Algebraic/Observation/SpectralTransfer.lean) `priceOfLogBound` is conditional on a weak log-majorization certificate. [AllMoments](../CRT/Algebraic/Observation/AllMoments.lean) `pairedLog` proves the premise and `allMoments` the unconditional minimum. The exponent may be below one. |
| Original ports | [ActiveSpectrum](../CRT/Algebraic/Observation/ActiveSpectrum.lean) `thin` checks the rectangular SVD. [PortContractions](../CRT/Algebraic/Observation/PortContractions.lean) `cheaper` gives the metric program transfer. [RectangularPrice](../CRT/Algebraic/Observation/RectangularPrice.lean) `rectangularPrice`, `freePrice`, `emptyPrice`, `rectangularOp` cover finite moments at all budgets and the operator endpoint at intermediate budgets with positive first cap. These results are unconditional under their stated rank and tariff hypotheses. |
| Fixed monitors | [MonitorEnergy](../CRT/Algebraic/Observation/MonitorEnergy.lean) `planePrice`, [MonitorBank](../CRT/Algebraic/Observation/MonitorBank.lean) `fixedPrice`, `turnedPrice`, [MonitorAdapter](../CRT/Algebraic/Observation/MonitorAdapter.lean) `adapterPrice` and [MonitorTrace](../CRT/Algebraic/Observation/MonitorTrace.lean) `graphTrace` check the plane, saturated bank, rotation frontier and symmetric graph aggregate. |
| Immutable labels | [MonitorPairs](../CRT/Algebraic/Observation/MonitorPairs.lean) `extraLower` and [MonitorUpgrade](../CRT/Algebraic/Observation/MonitorUpgrade.lean) `upgradePrice` give the exact budget between the spectral floor and the midpoint. The cap applies to the entire physical kernel. |
| Paper and experimental boundaries | Compactness, exact-kernel refinement, classification of matching supports and the fractional counterexample, the alternative partial-isometry proof, general spectral interpretation and acquisition costs are paper arguments. The Python checks use exact arithmetic through the fixed-wire controls and floating point for random banks. |

Paste the following into Lean. The unrestricted price is two. A cap of three rejects two products under identity wiring and admits three. With a permitted adapter two products reach 14/5.

```lean
import CRT.Algebraic.Observation.GraphLift
import CRT.Algebraic.Observation.MonitorTrace
import CRT.Algebraic.Observation.RectangularPrice
import CRT.Algebraic.Observation.MonitorAdapter
import CRT.Algebraic.Observation.MonitorUpgrade

open Incidence.Pure.Monitor
#check Incidence.Pure.Kernel.rectangularPrice
#check Incidence.Pure.Kernel.rectangularOp
#check Incidence.Pure.pairedLog

example : IsLeast {r | Relaxed (quarter 2) 5 1 r} 2 := by
  simpa using planePrice (quarterRotation 2) (by decide) (a := 5) (b := 1) (by norm_num)

example : ¬ Attained (quarter 2) 1 2 5 1 3 := by
  rw [upgradePrice (by norm_num) (by norm_num)]
  decide

example : Attained (quarter 2) 1 3 5 1 3 := by
  rw [upgradePrice (by norm_num) (by norm_num)]

example : IsLeast {r | Attained (quarter 2) (adapter (quarter 2) (3/5) (4/5)) 2 5 1 r}
    (14/5) := by
  convert adapterPrice (quarterRotation 2) (c := 3/5) (s := 4/5) (by norm_num)
    (a := 5) (b := 1) (by norm_num) (by norm_num) (by decide) (k := 2) (by decide) using 1
  norm_num
```

## Independent response caps

[Derivation and binary decision](../../docs/mathematics/incidence/monitor-coupling.md#where-does-instability-go-when-we-save-products) · [Dot's lead and reviewer control](https://github.com/barriecooper/computational-representation-theory/issues/450#issuecomment-8156145274) · [Independent replay](../../docs/mathematics/incidence/redistribution.py)

The new declarations are in `Incidence.Pure` and `Incidence.BinaryMeter`. Lean uses equal port sizes in the block interface. A cap is on a polar entry, so a diagonal cap is twice the corresponding square coefficient limit.

| Result | Proof boundary |
| --- | --- |
| Actual scalar programs | [PureCaps](../CRT/Algebraic/Observation/PureCaps.lean) `ofProgram`, `bank`, `scale`, `move`, `invariant`, `free`, `zeroCap`, `guard`. Lean checks necessity for arbitrary degrees and homogeneous synthesis. The guarded powered inequality uses [SoftHub](../CRT/Algebraic/Observation/SoftHub.lean). Port exchange and compactness are on paper. See [variational prices](#variational-prices) for checked common kernel feasibility. |
| Euclidean price | [PairedObstruction](../CRT/Algebraic/Observation/PairedObstruction.lean) `pairedLower` and [PairedAssembly](../CRT/Algebraic/Observation/PairedAssembly.lean) `pairedPrice` check the complete positive decreasing diagonal case, allowing ties, with squared Euclidean norms. With zero-based indices, paired indices sum to twice the budget minus one. The [variational extension](#variational-prices) checks the rectangular reduction and Frobenius price. The general entry comparisons are on paper. |
| Fixed wires | [Saturated](../CRT/Algebraic/Observation/Saturated.lean) `forced`, `volume`, `identityLower`, `prefixLower`. [FlatInverse](../CRT/Algebraic/Observation/FlatInverse.lean) `identityPrice` checks the Fourier optimum at positive size twice the budget. The repeated-group extension is on paper. [PrefixPrice](../CRT/Algebraic/Observation/PrefixPrice.lean) `prefixPrice` checks necessity and sufficiency at reverse cap $\varepsilon+2$ when $0\le\varepsilon(\varepsilon+2)\le1$ and $\varepsilon\ge0$. |
| Measured application | [BinaryMeter](../CRT/Algebraic/Observation/BinaryMeter.lean) `response`, `calibrated`, `reads`, `purchase`, `switch`, `buyTwo` use [binaryWitness_output](../CRT/Algebraic/Deformation/Results/Minimal.lean) and [rayRead](../CRT/Algebraic/Observation/PhaseReadout.lean). [RawPort](../CRT/Algebraic/Observation/RawPort.lean) `peak` and `attain` check the doubled private pulse at equality. Circuit costs per survey, noise propagation from `weightError`, simultaneous input bounds and clipping calculations are on paper. |

Paste into Lean to run the two tariff decisions and the adverse raw test.

```lean
import CRT.Algebraic.Observation.PairedAssembly
import CRT.Algebraic.Observation.PrefixPrice
import CRT.Algebraic.Observation.RawPort
open Incidence Incidence.BinaryMeter Incidence.ProjectiveProductPrograms

#check Incidence.Pure.pairedPrice
#check Incidence.Pure.prefixPrice
#check peak

example : ∃ p : TupleProgram 4 1 Unit, Pass 5 (1/2) 1 p :=
  (switch (by norm_num)).mpr (by norm_num)

example : (∃ p : TupleProgram 4 2 Unit, Pass 5 (1/4) 1 p) ∧
    ∀ k < 2, ∀ p : TupleProgram 4 k Unit, ¬ Pass 5 (1/4) 1 p :=
  buyTwo (by norm_num) (by norm_num) (by norm_num)

example : ¬ ∃ p : TupleProgram 4 1 Unit, Pass 5 (1/4) 2 p ∧
    ∀ s : Fin 5, ‖MvPolynomial.eval (Radial.phase s • doublePulse) (p.output ())‖ ≤ 2 := by
  rintro ⟨p,v,r⟩
  have := peak (by norm_num) (by norm_num) p v r
  norm_num at this
```

## Stable sharing

[Worked decision and proof](../../docs/mathematics/incidence/observer-sharing.md#how-much-leakage-can-sharing-tolerate) · [Issue #448](https://github.com/barriecooper/computational-representation-theory/issues/448)

| Step | Verified result and model |
| --- | --- |
| Singular extension | [FormExtension](../CRT/Algebraic/Observation/FormExtension.lean) `grow` extends a partial realization into a finite nonsingular complex symmetric space. `necessary` counts the retained radical. |
| Simultaneous gluing | [BagSynthesis](../CRT/Algebraic/Observation/BagSynthesis.lean) `tree` under `Coherent`, then `completeKernel` and `starDimension` under `Star`. The witness chooses one padded kernel per bag. |
| Product transfer | [BagPrice](../CRT/Algebraic/Observation/BagPrice.lean) `bank` uses [completion](../CRT/Algebraic/Observation/PairCompletion.lean) on ordered coordinate data. `starPrice` applies the rounded formula. |
| Escape lower bound | [TriangularLoss](../CRT/Algebraic/Observation/TriangularLoss.lean) `perturb`, `obstruction` and `corner`. The determinant constant is explicit and conservative. |
| Matching construction | [CyclicTable](../CRT/Algebraic/Observation/CyclicTable.lean) `cyclicRank`, `constants`, `cyclicBound` and `geometric`. |
| Arbitrary programs | [PrefixBank](../CRT/Algebraic/Observation/PrefixBank.lean) `tableRank`, `implement`, `prefixPrice`, `onePrice`, `reject` and `build` using [quadratic extraction](../CRT/Algebraic/Deformation/Lifting/QuadraticRank.lean). |
| Raw samples | [PhaseReadout](../CRT/Algebraic/Observation/PhaseReadout.lean) `recover`, `contrast`, `aliasTwo`, `weightError` and `rayRead` reuse [root sums](../CRT/Algebraic/Deformation/Lifting/TruncatedMultiplication.lean) and [rays](../CRT/Algebraic/Observation/RadialObserver.lean). |
| Observable decisions | [Leakage](../CRT/Algebraic/Observation/Leakage.lean) `measured`, `leakageLower`, `leakageUpper` and `calibration`. Exact hub and diagonal contrasts, one forbidden axis at a time. [SurveyDecision](../CRT/Algebraic/Observation/SurveyDecision.lean) `decision` compares budgets on a common grid. |
| Relaxed hub | [SoftHub](../CRT/Algebraic/Observation/SoftHub.lean) `softPrice` for arbitrary private response and `guarded` for a private cap. Both concern quadratic coefficients. |
| Interpretation | Power-law statements follow on paper by substituting the parameter in the checked bounds. Reading counts, the two-phase alternative and compactness comparison are paper arguments. The [rational replay](../../docs/mathematics/incidence/stable-sharing.py) tests the predictions independently. See [independent caps](#independent-response-caps) for the extension. Slot heights are separate. |

Paste this into Lean. The two-product bank faces the same phase count as every cheaper rival.

```lean
import CRT.Algebraic.Observation.BagPrice
import CRT.Algebraic.Observation.SoftHub
import CRT.Algebraic.Observation.SurveyDecision
open Incidence Incidence.Triangular Incidence.ProjectiveProductPrograms
#check Realization.tree
#check Realization.starPrice
#check onePrice
#check measured
#check softPrice
example : (∃ p : TupleProgram 6 2 Unit, Survey 3 5 p (1/16) (1/4)) ∧
    ∀ k < 2, ¬∃ p : TupleProgram 6 k Unit, Survey 3 5 p (1/16) (1/4) :=
  Incidence.Triangular.decision
```

## Overlap budgets

[How to use the separator test](../../docs/mathematics/incidence/observer-sharing.md#what-must-cross-an-overlap) · [Issue #445](https://github.com/barriecooper/computational-representation-theory/issues/445)

| Question | Evidence and assumptions |
| --- | --- |
| What survives restriction? | Lean [SeparatorRank](../CRT/Algebraic/Observation/SeparatorRank.lean) `separatorRank` for complex symmetric matrices and `separatorBudget` for observed bags and complete separator rows via [completion](../CRT/Algebraic/Observation/PairCompletion.lean). |
| Can fixed frames align? | Lean [TreeTransport](../CRT/Algebraic/Observation/TreeTransport.lean) `treeTransport` assumes a group action and running intersection. Assignments outside bags are ignored. |
| Which frames exist? | The [checked construction](#stable-sharing) extends partial maps directly. The separate Witt argument, message interpretation and extension to whole bags are in the guide. |
| Which probes fit? | Lean [NullHub](../CRT/Algebraic/Observation/NullHub.lean) `hubPrice`, `hubSpace`, `fullHub`, `oneProbe` for zero diagonal and null hub. `normalHub` uses [normalPrice](../CRT/Algebraic/Observation/FilteredChange.lean) under the stated scalar residual equality. |
| How large is the gap? | Lean [ProbeFamily](../CRT/Algebraic/Observation/ProbeFamily.lean) `matchedPrice` for every size. The cycle gain rule and interpolation are paper arguments with [finite controls](../../docs/mathematics/incidence/overlap.py). |

Try seven probes. The first six products cannot suffice even with arbitrary intermediate degrees.

```lean
import CRT.Algebraic.Observation.ProbeFamily
import CRT.Algebraic.Observation.TreeTransport
open Incidence.Radial
#check treeTransport
#check separatorBudget
#check hubSpace
#check normalHub
#check oneProbe
example :
    let E := hubPairs (firstHalf 7) (fun _ _ => True)
    Scalar (direction E) (values E (matched 7)) 7 ∧
      ¬Scalar (direction E) (values E (matched 7)) 6 := by
  exact ⟨(matchedPrice 7).mpr le_rfl, fun h =>
    (by decide : ¬7 ≤ 6) ((matchedPrice 7).mp h)⟩
```

## Filtered observer changes

[Local data and global cost](../../docs/mathematics/incidence/observer-sharing.md#which-local-observers-can-share-one-program) · [Exact controls](../../docs/mathematics/incidence/observer-sharing.py)

All names below are in `Incidence.Radial`. The budget counts products in one complex affine register bank. Correctness in `Buys` is exact along the lines. In `Changes` only the prescribed jet is tested.

| Inference | Source and proof boundary |
| --- | --- |
| Exact ray extraction and finite scales | Lean [RadialObserver](../CRT/Algebraic/Observation/RadialObserver.lean) `realize`, `finiteTests` use [QuadraticRank](../CRT/Algebraic/Deformation/Lifting/QuadraticRank.lean) after univariate restriction. |
| Joint trace dictionary | Lean [TraceSpace](../CRT/Algebraic/Observation/TraceSpace.lean) `dictionary`, `interpolating`, `axes`. Extension from independent directions by basis completion on paper. |
| Prescribed derivative and output quotient | Lean [ObserverPath](../CRT/Algebraic/Observation/ObserverPath.lean) `along_eval`, `second` and [FilteredChange](../CRT/Algebraic/Observation/FilteredChange.lean) `normalPrice`. The supplied path has no higher coefficients. |
| Composition and recoding | Lean [ObserverComposition](../CRT/Algebraic/Observation/ObserverComposition.lean) `accumulate`, `chain`, `compose`, `axisChange`. Two-sided recoding and dispatch comparison on paper. |
| Independent blocks | Lean [ChartSharing](../CRT/Algebraic/Observation/ChartSharing.lean) `glue`, `scalarGlue` require the displayed linear block maps. |
| Incomplete scalar data | Lean [PairCompletion](../CRT/Algebraic/Observation/PairCompletion.lean) `matrixTest`, `completion` and [PairGraph](../CRT/Algebraic/Observation/PairGraph.lean) `clique`, `code`, `twoColors`. |
| Exact window and cycle budgets | Lean [ChartFamilies](../CRT/Algebraic/Observation/ChartFamilies.lean) `windowPrice`, `pentagonPrice` on rays. The extension to whole windows and the parity family use paper proofs with arithmetic controls. |
| Beyond exact algebra | No numerical stability or efficient general completion algorithm is asserted. The orthogonal representation example uses the classical parity construction. Finding tractable optimal joint dictionaries beyond the interpolation regime remains open. |

```lean
import CRT.Algebraic.Observation.ChartSharing
import CRT.Algebraic.Observation.ChartFamilies
open Incidence.Radial
#check normalPrice
#check compose
#check glue
#check scalarGlue
#check twoColors
example : Fits (window 9 5) 3 ∧ ¬Fits (window 9 5) 2 := by
  rw [windowPrice (by decide) (by decide),windowPrice (by decide) (by decide)]
  decide
```

## Where to install a sensor

[Decision and proofs](../../docs/mathematics/incidence/grounded-recovery.md) · [Independent checks](../../docs/evidence/README.md#grounded-recovery)

Use `Incidence.Dirichlet`. Import `CRT.Algebraic.Observation.FivePins` for the five-site result, `CRT.Algebraic.Observation.ResistanceRefinement` for subdivision and `CRT.Algebraic.Observation.SharedPins` for the two-bag decision. The field has arbitrary constant offset. Each read costs one, including the first.

* [`split`](../CRT/Algebraic/Observation/DirichletTrace.lean#L31) projects invisible gradients. [`Split.universal`](../CRT/Algebraic/Observation/DirichletTrace.lean#L69) and [`trace_comp`](../CRT/Algebraic/Observation/DirichletTrace.lean#L82) concern attainable data. [`trace_zero`](../CRT/Algebraic/Observation/GroundedRadius.lean#L37) identifies the nullspace.
* [`network`](../CRT/Algebraic/Observation/GroundedRadius.lean#L149) gives equal attained extrema for positive conductances, edgewise connectivity and a nonempty observed set. [`grounded`](../CRT/Algebraic/Observation/GroundedRadius.lean#L60) requires a movable target and no moving invisible null field. Compare [`unbounded`](../CRT/Algebraic/Observation/GroundedRadius.lean#L134), [`increment`](../CRT/Algebraic/Observation/ResistanceRefinement.lean#L24) and [`improves`](../CRT/Algebraic/Observation/ResistanceRefinement.lean#L37).
* [`Reader.replay`](../CRT/Algebraic/Observation/RealReader.lean#L40) keeps the whole transcript. [`Reader.affordable`](../CRT/Algebraic/Observation/RealReader.lean#L103) gives equivalent adaptive and fixed-list error caps for a linear gradient into a finite-dimensional real inner product space.
* [`Path.graph`](../CRT/Algebraic/Observation/SeriesPath.lean#L30) uses one edge per successive pair. [`Path.tent_spec`](../CRT/Algebraic/Observation/SeriesPath.lean#L103), [`Path.observed`](../CRT/Algebraic/Observation/PinDesign.lean#L34), [`Path.one`](../CRT/Algebraic/Observation/PinDesign.lean#L102) and [`Path.two`](../CRT/Algebraic/Observation/PinDesign.lean#L70) give the extremal field and sharp prices. Natural indices outside the finite prefix need no data.
* [`Path.placement`](../CRT/Algebraic/Observation/GapPlacement.lean#L115) uses a positive read budget, nonnegative cap and a sorted layout with at most the given number of gaps. [`Path.forecast`](../CRT/Algebraic/Observation/FivePins.lean#L80) gives all twelve optima. [`Path.hit`](../CRT/Algebraic/Observation/PinChart.lean#L55) prices a specified successful scan. [`Path.transport`](../CRT/Algebraic/Observation/GapPlacement.lean#L40) keeps the old query and [`Path.subdivision`](../CRT/Algebraic/Observation/ResistanceRefinement.lean#L114) realizes the minimum for every old field.
* [`Separator.glue`](../CRT/Algebraic/Observation/SharedPins.lean#L20) assumes attained private minima conditional on one shared state. [`Separator.compatible`](../CRT/Algebraic/Observation/SharedPins.lean#L44) tests simultaneous attainment. [`Separator.private_trace`](../CRT/Algebraic/Observation/SharedPins.lean#L88), [`Separator.decision`](../CRT/Algebraic/Observation/SharedPins.lean#L129) and [`Separator.interface`](../CRT/Algebraic/Observation/SharedPins.lean#L188) concern a six-edge graph with two private midpoints. The transfer requires all installed addresses and the target to be retained.

## Path-independent messages

[Derivation and protocols](../../docs/mathematics/incidence/transport.md) · [Replay](../../docs/evidence/README.md#route-comparisons)

Import `CRT.Representations.Feedback.PricedDefect` and open `Incidence.Connection`. Use `LinearMap.pi` to stack the readers for persistence.

* **WalkDefect.** [`presentation`](../CRT/Representations/Feedback/WalkDefect.lean#L98) reduces all loop differences to framed edges. [`parallel`](../CRT/Representations/Feedback/WalkDefect.lean#L108), [`rebase`](../CRT/Representations/Feedback/WalkDefect.lean#L120) and [`descend`](../CRT/Representations/Feedback/WalkDefect.lean#L137) compare paths, change root and factor the reader. [`agreement`](../CRT/Representations/Feedback/WalkDefect.lean#L29) handles a directed pair without inverses.
* **StableDefect.** [`interval`](../CRT/Representations/Feedback/StableDefect.lean#L39) characterises admissible encoder kernels. [`between`](../CRT/Representations/Feedback/StableDefect.lean#L65) compares any two nested stable quotients. [`forward`](../CRT/Representations/Feedback/StableDefect.lean#L56), [`separate`](../CRT/Representations/Feedback/StableDefect.lean#L105) and [`optimum`](../CRT/Representations/Feedback/StableDefect.lean#L127) give feasibility, a short counterexample on failure and the optimal scalar packet on success.
* **LinearRepair.** [`channels`](../CRT/Representations/Feedback/LinearRepair.lean#L77) prices linear adapters. [`common`](../CRT/Representations/Feedback/LinearRepair.lean#L52) supplies the section used by [`repair`](../CRT/Representations/Feedback/LinearRepair.lean#L109). [`independent`](../CRT/Representations/Feedback/LinearRepair.lean#L159) adds separate minima. [`allWalks`](../CRT/Representations/Feedback/LinearRepair.lean#L173) uses one common terminal observation space.
* **PricedDefect.** [`recurrence`](../CRT/Representations/Feedback/PricedDefect.lean#L44) computes affordable kernels and [`saturate`](../CRT/Representations/Feedback/PricedDefect.lean#L172) bounds the budget for convergence. [`evidence`](../CRT/Representations/Feedback/PricedDefect.lean#L88), [`grows`](../CRT/Representations/Feedback/PricedDefect.lean#L121) and [`first`](../CRT/Representations/Feedback/PricedDefect.lean#L143) certify the first detection in the named menu. [`coupled`](../CRT/Representations/Feedback/PricedDefect.lean#L163) attains the same rank sum for independent edits against stationary references. [`delayed`](../CRT/Representations/Feedback/PricedDefect.lean#L195) prices one hidden rank-one direction.
* **Square.** Import `CRT.Examples.Feedback.TransportSquare`. Compare [`impossible`](../CRT/Examples/Feedback/TransportSquare.lean#L67) for persistent state with [`threshold`](../CRT/Examples/Feedback/TransportSquare.lean#L81) for finite budgets.

## Heat on variable meshes

[Question and derivation](../../docs/mathematics/incidence/heat-atlas.md) · [Rational replay](../../docs/evidence/README.md#heat-schedules)

Use the module names below under `CRT.Algebraic.Observation`. Import `HeatDecision` for the complete example.

* **FutureState.** For a surjective observation [`descent`](../CRT/Algebraic/Observation/FutureState.lean#L44) tests invariance of its kernel. [`sufficient`](../CRT/Algebraic/Observation/FutureState.lean#L76), [`extra`](../CRT/Algebraic/Observation/FutureState.lean#L99) and [`online`](../CRT/Algebraic/Observation/FutureState.lean#L115) distinguish finite prediction, extra rank and a reusable update. [`collision`](../CRT/Algebraic/Observation/FutureState.lean#L156) allows nonlinear decoders.
* **HeatStep.** [`incidence_step`](../CRT/Algebraic/Observation/HeatStep.lean#L42) identifies the free rows of the existing path Laplacian. [`monotone_iff`](../CRT/Algebraic/Observation/HeatStep.lean#L74) assumes increasing position, positive masses and nonnegative time. [`lumped`](../CRT/Algebraic/Observation/HeatStep.lean#L67) specialises the threshold.
* **SplitHeat.** [`hidden`](../CRT/Algebraic/Observation/SplitHeat.lean#L40) uses the two signed pulses. [`projected`](../CRT/Algebraic/Observation/SplitHeat.lean#L83) applies [`transport`](../CRT/Algebraic/Observation/TransportError.lean#L34) from the TransportError module under a bound on the harmonic residual.
* **HeatModes and HeatAccuracy.** [`physical`](../CRT/Algebraic/Observation/HeatModes.lean#L79) and [`faithful`](../CRT/Algebraic/Observation/HeatModes.lean#L118) justify switching to the mean after the halfway report. [`sharp`](../CRT/Algebraic/Observation/HeatAccuracy.lean#L52) gives the exact worst error of one step per half against two per half.
* **HeatDispatch and HeatDecision.** [`receipt`](../CRT/Algebraic/Observation/HeatDispatch.lean#L56) records the selected output and events. [`delivered`](../CRT/Algebraic/Observation/HeatDispatch.lean#L71) certifies each valid plan. [`common_min`](../CRT/Algebraic/Observation/HeatDecision.lean#L33), [`table_min`](../CRT/Algebraic/Observation/HeatDecision.lean#L56), [`affordable`](../CRT/Algebraic/Observation/HeatDecision.lean#L76) and [`break_even`](../CRT/Algebraic/Observation/HeatDecision.lean#L91) give attainment, the budget test and the switch for these two schedule classes.

## Access and recovery

[Guide and client](../../docs/mathematics/incidence/mesh-access.md) · [Evidence](../../docs/evidence/README.md#mesh-access)

Use namespace `Incidence.Access` and import `CRT.Algebraic.Observation.RingCharge` for the client. Import `CRT.Algebraic.Observation.MeshTransfer` or `CRT.Algebraic.Observation.PhysicalAccess` separately for the controls.

| Declaration | Scope |
| --- | --- |
| [`closeRead`](../CRT/Algebraic/Observation/ReachableRead.lean#L81) | Replay the zero branch. Use `oneRead` for the exact single-query criterion. |
| [`radius`](../CRT/Algebraic/Observation/AccessCover.lean#L25) | Attained finite optimum. See `install`, `transfer` and `count` for arbitrary requests. |
| [`budget`](../CRT/Algebraic/Observation/ServiceWalk.lean#L125) | `Graph.budget` splits paths. `Graph.compare` uses edge simulations and a lift. |
| [`upper`](../CRT/Algebraic/Observation/StripAtlas.lean#L112) | Prefix cover including the last requested column. |
| [`lower`](../CRT/Algebraic/Observation/StripGrowth.lean#L97) | Horizontal displacement controls every placement. |
| [`radial`](../CRT/Algebraic/Observation/RingAtlas.lean#L44) | Depth projection with both seam directions. |
| [`contrast`](../CRT/Algebraic/Observation/RingService.lean#L88) | Same movement and accuracy, four sectors against the strip. |
| [`corner`](../CRT/Algebraic/Observation/MeshTransfer.lean#L99) | Forward shift with separating variation. See also `Ring.change` and `jumpThreshold`. |
| [`shallow`](../CRT/Algebraic/Observation/PhysicalAccess.lean#L52) | Supply local parent bounds for `Strip.physical` and `Ring.physical`. |
| [`binary`](../CRT/Algebraic/Observation/BinaryService.lean#L31) | Exact alphabet criterion with unrestricted encoding. |
| [`execute`](../CRT/Algebraic/Observation/RingPacket.lean#L118) | Decode the start and serve the request. |
| [`charged`](../CRT/Algebraic/Observation/RingCharge.lean#L85) | Simultaneous error and work. `overhead` gives the three-bit comparison. |

## Moving dependencies

[What does a change of frame cost?](../../docs/mathematics/incidence/moving-frame.md) · [Search and replay](../../docs/evidence/README.md#moving-dependencies)

Use `CRT.Representations.Feedback` for the imports. The budget ranges over finite owner types and complete rectangular fibres, with arbitrary gaps. Each owner chooses one frame. The cap counts sites served in the moving frame.

* [`SiteCover.carry`](../CRT/Representations/Feedback/ChartTransport.lean#L23) redistributes matching witnesses. [`affordable`](../CRT/Representations/Feedback/ChartTransport.lean#L73) requires input and readout compatibility and an implementation bound. [`OwnerCost.exchange`](../CRT/Representations/Feedback/MovingFrame.lean#L49) gives the inverse for a renamed dependency. [`planBudget`](../CRT/Representations/Feedback/MovingFrame.lean#L102) preserves slot and entry caps.
* In `Incidence.DiagonalShift`, [`vertical`](../CRT/Representations/Feedback/MovingFrame.lean#L131) identifies both fresh starts. [`restore`](../CRT/Representations/Feedback/MovingFrame.lean#L154) recovers arbitrary words and tags.
* [`necessary`](../CRT/Representations/Feedback/MixedShift.lean#L35) charges stationary rims. [`validSlab`](../CRT/Representations/Feedback/ShiftSlab.lean#L65) and [`slabPrice`](../CRT/Representations/Feedback/ShiftSlab.lean#L163) give the competitor. [`extremes`](../CRT/Representations/Feedback/ShiftFrontier.lean#L39) proves the endpoints and [`sandwich`](../CRT/Representations/Feedback/ShiftFrontier.lean#L57) gives a uniform five-side allowance.
* [`paid`](../CRT/Representations/Feedback/MixedShift.lean#L66) covers every rival under a unit toll. [`lookupTrace`](../CRT/Representations/Feedback/ShiftSelector.lean#L54), [`reversal`](../CRT/Representations/Feedback/ShiftSelector.lean#L92) and [`rowSaving`](../CRT/Representations/Feedback/ShiftSelector.lean#L103) compare specified implementations. [`indexed`](../CRT/Representations/Feedback/ShiftCorner.lean#L48) and [`escape`](../CRT/Representations/Feedback/ShiftCorner.lean#L98) contrast lookup with predecessor steps.

Try the three decisions in a client.

```lean
import CRT.Representations.Feedback.ShiftSelector
import CRT.Representations.Feedback.ShiftCorner

open Incidence Incidence.DiagonalShift Incidence.OwnerCost

example : Possible 4 16 11 ∧ ¬ Possible 4 0 15 := by
  exact ⟨((extremes (k := 2) (by decide) 11).2).mpr (by decide),
    fun h => (by decide : ¬2*2*(2*2) ≤ 15) ((extremes (k := 2) (by decide) 15).1.mp h)⟩

example (p : 0 < 3) :
    price prev (slab p 1) < price prev (tile p) ∧
    price prev (tile p) + work p 9 < price prev (slab p 1) + work p 3 :=
  reversal p 1 (by decide) (by decide)

example : ¬ ∀ x : Site 9, traceBack x 7 = source x := by
  rw [escape 8 7]
  decide
```

## Conditional risk and sensor choice

`import CRT.Algebraic.Observation.SensorChoice`. With at least one fair sign and independent flip probability one quarter, `Incidence.Transcript.Parity.wins_iff` characterizes all winning purchases including ties. The purchase must fit and its best remaining score must reach the frontier. Metered mode caps each path. Free mode permits arbitrary decoding. To allow rare long scans at a mean charge use the [expected reads theorem](#stopped-innovations-and-expected-reads).

[When should we buy less information?](../../docs/mathematics/incidence/conditional-risk.md) · [Exact replay](../../docs/mathematics/incidence/sensor-check.py)

| Claim | Verification scope |
| --- | --- |
| Conditional projection | [ConditionalRisk](../CRT/Algebraic/Observation/ConditionalRisk.lean) proves `Law.project`, `Projection.split` and `innovation` for positive finite laws. Iteration along a filtration is explained in the guide. |
| Comparing purchases | [PurchaseRisk](../CRT/Algebraic/Observation/PurchaseRisk.lean) gives `Law.compare` with attained minima, `Law.simulation` and the shared product transfer `productSimulation`. |
| Adaptive lower bound | [ParitySensor](../CRT/Algebraic/Observation/ParitySensor.lean) computes the posterior. [AdaptiveParity](../CRT/Algebraic/Observation/AdaptiveParity.lean) proves `fineBound` for every tree below the scan depth and constructs `scan`. |
| Optimal choice | [SensorPrices](../CRT/Algebraic/Observation/SensorPrices.lean) prices the three nonempty purchases. [SensorChoice](../CRT/Algebraic/Observation/SensorChoice.lean) proves `decision`, `wins_iff`, `reversal` and `balance` with the stated acquisition and emission charges. |
| Recoding | [SensorRecoding](../CRT/Algebraic/Observation/SensorRecoding.lean) distinguishes a supplied extra address from exact manufacture. The small rational optimization is an independent executable check. |

```lean
import CRT.Algebraic.Observation.SensorRecoding
open Incidence.Transcript Incidence.Transcript.Parity
#check Law.compare
#check fineBound
#check balance
#check wins_iff
example (p : Purchase) :
    (Wins 6 .free 5 p ↔ p = .raw) ∧ (Wins 6 .metered 5 p ↔ p = .noisy) :=
  reversal (by decide) p
example : Wins 6 .metered 9 .both := by
  rw [wins_iff (by decide)]
  norm_num [start, score, Parity.frontier]
example : (law 6).Best target (menu 6 .metered 10) 0 := by
  simpa [Parity.frontier] using decision (n := 6) (by decide) .metered 10
#check manufacture
```

## Causal refinement

[Guide and checked client](../../docs/mathematics/incidence/causal-refinement.md) · [Evidence](../../docs/evidence/README.md#causal-refinement)

Use `Incidence.Transcript.Law` for projection, allocation and density. Use `Incidence.Transcript.Fair` for the execution bridge and its `Reliability` namespace for purchases. Import `CRT.Algebraic.Observation.BlindPrice` for both decisions. Add `PrefixRights` and `QueryLottery` under the same module prefix for legal prefixes and grid implementation.

| Declaration | Scope |
| --- | --- |
| [`parse`](../CRT/Algebraic/Observation/CausalBlock.lean#L46) | Recover the reply and tail. See Adapter.run and boundary for execution. |
| [`decode`](../CRT/Algebraic/Observation/CausalCharge.lean#L31) | Recover the old stopped record. Use budget for realised invoices. |
| [`permitted`](../CRT/Algebraic/Observation/PrefixRights.lean#L39) | Compose instruction permissions at the decoded boundaries. |
| [`account`](../CRT/Algebraic/Observation/MixedStopping.lean#L78) | Actual prefix variation. Adapter.gain compares the two stopped means. |
| [`allocate`](../CRT/Algebraic/Observation/QueryThreshold.lean#L83) | Construct a fractional optimum including a partly funded tie. |
| [`matched`](../CRT/Algebraic/Observation/AllocationGain.lean#L79) | Split the value. Use optimum for a separate competitor bound. |
| [`path`](../CRT/Algebraic/Observation/LastQuery.lean#L60) | Execute a continuation tree. See before, predictable and grid. |
| [`floor`](../CRT/Algebraic/Observation/ChoiceRisk.lean#L50) | Lower bound even with private randomisation of stop outputs. |
| [`realise`](../CRT/Algebraic/Observation/QueryLottery.lean#L52) | Buy any dyadic grid point at full depth. |
| [`oscillation`](../CRT/Algebraic/Observation/ReachedDensity.lean#L62) | Conditional likelihood and posterior change on reached cells. |
| [`margin`](../CRT/Algebraic/Observation/TiltMargin.lean#L99) | Transfer over the expanded competing menu. See Density.energy for uniform posterior bounds. |
| [`flagPost`](../CRT/Algebraic/Observation/ReliabilityLaw.lean#L80) | Compute both posteriors and the variance under a conditional tilt. |
| [`emulation`](../CRT/Algebraic/Observation/FlagProtocol.lean#L72) | Replay blind decisions. See strict and both path invoices. |
| [`constantFloor`](../CRT/Algebraic/Observation/QueryInvoice.lean#L63) | Bound every allocation under constant residual variance. |
| [`asymmetricBill`](../CRT/Algebraic/Observation/PriceWitness.lean#L53) | Compare direct service, the lazy lottery and sign-dependent stopping. |
| [`buyBlind`](../CRT/Algebraic/Observation/FlagDecision.lean#L64) | Stable interval. See buyFlag and optimalFlag for the other law. |
| [`splitValue`](../CRT/Algebraic/Observation/FlagValue.lean#L38) | Evaluate the matched identity. See posteriorBand and replayGain. |
| [`chargedFloor`](../CRT/Algebraic/Observation/SignSaving.lean#L66) | Any positive feasible blind purchase needs a paid root. |
| [`bestReliableBlind`](../CRT/Algebraic/Observation/BlindPrice.lean#L36) | The calibrated asymmetric strategy attains the blind minimum. |

## Paid randomness

[Theory and hypotheses](../../docs/mathematics/incidence/fair-bits.md) · [Numerical controls](../../docs/evidence/README.md#paid-randomness)

Use the following modules under `CRT.Algebraic.Observation`. Import `MixedCell`, `TapeFrontier` and `LazySixth` for the whole result.

* **FairTape and MixedCell.** Open `Incidence.Transcript.Fair.Plan`. [`replay`](../CRT/Algebraic/Observation/FairTape.lean#L83), [`implement`](../CRT/Algebraic/Observation/FairTape.lean#L110) and [`menu`](../CRT/Algebraic/Observation/FairTape.lean#L145) give the exact slot criterion for arbitrary Boolean interfaces. [`drawPrice`](../CRT/Algebraic/Observation/FairTape.lean#L132) prices the actual coin. [`halves`](../CRT/Algebraic/Observation/MixedCell.lean#L56) and [`unchanged`](../CRT/Algebraic/Observation/MixedCell.lean#L70) work at a history-dependent request.
* **TapeAccounting.** Open `Incidence.Transcript.Parity.Paid`. [`path`](../CRT/Algebraic/Observation/TapeAccounting.lean#L33) and [`realize`](../CRT/Algebraic/Observation/TapeAccounting.lean#L49) identify deterministic tape families with mixed readers for evaluation. [`stopped`](../CRT/Algebraic/Observation/TapeAccounting.lean#L133) and [`band`](../CRT/Algebraic/Observation/TapeAccounting.lean#L140) use the previous stopped posterior. [`rigid`](../CRT/Algebraic/Observation/TapeAccounting.lean#L154) isolates the completion argument and [`gap`](../CRT/Algebraic/Observation/TapeAccounting.lean#L163) bounds the finite shortfall.
* **PrefixScan, SecondQuery and TapeLottery.** [`gate`](../CRT/Algebraic/Observation/PrefixScan.lean#L98) supplies the adaptive branch. [`second`](../CRT/Algebraic/Observation/SecondQuery.lean#L80) covers even an error-first query. [`match_iff`](../CRT/Algebraic/Observation/TapeLottery.lean#L51), [`two`](../CRT/Algebraic/Observation/TapeLottery.lean#L65) and [`three`](../CRT/Algebraic/Observation/TapeLottery.lean#L81) compare exact free performance, the sharp intermediate result and the improving witness.
* **TapeFrontier and BitPurchase.** [`shorten`](../CRT/Algebraic/Observation/TapeFrontier.lean#L31) and [`frontier`](../CRT/Algebraic/Observation/TapeFrontier.lean#L83) justify finite optimisation. [`noisy`](../CRT/Algebraic/Observation/BitPurchase.lean#L27), [`switch`](../CRT/Algebraic/Observation/BitPurchase.lean#L48) and [`strict`](../CRT/Algebraic/Observation/BitPurchase.lean#L78) compare purchases. Totals before normalisation use one slot per tape.
* **DrawPrice and LazySixth.** [`saving`](../CRT/Algebraic/Observation/DrawPrice.lean#L104) and [`necessity`](../CRT/Algebraic/Observation/DrawPrice.lean#L144) bound actual draw prices even for varying finite cutoffs. [`scaled`](../CRT/Algebraic/Observation/LazySixth.lean#L56), [`truncation`](../CRT/Algebraic/Observation/LazySixth.lean#L66), [`limits`](../CRT/Algebraic/Observation/LazySixth.lean#L96) and [`allowance`](../CRT/Algebraic/Observation/LazySixth.lean#L136) attain the least combined bill while retaining the separate read cap. See the guide for the infinite execution bridge.

## Stopped innovations and expected reads

**Which sensor can I afford?** The target is the product of independent fair signs. Buy access to the individual signs and error bit, or to the product flipped by that independent bit, before observing. At five units one package costs three, emission costs one and each executed query costs one. Both packages already cost six. The supplier provides the noisy bit upstream. Under squared loss the metered reader must emit zero, a half sign or a full sign.

- For at most one read on **every path**, use [`Incidence.Transcript.Parity.wins_iff`](../CRT/Algebraic/Observation/SensorChoice.lean#L132) with the metered mode in `CRT.Algebraic.Observation.SensorChoice` with flip probability one quarter. A rare long scan still breaks the cap.
- For one read **on average**, `import CRT.Algebraic.Observation.TiltDecision`. Supply at least two target signs, disagreement odds q with `0 < q ≤ 1`, a policy and a purchase to [`Incidence.Transcript.Parity.Tilt.decision`](../CRT/Algebraic/Observation/TiltDecision.lean#L47-L55). An independent free seed may mix trees within the chosen package. [`Tilt.switch`](../CRT/Algebraic/Observation/TiltDecision.lean#L95) specializes to six signs. At error odds 7/17, half the observed sign and the scan lottery tie at loss 5/6 with these five allowed estimates. At disagreement odds one to two the [checked client](../../docs/research/library-audit/client/Choice.lean.in) finds a lottery tie at twelve and a fine-reader win at eight. Without the seed only noisy wins at eight.

The [Python checks](../../docs/evidence/README.md#reproduce-the-sensor-decisions) independently optimize small instances. The [live experiment](https://barriecooper.github.io/computational-representation-theory/Sensors.html) displays the six-sign calculation. Check its revision against the [source](../../Explorations/Sensors.html) and [display logic](../../Explorations/sensors.js). A wrong answer loses that cross-check or display. The Lean purchase results above still hold under their stated laws and policies.

[Can energy change which sensor to buy?](../../docs/mathematics/incidence/stopped-risk.md) · [Exact stopping replay](../../docs/mathematics/incidence/stopping-check.py)

| Claim | Verification scope |
| --- | --- |
| Law and posterior | [Disagreement](../CRT/Algebraic/Observation/Disagreement.lean) proves the edge identity, normalization, bias, counting and one-third controls, projection and residual loss. The entropy characterization is on paper. |
| Predictable transforms | [StoppedInnovation](../CRT/Algebraic/Observation/StoppedInnovation.lean) proves the martingale test, isometry, conditional variation, duration and stopped loss for finite prefixes. The anticipative counterexample is on paper. |
| Executed prefixes | [ReadHistory](../CRT/Algebraic/Observation/ReadHistory.lean) proves refinement, stopping, cost and replay. [ParityHistory](../CRT/Algebraic/Observation/ParityHistory.lean) identifies the conditional mean before and after coverage. |
| Sharp read costs | [Completion](../CRT/Algebraic/Observation/Completion.lean) charges each completion through stopped variation. [ExpectedReads](../CRT/Algebraic/Observation/ExpectedReads.lean) solves the fine lottery for any nonnegative allowance and the deterministic one-read case. [CodedSensor](../CRT/Algebraic/Observation/CodedSensor.lean) prices rounding and fractional reads. |
| Purchase at five | [TiltDecision](../CRT/Algebraic/Observation/TiltDecision.lean) gives all optimal purchases under either policy for at least two signs, the exact six-sign switch [`Tilt.switch`](../CRT/Algebraic/Observation/TiltDecision.lean#L95), the tie and the fixed-reader control. The Python optimization is independent. |

```lean
import CRT.Algebraic.Observation.TiltDecision
open Incidence.Transcript Incidence.Transcript.Parity
#check Law.Stream.martingale
#check Law.Stream.isometry
#check Law.Stream.stopped
#check Tree.cost
#check Tree.accounting
#check Tilt.lotteryPrice
#check Tilt.codedPrice
#check Tilt.decision
example (p : Purchase) :
    Tilt.optimal ⟨7/17, by norm_num, by norm_num⟩ 6 .lottery p ↔
      p = .noisy ∨ p = .raw := by
  norm_num [Tilt.switch]
example (p : Purchase) :
    Tilt.optimal ⟨5/11, by norm_num, by norm_num⟩ 6 .fixed p ↔ p = .noisy :=
  Tilt.withoutSeed p
example : Tilt.gain ⟨5/11, by norm_num, by norm_num⟩ = 1/8 := by
  norm_num [Tilt.gain, Tilt.rho]
```

## Changing the observer

[Mixed restriction and wire prices](../../docs/mathematics/incidence/observer-sharing.md#what-does-changing-the-observer-cost) · [Exact replay](../../docs/mathematics/incidence/observer-check.py)

| Claim | Verification scope |
| --- | --- |
| Composition and normal ambiguity | Lean [ObserverChange](../CRT/Algebraic/Observation/ObserverChange.lean) `Jet.change_assoc`, `normalChange`, `normalClass`, `flatten`, `mixedObstruction`. Apply the criterion to the difference of two symmetric coefficients. Formal inverses, geometric transport and the mixed example are on paper. |
| Finite actions | Lean [ObserverSymmetry](../CRT/Algebraic/Observation/ObserverSymmetry.lean) `symmetricExtension` averages a linear splitting. Residual representation decomposition on paper. |
| Which tests suffice? | Lean [Transcript](../CRT/Algebraic/Observation/Transcript.lean) `factor`, `thresholds`, `sumPurchase` and `transport`. Each conversion supplies one shared tuple. Atlas conditions and combined tariffs on paper. |
| Exact separation | Lean [PowerWire](../CRT/Algebraic/Observation/PowerWire.lean) `flatLower`, `separation`, `shearPrice`, `supplyPrice` count shared products with free affine operations on the promised image. [AlignedWire](../CRT/Algebraic/Observation/AlignedWire.lean) `fixedJetPrice` fixes the first three coefficients while proving the unbounded minimum. |
| Noise | Lean [WireNoise](../CRT/Algebraic/Observation/WireNoise.lean) `centred` and `tangentPrice` for coefficients and arbitrary estimators of the tangent signal. Shrinking domains, transported noise and full nonlinear risks on paper. |

```lean
import CRT.Algebraic.Observation.ObserverSymmetry
import CRT.Algebraic.Observation.AlignedWire
#check Incidence.Jet.normalClass
#check Incidence.Jet.symmetricExtension
#check Incidence.Transcript.transport
#check Incidence.Transcript.separation
#check Incidence.Transcript.tangentPrice
#check Incidence.Transcript.fixedJetPrice
```

## Equivariant jet experiments

[Derivation and purchases](../../docs/mathematics/incidence/probe-recovery.md#can-symmetry-replace-a-reverse-step) · [Independent arithmetic](../../docs/mathematics/incidence/phase-check.py)

| Question | Source and status |
| --- | --- |
| What changes under acceleration? | Lean [JetCopies](../CRT/Algebraic/Observation/JetCopies.lean) `Jet.expand` and [JetSeparation](../CRT/Algebraic/Observation/JetSeparation.lean) `Jet.normal` for polynomials. Taylor expansion and reparametrisation on paper. |
| Can we cancel a span? | Lean `Jet.separate`, `Jet.projected`, `Jet.characters`, `Jet.product` and `Jet.copies`. The projected risk assumes arbitrary additive nuisance. The symmetric-square character formula, metric interpretation and placement examples are on paper. |
| Can an arbitrary decoder beat the demodulated row? | Lean [PhaseRisk](../CRT/Algebraic/Observation/PhaseRisk.lean) `Phase.hidden`, `floorBound` and [PhaseFloor](../CRT/Algebraic/Observation/PhaseFloor.lean) `criterion` for the tied family. `relaxedPrice` concerns independent discs. |
| Does buying phases help? | Lean [PhaseOrbit](../CRT/Algebraic/Observation/PhaseOrbit.lean) `equivariant`, `distinct`, `forward`, `moment` and `triple`. Grouping by signed counts and gate costs on paper. |
| Could single-channel lists approach the floor? | Lean [PhaseGap](../CRT/Algebraic/Observation/PhaseGap.lean) `uniformGap` and `oddGap` for a compact family and the real cube. Phase rotation and the numerical 1.01 bound on paper. |

Read `r` as noise radius divided by the square root of the number of readings. The least gain in `Jet.projected` refers to the composed map.

```lean
import CRT.Algebraic.Observation.JetCopies
import CRT.Algebraic.Observation.PhaseOrbit
open Incidence
#check Jet.copies
#check Jet.projected
#check Phase.criterion
#check Phase.forward
#check Phase.oddGap
```

## Finite network design

[Price of curvature](../../docs/mathematics/incidence/witness-coefficient-tangents.md#what-does-unknown-curvature-cost) · [Rational replay](../../docs/mathematics/incidence/curvature.js)

[SignedCounts](../CRT/Algebraic/Observation/SignedCounts.lean) turns one feasible tuple per sign pattern into a bound for arbitrary fixed lists. [Stationary](../CRT/Algebraic/Observation/Stationary.lean) isolates matches and charges residual curvature. [EightSigns](../CRT/Algebraic/Observation/EightSigns.lean) excludes three or more high readings above a sufficient cap. [EightPrices](../CRT/Algebraic/Observation/EightPrices.lean) proves both root brackets, displacement and count bounds. [EightOptimum](../CRT/Algebraic/Observation/EightOptimum.lean) gives the rows and unrestricted comparison. Use `common` for simultaneous realization. The sharper switch and intermediate row are paper results.

```lean
import CRT.Algebraic.Observation.EightOptimum
open Incidence.ProductWitnessTangent.Experiment.IntegerRisk
#check certificate
#check Stationary.upper
#check Eight.smallCap
#check Eight.comparison
```

[Integer design](../../docs/mathematics/incidence/witness-coefficient-tangents.md#when-should-the-sample-locations-move) · [Root brackets and controls](../../docs/mathematics/incidence/integer-step.js)

[IntegerRisk](../CRT/Algebraic/Observation/IntegerRisk.lean) gives `common`, `hidden`, `row` and `countBound` for the quadratic path at horizon one. [SixQueries](../CRT/Algebraic/Observation/SixQueries.lean) checks physical displacements and separates the moved rule from every rule on the fractional sites. [SixOptimum](../CRT/Algebraic/Observation/SixOptimum.lean) constructs a real root and identifies the least guarantee over all fixed six-query lists and arbitrary decoders. Inspect `Match` for the risk bracket, `Guarantees` for the squared noise convention and `globalLower` for the unrestricted list quantifier. The general adjacent-count criterion, cap transitions and rounding rate are paper results.

```lean
import CRT.Algebraic.Observation.SixOptimum
open Incidence.ProductWitnessTangent.Experiment.IntegerRisk
#check Six.physical
#check Six.strictGain
#check Six.globalOptimum
```

[Bounded slot design](../../docs/mathematics/incidence/witness-coefficient-tangents.md#what-if-the-moving-slots-are-bounded) · [Exact replay](../../docs/mathematics/incidence/bounded-step.js)

[BallRecovery](../CRT/Algebraic/Observation/BallRecovery.lean) treats a linear target on a complex unit ball with noise included in the domain. [SlotSchedule](../CRT/Algebraic/Observation/SlotSchedule.lean) applies the result to all five independently scaled coefficients. Use `unit_iff` for the joint noise convention and `common` for realization by one path. [BoundedStep](../CRT/Algebraic/Observation/BoundedStep.lean) specializes the mixed gate response and compares all pairs of legal queries on the quadratic path without affine drift. The two-reading theorem uses horizon one and squared noise budget 32 times the square of R. The general spatial design and multistep comparisons are paper proofs.

```lean
import CRT.Algebraic.Observation.BallRecovery
import CRT.Algebraic.Observation.BoundedStep
import CRT.Algebraic.Observation.SlotSchedule
#check Incidence.ProductWitnessTangent.Experiment.Schedule.optimum
#check Incidence.BallRecovery.minimax
#check Incidence.ProductWitnessTangent.Experiment.Capped.optimum
```

[Worked decision](../../docs/mathematics/incidence/witness-coefficient-tangents.md#how-far-should-the-network-move) · [Replay](../../docs/mathematics/incidence/finite-step.py)

`import CRT.Algebraic.Observation.StepRisk` for `Incidence.Design.centred`. Fix a positive step t and a finite list of real locations whose squared quadratic distance D from the affine span is positive. The two readings have opposite signals and affine nuisance, an arbitrary common offset, coefficient drift of magnitude at most Ct² and a single Euclidean error budget δ across both readings. For nonnegative C and δ the least worst-case coefficient error is `Ct² + δ / (√2 · t · √D)`. This prices a supplied step. The worked choice of step above is a paper argument with a separate Python replay. This theorem does not optimize the step.

- [Incidence.Design.triple, midpoint, ceiling and balanced](../CRT/Algebraic/Observation/Placement.lean) bound the distance. [gaps](../CRT/Algebraic/Observation/TripleGap.lean) gives the exact unequal-gap formula.
- [residual, minimax, one_sided, optimal, invisible, centred, ambiguous and signed_cap](../CRT/Algebraic/Observation/StepRisk.lean) use raw Euclidean noise. The variable shift in Safe is measured in slope units.
- [Incidence.ProductWitnessTangent.Experiment.realize, mixed, square, collision, positive_realization and odd_realization](../CRT/Algebraic/Observation/FinitePath.lean) specialize the two-gate paths and realize the lower-bound observations.

## Importing weighted repair

[WeightedRepair](../CRT/Algebraic/Affine/WeightedRepair.lean) suffices for the attaining potential. Add [CycleMatching](../CRT/Algebraic/Affine/CycleMatching.lean) for `graph_connecting_total`. The former [WeightedCycle](../CRT/Algebraic/Affine/WeightedCycle.lean) route also brings in the worked examples.

```lean
import CRT.Algebraic.Affine.WeightedRepair
open Incidence.AffineGraph.Cycle
example {n : ℕ} (l e : Edges n ℝ) (hl : ∀ i, 0 < l i) :
    ∃ u : Vertices n ℝ, e - (graph n).deltaOver u = weightedMean l e • l :=
  weighted_potential l e hl
#check repairInf_eq
```

## Cyclic storage sections

[Construction, work and replay](../../docs/mathematics/incidence/feedback.md#what-if-the-roots-overlap-in-a-cycle)

- [Bags.optimal and impossible](../CRT/Representations/Feedback/BagSolve.lean) transfer TreeSolve through certified local products. [BagWork](../CRT/Representations/Feedback/BagWork.lean) bounds preparations, generated rows and pair scans.
- [ChargedRunner.Cache.bought, declined and samePrice](../CRT/Representations/Feedback/CyclicSection.lean) transfer the original permitted bill and refusal.
- [RingFan.linear](../CRT/Representations/Feedback/RingMarket.lean) and [classification, odd and untwisted](../CRT/Representations/Feedback/RingParity.lean) apply to every ring size from three.

[Choose a solver](../../docs/mathematics/incidence/feedback.md#which-section-solver-fits) · [Automatic recognition](../CRT/Representations/Feedback/AutoSection.lean) · [Selected purchase](../CRT/Representations/Feedback/PlannedPurchase.lean) · [Tariff crossover](../CRT/Representations/Feedback/StopPayoff.lean)

## Minimum storage sections

[Construction and work model](../../docs/mathematics/incidence/feedback.md#how-do-we-buy-one-coherent-section) · [Executable oracle](../../docs/mathematics/incidence/join-check.py)

- [Join.sound, complete, optimum, failure and work](../CRT/Representations/Feedback/TreeSolve.lean) certify conditional minima and scan counts. [Join.saving](../CRT/Representations/Feedback/Separator.lean) refines the ordered traces.
- [ChargedRunner.reach_iff, compatible_iff and lookup_eq](../CRT/Representations/Feedback/FiniteOrbit.lean) feed [bridge, faithful, accounting, image_bill, purchased and refused](../CRT/Representations/Feedback/SectionSolve.lean).
- [Colour, star and fan controls](../CRT/Representations/Feedback/JoinControls.lean) can be run in Lean.

```lean
import CRT.Representations.Feedback.JoinControls
open Incidence.Join Incidence.Join.Controls
#eval outcome
#eval wrong
#eval (run binary (fan 3)).2
#check Incidence.ChargedRunner.purchased
```

## Repeated tariff queries

[Decision rule and native observations](../../docs/mathematics/incidence/feedback.md#when-does-tree-selection-pay-for-itself)

- [Join.stable](../CRT/Representations/Feedback/TariffScan.lean) preserves visible boundaries and actual tests. [HiddenRoot.differs](../CRT/Representations/Feedback/HiddenRoot.lean) shows why visibility matters.
- [ChargedRunner.prepareStage and sameScans](../CRT/Representations/Feedback/TariffStage.lean) feed [stagedPrice and stagedWinner](../CRT/Representations/Feedback/TariffResult.lean). [SharedPath.switchColour](../CRT/Representations/Feedback/TariffChange.lean) changes every output.
- [Prim.audit_eq](../CRT/Representations/Feedback/MatrixReads.lean) counts planning comparisons. [consumed, amortise and cumulative](../CRT/Representations/Feedback/TariffWork.lean) separate readback and repeated costs. [Stop.Budget.crossover](../CRT/Representations/Feedback/StopPayoff.lean) gives a two-counter threshold.

## Optimal sufficient trees

[Reader example, hypotheses and work ledger](../../docs/mathematics/incidence/feedback.md#which-sufficient-tree-has-the-cheapest-pair-budget)

- [Prim.exchange](../CRT/Representations/Feedback/CutExchange.lean) and [optimal](../CRT/Representations/Feedback/Prim.lean) compare every spanning schedule. [comparePlan and selected](../CRT/Representations/Feedback/SelectTree.lean) minimise deficit and, on success, the [pair budget](../CRT/Representations/Feedback/PairBudget.lean).
- [Cache.evaluated](../CRT/Representations/Feedback/RowRun.lean) preserves exact traces and counts through row preparation. [planned, unsupported, refusal, winnerPlanned and priceBags](../CRT/Representations/Feedback/PlannedPurchase.lean) transfer to the original charged market.
- [passes and attained](../CRT/Representations/Feedback/PlanWork.lean) bound planning rounds and certify unpruned runs. [stable and reuse](../CRT/Representations/Feedback/Replan.lean) give conditions for keeping a plan.
- [Stop.Budget.rivals, saving and unbounded](../CRT/Representations/Feedback/ScanGap.lean) compare the implemented ear path to optimal actual scans on the common-stop family.

## Automatic tree discovery

[Method, ledger and replay](../../docs/mathematics/incidence/feedback.md#can-the-base-runner-find-its-own-tree)

- [Ears.exchange](../CRT/Representations/Feedback/EarExchange.lean) and [decision, obstruction](../CRT/Representations/Feedback/EarDecision.lean) justify any ear choice and stuck trace. [widthOne](../CRT/Representations/Feedback/TreeLayout.lean) relates success to valid layouts on nonempty labels.
- [ChargedRunner.discovery, recognises](../CRT/Representations/Feedback/Discover.lean) and [incidenceBudget, purchaseScans](../CRT/Representations/Feedback/DiscoveryWork.lean) cover the computed traversal. [automatic, noTree, noSection, cheapest and compareAutomatic](../CRT/Representations/Feedback/AutoSection.lean) expose the outcomes.
- [Weight.deficit, tight and maximum](../CRT/Representations/Feedback/TreeWeight.lean) certify the intersection-weight test.
- [SharedPath.forecast, returned and win](../CRT/Representations/Feedback/PathPurchase.lean) contrast with [RingFan.feasibleRejection](../CRT/Representations/Feedback/RingRefusal.lean).

## Sparse overlap supports

[Proof and cost guide](../../docs/mathematics/incidence/feedback.md#which-overlap-tests-can-we-drop) · [Replay](../../docs/mathematics/incidence/support-check.py)

- [Support and propagatePins](../CRT/Representations/Feedback/FibreSupport.lean) give the criterion. [universal and obstruction](../CRT/Representations/Feedback/SplitLift.lean) prove sharpness. [exact_iff](../CRT/Representations/Feedback/ExactTree.lean) treats a fixed tree without extra links.
- [Sparse.feasible, bought, declined and samePrice](../CRT/Representations/Feedback/SparseCache.lean) transfer the existing solver. [construct, constructed, occurrences, check_iff and bank_calls](../CRT/Representations/Feedback/OwnerStars.lean) handle graph and cache preparation. [filter_bound](../CRT/Representations/Feedback/LinkWork.lean) counts list adjacency comparisons.
- [helly and dense](../CRT/Representations/Feedback/CliqueBag.lean) force a common bag. [Stop.mandatory, separation, equivalent and built](../CRT/Representations/Feedback/StopWidth.lean) compare actual products on the charged family.

```lean
import CRT.Representations.Feedback.StopWidth
open Incidence Incidence.ChargedRunner.Cache
#eval (Stop.base 1).checkCuts some Stop.star
#eval (buy (Stop.lift 1) (Stop.market 1) (Stop.ids 1) Stop.star (Stop.layout 1)).map Prod.snd
#check Incidence.Stop.mandatory
```
