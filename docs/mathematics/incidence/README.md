# From presentations to observable extension

This topic studies typed constraints, how their solutions combine and when a specified solution extends. The [shared square in the introduction](../introduction.md#what-must-agree-when-computations-meet) gives the concrete gluing example.

[Where should we install the third sensor?](grounded-recovery.md) Predict the effect of changing one resistance and test what survives elimination of a shared state.

[Can we forget a vertex and still advance the heat?](heat-atlas.md) Test a static reduction against later temperatures and find the job mix that pays for a schedule table.

[Which geometry sets the price of a read?](mesh-access.md) Compare two meshes with the same inward depth. Decide whether sixteen starts suffice and follow the bits to the sampled address.

[When does the route matter?](transport.md) Decide which messages can survive every update and how many correction channels an affordable observation forces.

[Does it pay to follow a moving dependency?](moving-frame.md) Transport compatible choices across incidence covers. For one predecessor per site, count which charges survive renaming. For the open shift, find how much moving access the budget forces.

[When should we pay to learn where to look?](causal-refinement.md) Separate estimation from query allocation and check a purchase under changes of law.

[What does randomness cost?](fair-bits.md) Compare a uniform tape with early stopping. Decide when paying for random bits changes which reader wins.

[Can energy change which sensor to buy?](stopped-risk.md) [Try the live experiment](https://barriecooper.github.io/computational-representation-theory/Sensors.html) at the revision shown there. Keep prices fixed and change the probability of disagreement. Compare stopping after one read with buying a chance to finish a scan.

[When should we buy less information?](conditional-risk.md) Compare a noisy bit with the complete data. Find the budget at which reading both becomes the unique best purchase.

[When can we throw part of a wire away?](wire-quotients.md) Test every scalar context by compressing the wires. Compare installing a new probe with moving a hidden direction through a deformation.

[What do probes recover?](probe-reconstruction.md) Choose a question about reconstruction, sharing, coupling or calibration.

[Can redesign replace tighter calibration?](near-silent-directions.md#can-redesign-replace-tighter-calibration) Follow the obstruction from one kernel vector to every three-product completion. Test the certificate on a different sensor choice.

[Which near-silent directions are safe?](near-silent-directions.md#which-near-silent-directions-are-safe) Compare a selected plane, a spectral band and every small response. Test a four-wire purchase from noisy measurements.

[When does an optimal coupling buy a program?](monitor-coupling.md#when-does-an-optimal-coupling-buy-a-program) Pair singular directions to price every Schatten norm. Test whether an inexpensive plane can be the kernel of a bank on the available wires.

[Where does instability go when we save products?](monitor-coupling.md#where-does-instability-go-when-we-save-products) Compare two sensor limits on a marked binary network. A perfectly centered interaction can still overload a raw channel.

[How much leakage can sharing tolerate?](observer-sharing.md#how-much-leakage-can-sharing-tolerate) Use sixty scalar readings to decide whether one product suffices, and see what changes when the shared quadratic is only approximately zero.

[Sharing on overlaps](observer-sharing.md#what-must-cross-an-overlap) explains why changing one private probe doubles the bill and how to calculate the price of a whole family.

[Relative Hodge comparison](relative-hodge.md) predicts the additional harmonic modes and squared error created by graph contraction and parameter sharing.

[Counting summands](summands.md) recovers repeated diamonds from arrow equations and separates common-section repairs by ordered pairs of endpoint summands.

## Sharing and gluing

[Signed gluing of port rows](port-rows.md) characterizes linear combinations of ordered substitutions on join trees and tests why shared operands must be compared jointly.

[Interface defects](interface-defect.md) explain when local lifts survive several matching tests, which splittings respect signal actions and when weighted minima add.

[Which features depend on rank?](operand-incidence.md) compares unrestricted incidence, ordered paths, semantic transport, optimal once-only storage and weighted compression.

Repeating the shared squaring construction $n$ times gives $n$ stored squaring gates. In the checked unfolding, each reference to a shared operand becomes a separate subtree, giving exactly $2^n-1$ operation occurrences. The cost contrast is for unfolding this circuit. [Stored gates](../../../lean/CRT/Examples/Representations/Unfolding/OperandDAGExamples.lean#L40) · [Unfolded count](../../../lean/CRT/Examples/Representations/Unfolding/OperandDAGExamples.lean#L104)

In a finite typed presentation an occurrence has ordered ports, and an assignment includes a witness for each occurrence. Gluing along an interface identifies compatible pairs of assignments, so compatibility is tested on witnesses as well as vertex values. In a fixed type-valued model this comparison is natural in maps of spans. The exact weighted charge is the sum of the two presentation costs less the interface cost when the right leg in the theorem is injective on both vertices and occurrences. [Assignment comparison](../../../lean/CRT/Foundations/Presentations/Pushout.lean#L124) · [Cost identity](../../../lean/CRT/Foundations/Presentations/Cost.lean#L143) · [Checked gluing and transport](../../../lean/statements/incidence.md#compositional-representation-and-charged-gluing)

For a section of a boundary span the input is fixed and the readout is evaluated on the chosen witness. Compatible holomorphic sections glue over open covers. On the punctured plane, local logarithm lifts all read out the identity by exponentiation. Integrating the derivative of a hypothetical global lift around the unit circle gives the obstruction. A different presentation, the identity wire, realizes the same observable globally. General fibred extension and sheafification are research directions supported by prose. [Global obstruction](../../../lean/CRT/Analytic/Sections/Results/PuncturedLog.lean#L58) · [Section and cost statements](../../../lean/statements/incidence.md#sections-and-intrinsic-localglobal-cost) · [Folding and sections](folding-and-sections.md)


## Feedback and dynamics

A simultaneous closure imposes agreement on two interface restrictions. A delayed block instead uses a supplied initial state and produces a successor state at each tick. The Boolean negation gate has no simultaneous closed assignment and has a period-two delayed trajectory. The checked interface-path criterion explains when gluing preserves acyclicity, and matrix powers describe finite affine response. The formal resolvent recovers the ranked coefficient readout, while the singular fibre theorems distinguish solvability from uniqueness of the observable. Quadratic feedback gives actual local branches whose state witnesses fail to glue on the punctured plane while their squared-displacement readout is global. [Relational feedback and finite dynamics](feedback.md)

## Gluing, folding and maximal extensions

The domain order for a fixed logarithm witness can have incomparable maximal proper domains. For two-gate multiplication–exponential–logarithm witnesses for a power of degree greater than four, the connected-domain classification ties admissibility to the existence of a holomorphic coordinate logarithm. The rotated slit examples are checked. In this model the power observable itself still extends to the punctured plane using shared multiplication gates. The exterior transfer and general nonstraight cuts retain their paper scope. [Maximal MEL domains and evidence](../eml/maximal-mel-domains.md#maximal-specified-extensions-and-maximal-two-gate-domains) · [Lean slit maximality](../../../lean/CRT/Analytic/MEL/MaximalDomains.lean#L214)

[Presentations and pushouts](presentations-and-gluing.md) · [Folding and sections](folding-and-sections.md) · [Quantitative composition](quantitative-composition.md) · [Replay and coherent copy transport](replay-and-fold-transport.md) · [Affine interface obstructions](affine-interface.md) · [Pushout examples](../../../lean/CRT/Examples/Foundations/Presentations/PushoutExamples.lean)

### From matching to best approximation

If exact matching fails, [harmonic representatives](folding-and-sections.md#finite-dimensional-hodge-and-schur-comparisons) minimize residual energy. [Choosing among local programs](folding-and-sections.md#computational-atlases-and-charged-dispatch) adds validation and selection costs.

## Projective geometry and graded transport

The two affine charts of the plane blow-up and the weighted sign-quotient comparison give explicit changes of coordinates and exact product tariffs for their supplied projections. Filtered readout spans and graded supports track which polynomial outputs remain attainable under the transitions. The powered transverse chart has injective substitution but a singular input Jacobian on the exceptional axis for exponent greater than one. Its checked transverse lift quotient is a truncated jet with polynomial coefficients in the chart direction. Across the two charts the tangent obstruction classes have zero polynomial compatibility kernel and a finite Laurent overlap quotient. [Weighted charts](weighted-chart-product-cost.md) · [Power charts and obstruction quotients](joint-replay-obstructions.md) · [Lean lift criterion](../../../lean/CRT/Algebraic/Deformation/Ramification.lean#L81)

[Powered chart tangent gluing and Čech quotient](powered-chart-obstruction-gluing.md) · [Projective cancellation](projective-product-cancellation.md) · [Blow-up and sign quotient](blowup-product-transport.md) · [Filtered product spans](filtered-product-spans.md) · [Semantic overlap and graded support](semantic-overlap-and-graded-support.md)

## Coefficient deformation and quiver representations

Two minimum-cost two-product programs with the same nonzero output tuple have equal readout spans and different first-order coefficient images. At their marked coefficient points the square and mixed witnesses have differential ranks 13 and 14, with kernel dimensions 11 and 10. The checked declarations `binaryWitness_rank` and `binaryWitness_kernel_finrank` concern actual coefficient variation, with product instructions as the witness cost. They can distinguish transformations preserving the coefficient complexes even though the observables agree. The linearized register quiver alone agrees on the pair. [Minimal programs and precise statements](witness-coefficient-tangents.md#two-minimal-programs-with-nonzero-outputs) · [Lean rank calculation](../../../lean/CRT/Algebraic/Deformation/Results/MinimalRanks.lean#L328) · [Register path transfer](register-quiver-transfer.md) · [Joint replay](joint-replay-obstructions.md)

[Sharing one observer](observer-sharing.md#which-local-observers-can-share-one-program) gives the exact price of a moving window, a tuple of local corrections and a test for when independent charts can share every multiplication.

[Changing the observer](observer-sharing.md#what-does-changing-the-observer-cost) classifies quadratic information and prices the difference between reading a power and manufacturing it.

[Buying a forward orbit](probe-recovery.md#can-symmetry-replace-a-reverse-step) compares equal scalar budgets, including an odd budget where a single signed channel falls short.

[Buying eight readings](witness-coefficient-tangents.md#what-does-unknown-curvature-cost) explains when to split the signs, when to pair them and how to [check the switch](curvature.js).

[Spending six noisy observations](witness-coefficient-tangents.md#when-should-the-sample-locations-move) gives a sample list, an exact optimum for a marked path and a test for when rounding fails.

The [bounded-cost coefficient geometry](coefficient-geometry.md) gives the general scalar quadratic exact and border minimum, the gap between exact and limiting costs for separated inputs, and the distinction between a marked derivative and the tangent of the coefficient locus. The [theorem index](../../../lean/statements/incidence.md#framed-lifting-and-coefficient-geometry) names the checked declarations and the [evidence route](../../evidence/README.md#semantic-review-of-three-checked-results) records their hypotheses and controls. [Framed lifting](witness-coefficient-tangents.md#framed-state-equations-and-coefficient-geometry) and [actual chart descent](powered-chart-obstruction-gluing.md#gluing-actual-linearized-lifts) connect the state and readout equations without identifying their obstruction spaces.

### Shared products and approximation

The [length-two multiplication example](../introduction.md#how-cheap-can-a-representation-be) goes beyond separated operands. For arbitrary length, compare the [exact counts](observable-geometry-and-resources.md#truncated-multiplication), [sharp error constant](regular-pencils.md#sharp-full-coefficient-error) and [Fourier limits of optimal programs](regular-pencils.md#limits-of-optimal-programs).

When only cross terms matter, [regular pencils](regular-pencils.md) characterize the smallest budget for two outputs. Tests on [successive polynomial reductions](regular-pencils.md#testing-all-centers) distinguish exact from limiting computations. [Joint actions](regular-pencils.md#the-generated-algebra) and [splitting of module maps](diamond-specialization.md#reflection-detects-splitting) explain why the underlying representation matters.

[Observable geometry and realization resources](observable-geometry-and-resources.md) follows actual program slots into the rank-one output chart, distinguishes the mixed projection and full bilinear cost of $W$, and compares slot-height escape, rational dispatch, signed boundary gluing and parallel diagram specialization.

[Sharp sequential height](observable-geometry-and-resources.md#sharp-sequential-height-from-cubic-residuals), [common factors](observable-geometry-and-resources.md#common-factors-in-compressed-pencils) and [finite jets](diamond-specialization.md#finite-jets-and-multiplicity) distinguish full accuracy, mixed border membership and parameter multiplicity.

### Exceptional quotient homology

For the marked four-product diamond, extending the source resolution along the exceptional quotient kills the relation map and leaves the sink column as nonzero degree-two homology of the extended complex. Lean checks this concrete scalar-extension comparison in `extended_degree_two` and the adjacent statements. The separate Hom, Tor, Ext and Koszul comparisons have the scope recorded in the source note, including which identifications are on paper. [Scalar extension, source and verification](diamond-column-homology.md#scalar-extension-across-the-exceptional-quotient) · [Lean degree-two statement](../../../lean/CRT/Homological/Quivers/Results/Diamond/QuotientHomology.lean#L201)

[Deformation and obstruction](deformation-and-obstruction.md) · [Diamond invariants](diamond-quiver-invariants.md) · [Diamond specialization](diamond-specialization.md) · [Lean statements](../../../lean/statements/incidence.md)

[Mathematics](../README.md) · [Repository home](../../../README.md)
