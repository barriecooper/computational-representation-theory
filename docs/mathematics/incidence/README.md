# From presentations to observable extension

Split the [shared square](../../../README.md#start-with-a-shared-square) into two equations joined along $u$. A left assignment over input $2$ can glue to a right assignment over $u=4$, giving output $16$. A right assignment over $u=5$ cannot glue, even if another presentation gives the same final output. With unit gate weights and zero vertex weights the glued circuit costs two, since the common wire has zero cost.

Repeating this construction $n$ times gives $n$ stored squaring gates. In the checked unfolding, each reference to a shared operand becomes a separate subtree, giving exactly $2^n-1$ operation occurrences. The cost contrast is for unfolding this circuit. [Stored gates](../../../lean/Incidence/OperandDAGExamples.lean#L40) · [Unfolded count](../../../lean/Incidence/OperandDAGExamples.lean#L104)

In a finite typed presentation an occurrence has ordered ports, and an assignment includes a witness for each occurrence. Gluing along an interface identifies compatible pairs of assignments, so compatibility is tested on witnesses as well as vertex values. In a fixed type-valued model this comparison is natural in maps of spans. The exact weighted charge is the sum of the two presentation costs less the interface cost when the right leg in the theorem is injective on both vertices and occurrences. [Assignment comparison](../../../lean/Incidence/Pushout.lean#L116) · [Cost identity](../../../lean/Incidence/Cost.lean#L134) · [Checked gluing and transport](../../../lean/statements/incidence.md#compositional-representation-and-charged-gluing)

For a section of a boundary span the input is fixed and the readout is evaluated on the chosen witness. Compatible holomorphic sections glue over open covers. On the punctured plane, local logarithm lifts all read out the identity by exponentiation. Integrating the derivative of a hypothetical global lift around the unit circle gives the obstruction. A different presentation, the identity wire, realizes the same observable globally. General fibred extension and sheafification are research directions supported by prose. [Global obstruction](../../../lean/Incidence/HolomorphicSections.lean#L123) · [Section and cost statements](../../../lean/statements/incidence.md#sections-and-intrinsic-localglobal-cost) · [Folding and sections](folding-and-sections.md)


## Gluing, folding and maximal extensions

The domain order for a fixed logarithm witness can have incomparable maximal proper domains. For two-gate MEL witnesses for a power of degree greater than four, the connected-domain classification ties admissibility to the existence of a holomorphic coordinate logarithm. The rotated slit examples are checked. In this model the power observable itself still extends to the punctured plane using shared multiplication gates. The exterior transfer and general nonstraight cuts retain their paper scope. [Maximal MEL domains and evidence](../eml/maximal-mel-domains.md#maximal-specified-extensions-and-maximal-two-gate-domains) · [Lean slit maximality](../../../lean/Incidence/MELMaximalDomains.lean#L211)

[Presentations and pushouts](presentations-and-gluing.md) · [Folding and sections](folding-and-sections.md) · [Quantitative composition](quantitative-composition.md) · [Replay and coherent copy transport](replay-and-fold-transport.md) · [Affine interface obstructions](affine-interface.md) · [Pushout examples](../../../lean/Incidence/PushoutExamples.lean)

## Projective geometry and graded transport

The two affine charts of the plane blow-up and the weighted sign-quotient comparison give explicit changes of coordinates and exact product tariffs for their supplied projections. Filtered readout spans and graded supports track which polynomial outputs remain attainable under the transitions. The powered transverse chart has injective substitution but a singular input Jacobian on the exceptional axis for exponent greater than one. Its checked transverse lift quotient is a truncated jet with polynomial coefficients in the chart direction. Across the two charts the tangent obstruction classes have zero polynomial compatibility kernel and a finite Laurent overlap quotient. [Weighted charts](weighted-chart-product-cost.md) · [Power charts and obstruction quotients](joint-replay-obstructions.md) · [Lean lift criterion](../../../lean/Incidence/ProductWitnessRamification.lean#L81)

[Powered chart tangent gluing and Čech quotient](powered-chart-obstruction-gluing.md) · [Projective cancellation](projective-product-cancellation.md) · [Blow-up and sign quotient](blowup-product-transport.md) · [Filtered product spans](filtered-product-spans.md) · [Semantic overlap and graded support](semantic-overlap-and-graded-support.md)

## Coefficient deformation and quiver representations

Two minimum-cost two-product programs with the same nonzero output tuple have equal readout spans and different first-order coefficient images. At their marked coefficient points the square and mixed witnesses have differential ranks 13 and 14, with kernel dimensions 11 and 10. The checked declarations `binaryWitness_rank` and `binaryWitness_kernel_finrank` concern actual coefficient variation, with product instructions as the witness cost. They can distinguish transformations preserving the coefficient complexes even though the observables agree. The linearized register quiver alone agrees on the pair. [Minimal programs and precise statements](witness-coefficient-tangents.md#two-minimal-programs-with-nonzero-outputs) · [Lean rank calculation](../../../lean/Incidence/ProductWitnessMinimalRanks.lean#L328) · [Register path transfer](register-quiver-transfer.md) · [Joint replay](joint-replay-obstructions.md)

### Exceptional quotient homology

For the marked four-product diamond, extending the source resolution along the exceptional quotient kills the relation map and leaves the sink column as nonzero degree-two homology of the extended complex. Lean checks this concrete scalar-extension comparison in `extended_degree_two` and the adjacent statements. The separate Hom, Tor, Ext and Koszul comparisons have the scope recorded in the source note, including which identifications are on paper. [Scalar extension, source and verification](diamond-column-homology.md#scalar-extension-across-the-exceptional-quotient) · [Lean degree-two statement](../../../lean/Incidence/DiamondQuotientHomology.lean#L191)

[Deformation and obstruction](deformation-and-obstruction.md) · [Diamond invariants](diamond-quiver-invariants.md) · [Diamond specialization](diamond-specialization.md) · [Lean statements](../../../lean/statements/incidence.md)

[Mathematics](../README.md) · [Repository home](../../../README.md)
