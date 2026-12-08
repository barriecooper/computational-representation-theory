# From presentations to observable extension

Split the [shared square](../../../README.md#start-with-a-shared-square) into two equations joined along $u$. A left assignment over input $2$ can glue to a right assignment over $u=4$, giving output $16$. A right assignment over $u=5$ cannot glue, even if another presentation gives the same final output. With unit gate weights and zero vertex weights the glued circuit costs two, since the common wire has zero cost.

Repeating this construction $n$ times gives $n$ stored squaring gates. In the checked unfolding, each reference to a shared operand becomes a separate subtree, giving exactly $2^n-1$ operation occurrences. The cost contrast is for unfolding this circuit. [Stored gates](../../../lean/Incidence/OperandDAGExamples.lean#L40) · [Unfolded count](../../../lean/Incidence/OperandDAGExamples.lean#L104)

In a finite typed presentation an occurrence has ordered ports, and an assignment includes a witness for each occurrence. Gluing along an interface identifies compatible pairs of assignments, so compatibility is tested on witnesses as well as vertex values. In a fixed type-valued model this comparison is natural in maps of spans. The exact weighted charge is the sum of the two presentation costs less the interface cost when the right leg in the theorem is injective on both vertices and occurrences. [Assignment comparison](../../../lean/Incidence/Pushout.lean#L116) · [Cost identity](../../../lean/Incidence/Cost.lean#L134) · [Checked gluing and transport](../../../lean/statements/incidence.md#compositional-representation-and-charged-gluing)

For a section of a boundary span the input is fixed and the readout is evaluated on the chosen witness. Compatible holomorphic sections glue over open covers. On the punctured plane, local logarithm lifts all read out the identity by exponentiation. Integrating the derivative of a hypothetical global lift around the unit circle gives the obstruction. A different presentation, the identity wire, realizes the same observable globally. General fibred extension and sheafification are research directions supported by prose. [Global obstruction](../../../lean/Incidence/HolomorphicSections.lean#L107) · [Section and cost statements](../../../lean/statements/incidence.md#sections-and-intrinsic-localglobal-cost) · [Folding and sections](folding-and-sections.md)


## In this folder

[Presentations and pushouts](presentations-and-gluing.md) · [Folding and sections](folding-and-sections.md) · [Quantitative composition](quantitative-composition.md) · [Deformation and obstruction](deformation-and-obstruction.md) · [Witness coefficient tangents](witness-coefficient-tangents.md) · [Register quivers](register-quiver-transfer.md) · [Diamond invariants](diamond-quiver-invariants.md) · [Affine interface obstructions](affine-interface.md) · [Checked pushout examples](../../../lean/Incidence/PushoutExamples.lean) · [Lean statements](../../../lean/statements/incidence.md)
- [Polynomial diamond and base change](diamond-specialization.md)
- [Diamond projective columns and quotient homology](diamond-column-homology.md)
- [Polynomial replay and coherent copy transport](replay-and-fold-transport.md)
- [Joint replay and relative obstructions](joint-replay-obstructions.md)

[Mathematics](../README.md) · [Repository home](../../../README.md)
