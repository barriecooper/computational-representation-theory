# Quantitative observable-preserving transformations

An equation can specify an output even when it gives no explicit recipe for computing it. For example, on a regular branch of $y=x+y^2$, differentiation gives $y'=1/(1-2y)$. Introduce $R=1/(1-2y)$. Then $y'=R$ and $R'=2R^3$ are polynomial equations for the enlarged state. This rewriting makes polynomial tools available while keeping $y$ as the readout. It depends on $1-2y\ne0$, so the change of presentation has a domain and a cost of its own. [Reviewed implicit-curve example](regular-implicit-differential-presentations.md)

For fixed square polynomial residuals the reciprocal determinant coordinate gives a polynomial ambient field with checked defect identities, evaluated consistency and degree bounds under the stated unit and consistency hypotheses. Ordered blocks trade auxiliary coordinates against degree. The local analytic correspondence for regular implicit germs is a reviewed mathematical argument. [Checked lifts](../../../lean/statements/transformations.md#algebraic-polynomial-lifts) · [Ordered blocks](../../../lean/statements/transformations.md#ordered-block-polynomial-lifts) · [Regular implicit lifts](regular-implicit-differential-presentations.md)

For a fixed independent-pair partition on the common determinant-unit open, the fibre equivalence retains the pair values and selected evaluated chain maps compare the differential complexes. The $4n$ tally covers two reconstruction schedules with supplied determinants and reciprocals. Preparation, inversion and differential application have separate accounts. In the specialization controls a redundant row changes the cokernel while preserving solutions, and a reciprocal-required lift fails at zero while its square reading extends. [Fibre equivalence](../../../lean/Incidence/PartitionWitness.lean#L23) · [Reconstruction charge](../../../lean/Incidence/PartitionWitness.lean#L133) · [Specialization](specialization-certification.md) · [Prior work](relative-jacobian-complexes.md#m4-source-comparisons-and-readiness)


## In this folder

[Implicit differential lifts](regular-implicit-differential-presentations.md) · [Block construction](block-differential-lifts.md) · [Reciprocal certificates](reciprocal-partition-certification.md) · [Specialization controls](specialization-certification.md) · [Checked lift source](../../../lean/Incidence/PolynomialLift.lean) · [Lean statements](../../../lean/statements/transformations.md)

[Mathematics](../README.md) · [Repository home](../../../README.md)
