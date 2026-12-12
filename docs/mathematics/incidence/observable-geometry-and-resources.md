# Observable geometry and realization resources

The geometry depends on the observation and the admissible witnesses. A fixed-budget arithmetic tuple exposes polynomial coefficients. A chart can expose an observable while changing the state equation used to reconstruct it. A boundary relation exposes state and force after eliminating internal variables. The comparisons below use the existing maps in each model. [Issue #266](https://github.com/barriecooper/computational-representation-theory/issues/266) · [Lean statements](../../../lean/statements/incidence.md#observable-geometry-and-realization-resources)

## Marked jets and rank-one output geometry

The actual slot chart evaluates the universal output coefficients at the operand and readout slots. Along a polynomial path of these slots, the polarized path specializes to the polarization of the program at that parameter. Its first coefficient is the polarization of the evaluated program Jacobian on the marked slot direction. The linear observation is the four-evaluation polarization, so for quadratic output it represents twice the quadratic part. For general higher-degree output the resource comparison below first takes the homogeneous degree-two component. [Universal coefficients](../../../lean/CRT/Algebraic/Deformation/Lifting/CoefficientGeometry.lean) · [Observed jet and arc](../../../lean/CRT/Algebraic/Deformation/Lifting/ProgramRankArc.lean)

The one-product path $(x_0+a x_1)^2$ has polarized matrix with rows $(2,2a)$ and $(2a,2a^2)$. The pivot is the constant invertible block $2$. Its Schur complement is exactly zero, giving rank one along the actual admissible arc. Dropping the $2a^2$ correction makes the rank differ from one for every $a\ne 0$. At the marked square, varying arbitrary operand and readout slots gives zero lower-right first coefficient. In these coordinates the lower-right entry is the symmetric normal restriction to the kernel line. On any linear pattern its image is surjective exactly when a pattern direction has nonzero lower-right entry. The complementary diagonal pattern passes this test, and the symmetric off-diagonal pattern fails it. The diagonal direction is excluded from the marked derivative image. The polynomial arc comparison in the earlier checkpoint places the observed marked directions in the fixed-budget equation tangent through their unobserved coefficient arcs. For polynomial rank-one arcs through a diagonal pivot, the determinant equation also forces the complementary first coefficient to vanish when the pivot itself varies. General higher-rank smooth strata and admissible patterns require further comparison. [Rank blocks](../../../lean/CRT/Algebraic/Deformation/RankBlockChart.lean) · [Equation and arc comparisons](witness-coefficient-tangents.md)

## Shared products, mixed coefficients and border escape

At product count $t$, the homogeneous quadratic parts of all readouts lie in the common span of $t$ actual products of operand linear parts. This follows from chronological register semantics and homogeneous multiplication. A product’s constant–quadratic terms propagate existing directions. Its linear–linear term supplies the new generator. This argument allows higher-degree intermediates and cancellation in the readout. Flattening the polarized tuple with outputs as rows gives rank at most $t$. Restricting between disjoint variable blocks recovers the actual mixed coefficients and gives at most $2t$ separated tensor summands with common output weights. In particular the existing separated compiler realizes the extracted tensor with $2t$ product slots. The flattening with one input block as rows and output–other-input pairs as columns has rank at most $2t$. [Program resources](../../../lean/CRT/Algebraic/Deformation/Lifting/JointQuadraticResources.lean) · [Separated compiler and its semantics](coefficient-geometry.md)

For the existing $W$ tensor, the tuple $((x_0+y_0)(x_1+y_1),x_0y_0)$ uses two actual products. Mixed extraction gives $W$, and two observed columns give an identity minor, so every unrestricted program realizing that mixed projection uses at least two products. Its first output also has a pure $x_0x_1$ term. This price is for the projection. The full bilinear tuple has exact minimum three and Euclidean border minimum two even with unrestricted sequential syntax. With two products the two independent outputs would span the two actual quadratic generators. Any vector in this output pencil with a nonzero first-output weight has a nonzero $3\times3$ polarization minor. Every individual product of linear forms has polarization rank at most two, so both generators would lie on the remaining line. The separated compiler supplies the three-product exact witness and the two-product border family. A joint minor excludes budget one on the unrestricted closure. [Projected witness and lower bound](../../../lean/CRT/Algebraic/Deformation/Lifting/JointQuadraticResources.lean) · [Full unrestricted cost](../../../lean/CRT/Algebraic/Deformation/Lifting/FullWResources.lean) · [Separated $W$](../../../lean/CRT/Algebraic/Deformation/Lifting/BilinearTensor.lean)

In a fixed coefficient ambient containing degree two, the output-flattening minors of size $t+1$ vanish throughout the Euclidean closure of the budget-$t$ image in that ambient. The minors use only degree-two coordinates, even when the box discards higher coefficients. In the full coefficient box for budget $t$, every closed slot box has compact image under the actual coefficient map. Consequently a converging budget-$t$ witness sequence towards a nonattained point eventually exceeds every fixed slot-magnitude bound. The same point lies in every closed tail of the natural ceiling of the maximum slot magnitude. The full $W$ gap supplies such a point in the degree-four box at budget two. This height measures complex coefficients under a specified bound. Computing bit lengths or intrinsic time requires an encoding and a different resource comparison. [Quantitative escape](escape-loci.md) · [Fixed-budget source](../../../lean/CRT/Algebraic/Deformation/Lifting/JointQuadraticResources.lean)

## Exact rational dispatch and conditioning

On $D=[0,2]\cap\mathbb Q$, the observable is $x/(1+x)$. On $[1,2]$ the far evaluator solves $x(1+x)s=x^2$, while on $[0,1]$ the near evaluator solves $(1+x)s=x$. Both accept $1$ and the dispatcher uses the far chart there. The boundary $0$ returns the uniquely selected near state, though the original equation there admits every state. Outside $D$ dispatch misses. The original inverse pivot is unbounded for positive inputs approaching zero. Both accepted pivots have reciprocal at most one. For the shifted equation a rational right-hand-side perturbation propagates with factor at most one on all of $D$. [Exact rational checks](../../../lean/CRT/Examples/Complexity/ConditionedAtlas.lean)

The two-chart dispatch charges up to six source operations, including its prefix of tests. It stores four test literals, two evaluator literals and two units of selector metadata under the declared accounting. The singleton shifted presentation has the same dispatch output and charges at most four operations. This control separates improved conditioning relative to the original equation from any efficiency advantage of switching. The model charges exact rational operations uniformly. It leaves rational bit complexity, storage in bits and general selection guarantees open. [Dispatch semantics and charges](../../../lean/CRT/Execution/Atlases/Dispatch.lean)

## Composition of exposed state and force

Each piece uses its own outward force orientation. Gluing shares the interface state and requires opposite forces. The relation laws include associativity, the force-reversing wire and exchange of the external ports with reversal of composition order. For symmetric Schur pieces the relational composition agrees with the actual attainable relation of the joint system. This identifies the witnesses on the interface through the force-balance equation, with no need to select a preferred internal lift. [Shared force equations](../../../lean/CRT/Algebraic/Deformation/Lifting/SharedBoundary.lean) · [Boundary composition](../../../lean/CRT/Algebraic/Deformation/Lifting/BoundaryComposition.lean)

For real linear Lagrangian relations the proof descends the annihilator functional through the difference of interface ports, extends it to the full interface, and uses finite-dimensional Riesz representation there. This establishes self-annihilation of the composition with no extra interface transversality premise. Symmetric exposed force graphs satisfy the hypotheses. With the zero internal block and identity couplings, compatibility is $p+q=0$ and the two forces agree at an arbitrary scalar. The input pair $(1,1)$ fails compatibility. For positive semidefinite assemblies the earlier energy theorem gives an attained effective graph. A compatible staged lift agrees with the joint minimum-norm lift exactly when it lies in the orthogonal complement of the joint kernel. An effective selector, preservation of syntax and cost, and general quantitative norm control for composition need separate bridges. [Singular Schur and selection](../../../lean/CRT/Algebraic/Deformation/Lifting/SingularSchur.lean) · [Selected-state control](../../../lean/CRT/Examples/Foundations/Presentations/SingularSelection.lean)

## Independent defects in parallel diagram actions

The product of two fixed diamond path algebras acts componentwise on two matrix blocks. The polynomial action commutes with evaluation on both blocks. The actual image is algebraically equivalent to the product of the actual images. Along parameter weights $z$ and $z-1$, the two terminal directions disappear at different points, and the resulting complex image has dimension $17$ at $0$ or $1$ and $18$ elsewhere. Over the complex polynomial ring the pair of terminal coordinates lies in the actual image exactly when its components are divisible by $X$ and $X-1$ respectively. The common terminal class has annihilator generated by $X(X-1)$. The calculation uses a disjoint union with independent actions. An interacting shared-vertex diagram and a corresponding homological comparison remain open. [Parallel specialization](../../../lean/CRT/Homological/Quivers/Results/Diamond/ParallelSpecialization.lean) · [Single-diamond specialization](diamond-specialization.md)

## Bounded slot error and shared generators

At a fixed product count, restrict every operand and output coefficient
to magnitude at most the natural number $M$. The actual slot chart
maps this compact, nonempty box to a compact coefficient image.
Its distance from a target in the finite coefficient sup norm is attained.
Feasibility in a closed error ball is equivalent to comparing its radius with
that minimum. Increasing the slot bound can only decrease the error.
At radius zero this tests exact attainment at the specified height.
Euclidean border membership means that every positive tolerance can be
met at some height. At a nonattained border point each fixed height has
positive error, so sufficiently small tolerances force every witness to
exceed that height.

At positive product count every exact coefficient tuple also has
arbitrarily tall witnesses. Reciprocal scaling of the last operands preserves
the registers. If the right operand is zero, varying the left operand
preserves the zero product. Thus an exact tuple has a finite height
with zero error and also belongs to every high-witness tail.
These magnitudes describe complex coefficients. Bit and runtime models
require additional encoding and execution data.

For full $W$, the centered family uses
$h=1/(2M^3)$, the two products of $M(x_0\pm h x_1)$ and
$M(y_0\pm h y_1)$, and readouts $M(G_+-G_-)$ and $Mh(G_++G_-)$.
For integer $M\ge1$ every slot is bounded by $M$. The sole
coefficient discrepancy is $h^2x_1y_1$ in the second output, so the attained
error is positive and at most $1/(4M^6)$. The positive lower bound from
compactness depends on $M$. Its rate remains open.

For a tuple of degree at most two, the quadratic components of all outputs
must lie in the span of a common list of $t$ products of homogeneous linear
forms. Chronological extraction proves necessity even with higher-degree
intermediate expressions. For sufficiency, schedule the supplied products
once and use independent affine readouts. The empty list covers budget
zero and the characterization permits zero factors for padding. Projecting
a tuple to its homogeneous quadratic components preserves realizability at
its original product count. For two independent homogeneous outputs at
budget two, the factor list is a basis of the pencil. Over the complex
numbers this is equivalent to having a basis of quadrics of rank at most two.

Strassen's square slice equation gives a further obstruction on the mixed
observation. With $n$ separated terms and $n$ coordinates per input block,
the slices have form $L D_i R$ with diagonal $D_i$. Adjugate
multiplicativity contracts the exterior factors and leaves commuting
diagonal terms, even when the base slice is singular. The polynomial
identity passes to Euclidean closure. At three unrestricted products,
the mixed compiler gives six separated terms. The target slices
$I_6,E_{12},E_{21}$ fail the equation because the two products of matrix
units differ. Its three flattening ranks are $3,6,6$, within the
previous bounds. Extracting the mixed block continuously from any fixed box
that includes degree two transports the obstruction to the actual
coefficient image. The equation is classical. See Strassen, *Rank and optimal computation of generic tensors* (1983).

For compatible affine fibres $Dw=Av+b$, orthogonal reconstruction
selects the unique least-norm eliminated coordinate for each retained
value $v$. Linearity makes the reconstruction affine in $v$.
The Pythagorean identity for the eliminated coordinate gives the exact
staged squared objective by substituting this reconstruction into the
joint squared norm. The equivalence holds on any retained feasible set
whose right-hand sides lie in the range of $D$. For the reconstructed lift
$A'v+b'$, the transported real quadratic form has positive metric
$I+(A')^*A'$ and linear term $2\langle v,(A')^* b'\rangle$.
In the singular selection control the induced objective is
$v^2+(p-v)^2$. Its unique retained minimizer $p/2$ reconstructs to the
actual joint selected state $(p/2,p/2)$.
