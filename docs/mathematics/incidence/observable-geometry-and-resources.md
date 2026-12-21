# Observable geometry and realization resources

The geometry depends on the observation and the admissible witnesses. A fixed-budget arithmetic tuple exposes polynomial coefficients. A chart can expose an observable while changing the state equation used to reconstruct it. A boundary relation exposes state and force after eliminating internal variables. The comparisons below use the existing maps in each model. [Issue #266](https://github.com/barriecooper/computational-representation-theory/issues/266) · [Lean statements](../../../lean/statements/incidence.md#observable-geometry-and-realization-resources)

## Marked jets and rank-one output geometry

The actual slot chart evaluates the universal output coefficients at the operand and readout slots. Along a polynomial path of these slots, the polarized path specializes to the polarization of the program at that parameter. Its first coefficient is the polarization of the evaluated program Jacobian on the marked slot direction. The linear observation is the four-evaluation polarization, so for quadratic output it represents twice the quadratic part. For general higher-degree output the resource comparison below first takes the homogeneous degree-two component. [Universal coefficients](../../../lean/CRT/Algebraic/Deformation/Lifting/CoefficientGeometry.lean) · [Observed jet and arc](../../../lean/CRT/Algebraic/Deformation/Lifting/ProgramRankArc.lean)

The one-product path $(x_0+a x_1)^2$ has polarized matrix with rows $(2,2a)$ and $(2a,2a^2)$. The pivot is the constant invertible block $2$. Its Schur complement is exactly zero, giving rank one along the actual admissible arc. Dropping the $2a^2$ correction makes the rank differ from one for every $a\ne 0$. At the marked square, varying arbitrary operand and readout slots gives zero lower-right first coefficient. In these coordinates the lower-right entry is the symmetric normal restriction to the kernel line. On any linear pattern its image is surjective exactly when a pattern direction has nonzero lower-right entry. The complementary diagonal pattern passes this test, and the symmetric off-diagonal pattern fails it. The diagonal direction is excluded from the marked derivative image. The polynomial arc comparison in the earlier checkpoint places the observed marked directions in the fixed-budget equation tangent through their unobserved coefficient arcs. For polynomial rank-one arcs through a diagonal pivot, the determinant equation also forces the complementary first coefficient to vanish when the pivot itself varies. General higher-rank smooth strata and admissible patterns require further comparison. [Rank blocks](../../../lean/CRT/Algebraic/Deformation/RankBlockChart.lean) · [Equation and arc comparisons](witness-coefficient-tangents.md)

## Shared products, mixed coefficients and border escape

At product count $t$, the homogeneous quadratic parts of all readouts lie in the common span of $t$ actual products of operand linear parts. This follows from chronological register semantics and homogeneous multiplication. A product’s constant–quadratic terms propagate existing directions. Its linear–linear term supplies the new generator. This argument allows higher-degree intermediates and cancellation in the readout. Flattening the polarized tuple with outputs as rows gives rank at most $t$. Restricting between disjoint variable blocks recovers the actual mixed coefficients and gives at most $2t$ separated tensor summands with common output weights. In particular the existing separated compiler realizes the extracted tensor with $2t$ product slots. The flattening with one input block as rows and output–other-input pairs as columns has rank at most $2t$. [Program resources](../../../lean/CRT/Algebraic/Deformation/Lifting/JointQuadraticResources.lean) · [Separated compiler and its semantics](coefficient-geometry.md)

For the existing $W$ tensor, the tuple $((x_0+y_0)(x_1+y_1),x_0y_0)$ uses two actual products. Mixed extraction gives $W$, and two observed columns give an identity minor, so every unrestricted program realizing that mixed projection uses at least two products. Its first output also has a pure $x_0x_1$ term. This price is for the projection. The full bilinear tuple has exact minimum three and Euclidean border minimum two even with unrestricted sequential syntax. With two products the two independent outputs would span the two actual quadratic generators. Any vector in this output pencil with a nonzero first-output weight has a nonzero $3\times3$ polarization minor. Every individual product of linear forms has polarization rank at most two, so both generators would lie on the remaining line. The separated compiler supplies the three-product exact witness and the two-product border family. A joint minor excludes budget one on the unrestricted closure. [Projected witness and lower bound](../../../lean/CRT/Algebraic/Deformation/Lifting/JointQuadraticResources.lean) · [Full unrestricted cost](../../../lean/CRT/Algebraic/Deformation/Lifting/FullWResources.lean) · [Separated W](../../../lean/CRT/Algebraic/Deformation/Lifting/BilinearTensor.lean)

In a fixed coefficient ambient containing degree two, the output-flattening minors of size $t+1$ vanish throughout the Euclidean closure of the image at budget $t$ in that ambient. The minors use only degree-two coordinates, even when the box discards higher coefficients. In the full coefficient box for budget $t$, every closed slot box has compact image under the actual coefficient map. Consequently a converging sequence of witnesses at budget $t$ towards a nonattained point eventually exceeds every fixed slot-magnitude bound. The same point lies in every closed tail of the natural ceiling of the maximum slot magnitude. The full $W$ gap supplies such a point in the degree-four box at budget two. This height measures complex coefficients under a specified bound. Computing bit lengths or intrinsic time requires an encoding and a different resource comparison. [Quantitative escape](escape-loci.md) · [Fixed-budget source](../../../lean/CRT/Algebraic/Deformation/Lifting/JointQuadraticResources.lean)

## Exact rational dispatch and conditioning

On $D=[0,2]\cap\mathbb Q$, the observable is $x/(1+x)$. On $[1,2]$ the far evaluator solves $x(1+x)s=x^2$, while on $[0,1]$ the near evaluator solves $(1+x)s=x$. Both accept $1$ and the dispatcher uses the far chart there. The boundary $0$ returns the uniquely selected near state, though the original equation there admits every state. Outside $D$ dispatch misses. The original inverse pivot is unbounded for positive inputs approaching zero. Both accepted pivots have reciprocal at most one. For the shifted equation a rational right-hand-side perturbation propagates with factor at most one on all of $D$. [Exact rational checks](../../../lean/CRT/Examples/Complexity/ConditionedAtlas.lean)

The two-chart dispatch charges up to six source operations, including its prefix of tests. It stores four test literals, two evaluator literals and two units of selector metadata under the declared accounting. The singleton shifted presentation has the same dispatch output and charges at most four operations. This control separates improved conditioning relative to the original equation from any efficiency advantage of switching. The model charges exact rational operations uniformly. It leaves rational bit complexity, storage in bits and general selection guarantees open. [Dispatch semantics and charges](../../../lean/CRT/Execution/Atlases/Dispatch.lean)

## Composition of exposed state and force

Each piece uses its own outward force orientation. Gluing shares the interface state and requires opposite forces. The relation laws include associativity, the force-reversing wire and exchange of the external ports with reversal of composition order. For symmetric Schur pieces the relational composition agrees with the actual attainable relation of the joint system. This identifies the witnesses on the interface through the force-balance equation, with no need to select a preferred internal lift. [Shared force equations](../../../lean/CRT/Algebraic/Deformation/Lifting/SharedBoundary.lean) · [Boundary composition](../../../lean/CRT/Algebraic/Deformation/Lifting/BoundaryComposition.lean)

For real linear Lagrangian relations the proof descends the annihilator functional through the difference of interface ports, extends it to the full interface, and uses finite-dimensional Riesz representation there. This establishes self-annihilation of the composition with no extra interface transversality premise. Symmetric exposed force graphs satisfy the hypotheses. With the zero internal block and identity couplings, compatibility is $p+q=0$ and the two forces agree at an arbitrary scalar. The input pair $(1,1)$ fails compatibility. For positive semidefinite assemblies the earlier energy theorem gives an attained effective graph. A compatible staged lift agrees with the joint minimum-norm lift exactly when it lies in the orthogonal complement of the joint kernel. An effective selector, preservation of syntax and cost, and general quantitative norm control for composition need separate bridges. [Singular Schur and selection](../../../lean/CRT/Algebraic/Deformation/Lifting/SingularSchur.lean) · [Selected-state control](../../../lean/CRT/Examples/Foundations/Presentations/SingularSelection.lean)

### Pricing compatible lifts

Assign each piece an extended nonnegative price by taking the infimum of
its cost over the actual lift fibre. An empty fibre has infinite price.
After fixing a seam port, the two private lift fibres form a product.
Additivity of the private costs lets the infimum separate over those
fibres. Minimizing over the seam then gives the composed price. The
seam's squared state norm is charged once, and the two forces have
opposite signs. Applying the same infimum calculation at two seams gives
associativity with each seam charged once.

For the exposed Schur blocks the finite-price relation agrees with actual
attainment at the external state and force. Its price is the infimum of
the squared common state norm over the force-balanced lifts. The positive
definite objective $x^2+y^2+xy$ has a nonzero mixed difference on the
four pairs in $`\{0,1\}^2`$. It cannot be represented by independent
private costs plus a constant charge on a fixed seam. [Priced boundary](../../../lean/CRT/Algebraic/Deformation/Lifting/PricedBoundary.lean)

## Independent defects in parallel diagram actions

The product of two fixed diamond path algebras acts componentwise on two matrix blocks. The polynomial action commutes with evaluation on both blocks. The actual image is algebraically equivalent to the product of the actual images. Along parameter weights $z$ and $z-1$, the two terminal directions disappear at different points, and the resulting complex image has dimension $17$ at $0$ or $1$ and $18$ elsewhere. Over the complex polynomial ring the pair of terminal coordinates lies in the actual image exactly when its components are divisible by $X$ and $X-1$ respectively. The common terminal class has annihilator generated by $X(X-1)$. The calculation uses a disjoint union with independent actions. The interacting example and its derived comparison appear in the diamond note. [Parallel specialization](../../../lean/CRT/Homological/Quivers/Results/Diamond/ParallelSpecialization.lean) · [Single-diamond specialization](diamond-specialization.md)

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
compactness depends on $M$. The initial estimate below is superseded by the sharp bounds later in this note.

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
$`I+(A')^*A'`$ and linear term $`2\langle v,(A')^* b'\rangle`$.
In the singular selection control the induced objective is
$v^2+(p-v)^2$. Its unique retained minimizer $p/2$ reconstructs to the
actual joint selected state $(p/2,p/2)$.

## Quantitative W and paired mixed generators

For full $W$ the two-product error at integer height $M\ge 1$ satisfies

$$
\frac{1}{165888 M^{14}} \le E_2(M,W) \le \frac{1}{4M^6}.
$$

The lower estimate holds for every unrestricted two-product witness in the
full degree-four coefficient sup norm. The first register contributes its
quadratic part to the second product through the constant parts of its
operands. Its linear part enters those operands through their register slots.
The chronological calculation gives effective readout bounds $M$ and $5M^5$
for the newest and earliest generators. The associated bounds on polarization
entries are $18M^6$ and $2M^2$, respectively.

If the error is at most $1/4$, the $(0,2)$ entry of the second output
polarization has magnitude at least $1/2$. For some generator $j$ the second
output weight consequently has magnitude at least $1/(4K_j)$, where $K_j$
bounds that generator's entries. Combine the two output rows to cancel
generator $j$. The resulting matrix has rank at most two, even when the
effective readout matrix is singular. The same combination of the target
rows has two transposed blocks of the form
$`\left(\begin{smallmatrix}b&a\\a&0\end{smallmatrix}\right)`$.
Solving against a normalized kernel vector of the actual matrix gives
$|a|^2\le 4(|a|+|b|)\delta$, where $\delta$ bounds the coefficient
perturbation of its polarization. The paired bound $B_jK_j\le 18M^7$
then yields the exponent 14. The previous exponent-21 inequality still
follows. The effective readout determinant equals the raw readout
determinant, and the cubic part of each output is the newest raw readout
weight times $A(cV+dU)$, where $A$ is the first quadratic generator,
$U,V$ are the second operands' effective linear parts and $c,d$ their
register weights. The earlier exponent-14 estimate is superseded in rate
by the sixth-power law below.
[Lean source](../../../lean/CRT/Algebraic/Deformation/Lifting/FullWResources.lean)

For homogeneous quadrics the shared budget is a property of the spanned
subspace. It is monotone under inclusion, bounds the dimension and half the
largest polarization rank, and has a finite upper bound from the ordered
quadratic monomials. At budget equal to the dimension, the space must have
a basis of rank-at-most-two quadrics. The diagonal example with coefficient
forms $a,b,a+b,a-b$ has no nonzero direction of rank at most two. Its two
specified outputs each use two products in isolation, and their actual
shared minimum is three.

Deleting coefficients of degree greater than two from a common box maps
the unrestricted coefficient image onto the image with outputs of degree
at most two, at the same budget. The same-budget compiler retains the
constant and linear terms. The continuous projection fixes low-degree
targets and yields the border equivalence in the specified box. Reading
this as a statement about full output polynomials requires the box to
retain their support. A fixed invertible output change preserves the
coefficient border by continuous mixing and inverse mixing. At positive
product budget the raw slot escape locus equals the entire Euclidean border.

For mixed observations a product contributes one matrix of rank at most
two and a single weight for each output. Conversely, a rank-at-most-two
matrix decomposes into two outer products, which the actual compiler
realizes as the two cross terms of one product. The diagonal mixed pencil
with slices from $a,b,a+b,a-b$ has a four-term separated decomposition and
a three-product mixed realization. Two products cannot reach it even in
Euclidean closure. Every two-product mixed witness has a norm-one pencil
direction of rank at most two, obtained by canceling one shared generator.
This condition is closed by compactness of the direction sphere and
closedness of the rank condition. Every direction of the limiting
diagonal pencil has rank at least three.

The transported squared objective has a unique minimizer on any affine
translate of a subspace of a finite-dimensional real inner product space.
The proof uses orthogonal reconstruction for the map
$s\mapsto (s,As)$ from the translating subspace into the product with its
squared norm.


## Truncated multiplication

For $n\ge 1$, the target has $n$ complex polynomial outputs

$$
q_i=\sum_{j+k=i}x_jy_k,\qquad 0\le i<n.
$$

Count product registers. Operands and readouts can use affine combinations of inputs and earlier registers. **Full output** checks every coefficient, including unwanted terms. **Mixed observation** keeps only the coefficients of $x_jy_k$. At length two the [worked example](../introduction.md#how-cheap-can-a-representation-be) shows how ignoring pure terms saves a product. At that length the full target is $W$ with its outputs reversed.

| Observation | Exact | Euclidean border |
| --- | --- | --- |
| Full output | $2n-1$ for polynomial equality | $n$ in any fixed coefficient box retaining quadratics |
| Mixed | $n-1+\lceil n/2\rceil$ | $n$ |

Exact cost requires a program realizing the target. Border cost allows a sequence at that budget whose outputs converge to the target.

A coefficient box keeps monomials up to a specified exponent in each variable. For the exact lower bound, agreement inside a box implies polynomial equality when the box contains the whole support. For a competitor using $t$ products, the [box theorem](../../../lean/statements/incidence.md#truncated-multiplication) assumes both $2\le 2^{\mathrm{ambient}}$ and $2^t\le 2^{\mathrm{ambient}}$. For the border minimum, only the first condition is needed.

The exact full construction evaluates at the
roots of unity of order dividing $2n-1$ and recovers coefficients by the finite
geometric sum. For the lower bound the common quadratic readout weights
span the output space, as witnessed by the $x_0y_i$ coefficients.
An output functional annihilates $n-1$ generator weights while taking
value one on the last output coordinate vector. The contracted mixed
matrix is anti-triangular with a unit anti-diagonal. For full outputs the
polarization has rank $2n$, and each surviving product contributes
rank at most two. This argument uses the quadratic parts of actual
sequential programs, including programs with higher-degree intermediates.

The full Euclidean border count is $n$ in every common box retaining
quadratics. The border witnesses have purely quadratic outputs, and the
lower bound uses the closed identity minor on the coefficients $x_0y_i$.
Using $n$ roots at radius $\rho>0$ produces the wrapped coefficients
$q_i+\rho^n q_{i+n}$, with $q_{i+n}$ given by the untruncated convolution.
Taking $\rho$ to zero gives the border witness.
The exact–border gap is $n-1$ and the ratio $2-1/n$ tends to two.

For the mixed projection the contraction gives rank $n$, and each
surviving product still contributes rank at most two. The [reflected evaluation construction](#reflected-evaluations-and-sequential-height) reaches the lower bound at every length. The key is that two rank-one terms can share one readout direction. This is also the starting point for [matrix pencils](regular-pencils.md#when-the-rank-bound-is-attained).
The mixed border count is $n$, certified by the wrapped family and a
closed rank condition on the identity block.

For $M\ge 1$ and $0<\rho\le 1$, balance the two operands and the
readout in the wrapped family. Whenever

$$
1\le M^3\rho^{n-1},
$$

all actual slots are bounded by $M$ and the full coefficient error is
at most $\rho^n$. This gives an upper estimate on the height for parallel
programs, using a separated witness. The [sharp error analysis](regular-pencils.md#sharp-full-coefficient-error) balances all three scales and shows why even sequential programs cannot improve the leading constant. [Use the limit theorem in Lean](../../../lean/README.md#use-the-algebra-results).

The evaluation argument uses classical polynomial interpolation. The
Astra audit supplied the quantitative proof leads used here. The checked
results concern multiplication counts and complex slot magnitudes.
[Lean source](../../../lean/CRT/Algebraic/Deformation/Lifting/TruncatedMultiplication.lean) · [Astra audit, F1–F2](../../research/audits/2026-12-12-codex-71c9-1406.md) · [Comparative review](https://github.com/barriecooper/computational-representation-theory/pull/273#issuecomment-7654789477)


## Sharp height bounds and paired border directions

For full $W$ at two unrestricted products there is a constant $c>0$ so that
for every integer $M\ge 1$ the attained full coefficient error satisfies

$$
\frac{c}{M^6}\le E_2(M,W)\le\frac{1}{4M^6}.
$$

In the small-error regime the two mixed identity entries keep the output
pencil independent. The rank-two kernel estimate bounds both inverse readout
directions by comparison with the second target. The effective determinant
equals the raw determinant. Together these facts bound the newest raw weight
times the newest generator's mixed pivot and also bound the product of both
generators' pivots times the determinant.

When the newest operands' effective linear parts are at most twice the
slot bound, their mixed pivot is of order at most $M^2$. If one of the
linear parts exceeds twice the bound, an inherited linear term must be
large. The two diagonal entries adjacent to the newest mixed pivot are
small relative to that pivot. The identity between the squared wedge
of the two linear factors and the corresponding two-by-two determinant
then gives a lower bound on their linear combination in the cubic
residual. Compactness of fixed finite coefficient unit spheres bounds
the coefficient norm of the product from below. The full cubic
coefficient estimate makes this amplified case at least as costly as the
unamplified case. The constant $c$ is existential because the product norm
bound uses a compact minimum. [Sharp W proof](../../../lean/CRT/Algebraic/Deformation/Lifting/SharpWHeight.lean) · [Coefficient product bound](../../../lean/CRT/Algebraic/Deformation/Lifting/CoefficientProductBounds.lean)

For fixed $n\ge 2$, let $\epsilon$ be the full coefficient error of an
actual parallel $n$-product program at integer height $M\ge1$. Parallel
syntax allows arbitrary affine input forms and readouts, with zero
earlier-register operand slots. For some constant $C_n>0$,

$$
1\le C_n M^3\epsilon^{(n-1)/n}.
$$

The full polarization has the truncated Hankel block and its transpose.
Three-row minors control the anchored Hankel minors. On the unit sphere
the leading weight is bounded away from zero near rank two, since a
highest nonzero positive anti-diagonal produces a nonzero three-row
minor. The anchored minors give an approximate geometric recurrence.
Its terminal zero yields the power $(n-1)/n$ for the last output weight.
The mixed identity entries bound the inverse readout directions in
terms of the actual generator norm, and the raw readout slots give the
factor $M^3$. The wrapped evaluation witness at error
$0<\epsilon\le 1$ has slot height at most
$\lceil\epsilon^{-(n-1)/(3n)}\rceil$. These are matching powers for each
fixed length. Length two agrees in exponent with the unrestricted $W$
law. [Parallel bounds](../../../lean/CRT/Algebraic/Deformation/Lifting/ParallelMultiplication.lean) · [Hankel estimates](../../../lean/CRT/Algebraic/Deformation/Lifting/TruncatedHankel.lean)

Any mixed border tuple of budget $t$ has a unit output contraction of
matrix rank at most $2(t-s)$ whenever $s\le t$ and $s<k$, where $k$ is
the number of outputs. The exact witnesses supply such a direction by
annihilating $s$ readout weights. Projection along the compact unit sphere
preserves closedness of the rank condition and covers dependent
approximating slices. The independent-output budget bound follows
separately from closed rank of the output flattening. A diagonal
three-output example has a separated six-product witness and lies
outside the actual three-product mixed border. For length five, the explicit mixed
construction and substitution bound gave an initial interval between
seven and eight. The reflected construction below attains seven. [Paired border directions](../../../lean/CRT/Algebraic/Deformation/Lifting/PairedBorderDirections.lean)

Alder and Strassen's *On the algorithmic complexity of associative
algebras*, Theoretical Computer Science 15(2), 201–211 (1981), is a
classical reference for algebra multiplication lower bounds. The
truncated algebra has one maximal ideal, so the familiar
$2\dim A-t(A)$ comparison gives the same number in the bilinear
algebra setting. The project certifies its actual unrestricted
division-free slot statement directly by quadratic extraction and
substitution. Its upper witness uses interpolation at roots of unity
and the finite geometric-sum identity. [Bibliographic reference](https://github.com/OlliNiemitalo/kernel-rank-lean/blob/439b6a4eebaff21af25325666564820602cea814/paper/main.tex#L1194-L1197) · [Separated formal comparison](https://github.com/OlliNiemitalo/kernel-rank-lean/blob/439b6a4eebaff21af25325666564820602cea814/KernelRankLean/MultiComplexRank.lean#L371-L389)


## Compatible contraction flags

For a budget of $t$ products and $k\le t$ outputs, the mixed border
image admits an orthonormal frame whose first $k-s$ vectors span a
space of contractions of rank at most $2(t-s)$ for each $0\le s\le k$.
The exact construction starts with the strongest annihilation
condition. At each step the number of readout equations decreases by
one and the number of orthogonality equations increases by one.
Rank inequalities for every vector in each flag subspace are closed
by the minor equations. Projection along the compact frame space
preserves closedness. The same proof applies to full quadratic
polarization in any common coefficient box containing the quadratic
coefficients. The existing output flattening excludes $t<k$ for
independent mixed slices.

A strict three-output control has diagonal contractions
$(a,a,b,c,b+c,b-c)$. The $a$-axis supplies a rank-two direction and the
plane $a=0$ satisfies the rank-four bound. Every nonzero vector of the
$(b,c)$ pencil has at least three nonzero entries in its block.
Consequently a rank-two line must be the $a$-axis, and every plane
containing that axis contains a vector of rank at least five.
The point tests and the separate subspace bounds therefore pass while
the compatible flag test fails. [Lean source](../../../lean/CRT/Algebraic/Deformation/Lifting/ContractionFlags.lean)

## Transported quadratic metrics

For a private block $C$ and coupling $B$ from the retained space to the
private space, the affine conditional state is $-C^{-1}(Bv+b)$.
Completing the square transports the metric, the linear coefficient
and the constant to

$$
\left(A-B^*C^{-1}B,\ g-B^*C^{-1}b,\ d-\langle b,C^{-1}b\rangle\right).
$$

Strict positivity of the private block makes its conditional optimum
unique. Joint positive definiteness passes to the transported metric.
On an affine retained fibre the optimizer exists uniquely, and the
conditional formula reconstructs the unique joint state. When both
blocks are free, either exact elimination order gives the same state
and value. In the homogeneous force equation the conditional state is
the actual compatible lift and the reduced metric gives the external
force. The inverse requires a positive private block. For singular blocks, feasibility is governed by the earlier kernel
conditions. A feasible exposed Schur fibre has a unique least
squared seam state even when the private block is singular.

The coupled scalar objective
$2v^2+2x^2+2vx-4v-4x$ has optimum $(2/3,2/3)$.
Omitting the cross term gives $(1,1)$. The zero-charge priced
composition also has a force-reversing wire as its two-sided identity.
[Transported quadratic proof](../../../lean/CRT/Algebraic/Deformation/Lifting/TransportedQuadratic.lean) · [Priced boundary](../../../lean/CRT/Algebraic/Deformation/Lifting/PricedBoundary.lean)

In the amplified two-product $W$ regime, a newest effective linear
coefficient exceeds $2M$. At small error the checked lower estimate
has the stronger inverse fifth power in $M$. This is a conditional
bound on actual witnesses within the same coefficient box and raw
slot model. At any fixed sixth-power error budget, sufficiently large
heights therefore exclude amplification of the newest effective linear
coefficients. [Amplified bound](../../../lean/CRT/Algebraic/Deformation/Lifting/SharpWHeight.lean)

## Intrinsic flags and output changes

At dimension $k-s$ every contraction in the nested coefficient space
must have rank at most $2(t-s)$. The next space has dimension greater
than the number of orthogonality equations, giving an adapted frame
starting with the empty frame. For independent slices the contraction
map identifies the flag with subspaces of its image. The coefficient
formulation also covers dependent slices.

Mixing outputs by $L$ sends coefficients to $L^{\mathsf T}a$ by
bilinearity. Hermitian orthogonality enters only in choosing the frame.
Invertible mixing preserves the diagonal obstruction and the exact
and border mixed images at fixed product count. The proof uses the
program span for readouts and continuity for the border. It gives no
fixed slot-height bound. With fewer outputs, pullback of a codimension
$s$ space has codimension at most $s$. Choosing the frame inside
these preimages retains the budget. Rectangular input maps cannot
increase ranks, and invertible ones preserve the flag in both
directions. The regular pencils below rule out sufficiency of the flag alone.
[Lean proof](../../../lean/CRT/Algebraic/Deformation/Lifting/ContractionFlags.lean)

## Constrained elimination

On the projected feasible domain write a state as $x_0+Lv+Ju$.
For a symmetric quadratic part $H$ and linear coefficient $2g$,
substitution gives blocks $L^{\ast}HL,J^{\ast}HL,J^{\ast}HJ$, linear terms with twice the
coefficients $L^{\ast}(Hx_0+g),J^{\ast}(Hx_0+g)$ and the original value at
$x_0$. Only the private compression needs positive definiteness for
conditional reconstruction. Completing the square gives the
[transported metric](#transported-quadratic-metrics). Uniqueness
of the actual optimizer gives independence of the section.

A section on the range parameterizes each nonempty equation fibre
by the kernel. Outside the range the infimum price is infinite.
The seam instance retains balance and both exterior force equations
even for singular interface blocks. On $x+y=1$ the least Euclidean
lift has $y=1/2$, whereas $x^2+3y^2=3/4+4(y-1/4)^2$.
The Euclidean lift costs one instead of the optimum $3/4$.

Exact steps compose by composing projections and reconstructing in
reverse order. Each step carries the projected domain and attained
price. Under joint uniqueness, two such orders with attained final
minima recover the same state and value. The existence proofs give
no algorithmic cost bound.
[Lean proof](../../../lean/CRT/Algebraic/Deformation/Lifting/AffineElimination.lean)

### Reflected evaluations and sequential height

At length $N\ge 1$ the exact mixed minimum is
$N-1+\lceil N/2\rceil$. In particular seven products suffice at length five.
The distinction between mixed and full output matters here. A single
mixed generator can combine two rank-one evaluations provided both
use the same output direction.

Let $p$ be the ordinary product polynomial of degree at most $2N-2$.
At each of the stated number of points $a=2,3,\ldots$ take one sample

$$
D(a)=p(a)(1-a)^N-p(1-a)a^N.
$$

If all samples vanish, antisymmetry supplies the reflected roots and
the fixed root $1/2$. These distinct roots outnumber the degree bound
$3N-2$. Thus $D=0$, and coprimality forces $X^N$ to divide $p$.
Each low coefficient therefore factors linearly through the sample
image and extends to the sample space. Applying the resulting readout
to monomials gives a shared rank-at-most-two decomposition. The actual
mixed compiler realizes it, and the earlier substitution bound proves
minimality. This argument allows pure terms. It gives no small-slot
guarantee. [Proof](../../../lean/CRT/Algebraic/Deformation/Lifting/ReflectedPairs.lean)

For the **full** coefficient box, any unrestricted $n$-product program
at length $n\ge 2$ with raw slot height at most $M\ge 1$ and error
$\varepsilon$ satisfies, for a positive constant depending only on $n$,

$$
1\le C_n M^{2^{n+1}-1}\varepsilon^{(n-1)/n}.
$$

Number pushes from one. The newest register has index zero, so index
$i$ after $n$ pushes corresponds to push $j=n-i$. Start with $E_0=1$,
set $A_t=(t+1)ME_t$ and $E_{t+1}=2A_t^2$. The constant and each linear
operand coefficient at push $j$ are bounded by $A_{j-1}$, of height
degree $2^j-1$. Its polarized generator has envelope $E_j$ of degree
$2^{j+1}-2$. Multiplying earlier registers by one raw slot and the
other operand constant gives feedback of degree at most $2^j$.

In $Q=G+BQ$ the feedback is strictly triangular in the stored order.
The induction propagates each generator weight times its own envelope.
For $W=U(I-B)^{-1}$ this bounds $|W_{ij}|E_j$ by $A_n$ in chronological
columns. Hence the column exponent is $1+2^{n+1}-2^{j+1}$.
The near-identity projection and normalized Hankel argument need just
this weighted estimate. The bound does not assume small higher-degree
intermediates. The cubic argument below sharpens this bound at every length.
[Weights](../../../lean/CRT/Algebraic/Deformation/Lifting/SequentialWeights.lean) · [Height proof](../../../lean/CRT/Algebraic/Deformation/Lifting/ParallelMultiplication.lean)

Independent linear substitutions in the input blocks compile at the
same product count. The full quadratic polarization transforms by
congruence even with higher terms. Singular maps give forward inclusion,
and invertible maps preserve membership in the exact and border mixed
images in both directions. Neither raw height nor coefficient distance
is asserted invariant. [Input transport](../../../lean/CRT/Algebraic/Deformation/Lifting/InputTransport.lean)

### Projection and seam cost

For feasible set $x+S$ the projected domain is $\pi x+\pi S$.
A linear section on the image yields a fibre origin. Its private
directions are $S\cap\ker\pi$. Positivity on nonzero directions in
$S$ gives both positive private compression and positive reduced
curvature on nonzero image directions. This permits repeated
elimination. Identity and associativity hold for supplied selectors.
For a common projection the attained prices agree on feasible states,
and uniqueness there identifies reconstructed minimizers. There is no
canonical off-domain choice or effective section algorithm here.

For an attained exposed system, fix both external ports and impose
force balance and both external force equations. Charge the squared
seam norm once, with zero local lift charges. Subtracting the orthogonal
projection onto homogeneous feasible directions gives an optimal seam
$v$. Every feasible $w$ costs $\lVert v\rVert^2+\lVert w-v\rVert^2$.
This compares actual glued prices without assuming unique feasible
seams. It supplies no dispatch or storage bound for a chart atlas.
[Projection and gluing](../../../lean/CRT/Algebraic/Deformation/Lifting/ProjectedElimination.lean)

## Sharp sequential height from cubic residuals

Fix length $n\ge2$, exactly $n$ actual products and raw slot height at
most the integer $M\ge1$. Write $E_n(M)$ for the minimum full coefficient
box distance to truncated multiplication. With positive constants
depending only on $n$, the checked estimates are

$$
c_n M^{-3n/(n-1)}\le E_n(M)\le M^{-3n/(n-1)}.
$$

At tolerance $0<\varepsilon\le1$, put $s=(n-1)/(3n)$. Every such
height budget achieving this tolerance is at least
$c'_n\varepsilon^{-s}$, and the parallel family achieves the ceiling of
$\varepsilon^{-s}$. The lower bound permits constants, feedback and
higher-degree outputs. It depends on observing the pure coefficients
and the cubic residual. Dropping these measurements changes the problem.

### From the program to the cubic

Write the output as $Y=D+Ur$ with affine readout $D$, stored registers
$r$ and raw readout matrix $U$. At sufficiently small full error, the
mixed pivot on $x_0y_j$ is close to the identity and factors through $U$.
Hence $U$ is invertible. Each push prepends a register. Padding the older
operands with zero slots at each later push identifies their actual
coefficients in this order.

For a gate with inverse row $b$, write the two operands as their raw
affine parts plus $u(Y-D)$ and $v(Y-D)$. Thus $uU,vU$ are the padded
register rows. With constants $c,d$ and effective linear parts $L,R$,
put $a=b-cv-du$. The current entry of $aU$ is one. Comparing homogeneous
parts gives

$$
aY_2=LR,\qquad aY_3=L(vY_2)+R(uY_2).
$$

The first equation forces both linear factors to be nonzero. There is
no bound assumed on the inverse or on any intermediate register.
[Gate identities](../../../lean/CRT/Algebraic/Deformation/Lifting/GateCoordinates.lean)

### Recovering feedback

Use sup norms of linear coefficients and rows. A fixed finite family
of linear measurements on the coefficient box controls constants,
linear terms and third differences at sums of unit inputs. The second
polarization counts a repeated diagonal twice. The third difference
of a linear times a quadratic is the sum over the three choices of
linear input, including repeated indices. All measurement errors can
therefore use one scale $\delta=K_n\varepsilon$, where $\varepsilon$
is the actual error. [Measurement bounds](../../../lean/CRT/Algebraic/Deformation/Lifting/CubicReadout.lean)

Set $l=\lVert L\rVert$, $r'=\lVert R\rVert$. The pivot gives
$\lVert a\rVert\le4lr'$. If $L$ attains its norm at $x_i$, the pure
entries at $(x_i,x_i)$ and $(x_i,x_k)$ bound the entire $x$ block
of $R$ by $8\delta r'$. Thus $R$ attains its norm in the other block.
The opposite orientation follows by exchanging the blocks.

For $j$ maximizing $|v_j|$, the leading contributions to the polarized
cubic at $(x_i,x_i,y_j)$ and $(x_i,x_0,y_j)$ are
$2L_i v_{i+j}$ and $L_i v_j+L_0 v_{i+j}$, with out-of-range entries
zero. The first controls cancellation in the second. Interchanging
the factors and the blocks recovers the other row. Absorbing the
errors together at $\delta\le1/128$ gives
$\lVert u\rVert\le64\delta l$ and $\lVert v\rVert\le64\delta r'$.
[Two tests and absorption](../../../lean/CRT/Algebraic/Deformation/Lifting/CubicEstimate.lean)

If also $n\delta M\le1/256$, the affine equations give
$l,r',|c|,|d|\le2M$ and the transformed rows have norm at most
$128\delta M$. This is a rigidity estimate. Feedback can still be
nonzero. Apply the normalized Hankel bound to $aY_2$, whose polarization
has rank at most two. The correction from $a$ to $b$ costs at most
$512\delta M^2$. The last diagonal of the raw inverse identity now gives
$1\le C_n M^3\varepsilon^{(n-1)/n}$. Outside the small regime the
threshold itself supplies the estimate after enlarging the constant.
Attainment at bounded slots and the earlier rounded parallel witnesses
give the stated two-sided laws.
[Sharp sequential estimates](../../../lean/CRT/Algebraic/Deformation/Lifting/SharpSequential.lean)

## Common factors in compressed pencils

Take a mixed border point at budget $t$ and any fixed left and right
compression to size $2t$. Denote the compressed matrix of output
contractions by $F(a)$. For exact witnesses each generator splits into
two outer products. Hence $F=LDR$ where the diagonal of $D$ contains
each of $t$ linear forms twice. Writing $h$ for their product gives

$$
\det F=c h^2,\qquad h\mid\mathrm{adj}(F)_{ij}.
$$

Deleting one diagonal entry leaves at least one copy of every factor.
The reversed product formula for adjugates gives the cofactor assertion
even for singular constant factors.

On the border assume some contraction of this compression is invertible.
Normalize each linear form in finite-dimensional coordinates. The
product of the limiting nonzero forms remains nonzero. To pass each
cofactor identity to the limit, normalize the pair consisting of its
scalar denominator and its homogeneous quotient of degree $t-1$.
The closed equation is denominator times cofactor equals root times
quotient. A zero limiting denominator would force the quotient to vanish,
contradicting normalization. This proves simultaneous divisibility
and complete splitting in the polynomial ring. The square root is
unique up to nonzero scalar. The border conclusion requires the
nonzero determinant hypothesis. [Proof](../../../lean/CRT/Algebraic/Deformation/Lifting/SharedFactors.lean)

Two regular pencils of size four have independent slices and full
input flattenings. Both pass the intrinsic budget-two flag.

* $\mathrm{diag}(s,s+t,t,t)$ has rank two at $(1,0)$.
  Its determinant $s(s+t)t^2$ has a simple factor $s$, ruling out a square.
* The direct sum of $sI_2$ and the upper triangular block with diagonal
  $t,t$ and upper entry $s$ has rank two at $(0,1)$. Its determinant
  is $(st)^2$. Deleting row four and column three leaves minor $s^3$,
  so the adjugate cannot have the required divisor $st$.

Both fail mixed border budget two. These are successive tests in
combination. No classification follows from the flag or determinant
alone. [Checked controls](../../../lean/CRT/Algebraic/Deformation/Lifting/PencilControls.lean)

## Dispatch with shifted readings

For exact rational readings $c=ax$ and $d=b(x+1)$, prepare $y=d-b$
once and cache whether $ay=bc$. The domain requires consistency and
at least one nonzero pivot. Dispatch tests the cached Boolean and
each pivot in order. On the overlap both $c/a$ and $y/b$ recover the
same unique observable. Outside the domain the dispatcher returns no
value, including for consistent readings with both pivots zero.

One coordinate correction and three shared validation operations
precede dispatch. Each tested chart charges two operations, each hit
one division. The first hit costs seven in total and fallback costs
nine. The storage convention counts two test literals, zero evaluator
literals, two selector entries and two shared fields. These are declared
source charges. General cover selection, maximal extension and bit
complexity require separate analysis.
[Dispatcher and controls](../../../lean/CRT/Examples/Complexity/ShiftedPivots.lean)

The [regular pencil classification and sharp approximation theorem](regular-pencils.md)
identify when the mixed rank bound is attained, exhibit a joint obstruction
invisible on pairs and compute the leading constant for full truncated multiplication.

## Finite rational pivot covers

Take $n$ exact rational equations $a_i(x+s_i)=c_i$ with unknown $x$.
The computational domain consists of readings with exactly one feasible
$x$. Prepare a shared vector $y_i=c_i-a_i s_i$ and validate all ordered
pairs by $a_i y_j=a_j y_i$. A reading belongs to the domain precisely
when validation succeeds and some $a_i$ is nonzero. On that chart the
forced value is $y_i/a_i$. Every overlap agrees. The executable dispatcher
returns a value exactly for feasible solutions on this domain. All-zero
pivots give no unique solution, including when the equations are consistent.

### The minimum number of fixed pivots

A chart can use a fixed rational linear functional $l$ to divide $l(y)$
by $l(a)$ when the latter is nonzero. A family covers the domain exactly
when the combined linear map on coefficient vectors is injective. Indeed,
any nonzero vector in its kernel occurs in a valid reading with zero shifts
and zero observations. Conversely, injectivity leaves some denominator
nonzero for every valid reading. Dimension gives a lower bound of $n$,
attained by coordinate projections. In any fixed order, some valid input
forces the first $n-1$ tests to miss when $n>0$.

This restriction on the denominator matters. Allowing coefficients that
depend on the input gives a single expression

$$
x=\frac{\sum_i a_i y_i}{\sum_i a_i^2}.
$$

Use the same validation and test the denominator before division. Over the
rationals a sum of squares vanishes precisely when all entries vanish.
The guarded formula has exactly the same optional output as dispatch.

### Shared charges

The declared source budget reserves $S=2n+4n^2+n$ once for the corrected
table, two products, equality and Boolean combination per ordered pair,
and an outer Boolean fold. Coordinate tests each charge two and the selected
evaluator one division. The bound $S+2n+1$ is attained for $n>0$ by placing
the sole nonzero coefficient last. Storage counts $n$ test literals, no
evaluator literals, $n$ selector entries and $n+1$ shared fields for the
table and validity bit, excluding the supplied input.

The alternative formula accumulates each dot product from zero and charges
two for the guard. Its successful charge is $S+4n+3$ including division.
The comparison concerns these implementations under the stated charges.
It gives no bit complexity or optimality among all rational programs.
[Lean dispatcher, coverage theorem and executable controls](../../../lean/statements/incidence.md#finite-pivot-covers)

[Related mathematics and references](../comparisons.md#multiplication-and-conditioning)

## Which conclusions transfer between models

The [deformation comparison](https://github.com/barriecooper/computational-representation-theory/issues/264#issuecomment-7649406326) uses finite Hermitian windows and fixed pivots. Extending it to a Hilbert completion needs bounded maps and control of ranges. For [marked program jets](https://github.com/barriecooper/computational-representation-theory/issues/266#issuecomment-7652868146), which normal directions persist at higher rank when pivots vary and only the permitted entries can move? [Moving planes](relative-hodge.md#moving-planes) allow general variations. [Interacting diagram actions](diamond-specialization.md#interacting-terminal-branches) go beyond independent parallel defects, but one action's specialization defect does not compute homology for arbitrary interacting diagrams. Seek compatible chain maps and bounds on lift costs. [Rational dispatch](#finite-rational-pivot-covers) still leaves intrinsic observer charges and global bit-sensitive selection open.

The [bounded-height question](https://github.com/barriecooper/computational-representation-theory/issues/270#issuecomment-7654181176) and [exponent question](https://github.com/barriecooper/computational-representation-theory/issues/272#issuecomment-7655375417) have a [sharp answer](#sharp-height-bounds-and-paired-border-directions) for full W with two products. The inverse sixth power concerns raw slots and every coefficient. Projected exact cost two permits unwanted terms. Which mixed approximants lift to full outputs with controlled height at the same budget? [Compatible flags](#compatible-contraction-flags) impose necessary simultaneous tests. [Regular pencils](regular-pencils.md#when-the-rank-bound-is-attained) classify two mixed slices at saturated even size with an invertible combination. Joint tests and [restriction to algebra summands](regular-pencils.md) still leave primary blocks with repeated characters, singular families and general multi-output exact and border costs.

For [successive elimination](#constrained-elimination), exact projected prices and reverse reconstruction settle order independence under joint uniqueness and attainment. What quantitative bounds on lift norms and execution survive long compositions? The [network question](folding-and-sections.md#spectral-limits-and-boundary-reconstruction) additionally requires realising the relation by the specified presentation.
