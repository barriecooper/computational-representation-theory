# Coefficient deformations of shared product witnesses

See [conditioning and recovery](probe-reconstruction.md#which-full-rank-measurement-survives-noise) for the projected variation and the binary network diagnostic.

A tuple of polynomials can have two minimum-cost shared programs with the same readout span and different first-order output variations. The distinction occurs at the coefficient points of the actual programs. [Issue #188](https://github.com/barriecooper/computational-representation-theory/issues/188)

## The coefficient differential

[Univariate two-product jets](two-product-jets.md) characterize the union over implementations, its joint closure and a case with the same obstruction line at every minimum witness.

Fix an indexed program with $r$ inputs, $t$ products and a finite tuple of affine readouts. At chronological stage $j$, each of the two operand forms has $1+r+j$ scalar slots. Each readout has $1+r+t$ scalar slots. A direction varies all of these coefficients, including currently zero coefficients. The coordinate inputs remain fixed. The number of products and the available registers at each stage are fixed. In particular, a new coefficient may turn on a reference to an earlier register that the baseline operand omits.

Write $R=LM$ at a stage. The variation of $L$ is the sum of its coefficient variation evaluated on the old basis and its old register coefficients applied to the register variations. The product has variation $\delta R=(\delta L)M+L(\delta M)$. The readouts obey the same affine variation rule. Lean identifies the constant part of dual-number evaluation with the actual indexed program and identifies the linear part with this forward recurrence. [Tangent implementation](../../../lean/CRT/Algebraic/Deformation/Tangent.lean)

The resulting linear map $J_P$ sends coefficient directions to polynomial tuple directions. Its image is the set of liftable first-order outputs, its kernel gives output-preserving directions, and the class of a target in the quotient by its image vanishes exactly when the target lifts. Choosing one lift gives the translation bijection from the kernel to the fibre of lifts. The implementation offers both the full polynomial target and the submodule of tuples of total degree at most $2^t$ for finite readouts. The degree bound follows the actual register derivative through each product. For a target in the smaller submodule, the two choices give the same liftability test. [Finite target and degree bound](../../../lean/CRT/Algebraic/Deformation/Degree.lean)

## The one-product comparison

Use inputs $x,y$ and let $A=\mathop{\mathrm{span}}(1,x,y)$. At both $0\cdot0$ and $x\cdot0$, the readout selects the stored product, the polynomial output is zero, and the actual readout span is $A$. Varying the readout coefficients contributes an arbitrary element of $A$. The product variation is zero at the first point and $x\delta M$ at the second. Thus the images are $A$ and $A+xA$, of dimensions three and five by the monomial bases $1,x,y$ and $1,x,y,x^2,xy$. In particular $xy$ lifts only at $x\cdot0$. The stored product budget in this control is one. Its zero output also admits a zero-product program. [Exact image and obstruction statements](../../../lean/CRT/Algebraic/Deformation/Results/ZeroProduct.lean) · [Checked ranks](../../../lean/CRT/Algebraic/Deformation/Results/ZeroProductRanks.lean)

Lean treats regular polynomial coefficient paths through the actual coefficient point. Taking the first jet is a ring homomorphism and commutes with evaluation, so no such path through $0\cdot0$ has output $\tau xy$. The path $(\tau x)(\tau y)$ has output exactly $\tau^2xy$. The path $x(\tau y)$ through $x\cdot0$ gives exactly $\tau xy$. Pulling the target back by $\tau\mapsto\tau^2$ therefore admits a lift through the first point. The first derivative of that pulled-back target is zero. Any coefficient direction has a linear coefficient path that realizes its first jet, while prescribed higher output coefficients impose additional equations. The same first-jet obstruction for holomorphic germs follows by taking their Taylor coefficients through order one. The checked path theorems use polynomial coefficients. [Polynomial path implementation](../../../lean/CRT/Algebraic/Deformation/ParameterFamilies.lean) · [Exceptional order comparison](weighted-chart-product-cost.md)

## Two minimal programs with nonzero outputs

| Product registers in execution order | Readout |
| --- | --- |
| $R_1=x^2,\ R_2=xy$ | $(R_1,R_2)$ |
| $S_1=x(x+y),\ S_2=xy$ | $(S_1-S_2,S_2)$ |

Both give $(x^2,xy)$ and span $1,x,y,x^2,xy$. Their common linear factor $x$ and the independent coordinates give the exact two-product lower bound for the shared tuple. That bound already allows arbitrary affine readouts. At the first witness, every first-coordinate variation is the sum of a baseline span element and $\delta R_1=x(\delta L+\delta M)$. Both summands have zero $y^2$ coefficient, even when the direction freely varies the second stage and both readouts. At the second witness, vary the first left operand by $y$ and the first readout by $-S_2$. The first coordinate varies by $y(x+y)-xy=y^2$, while the second stays fixed. Lean checks the two output identities, span equality, minimality and obstruction values. [Minimal controls](../../../lean/CRT/Algebraic/Deformation/Results/Minimal.lean) · [Exact shared tuple bound](projective-product-cancellation.md)

For comparison, the single nonzero homogeneous quadratic product $LM$ has quadratic variation $L\cdot V+M\cdot V$ for the vector space $V$ of linear forms. Rescaling or swapping the two nonzero factors leaves this subspace as it is. Unique factorization fixes the two factor lines of the same nonzero quadratic over $\mathbb C$. This paper calculation motivates using a shared two-output block where distinct bases of the common quadratic span give genuinely different operands.

## Exact parameter paths at the minimal witnesses

At the mixed witness set $S_1=(x+\tau y)(x+y)$, $S_2=xy$ and use the readout $(S_1-(1+\tau)S_2,S_2)$. Its output is exactly $(x^2+\tau y^2,xy)$. The same construction works with any polynomial $q(\tau)$ with $q(0)=0$ in place of $\tau$. At the square witness, taking the coefficient of $\tau$ in any polynomial path with this output would lift $(y^2,0)$, contradicting the obstruction. This applies when every operand and readout slot is allowed to vary. After the target is pulled back by $\tau\mapsto\tau^2$, the square witness also lifts it. Its first gate becomes $(x+i\tau y)(x-i\tau y)$, and the second gate and the two readouts stay at their baseline values. [Checked paths and nonexistence](../../../lean/CRT/Algebraic/Deformation/Results/MinimalPath.lean)

For a holomorphic germ path, its Taylor coefficients through order one give the same obstruction by the dual-number calculation. This extension to germs is a paper argument. The mixed path exists on the full parameter line, while the square point obstructs even a local lift of the unramified target. This is the coefficient analogue of comparing extensions of a specified witness with availability of its observable on a larger domain. [Maximal nonglobal domains](../eml/maximal-mel-domains.md)

Each scalar specialization of the mixed path is a two-product witness. Projection onto the coefficients of $x^2$ and $xy$ gives independent coordinate vectors and kills every affine polynomial. The shared rank bound then shows that the minimum is two at every scalar, including zero. [Checked specialized budget](../../../lean/CRT/Algebraic/Deformation/Results/MinimalRanks.lean)

## Exact ranks and the two-term complexes

Let $W=\mathop{\mathrm{span}}(1,x,y,x^2,xy)$. At either witness the readout variations independently supply $W$ in each coordinate. For the mixed witness, adding the second readout to the first converts the two readouts to the earlier and later registers. The checked matrix transport applies the same basis change to the tangent spaces. In those coordinates the two rows vary independently. The earlier gate only uses the fixed input variables. At the later gate, the baseline operands also use only the inputs, yet a coefficient direction may enable a reference to the earlier register $R$.

| Witness | Earlier row image | Later row image | Rank | Kernel dimension |
| --- | --- | --- | ---: | ---: |
| Square | $W$ | $W+\langle y^2,x^3,x^2y\rangle$ | 13 | 11 |
| Mixed | $W+\langle y^2\rangle$ | $W+\langle y^2,x^3+x^2y,x^2y+xy^2\rangle$ | 14 | 10 |

Lean checks both inclusions of the image descriptions by expanding the actual slots and constructing directions for arbitrary coefficients in these row spaces. In the later row the cubic generators are $Rx$ and $Ry$. The coefficients of $x^3$ and $x^2y$ separate them by a triangular system. The earlier row at the mixed witness gains $y^2$ from the first left-operand direction. Coefficients of the remaining monomials prove independence. Counting all operand and readout slots gives $2(3+4)+2\cdot5=24$ and rank-nullity gives the kernel dimensions. The kernels are therefore not linearly isomorphic, so these two-term complexes cannot be quasi-isomorphic even after forgetting how their images sit in the same output space. The degree-four binary target has 15 monomials per component and dimension 30. Its two cokernel dimensions are 17 and 16. These dimension statements use the bounded target. [Checked rank and quotient calculations](../../../lean/CRT/Algebraic/Deformation/Results/MinimalRanks.lean)

For an explicit calculation with this differential, see [choosing six measurements by character](probe-reconstruction.md#choosing-six-measurements-by-character). Two readout coefficients suffice to distinguish a missing representation from a poor choice of seed.

## What can a finite batch detect?

Fix the program shape and vary all its complex slots. For a batch $Z$ of
inputs in $\mathbb C^r$, let $S_Z$ evaluate every output on those inputs.
The realization $\rho$ and its first variation factor through the same
degree box, with $b=2^t$ for $t$ products. Evaluating the constant and
linear parts of the dual output gives $S_Z\rho$ and $J_Z=S_ZJ_P$.
Consequently no batch increases rank. A product grid with $b+1$ distinct
complex numbers per axis separates the box by polynomial interpolation.
It attains the **maximum** batch rank and preserves every lift fibre over
a sampled polynomial target. The grid need not be smallest.
[Checked evaluation and rank](../../../lean/CRT/Algebraic/Deformation/Batch.lean)

For the two minimal witnesses, the [same 25 inputs](../../../lean/CRT/Algebraic/Deformation/Results/BatchWitness.lean)
give identical observed values but ranks 13 and 14. They still distinguish
the lift of $(y^2,0)$ through the mixed witness from its obstruction at the
square witness. The kernel dimensions remain 11 and 10. The cokernel
dimensions 17 and 16 are relative to the 30-dimensional image of the
degree box. The full 50-entry table has another 20 dimensions of
interpolation constraints. First-order separation leaves the ramified
path above intact.

This is a polynomial analogue of the finite-batch functional dimension
of Grigsby, Lindsey, Meyerhoff and Wu in [Functional dimension of feedforward ReLU neural networks](https://arxiv.org/abs/2209.04036)
(Definition 4.12). Their definition uses batches of parametrically smooth
inputs; the connection with the neural tangent kernel is developed in
Section 6. See also the [research discussion](https://github.com/barriecooper/computational-representation-theory/issues/299).
Lean checks algebraic jets. On paper the slot formulas are polynomial,
so the dual linear term is also the complex derivative. Restricting both
spaces to real scalars doubles the rank of this complex-linear map.
A real ReLU comparison must instead specify inputs where evaluation is
differentiable in the parameters. Neither smoothness at a kink nor a
polynomial degree bound transfers to that model.

### Equal rank and unequal repair costs

Choose inner products on directions and observations, and write $A$
for the matrix of $J_Z$ in those metric coordinates. The empirical
tangent Gram operator $AA^*$ is the [Hodge operator with zero outgoing differential](../../../lean/CRT/Algebraic/Deformation/BatchMetric.lean).
Its image is the attainable space and its kernel is $\ker A^*$.
The shortest least-squares lift $u$ is perpendicular to $\ker A$ and
$y-Au$ is the orthogonal obstruction. A positive lower gain $s$ on the
kernel complement gives $s\lVert u\rVert\le\lVert y\rVert$.
Likewise a fixed injective evaluation has a positive lower gain in
finite dimensions. Exact lift feasibility survives sampling, while
least-squares distances depend on the metric.

For a [seven-slot example](../../../lean/CRT/Algebraic/Deformation/Results/SlotEnergy.lean)
store $x\cdot 0$ and read out $x+a(x\cdot 0)$ with $a\ne0$.
The product is deliberately redundant. All scales give the identity
and the same attainable space. Only the slope of the second operand
can supply the quadratic term. To lift $x^2$ its variation must be
$1/a$, and setting every other variation to zero suffices. The minimum
sum of squared slot moduli is therefore $1/|a|^2$, also on separating
batches. Doubling the readout scale quarters this cost while increasing
the size of that slot. This compares absolute parameter changes at
marked realizations. It gives no improvement in input stability, bit
precision or learning performance. For a network with shared parameters,
the comparable experiment would keep parameter tying and a fixed
parameter metric, then compare the cost of the same requested output
change alongside batch ranks.

## Morphisms and scope

The coefficient differential gives the two-term complex from coefficient directions to output directions. An actual differentiable coefficient map and an output map that intertwine evaluation give a commuting square after differentiation. Lean checks the case that selects or repeats readouts by an index map: the product block stays fixed and the same index map acts on readout coefficients and polynomial output directions. The square takes kernels to kernels and descends to the quotient of output directions by liftable directions. For a scalar matrix $A$, the actual transformed readouts are the corresponding linear combinations of affine readouts. Operand directions stay fixed and readout directions are multiplied by $A$. An inverse matrix gives linear equivalences on coefficients, outputs, kernels and obstruction quotients. [Checked readout combinations](../../../lean/CRT/Algebraic/Deformation/ReadoutMix.lean)

Fixed affine substitution $x_i\mapsto a_i+\sum_j B_{ij}z_j$ gives a second commuting square. Substitute this expression into each operand form and readout, accumulating the new constant and input coefficients while keeping the older-register coefficients in their slots. The recursive transformation keeps the stored product budget. The general semiring evaluator verifies this replay at all stages, and the dual-number calculation transports both the baseline evaluation and the first variation. Polynomial substitution acts on the target, and the square induces kernel and quotient maps. Specializing $y$ to zero sends the square witness's nonzero obstruction for $(y^2,0)$ to zero. [Checked affine replay](../../../lean/CRT/Algebraic/Deformation/AffineTransport.lean) · [Specialization control](../../../lean/CRT/Algebraic/Deformation/Results/MinimalRanks.lean)

A varying coordinate map would add its own variation term. The existing existential polynomial-prefix or suffix replay chooses affine forms from a span. A tangent comparison for that replay requires an explicit map on slots, with the source prefix frozen if only the target directions are being transported. Allowing free prefix coefficients enlarges the permitted directions. Thus neither existential replay nor the cost of a semantic meet provides a map on these complexes. The non-submodular meet example constrains reuse of stored products. Here the equal spans already fail to determine infinitesimal output liftability. [Semantic overlap](semantic-overlap-and-graded-support.md) [Readout transport](../../../lean/CRT/Algebraic/Deformation/Tangent.lean)

The earlier based equation complex sends state variations to constraint residuals at a selected solution. Split auxiliary extension there uses explicit reconstruction and a checked contraction. The coefficient complex instead uses a marked witness and its allowed coefficient variations. Eliminating internally determined registers by forward recurrence produces its differential. Equality of the observable, the readout span and the stored budget does not suffice to identify the images inside the common output space, as the two minimal programs show. This is an obstruction to descent along a quotient that forgets the coefficient point and keeps the indicated output coordinates. A comparison that preserves obstruction classes needs specified morphisms and their action on coefficient and output spaces.

A paper padding control illustrates the distinction. Append a $0\cdot0$ register that every baseline readout ignores. Its state equation contributes an identity block in the new state variable. In the coefficient calculation the new product has zero derivative, and every new readout slot multiplies the baseline zero register. The padded differential therefore factors through projection to the old slots. Its image agrees with the old one and its kernel gains the newly permitted coefficient directions. Freezing the new slots removes those extra directions. [Based equation complexes](deformation-and-obstruction.md) · [Representation morphisms](../../research/representation-morphisms.md) · [Checked contractions](../../../lean/CRT/Transformations/PresentationContraction.lean)

The observer foundations give a separate example of specified transport. Their maps intertwine event updates and preserve the resulting readings under a fold. Here the transported data are coefficient directions and output residual classes. The two settings use different source and target data. [Event observer transport](../../../lean/CRT/Execution/Observers/EventObserver.lean) · [Observed execution](../../../lean/CRT/Execution/Observers/EventExecution.lean)

Dual-number tangent spaces provide the standard first-order framework. Arithmetic-circuit polynomial parameter maps, tangents to tensor factorization and secant varieties, and approximative complexity provide adjacent geometric viewpoints. The checked obstruction is based at one coefficient point. Images over several witnesses, tangents of their closures, and border complexity require additional arguments. Higher-order deformation theory, general derived comparisons and intrinsic cost lower bounds remain separate questions. [Stacks Project, Tangent spaces](https://stacks.math.columbia.edu/tag/0B28) · [Raz, Elusive Functions and Lower Bounds for Arithmetic Circuits](https://theoryofcomputing.org/articles/v006a007/) · [Landsberg, Secant varieties and the complexity of matrix multiplication](https://arxiv.org/abs/2208.00857) · [Bürgisser, Clausen and Shokrollahi, Algebraic Complexity Theory](https://doi.org/10.1007/978-3-662-03338-8)

Issue #192 factors the actual differential through a finite chronological register path sum. Equal internal quiver representations can still have different coefficient response ranks. [Register quivers and coefficient response](register-quiver-transfer.md)

## Framed state equations and coefficient geometry

A framed linearized system has a state derivative $L:V\to W$, a permitted forcing map $B:P\to W$, a state readout $C:V\to Y$, and a direct readout $D:P\to Y$. The obstruction of $p$ is the class of $Bp$ in the cokernel of $L$. A nonempty lift fibre is translated by the kernel of $L$. Its output fibre is translated by the image of that kernel under $C$. On admissible parameters the resulting class in the quotient of $Y$ by that image is linear and independent of how a lift is chosen. A specified map of framed systems carries solutions, readouts and obstruction classes through actual commuting squares. [Framed linearized systems](../../../lean/CRT/Algebraic/Deformation/Lifting/Framed.lean)

A framed isomorphism gives an equivalence of actual lift fibres over the transported parameter and reflects attainable readouts, vanishing of the forcing obstruction, and membership in the readout ambiguity. A zero comparison from the free-state control erases the nonzero forcing class of $1$ and sends its nonzero ambiguity value $1$ to zero. In series, the composite state stores the upstream state, shared value, and downstream state. Its middle residual requires the shared value to equal the upstream readout. The composite attains precisely the outputs for which some shared value has both actual lifts. This statement includes parameters for which one or both lift fibres are empty. [Fibre comparison and series](../../../lean/CRT/Algebraic/Deformation/Lifting/Framed.lean)

Triple series reassociation reorders the same state entries and equation residuals. The four framed squares identify both bracketings and give actual lift equivalences with preserved observations. For invertible upstream state, eliminating that state and its shared readout leaves the actual downstream fibre, with a unique inverse reconstruction of the two eliminated entries. In the ranked instance the downstream parameter is the actual program differential $J$. For joint replay, the actual ranked lift is obtained by assembling the prefix dual registers and the transported target dual registers, then taking their chronological tangent components. The whole replay comparison now pulls back the ranked system along the actual joint direction map. It identifies the resulting system with two chronological register blocks by inverse linear state and residual maps. The prefix residual is the actual ranked prefix equation and has no contribution from downstream state. The downstream residual and readout retain the couplings of the replayed program. Both descriptions use the same joint parameters and outputs, and all four framed squares commute. The map to the unrestricted replay system uses the specified joint direction map on parameters. The isomorphism is between systems over the joint parameter space. It gives the actual assembled witness and its joint differential readout. [Series associativity and elimination](../../../lean/CRT/Algebraic/Deformation/Lifting/Framed.lean) · [Ranked series](../../../lean/CRT/Algebraic/Deformation/Lifting/Ranked.lean)



The inverse of the actual ranked residual is the existing finite register transfer. With the program's forcing and readout maps, elimination gives the existing coefficient differential $J$. Restricting this comparison to joint replay gives exactly the sum of the prefix and target responses. The state residual, the resulting coefficient differential and the chart transition each act on their own spaces. [Ranked comparison](../../../lean/CRT/Algebraic/Deformation/Lifting/Ranked.lean) · [Joint replay](joint-replay-obstructions.md)

At a translated quadratic critical point the marked state slope is the transverse derivative of the power-two chart scaled in the target by $-a$. In the rational critical control with $a=1$ and $z=1/2$, a unit input increment has no lift at fixed parameter. Allowing parameter increment $-4$ cancels its forcing. This is an explicit comparison of linearized equations. The cubic ramified example still obstructs higher-order lifting. [Quadratic comparison](../../../lean/CRT/Algebraic/Deformation/Lifting/QuadraticComparison.lean) · [Ramified feedback](feedback.md#actual-ramified-lifts-and-the-state-obstruction)

[Bounded-cost coefficient geometry](coefficient-geometry.md) gives the finite polynomial parameterization and a closed rank obstruction for the exact shared-product model.
