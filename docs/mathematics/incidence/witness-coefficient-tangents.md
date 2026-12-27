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

## How far should the network move?

With eight scalar readings, a known zero baseline and total Euclidean noise 0.1, can we distinguish quadratic slopes zero and 0.2? **Yes with opposite parameter steps, no with a single positive step**, under the bounds below. This tests a chosen path. Even a mixed network can stay still.

| Assumption | Experiment |
|---|---|
| Query | First output at $(0,y)$, real $0\le y\le2$, one charge per reading including repeats |
| Path | Same two gates and same slot polynomials for all queries, complex coefficients, real steps $0\lt t\le T$ and negative steps only when accessible |
| Signal | $q(t)y^2$ plus unknown affine terms in $y$, with $q(t)=ct+bt^2+et^3$ |
| Bounds | $\lvert b\rvert\le B$, $\lvert e\rvert\le C$, unrestricted intercept and slope drift, known baseline. The worked comparison uses $T=B=1$, $C=0$ |
| Error | One closed ball of radius $\delta$ for the concatenated raw complex readings, absolute error in $c$ |

### Which paths are legal?

In the [minimal construction](#exact-parameter-paths-at-the-minimal-witnesses), multiply $x+l(t)y$ by $x+h(t)y$, retain the other product $xy$, and subtract $(l+h)xy$ from the first product. Add readout slots $A(t)+L(t)y$. These are polynomials with $A,L,l$ zero at zero. Take $h=1$ and $l=q$ for the mixed witness. This realizes every polynomial $q$ vanishing at zero. For the square witness take $l=t$ and $h=bt$. Its quadratic response starts at second order, consistent with the [tangent obstruction](probe-reconstruction.md#a-network-diagnostic-without-symmetry). At step one the unit linear and unit quadratic paths agree, despite different derivatives. At a single positive step a slope change $s$ can be hidden by a curvature change $-s/t$ only when the allowed difference includes it.

At fixed positive step any desired affine adjustment is achieved by linear slot drift divided by that step. Opposite adjustments at opposite steps use the same drift. This proves reachability for the lower bounds even with a common path. Fixed gate count imposes no uniform slot cap. For example the moving mixed gate coefficient is bounded by $|c|T+BT^2+CT^3$ on the interval, and the compensating register coefficient moves by the same amount. A slot cap could exclude the affine corrections or large slopes. No such cap is assumed.

### Optimal spatial placement

Let $D$ be the Euclidean distance from the sampled quadratic column to the complex span of the constant and sampled input columns. Orthogonally project off that span. The remaining column $v$ has norm $D$. If there are at most two distinct inputs an affine function interpolates the quadratic and no slope guarantee is possible. Three distinct points suffice by polynomial root counting.

For three sorted locations with adjacent gaps $a,b$, the contrast $(b,-a-b,a)$ kills both nuisance columns and returns $ab(a+b)$. Unless all coincide this spans their orthogonal complement. Thus

```math
D^2=\frac{a^2 b^2(a+b)^2}{a^2+(a+b)^2+b^2}.
```

The secant lowered by $ab/3$ leaves errors $ab(1,-2,1)/3$, so $D^2\le2/3$ because $ab\le1$. Equality requires the endpoints and midpoint and is attained there. With equal spatial gaps $s$ this recovers $2s^2/\sqrt6$ for the distance.

For $n$ readings the affine candidate $2y-1/2$ leaves $(y-1)^2-1/2$, bounded in modulus by one half. Hence $D\le\sqrt n/2$. Equality requires support on zero, one and two and residual orthogonality to both columns. The endpoint counts must agree and their sum must equal the midpoint count. Repeat the block $(0,1,1,2)$ for every multiple of four. Under individual absolute caps $\epsilon$, the aggregate bound grows as $\epsilon\sqrt n$. Repeats cannot defeat a coherent error of the same sign at each copy.

This is the classical Chebyshev alternation mechanism for estimating a leading coefficient, related to [Elfving's optimal allocation](https://doi.org/10.1214/aoms/1177729449) and Kiefer and Wolfowitz, “The equivalence of two extremum problems” (1960), for the wider design framework. Here the budget is deterministic and counts actual observations.

### Recovering the slope

Project the raw vector off affine columns, take its Hermitian inner product with the unit residual in the first argument, and divide by $tD$. Put $A_0=\delta/D$. For a quadratic path the exact one-sided minimax error is

```math
R_+(t)=Bt+A_0/t.
```

Indeed the shift is $bt$ and the projected noise contributes at most $A_0/t$. For slopes $\pm R_+$ choose opposite curvature of magnitude $B$, remove the fitted affine parts and cancel the two remaining vectors by opposite noises of norm $\delta$. Both yield zero data. For positive noise and curvature choose $\min(T,\sqrt{A_0/B})$ by balancing the terms. With zero curvature choose the cap. With zero noise and positive curvature the infimum zero is unattained. If both vanish every step works.

With readings at both signs take half the difference before the same recovery. Its noise norm is at most $\delta/\sqrt2$ by the joint ball, attained by opposite errors. The even term cancels. The exact error with cubic drift is

```math
R_{\pm}(t)=Ct^2+A_0/(\sqrt2\,t).
```

Here $D$ uses only the locations at one sign. The same lower construction uses cubic shifts $\mp Ct^2$ and zero even term. With both terms positive the optimum is the smaller of the cap and $(A_0/(2\sqrt2 C))^{1/3}$ by differentiation. Zero cases follow the same rules. At one sign a cubic adds $Ct^2$ to the quadratic bound. More generally each higher coefficient bounded by $M_j$ contributes at most $M_j t^{j-1}$ after division, with even powers absent in the centred rule. This is the deterministic truncation versus amplification trade-off of numerical differentiation. Exact adversaries require independently attainable coefficients. Unrelated paths at opposite signs need not cancel.

For two slopes with independently adversarial nuisance the closed data sets are disjoint exactly when the separation exceeds twice the appropriate radius. At equality the midpoint is shared. Smaller separations follow by scaling the opposite adversaries and translating both slopes. If curvature must be identical across alternatives, its contribution cancels in pairwise distances. If even the affine terms are shared, replace $D$ by the raw quadratic norm for that conditional comparison. An unknown common offset across repeated experiments is different from allowing separate fits to a single observation.

### Eight readings and the signed ceiling

The [prediction](https://github.com/barriecooper/computational-representation-theory/issues/403#issuecomment-8098442071) compares a conventional forward difference using two balanced blocks against one block per sign. Run [the exact replay](finite-step.py) with Python and SymPy 1.14. It specializes the gate products and readout, fits both affine columns, and constructs opposite data cancelled by noise of exactly 0.1.

| Protocol | Step magnitude | Worst coefficient error | Separation 0.2 |
|---|---:|---:|---|
| Best common positive step | 0.265915 | 0.531830 | ambiguous |
| Opposite steps | 1 | 0.070711 | guaranteed |
| Opposite steps with cubic cap one | 1 | 1.070711 | ambiguous |

In fact no fixed signed schedule with $n$ scalar queries beats $2\delta/(T\sqrt n)$ on the quadratic family. Choose linear-in-step affine drift to leave only $t_i((y_i-1)^2-1/2)$ per unit slope. Its total norm is at most $T\sqrt n/2$. Opposite slopes at that radius can therefore be hidden even with zero curvature. Balanced opposite blocks attain this lower bound for multiples of eight. This comparison charges each sign and uses no baseline queries. An unknown baseline needs cancellation or an explicit extra budget.

[Lean declarations](../../../lean/statements/incidence.md#finite-network-design) check path specialization and reachability, the unit collision, distances, projected risk, capped one-sided inequality, centred reduction, ball intersection and signed energy ceiling. Identifying the path parameters with the abstract shifts, equality counts, binary interpretation, signed optimality argument and higher-degree calculus above are paper steps. The table is independently replayed. No statistical, training or runtime conclusion follows.

### What if the moving slots are bounded?

**With eight readings, quadratic motion, a slope cap of one, unit horizon, unit displacement ceiling and total noise 0.1, take all readings at the top of the interval if both affine slots are fixed.** Split them equally across the two signs. The worst error is about 0.00884, one eighth of the unrestricted-drift optimum. When the linear drift cap alone binds, move half the readings to a second location determined by the cap. The old three-location allocation returns when both affine caps are sufficiently large. These results concern one marked implementation. [Lean](../../../lean/statements/incidence.md#finite-network-design) checks the kernel minimax theorem, its scaled schedule instance and the two-query optimum without affine drift at unit horizon. The explicit row support formula, envelope reduction, general design transitions and step-size calculations are paper arguments. The [exact controls](bounded-step.js) use integer arithmetic.

#### Which parameters move?

Take the two products $(x+q(t)y)(x+y)$ and $xy$. Give the second register coefficient $-(1+q(t))$, and add $ta+t\ell y$. The result is $x^2+ta+t\ell y+q(t)y^2$, with $q(t)=ct+bt^2+et^3$. Thus the four displacements from baseline are $q,-q,ta,t\ell$. The compensator starts at minus one. A bound on its absolute value is different from a displacement bound. The known baseline vanishes at $x=0$. One complex tuple is used on every row of a hypothesis.

Impose nonnegative finite caps $A,L,S,B,C$ on the moduli of $a,\ell,c,b,e$, respectively. Optionally impose **also** a common displacement ceiling $M$ on each moving slot throughout the real interval $[-T,T]$, even for a forward experiment. Here $T\gt0$. Replace $A,L$ by their minima with $M/T$. For $C=0$ the remaining exact test is

```math
T^2|c|^2+T^4|b|^2+2T^3|\Re(c\overline b)|\le M^2.
```

Indeed, at a given magnitude take the larger squared modulus over both signs. Every term is nondecreasing in the magnitude. In particular $|c|\le M/T$, attained when $b=0$ and the slope cap permits. For cubics check both endpoints and all interior real zeros of the derivative of $|q(t)|^2$, treating a constant polynomial separately. The uniform estimate $TS+T^2B+T^3C$ is sharp over the entire box by alignment. For one path it may overestimate severely. With $T=1$, $q=t-t^3$ vanishes at both ends but peaks at $2/(3\sqrt3)$ in modulus. Speed would constrain $q'=c+2bt+3et^2$ and the two affine coefficients instead.

A schedule consists of $n\ge1$ fixed scalar queries $(t_i,y_i)$, $0\le y_i\le2$, $0\lt |t_i|\le T$. Forward means positive steps only. Signed access permits either sign. Every duplicate and each sign costs one. Add one arbitrary complex vector of Euclidean norm at most $\delta$ to the raw readings. No fresh drift or noise budget is granted at a new point. These formulas do not cover arbitrary realizations, higher-order affine motion or an unknown baseline.

#### A certificate for any fixed schedule

Write $v_a,v_\ell,v_c,v_b,v_e$ for the sampled columns $t,ty,ty^2,t^2y^2,t^3y^2$. For the independent discs the exact minimax error over **all** estimators is

```math
\min_w\left(S|1-w(v_c)|+A|w(v_a)|+L|w(v_\ell)|
+B|w(v_b)|+C|w(v_e)|+\delta\|w\|_2\right)
=\max_{\text{feasible zero readings}}|c|.
```

Here $w$ is a complex-linear row. Zero is allowed. To prove equality take the max norm on five complex coordinates and one Euclidean noise vector. Scale each block by its radius **inside** the measurement map $H$ and the target $f$. The unit ball maps onto precisely the allowed inputs, also when radii vanish. The right side is the norm of $f$ restricted to $\ker H$, attained by compactness. Opposite hidden inputs have the same readings and targets distance twice their modulus apart. This lower bound uses no linearity of the estimator.

Extend the restriction to a complex functional $E$ on the full product with unchanged norm by Hahn–Banach. Then $f-E$ vanishes on the kernel, hence equals $wH$ for some linear row on the image, extended arbitrarily to the observation space. Its worst error is exactly the restriction norm. For each row the independent complex discs can align every contribution in phase and the Euclidean block can use the conjugate row direction. Zero terms need no phase. This gives the displayed sum and proves the minimum is attained even with dependent columns. This uses the same opposite-data principle as [noisy interpolation](regular-pencils.md#a-row-test-for-arbitrary-measurements), now allowing bias on the target itself.

For a simultaneous displacement cap, use the span of the feasible tuples with the gauge of that body as norm, including the noise block. The body is compact, convex and complex balanced and absorbs its span. Thus the same proof applies. The error is the support of the **intersection** evaluated at the residual row, not the sum of separate prices for each constraint. In particular the zero rule always achieves the effective slope cap.

#### Choosing spatial locations under both affine caps

Take $C=0$. Use $r=\delta/(T\sqrt n)$ and $S_0=\min(S,M/T)$, dropping the second term without a physical ceiling. The following scalar test gives a universal lower bound for all fixed signed schedules and the **exact approximate-design optimum**. Here approximate design means fractions of a total mass $n$, with each row multiplied by the square root of its mass and one joint noise ball. It is also the exact integer optimum whenever the indicated counts exist.

For $r\gt0$ find the largest $s\gt0$ passing this test:

```math
u=\min\left(1,\frac L{2s},\sqrt{\frac{A+r}{s}}\right),\qquad
a_*=\max(-A,su^2-r),\qquad
a_*+4s(1-u)\le r .
```

The result is $\min(S_0,s)$. Each bisection step takes constant arithmetic work including a square root. Averaging and applying the chosen row take linear work in the number of raw readings. These are arithmetic counts without bit complexity or a charge for computing the design inside the network. The test ignores the slope cap until the last step. One can bisect on $[r/4,2r]$. At zero noise use the three locations 0, 1, 2 with both signs to recover exactly when enough queries are available.

**Why the test works.** Seek a real quadratic $p(y)=a-my+sy^2$ of norm at most $r$ on $[0,2]$ with the two affine caps. Negative $m$ can be replaced by zero, reducing the maximum while keeping the minimum at zero's value. For $m\gt2s$, reduce it to $2s$. This raises the minimum and leaves the maximum at zero's value. For $m=2su$ with $0\le u\le1$ the minimum is $a-su^2$ at $u$, the maximum $a+4s(1-u)$ at 2. The test takes the smallest legal intercept for this minimum and the largest possible $u$. If this choice fails no smaller permitted vertex works because both $-A+4s(1-u)$ and $s(2-u)^2-r$ decrease with $u$. Feasibility is closed and preserved on scaling down. The constant affine choice zero permits $r/4$ and the spread is at least $s$, forcing $s\le2r$. At the optimum the last test is tight by continuity.

Take $c=s$, $\ell=-2su$, $a=a_*$ and $b=0$. Each raw entry has modulus at most $Tr$, so a single admissible noise vector hides this tuple. Scale the **entire** tuple down if $S_0$ binds. This also verifies every physical displacement. The two signs of the tuple give the universal lower bound. Conversely, use the zero rule if clipped. Otherwise the following rows attain the bound. Write $D_y$ for the average of the readings divided individually by their signed steps at location $y$, using equal counts at $T$ and $-T$. It contains $a+\ell y+cy^2$ plus noise. Curvature cancels. For a combination of these averages, allocate fractions proportional to the absolute row coefficients. Cauchy–Schwarz gives noise price $r$ times their sum of absolute values. Indeed fractions $f_y$ give price $r\sqrt{\sum_y |w_y|^2/f_y}$ before optimization. Omit unused rows.

| Active condition at the optimum | Decoder | Worst error before slope clipping |
| --- | --- | --- |
| $a_*=-A$ and $2su=L$ | $D_2/4$ | $(r+A+2L)/4$ |
| $a_*=su^2-r$ and $2su=L$ | $(D_2-D_u)/(4-u^2)$ | $(2r+L(2-u))/(4-u^2)$ |
| $a_*=su^2-r=A$ and $0\lt u\lt1$ | $(uD_2-2D_u)/(4u-2u^2)$ | $((2+u)r+(2-u)A)/(4u-2u^2)$ |
| $u=1$ | $(D_0-2D_1+D_2)/2$ | $2r$ |

In each row the displayed expression equals $s$ by the tight endpoint and the indicated active constraint. The second row cancels intercept, the third cancels linear drift. The branches exhaust the minimum defining $u$. If $u=1$, tightness requires $a_*=r$ and $s=2r$. Otherwise either the slope of the affine term binds or $su^2=A+r$. Zero affine caps give the first row. Integer counts must realize the proportions **and** split each used location evenly by sign. Thus the first two rows work for multiples of two and four respectively, the fourth for multiples of eight. The third needs proportions $u:2$ at $2,u$ and may require fractional weights. Rounding yields an upper bound using the unoptimized noise formula. The fixed-schedule dual remains exact.

The fractional optimum equals the former $2r$ exactly when $S_0\ge2r$, $L\ge4r$ and $A\ge r$. Indeed the spread forces $u=1$ and then $a_*=r$. These conditions suffice for multiples of eight. Necessity of the full threshold for arbitrary integer budgets does not follow from approximate design. With no affine drift the old balanced placement loses strictly if the slope cap is slack. Even with curvature fixed at zero its signal has squared spatial norm 36 across eight readings, versus 128 at the endpoint. Opposite slopes of size $\delta/(6T)$ are hidden on that old list whenever permitted.

#### How much is a second sign worth?

For a common magnitude $h\in(0,T]$, put $d=\delta/(4h\sqrt n)$. First take no affine drift, no cubic and even $n$. At one positive step the exact optimum over locations is $\min(S,d+Bh)$ without a displacement cap. The endpoint average divided by $4h$ gives the upper bound. For a matching hidden input take $c=d+Bh$, $b=-B$ and scale down together as necessary. With opposite signs the optimum is $\min(S,d)$ by cancellation and the hidden input $c=d,b=0$ before clipping. Both lower bounds work for any locations at that magnitude. At positive noise and $B\gt0$ the best common forward step without displacement clipping is the smaller of $T$ and $\sqrt{\delta/(4B\sqrt n)}$. Signed quadratic access prefers $T$. This does not optimize over unequal forward steps.

With the full symmetric-interval displacement bound put $K=M/T$. Signed error becomes $\min(S,K,d)$. Forward error becomes

```math
\min\left(S,K,d+Bh,\frac{Td+hK}{T+h}\right).
```

Indeed $c$ is the convex combination of $c+hb$ and $c-Tb$ with weights $T/(T+h)$ and $h/(T+h)$. Apply the first weight to the endpoint estimate of $c+hb$ and drop the second term, bounded by $K$. For the lower bound let $c$ be the displayed minimum and $b=-\max(0,c-d)/h$. Then $c+T|b|\le K$ and $|b|\le B$. This one path fits the whole physical interval. For instance with $T=1$, $K=2d$, $h=1$, $B\ge d$ and $S\ge2d$, the forward error is $3d/2$ versus $d$ signed.

With cubic contamination and no displacement constraint, still with no affine drift, equal opposite steps give $\min(S,d+Ch^2)$, while common forward steps give $\min(S,d+Bh+Ch^2)$. The same adversaries use $e=-C$ and increase the unclipped slope by $Ch^2$ before scaling. For $C,\delta\gt0$ the signed minimizer is $\min(T,(\delta/(8C\sqrt n))^{1/3})$. At zero noise the infimum as $h$ decreases to zero need not be attained. With zero contamination larger steps weakly improve the noise term. A binding cubic displacement envelope or a variable-magnitude schedule requires a fresh optimization.

**Eight-reading controls.** Return to $T=B=S=1$, $C=0$, $\delta=0.1$, with common displacement ceiling one. Here $r=\sqrt2/40$. The former signed extremizer uses $(a,\ell,c)=(r,-4r,2r)$ and zero curvature, feasible for $A=L=1$. Fixing both affine slots excludes it and certifies error $r/4$. For $A=r,L=8r/9$, use $u=1/2$, $a=-7r/9$, $\ell=-8r/9$, $c=8r/9$. The two-site design has four readings at each location, two per sign. It attains $8r/9$ while the old balanced design has slack in the noise of this adversary at zero and one. Increasing only $c$ slightly keeps the caps and hides a larger slope there. For a positive-intercept example take $u=9/10$, $s=200r/121$, $A=41r/121$ and $L=4r$. Use counts 18 and 40 at the two sites for a 58-reading experiment with $r$ recomputed for that budget.

All radii compare worst-case estimation over the indicated centred set. A pair farther apart than twice an upper bound separates. To translate an opposite collision to another pair, check the caps and the full displacement on both translated paths. In particular the forward cancellation need not remain feasible after translation. None of these results changes the earlier free-drift table.
