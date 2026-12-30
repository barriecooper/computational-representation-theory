# Coefficient deformations of shared product witnesses

See [conditioning and recovery](probe-reconstruction.md#which-full-rank-measurement-survives-noise) for the projected variation and the binary network diagnostic.

A tuple of polynomials can have two minimum-cost shared programs with the same readout span and different first-order output variations. The distinction occurs at the coefficient points of the actual programs. [Issue #188](https://github.com/barriecooper/computational-representation-theory/issues/188)

[Which two readings protect the mixed witness?](probe-reconstruction.md#which-two-readings-protect-the-mixed-witness) keeps the same diagnostic line. A joint bound on three coefficient edits makes a guard possible with two readings even though the unrestricted affine nuisance prevents recovery.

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
tangent Gram operator $`AA^*`$ is the [Hodge operator with zero outgoing differential](../../../lean/CRT/Algebraic/Deformation/BatchMetric.lean).
Its image is the attainable space and its kernel is $`\ker A^*`$.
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

### When should the sample locations move?

Suppose you have **six** raw readings. In the last intercept example set $T=r=B=1$, $A=41/121$, $L=M=4$, $S=2$ and $C=0$. A fractional experiment would spend $54/29$ readings at 2 and the rest at $9/10$. Even the best rule on those two sites loses to this shopping list of pairs $(t,y)$.

```text
(+1, 2)     (-1, 2)
(+1, 0.91)  (-1, 0.91)
(+1, 0.91)  (-1, 0.91)
```

Subtract the known baseline, subtract the negative reading from the positive in each pair and divide by two. Call the first result $D_2$ and average the other two to get $D_v$. Return

```math
\widehat c=\frac{vD_2-2D_v}{2v(2-v)},\qquad v=91/100.
```

The worst error is below $1.65447$. On the old sites **every** fixed list and decoder costs at least $1.6545$. Moving slightly less, to $v$ near $0.909619$, achieves the global fixed optimum between $1.6544613$ and $1.6544614$. At that optimum two opposite paths separated in slope by twice the risk can both read zero. See the [Lean results](../../../lean/statements/incidence.md#finite-network-design) and [exact controls](integer-step.js). These statements concern the marked implementation. The list is chosen before seeing data.

**Check the transfer.** Keep the same $a,\ell,c,b$ throughout. With $q=tc+t^2b$ the mixed product $(x+qy)(x+y)$ contributes an unwanted $(1+q)xy$. Its readout coefficient on the other product is $-1-q$. Thus displacements are $q,-q,ta,t\ell$ and the baseline is $x^2$. The ceiling is redundant if $M\ge\max(TA,TL,TS+T^2B)$, as here. In general intersect $A,L,S$ with $M/T$ first, writing the resulting slope cap as $S_0$. The slope bound follows by differencing the displacements at opposite endpoints. These marginal caps suffice for our upper rows because they cancel curvature. Every lower construction in the curvature-free relaxation has $b=0$, so the marginal caps suffice there too. The full coupled constraint still matters for a general row.

#### Price one list first

Assume $T\gt0$, $n\gt0$ and $e=0$. The earlier fixed-schedule formula applies to independent discs by `Schedule.optimum` and `BallRecovery.minimax`, with the support calculation above. Conjugating a row preserves its price since all columns are real and the bodies are conjugation invariant. Averaging the two rows cannot increase the convex price, so real rows suffice. Repeated identical observations enter the noiseless part only through the sum of their weights. For total weight $w$ on $m$ copies, Cauchy–Schwarz gives squared norm at least $|w|^2/m$, attained by equal weights. This argument also applies to the joint physical support.

Fixing $b=0$ gives a lower bound on the original minimax risk. In this relaxation a query at $t$ can be simulated by scaling a maximal reading by $t/T$, a contraction of the joint noise ball. After correcting signs all locations therefore have the same available magnitude. A maximal paired schedule implements any compressed relaxed row at its original norm by equal splitting after sign correction. It cancels $b$ exactly. Replacing smaller steps this way for unknown $b$ without pairing has no such justification.

Take $k$ readings at 2 and $m=n-k$ at $0\lt v\lt2$, with both counts positive. Use maximal steps in the relaxation or even counts split equally by sign in the full problem. Put $H=\delta/T$, $r=H/\sqrt n$ and define

```math
D=2v(2-v),\quad h=\sqrt{v^2/k+4/m},\quad
F_k(v)=\frac{(2-v)A+Hh}{D}.
```

The shopping-list row has intercept gain $-(2-v)/D$, linear gain zero and slope gain one. Its raw noise price is $Hh/D$. This gives an upper bound. For a match at positive noise set

```math
s=F_k(v),\quad X=\frac{Hv}{kh},\quad Z=\frac{2H}{mh},\quad
a=A,\quad \ell=\frac{X-A-4s}{2},\quad c=s.
```

Then $P(y)=A+\ell y+sy^2$ has $P(2)=X$, $P(v)=-Z$, $2kX=mvZ$ and $kX^2+mZ^2=H^2$. The middle equality is the normal equation for least squares in $\ell$. The exact tests for this tuple are $|\ell|\le L$ and $s\le S_0$. Cancel $tP(y)$ at every raw coordinate and use opposite tuples. Even nonlinear rules must pay at least $s$. More generally scale the tuple by the smaller of one and $S_0/s$. If the scaled linear coefficient fits, the exact risk is $\min(s,S_0)$, using the zero rule when clipped. Equality of prices permits either rule.

If the linear test fails, use the following fallback. For trial $0\le c\le S_0$ minimize

```math
k(a+2\ell+4c)^2+m(a+v\ell+v^2c)^2
\quad\text{over}\quad |a|\le A,\quad |\ell|\le L .
```

Compare the minimum with $H^2$. Rotate any hidden tuple to make $c$ real positive and take real parts, which only decreases energy and slot magnitudes. Conversely real feasible values hide with zero curvature. The kernel formula and pairing prove that the largest passing $c$ is exact. Solve the two normal equations and test the four edges with their one-variable minimizers clamped to the edge. Flat edges permit either end. Feasibility is monotone by scaling. For an attaining row one can minimize the earlier convex row price on the two corrected averages with $b=0$, then expand evenly. This fallback makes no assumption about annihilating linear drift.

For a single occupied site $y\gt0$ the answer is $\min(S_0,(r+A+yL)/y^2)$ by direct cancellation and the average divided by $y^2$ or zero. Merge coincident sites first. At zero alone the answer is $S_0$. A site at zero together with 2 uses the box test directly. With zero noise enforce the equations exactly. At two distinct positive sites they give $a=2vc$, $\ell=-(2+v)c$, so take the largest slope fitting both and the slope cap. Three distinct paired locations recover exactly by interpolation. Empty data give the effective slope cap. Single-site and interpolation claims use the same relaxation or pairing convention.

#### Optimize the location and certify the count

For positive noise minimize the contrast price at each split. Write $N=(2-v)A+Hh$. The derivative has sign $N'D-ND'$. This expression increases strictly because $N''D-ND''\gt0$ and changes sign between the endpoints. The price diverges at both ends. There is a unique stationary vertex. To see why it is a vertex, differentiate $Ds=(2-v)A+Hh$. At stationarity $D's=-A+X$, hence $\ell=-2sv$. This alone optimizes a row. To prove that no other row or location wins we need a lower certificate.

Here is a sufficient test for a whole family. Take the interior fractional branch with $0\lt A\lt r$, $u\lt1$, $s_f=(A+r)/u^2=2r/(2-u)^2$, $2s_fu\le L$. Initially ignore slope clipping. Put $p_f=u/(2+u)$. Choose a count stride of one for all lists or two for lists made of opposite pairs at common locations. Bracket $np_f$ by adjacent interior stride counts $k_-,k_+$. For each compute the stationary $(v,s,X,Z)$ above. Require $2sv\le L$, $A\le Z$, and $X\ge Z$ on the smaller count, $X\le Z$ on the larger. Find **one** threshold $\tau$ satisfying, for both branches,

```math
v\le\tau\le2,\qquad -X\le s(\tau-v)^2-Z\le Z .
```

Equivalently intersect the intervals from $v+\sqrt{\max(0,Z-X)/s}$ to $\min(2,v+\sqrt{2Z/s})$. The smaller stationary risk is then a lower bound for the entire class before clipping.

Indeed $P(y)=s(y-v)^2-Z$ has modulus at most $Z$ on $[0,\tau]$ by its vertex and endpoints, and at most $X$ on $[\tau,2]$ by monotonicity there. Count the actual readings with $y\ge\tau$, say $j$. For $j\le k_-$ use the smaller-count polynomial, otherwise $j\ge k_+$ and use the other. In either case

```math
\sum_i |t_iP(y_i)|^2\le T^2(jX^2+(n-j)Z^2)
\le T^2(kX^2+(n-k)Z^2)=\delta^2.
```

This counts unsplit observations even on a many-site list. Scale each adversary down for slope clipping. If the winning split is implementable, its contrast or the zero rule attains the lower bound. A tie lets us select either winner. With stride one and even winning counts the optimum is thus **global over arbitrary fixed signed schedules**. With an odd count it is exact for $B=0$. For unknown curvature retain the lower bound and use a paired design for an upper bound, unless clipping already closes the gap. Stride two certifies only the paired class. A failed envelope test leaves the fixed-list results and fractional lower bound intact.

For the six readings, $\tau=17/10$ works at counts one and two. Lean uses an even simpler certificate below two. Take $a=A$, $\ell=-14/5$, $c=331/200$. The two modulus bounds below and above the threshold are $17/20$ and $34/25$. At two or more use the stationary polynomial for $k=2$ with $X=vZ$. This proves optimality without assuming a particular support.

For comparison on the **old** sites set $c=3309/2000$ and $a=A$. The least-squares choice is

```math
\ell=-\frac{2k(A+4c)+(6-k)u(A+u^2c)}{4k+(6-k)u^2}.
```

All seven choices fit. The largest squared residual is $10198448637001/1700050000000$ at $k=2$, strictly below six. Lean instead uses just two rational linear coefficients across the seven counts. At $v=91/100$ direct squaring gives $F_2(v)\lt165447/100000$. The matching tuple fits as well. Thus even without computing the optimal root the shopping list strictly improves on every old list.

#### How much can rounding cost?

If $S_0\le s_f$, zero already attains the fractional floor after clipping. Otherwise a realizable fractional split attains $s_f$ exactly. For instance with 58 readings take 18 and 40, split equally by sign. Conversely the fractional hidden polynomial has modulus $r$ only at $u,2$. Any smaller step or different location leaves noise slack, allowing a small increase of $c$ alone. Even on those sites a wrong count leaves room. For a wrong positive split the derivative in $\ell$ at the fractional tuple is nonzero. If the linear cap is slack, moving slightly downhill frees energy, again allowing an increase of $c$. The same argument covers an empty site. Thus for $2s_fu\lt L$ and nonintegral $np_f$ the loss is strict even for unpaired lists. This is a uniform gap since the closed list space allowing zero steps is compact and strict noise slack for each increased slope persists locally. In the paired class use nondivisibility by two instead. No necessity of pairing for arbitrary signed designs is asserted.

To bound the excess use the nearest positive implementable split $p=k/n$ at the old vertex. The identity

```math
\frac{u^2}{p}+\frac4{1-p}=(2+u)^2+
\frac{(2+u)^2(p-p_f)^2}{p(1-p)}
```

and $\sqrt{1+x}\le1+x/2$ give excess at most $r(2+u)(p-p_f)^2/(4u(2-u)p(1-p))$. With even $n$, both adjacent even counts interior and $p,1-p,u$ bounded below, this is $O(r/n^2)$ because $|p-p_f|\le1/n$. Reoptimizing cannot cost more. At a wrong split the old location need not even be stationary.

**Nearest can fail.** At $r=1$, $L=4$, $S_0=2$, take $u=83/100$ and $A=2u^2/(2-u)^2-1$. For ten readings the target count is $830/283\lt3$. Among paired designs four wins over two, with errors near $1.49161$ and $1.49410$ at their stationary sites. The lower envelope for at most two high readings certifies the latter bound for all such lists. For $B=0$, eight readings and $u=897/1000$ with the same prescription for $A$, three beats the nearer integer two. Both tests use $\tau=17/10$. Moving the second site up to or beyond the threshold would put all readings in the high class. Since $X\lt Z$ on the winning branch in each example, that leaves strict noise slack and permits a slope increase. Thus the nearer split cannot tie by moving its second site.

#### What does unknown curvature cost?

Buy eight readings with $u=.897$, $A=2u^2/(2-u)^2-1$, $L=4$, $S=2$, $0\le B\le1$, unit horizon and no cubic. Subtract the known baseline. Each reading gives $t(a+\ell y+cy^2)+bt^2y^2$ plus its share of one noise vector of squared norm at most eight. All four complex coefficients are common. The four displacements above fit $M=4$ even at the ends of the step interval.

| Cap | At 2 | At the interior site | Site | Minimax error |
| --- | --- | --- | --- | --- |
| Zero | ++− | ++++− | .922578757295… | 1.655993026… |
| One | +− | +−+−+− | .867382470147… | 1.656068430… |

Each sign costs one reading at unit magnitude. For $k$ high readings and $m=8-k$ others set $q=mv/(2k)$, $D=mv(2-v)$. Multiply each reading by its sign. Return $q$ times the sum at 2 minus the interior sum, all divided by $D$. The gains on the intercept, linear term and target are $-1/(2v),0,1$. Sign sums $i,j$ leave curvature gain $(4qi-jv^2)/D$. Add its absolute value times $B$ to the stationary price. For the odd row $i=1,j=3$ minimizes the leakage up to reversal, by comparing $4q/v^2$ with the odd integers and checking $i=3$. This row beats pairing through .000718.

For the exact entries solve

```math
z=sv^2-A,\qquad A+4s(1-v)=qz,\qquad (kq^2+m)z^2=8.
```

Use the site intervals starting at the displayed twelve decimal places with width one trillionth. The [Lean comparison](../../../lean/statements/incidence.md#finite-network-design) isolates roots even more tightly. Its price intervals start at the displayed nine places with width one billionth. The increase lies between 75403 and 75405 billionths. The stationary adversary uses $\ell=-2sv$. With $\tau=1.7$, the two-count root has $q\gt1$ and covers at most two high readings. The three-count root has $q\lt1$ and covers at least three. Both pass the earlier envelope tests. This proves the zero-cap result. For any cap, paired lists have even high count. Four or more high readings already lose to the two-count price by the zero-curvature test below. So that price is the best paired purchase throughout.

**A reusable test for pairing.** At each count pattern choose a single feasible real tuple with target at least the proposed paired price. Let $P=a+\ell y+cy^2$ and $P_\sigma=P+\sigma by^2$. Bound the absolute values of the latter by $X_\sigma$ above or at the threshold and $Z_\sigma$ below. For positive $d=c+\sigma b$, try $X_\sigma=a+2\ell+4d$ and $Z_\sigma=\ell^2/(4d)-a$. Check that the vertex is below the threshold, $a\le Z_\sigma$ and the threshold value lies between $-X_\sigma$ and $Z_\sigma$. Convexity and monotonicity then suffice. Require also that each bound exceeds or equals $4|b|$. For either bound $U$, $|P|\le2U$ in its region. With $h=|t|$ the sign-corrected signal is

```math
h(1-h)P+h^2P_\sigma,\qquad
2h(1-h)+h^2=1-(1-h)^2\le1.
```

Thus unequal steps cannot break the bound. Sum the four squared bounds with their actual sign counts. If the result fits the squared noise budget for every pattern, cancel the whole vector and negate both tuple and noise for the second input. At zero data any decoder misses at least one target by the proposed price. A matching paired row now certifies global optimality over fixed lists. Setting $b=0$ recovers ordinary count tests. A failed test is inconclusive.

For three high readings reverse all signs if needed so $i\gt0$, reversing the chosen curvature back afterwards. The original test uses $a=A$, $\ell=-3.0556$, $c=1.656069$ and $b=-.002$ except at $(1,5)$ where it uses $+.002$. The worst energy is between 7.998776413 and 7.998776414 at $(1,3)$. Zero perturbation fails here. With four or more high readings use zero perturbation, giving at most 7.518311563. Lean retunes the tuple to $\ell=-3.055193654$, $c=1.656068431$ and magnitude .000742 with the same sign rule. It rounds the envelopes outwards and proves pairing globally optimal from that cap onwards.

#### Where does pairing take over?

The following **paper argument** resolves the intermediate regime. Write $s_3,s_2$ for the odd and paired prices. For $0\le B\le.000742$ and $s_3\le c\le s_2$ take $a=A$, $b=-B$. Write $v_\sigma=-\ell/(2(c-\sigma B))$. Minimize over $-3.058\le\ell\le-3.053$ the energy for sign sums $(1,3)$,

```math
E=2X_+^2+X_-^2+4Z_+^2+Z_-^2,\qquad H(c,B)=\min_\ell E.
```

Here are details ensuring this one pattern suffices. The [rational checker](curvature.js) bounds the effective quadratic coefficients between 1.655250 and 1.656812. Monotone substitution gives $X$ in [.827,.844], $Z$ in [1.083,1.091], $v$ in [.921,.924] and threshold values in [−.093,0]. These pass all envelope checks. For four or more high readings use $b=0$ and the same box, since $4(.844^2+1.091^2)\lt8$.

For positive $B$ put $R=(X_-^2-X_+^2)/(Z_+^2-Z_-^2)$. Differentiating in the effective coefficient gives $3\lt R\lt4$ by the mean value theorem, since the derivative ratio in magnitude is $4X/(Zv^2)$. Increasing the high sign sum by two saves $R$ units of the denominator and increasing the low sum by two costs one. Thus $i=3$ always improves on $(1,3)$ and so does $i=1,j\lt3$. At $(1,5)$ reverse the curvature, equivalent to $(-1,-5)$, changing the energy by $R-4$ units. At zero all signs tie.

The minimum is unique and interior. The squared endpoint terms are strictly convex in $\ell$ and the squared depths convex there. Half the derivative is the sum of $2X$ over high rows minus the sum of $vZ$ over low rows. Even substituting the largest effective coefficient throughout gives a negative derivative on the left, and the smallest gives a positive one on the right. Write $P_i$ for the signed-polynomial values at the two endpoints of the design classes, namely $X_\sigma$ at 2 and $-Z_\sigma$ at $v_\sigma$. The box gives

```math
G=\sum P_i y_i^2\gt0,\quad
J=\sum \sigma_i P_i y_i^2
=4(2X_+-X_-)-4Z_+v_+^2+Z_-v_-^2\gt0,\quad
\sum P_i\lt0.
```

Consequently $E_c=2G$ and $E_B=-2J$. These strict uniform signs persist for the continuous minimum. At zero curvature $H(s_3,0)=8$ by stationarity. At .000742 the retuned certificate gives $H(s_2,.000742)\lt8$. Hence the unique switch solves $H(s_2,B)=8$. Above it use pairs. Below it take the unique $c$ with $H(c,B)=8$. The envelope argument gives the lower bound for this price, using the two-count adversary for at most two high readings.

**Buy the matching row.** Use two positive and one negative reading at 2, four positive at $v_+$ and one negative at $v_-$. Weight the raw data by $\sigma_i P_i/G$. The minimizing derivative gives $\sum P_i y_i=0$. Target gain is one. The intercept and curvature biases point the same way at $a=A,b=-B$. Noise contributes $8/G$ by saturation. Expanding $\sum P_i^2=8$ gives $8=A\sum P_i+cG-BJ$, so the total error is exactly $c$. This argument uses a known baseline and the marked path throughout. It makes no claim about adaptive queries or other implementations.

Run `node curvature.js 741905046` from this directory. The argument is a cap in trillionths. The switch lies strictly above .000741905046 and at most .000741905047. The checker uses the earlier 70-step root brackets and 42 derivative bisections. It bounds the minimum from below by a tangent at the lower price and from above by a trial value at the upper price. Overlap returns `inconclusive`. It also replays raw gates, row gains, displacements and near-saturation at rational approximations, the failed perturbation and the six-reading control where pairing costs nothing. These are rational operations with growing integer lengths, separate from the eight observations. For general $n$, enumerating sign counts costs $\sum_{k=0}^n(k+1)(n-k+1)$ pattern tests with constant arithmetic per supplied tuple. Multiplying every coefficient cap, displacement ceiling and noise radius by the same positive factor scales data, errors and the switch by that factor, by scaling the decoder input back and its output forward. The inverse scaling transfers the lower bound.

#### Reproduce the decision

Run from this directory with Node. The first command runs the controls including slope clipping, rejection of a binding linear cap, a drift-free endpoint check and zero-noise interpolation. The second prints rational brackets for the six-reading purchase. The third restricts competitors to pairs.

```sh
node integer-step.js
node integer-step.js 6 9 10 1
node integer-step.js 10 83 100 2
```

The [script](integer-step.js) takes even $n$, numerator and denominator of $u$, and stride. It uses $T=r=1$, the preceding prescription for $A$, $L=4$, $S_0=2$. The exported `design` also accepts rational caps, bisection depth and threshold. For each reported contrast use the returned count at 2, the rest at the unique root in the vertex bracket, and the shopping-list formula with the corresponding averages. For an odd winner in the relaxation use maximal positive steps with known zero curvature. For a finite-precision purchase choose a rational interior point in the bracket and recompute $F_k$ there for a guaranteed upper price. The exact optimum refers to the root.

The rational root test puts $q=mv/(2k)$ and $d=qv^2+4v-4$. Solve $X=qZ$ to get

```math
s=\frac{A(1+q)}d,\qquad Z=\frac{A(2-v)^2}d,\qquad
(kq^2+m)Z^2=n.
```

Discard $d\le0$. On the remaining interval $d$ and $d/v$ increase strictly. Thus $s,Z,qZ$ decrease and energy falls from infinity to zero. Bisection encloses the unique root and interval endpoints bound the envelope tests. An unresolved comparison, including a possible tie, stops the script. Refine precision or check equality algebraically before claiming a decision. Outside this sufficient family use the box test for a proposed list and keep separate global bounds.

Each of $b$ bisections costs constant arithmetic work per split. Testing all splits would cost $O(nb)$ operations, the adjacent certificate $O(b)$. Dyadic vertices after $b$ steps have width $2^{1-b}$ and evaluating these fixed degree rational expressions needs integers of bit length $O(b+\log n+H_0)$ for input bit length $H_0$. Multiplication, division and gcd are not unit cost in bits. No uniform precision for deciding near ties is claimed. Buying and combining readings takes $n$ physical queries and linear arithmetic work. These design calculations are external to the two-product witness.
