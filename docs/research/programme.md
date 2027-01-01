# Mathematical research programme

<a name="research-strategy"></a>
<a name="programme"></a>

**Which features of a computation explain its behaviour and predict what survives a change of representation?**

Take the [fourth power](../mathematics/introduction.md). Square the input once and multiply the result by itself. Or build each of the two equal factors separately. A reader of the output sees the same function. A reader of multiplication events sees two events in one calculation and three in the other. A reader allowed to perturb one copy of the square may be asking for a change that has no counterpart in the shared calculation.

The three readers suggest three questions. Which distinctions does an observation erase? When can we lift an observed answer or a change of answer back to an implementation? If we can, what must we spend? We will follow the same questions from diagrams to branches of analytic functions and then to circuits where erasing a temporary value hides the reason for a saving.

<a name="proposed-architecture"></a>

## Computations and their observations

A **presentation** names the wires, their types and the relations they must satisfy. Ports are ordered and can repeat. The last multiplication of the shared square has two ports and one predecessor. A **representation** interprets the constraints, and a state assigns compatible values to the wires. Specifying inputs and reading outputs gives two maps from the state space. A witness for a function chooses states over its domain with the required readout, subject to any regularity conditions of the model. We call the witness **marked** when that particular choice matters.

Gluing diagrams identifies interface wires. A state of the result amounts to a state on each piece with equal values on the interface. Thus a construction on syntax becomes a pullback, the space of matching pairs, on states. This [reversal of direction](../mathematics/incidence/presentations-and-gluing.md) explains why a wiring map can transport a solution. It does not count the work needed to implement that map. Even an isomorphism of state spaces over inputs and outputs can forget a repeated gate.

<a name="historical-checkpoint-on-implicit-and-cyclic-presentations"></a>
<a name="checkpoint-after-pr-73"></a>

The distinction becomes essential with cycles. In an acyclic circuit with one defining operation per internal wire we can evaluate in order, provided each operation is defined and single-valued. [Closing a feedback loop](../mathematics/incidence/feedback.md) imposes simultaneous equations. A bit equal to its own negation has no solution. With a one-step delay and an initial bit the same connection produces an alternating sequence. For an affine update, solving the stationary equation and proving convergence likewise require different information. The [feedback results](../mathematics/incidence/feedback.md) and [regular implicit presentations](../mathematics/transformations/README.md) separate the choice of solution, its local continuation and the rule for executing a step.

<a name="structural-and-quantitative-priorities"></a>

## What can an invariant tell us?

If a change of wiring preserves the observation, can we recognise that fact without finding the wiring itself? An invariant obstructs an equivalence only if the proposed transformations preserve it. Different values can then rule out equivalence. Equal values leave a reconstruction problem. Forgetting the coordinates of a state can expose a symmetry, while forgetting how a symmetry acts can hide the very obstruction we need.

### Which representations preserve information about equivalence?

In a [diamond of four products](../mathematics/incidence/diamond-specialization.md), two paths reach the same sink. Linear combinations of paths acting by zero form an ideal. With the arrows labelled, *which* combinations vanish can distinguish parameters even at equal ideal dimension. The [classification](../mathematics/incidence/diamond-quiver-invariants.md) uses the fixed path algebra. Abstract isomorphism of quotient algebras would allow more changes.

There is a second trap. Form the image algebra in a polynomial family and then set the parameter to zero. Its abstract fibre has dimension nine. Set the parameter to zero in the matrices first and their image has dimension eight. A class in the ambient cokernel killed precisely by multiples of the parameter accounts for the lost direction. This matters whenever a calculation on a family is meant to predict an exceptional member.

### What survives scalar extension along an exceptional quotient?

Changing scalars along the quotient of the diamond asks a different question. In the [extended column resolution](../mathematics/incidence/diamond-column-homology.md) the relation map becomes zero but its sink column survives. The resulting degree-two homology detects a failure of exactness. Neither a dimension count in the original algebra nor substitution in a matrix is this test. A wider comparison with diagram ideals would need to identify the actual relations and how they compose. The [Koszul comparisons](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7458765618) motivate looking for a coalgebra of relations when the coproduct and twisting map arise from the presentation itself.

### From actions to diagram maps

Can a decomposition of a linear action be implemented? The [probe comparison](../mathematics/incidence/probe-recovery.md) shows why keeping all intertwining maps can recover information lost by recording multiplicities alone. Even then a projector commuting with the action need not come from a diagram map. In [ordered pullbacks](../mathematics/incidence/probe-presentations.md), a single shared operand can hide a signed difference of two consumer coordinates. A projector outside the span of substitutions and a fold that really splits occur on the same diagram. Membership in the span, lifting an idempotent and finding an actual splitting are three different tests.

For a resource consequence we need a way both to restrict and to recombine. Consider a tuple of bilinear forms. Charge for products of affine expressions and keep only terms mixing the two input groups. The mixed border budget allows limits of these coefficients. A family of matrices acting on a space can split into invariant summands. Can we realise their actions separately and put the answers back together? For [invariant algebra summands](../mathematics/incidence/regular-pencils.md#restriction-and-recombination-at-minimum-cost) at the minimum regular mixed budget the two operations work for exact realisations and in closure.

Within a single primary component, even the same square-zero algebra and graded dimensions can hide different intersections of images. [Graded minor bounds](../mathematics/incidence/regular-pencils.md#eight-minors-instead-of-a-large-matrix) separate actions from size ten onward in every even size. In [branching examples](../mathematics/incidence/regular-pencils.md#from-marked-minors-to-minimum-cost) the ordering revealed by the minors suggests how to integrate differences along a forest and attain the minimum in the limit. [Coupling a separate edge](../mathematics/incidence/regular-pencils.md#can-the-separate-edge-survive) can supply a spare vertex to repair a cycle even when a fold of the same size fails. This is a reason to distinguish failure of a proposed construction from impossibility at that budget.

### Cyclic observations with hard support

A related question arises when an observation is a table on a few wires. Is it the restriction of a linear combination of global assignments? On a [join tree](../mathematics/incidence/port-rows.md#test-without-listing-substitutions), matching weights on **whole shared tuples** is enough under the support hypotheses. Matching each wire separately can lose correlations. Without a tree, intersection and majority closure of Boolean [solution events](../mathematics/incidence/boolean-moments.md) can supply a different reconstruction argument.

Ternary parity takes us outside the majority case. In the [affine comparison](../mathematics/incidence/affine-tables.md), the observed functions reduce to leaf bits and selected products. Over a coefficient field of characteristic two the leaves already span the linear part. The remaining quadratic directions can be counted on paper by exterior squares. The assignment bits and the coefficient field play different roles. With larger observations, cancellation of the highest terms could expose lower directions. To understand what an observation forgets we must therefore ask which local data extend together.

## Sections and extension

A section chooses an internal state above each input. For holomorphic sections, compatible local choices glue. Their observable images can agree even when the choices do not. On the punctured complex plane choose [local holomorphic logarithms](../mathematics/incidence/folding-and-sections.md#gluing-and-obstructions). Their values on an overlap can differ by a multiple of $2\pi i$. Exponentiating gives the identity on every patch. Around a loop enclosing zero once the logarithm changes by $2\pi i$, so no single holomorphic logarithm exists on the whole domain.

Here the identity wire solves the observable problem globally. The presentation using a logarithm cannot do that with a single-valued internal branch. An **internal extension** preserves the old wire values wherever already defined. An **observable extension** preserves the readout and may replace the witness. An intermediate question allows a specified [transport of states](../mathematics/incidence/folding-and-sections.md). Passing to a covering space changes the domain again.

This is the gap between the image of global sections and sections that are locally in the image. Branch differences on overlaps give a concrete obstruction to making the local choices agree. For a square root away from zero the differences are signs instead of additive periods. In a tower of such choices even the next lifting problem can depend on the preceding lift. These overlaps are in the input domain. A complex built from vertices and edges of the computation has a different base.

Suppose the local assignments do glue. Can the maps that witness them be transported within a budget? For [maps of presentations](representation-morphisms.md#objects-and-maps), ask which universal properties survive when a morphism must carry compatible witnesses at a specified cost. Even if a unique mediating map exists on the assignments, what does constructing it on the witnesses cost?

### Maximal solutions in filtrations

How far can a choice extend while its cost stays bounded? A maximal domain can have incomparable rivals. For two gates with multiplication, exponential and relational logarithm (MEL), the [power-domain classification](../mathematics/eml/maximal-mel-domains.md) gives maximal slit domains for powers above four. The exterior-domain argument remains on paper, including the boundary zero-count step. Gluing a chain of consistent sections on its union need not produce a single finite program when the presentation changes along the chain.

There is a useful positive case. In a fixed polynomial ring a fixed number of products bounds degree. The possible readout spaces then lie in one finite-dimensional space, so a directed family of [filtered readout spans](../mathematics/incidence/filtered-product-spans.md) stabilises. Even here two maximal one-product extensions of the affine seed can have join cost two. At budget two the [overlap example](../mathematics/incidence/semantic-overlap-and-graded-support.md) is sharper. Both spaces and their intersection cost two, yet the join costs three. Subtracting the cost of their intersection would predict two. An intersection of readouts gives no common implementation of the prefix.

## Projective direction

What replaces a single polynomial ring when the inputs are projective points? A homogeneous polynomial represents a section with a fixed transition weight. The tuple $[x:y] \mapsto [x^2:xy]$ agrees with the identity as a rational map but is undefined where $x=0$. Cancelling a factor changes the displayed domain. In the [shared tuple example](../mathematics/incidence/projective-product-cancellation.md) the products $H X_i$ cost exactly $r$ for $r$ outputs before cancellation and zero afterwards.

A [blow-up](../mathematics/incidence/blowup-product-transport.md) records a direction over the base point. Each chart projection in the plane costs one product from the supplied chart parameters. The inverse direction and reciprocal transition have no polynomial realisation on their full domains. Charging for the lift can therefore change the comparison. On [weighted charts](../mathematics/incidence/weighted-chart-product-cost.md) a transverse power substitution scales exceptional order while retaining its leading coefficient directions. Independence of those directions forces a joint product bound. The increasing spaces of compatible chart polynomials through each transverse degree have no common finite support budget. This is exactly where the fixed-ring argument needs its uniform degree bound.

We can also vary the data that we want to extend across charts. Even on a single chart we can ask a more local question. Given one witness, which infinitesimal changes of the answer can it realise?

## Deformation and obstruction

<a name="deformationmoduli"></a>

### Which deformations lift through a specified witness?

Consider a polynomial program whose stored products take affine combinations of earlier registers and inputs. Vary the scalar coefficients of those combinations and of the readouts. The first variation is linear in these changes. Its kernel records invisible changes, and an output request gives an obstruction by its class modulo the image. A zero class gives a first-order lift. Higher orders can still fail.

Two [minimal two-product witnesses](../mathematics/incidence/witness-coefficient-tangents.md) of the same tuple have the same readout span but different liftable variations. Their kernels have dimensions eleven and ten. The [linearised register diagram](../mathematics/incidence/register-quiver-transfer.md) explains why propagation between registers alone misses the difference. It also matters where the coefficient changes enter and which signals reach the output. A change of parameter can matter too. An output path may lift only after replacing the parameter by a power of a new one.

Can we infer a bound for *every* witness? Splitting gains on copies of a [nested square](../mathematics/incidence/forest-repair.md#one-arithmetic-witness-under-three-storage-policies) enlarges a marked response, yet varying the readouts absorbs these requests at minimum cost over the complex numbers. For an all-witness obstruction consider instead the [univariate two-product classification](../mathematics/incidence/two-product-jets.md). The first square can supply the missing low terms. The cubic and quartic output columns from the last product share one vector of readout weights. Where both columns vanish, differentiating this factorisation leaves at most one rank-one term. Moving the base output allows rank two in the limit. The output locus is closed while the joint locus of outputs and first variations is not. The distinction between exact and border cost survives the freedom to change witnesses.

### Which changes of presentation transport deformations?

Substituting one polynomial prefix into another transports its marked directions. If the prefix may move too, its response adds to the downstream image. Thus the extra directions available in the [joint problem](../mathematics/incidence/joint-replay-obstructions.md) are the prefix responses modulo their overlap with that image. In the composed square even this larger image misses a direction from reading the original input directly. A full replay can permit that readout. The choice of interface changes the answer.

Folding copies poses the converse problem. [Coherent variations](../mathematics/incidence/replay-and-fold-transport.md) on the copies descend, while a difference between copies can be invisible at the output. Even if averaging responses preserves the coarse image, simulating a [deletion policy](../mathematics/incidence/operand-incidence.md) across the fold requires its own cost argument.

For the [powered charts](../mathematics/incidence/powered-chart-obstruction-gluing.md) the tangent comparison gives a finite-dimensional quotient measuring overlap obstructions. For full compatible targets with local lifts already supplied, injectivity on the Laurent overlap forces the states to agree. Neither conclusion constructs a lift of an arbitrary target.

This suggests comparing three obstruction tests. An affine graph tests consistency around cycles, analytic descent compares branches on overlaps, and a based deformation complex tests lifts at a chosen witness. On which domains and under which maps are their obstructions functorial? What is preserved, distorted or forgotten? When does vanishing suffice for a lift, and what does computing or certifying the test cost? Seek comparison theorems where the hypotheses match. The tests may live in different theories, and an obstruction at one witness alone gives no lower bound over every redesign.

### From forest folds to a transfer test

What if two pieces of a diagram can each lift an output change, but must agree on the correction to a shared input? In a well-founded polynomial diagram, after fixing lower coefficients, the [equation at each positive order](../mathematics/incidence/forest-repair.md) is linear in the new correction. The lower orders supply a known forcing term. Copying a vertex with tied corrections preserves this test.

The [interface prediction](https://github.com/barriecooper/computational-representation-theory/blob/0265a17267cf6c2e5e7ffa4a178d64dfe41e5b04/docs/research/programme.md#L71-L73) was that eliminating internal variables should leave just one obstruction. Suppose both systems are solvable over the same field and the only coupling is equality on the interface. Project each solution space there. The results are translates of subspaces, say $a+U$ and $b+V$. Changing either particular solution changes $a-b$ by an element of $U+V$. Its class vanishes exactly when the translates meet. With more than one matching condition, the [successive exact sequence](../mathematics/incidence/interface-defect.md) identifies what may first become impossible **after** imposing the first match.

This argument predicts a concrete failure in a different representation. Take the principal exp-minus-log gate $E(x,y)=\exp(x)-\mathrm{Log}(y)$. At input one the two gates $E(x,1)$ and $E(1,x)$ have derivatives $e$ and $-1$. With first input coefficient zero, one common second coefficient $u$ produces $(eu,-u)$. The request $(e,0)$ works separately and fails jointly, while $(e,-1)$ works jointly.

Why trust the polynomial test here? The [holomorphic comparison](../mathematics/eml/jet-matching.md) proves that Taylor truncation commutes with the required substitutions at a common base. The reachable logarithm arguments stay off the cut in a neighbourhood. Corrections respecting the input policy are realised by analytic arcs. Thus the test transfers to these marked finite jets, including the two predicted outcomes. Neither global continuation nor a uniform gate bound follows.

A different compatibility issue arises if a choice of lifts must respect symmetries. A section commuting with each generator separately may depend on the generator. [Tied gains on internal observations](../mathematics/incidence/common-sections.md) can prevent a common section. The [two-equation obstruction](../mathematics/incidence/common-sections.md#what-individual-tests-miss) also has a binary form on equal data. Whether equality constraints alone force such a failure without the chosen ties remains a separate question.

### Which harmonic modes survive restriction?

If exact agreement fails, how much can a bounded correction remove? In an inner product space the component orthogonal to the response image survives every correction. Even inside the image a small singular value can make repair expensive. [Relative Hodge comparison](../mathematics/incidence/relative-hodge.md) identifies the matching quotient. [Budgeted repair](../mathematics/incidence/repair-budget.md) keeps the metric and the actual ball of allowed corrections. Sharing changes that ball.

#### Second-order repair

Can one correction predict the whole limiting error curve? Yes, for [fixed finite-dimensional real inner product spaces](../mathematics/incidence/repair-budget.md#what-if-the-first-normal-motion-vanishes). Write the response as $A+tB+t^2L_t$ with $L_t$ tending to $C$ in operator norm. Require $B$ to send the **whole** kernel of $A$ into its image. Let $P$ project orthogonally off that image and let $G$ project onto it and invert $A$ there into the kernel complement.

For a fixed target $y$ and $R\gt 0$, as nonzero real $t$ tends to zero the least error at radius $R/t^2$ tends to the distance from $Py$ to the image of the closed kernel ball of radius $R$ under $P(C-BGB)$. The indirect term comes from cancelling first-order leakage. Two first corrections differ by a kernel vector, whose next contribution vanishes after projection by the whole-kernel hypothesis. [Lean theorem](../../lean/CRT/Algebraic/Deformation/Lifting/SecondRepair.lean#L219-L222) · [Tied copies and the gain cycle](../mathematics/incidence/repair-budget.md#a-forest-driving-a-gain-cycle)

The [ordered spectral comparison](../mathematics/incidence/relative-hodge.md#which-eigenvalues-emerge) takes orthonormal Gram eigenframes as data. Uniformity under refinement is a further problem. A cochain map of norm at most $K$ sends a unit cocycle to a vector of norm at most $K$. If every positive singular value of the target vertex differential is at least $\sigma>0$, the exact component of the transported cocycle can be removed at cost at most $K/\sigma$ in potential norm. The [balanced loop](../mathematics/incidence/folding-and-sections.md#restricted-graph-sections-and-uniform-subdivision) admits uniform weighted estimates while the ordinary closing sum grows in norm. Which comparisons preserve the required gap as the mesh changes?

<a name="quantitative-programme"></a>

## From a witness to a minimum

The norm of a correction, the number of stored gates and the effort needed to find them answer different questions. Fix a class of admissible programs. The global cost on a domain is the least cost of a witness defined throughout, or infinity if none exists. At a point take the infimum over neighbourhoods. The supremum of those point costs is the local cost. When restriction is free, the local cost is at most the global one. Equality requires an argument about **all** ways of computing the function.

### A global price for a local choice

Return to the punctured plane. In [ranked MEL circuits](../mathematics/eml/README.md) allow arbitrary complex scalar leaves and free nonzero scaling at ports and output. Count every stored operation. A local logarithm $L$ gives $z^8=\exp(8L(z))$ in two gates. Globally three shared squarings work. Failure to choose $L$ globally only rules out that particular recipe. The low-budget classification excludes **every** two-gate global witness and every local witness with fewer than two gates. [Lean proves the two minima together](../../lean/CRT/Analytic/MEL/Results/PowerEight.lean#L68) unconditionally. The [evidence](../evidence/README.md#connected-intrinsic-circuit-gap) gives the model and verification route.

For the larger family $z^{2^n}$ with $n\ge 2$, the [global degree argument](../mathematics/eml/global-mel-degree-filtration.md) uses a polynomial-coefficient exponential independence premise. Under that premise a nonzero polynomial with $s$ reachable multiplications has degree at most $2^s$. This is a certified implication. The special eighth-power result does not depend on that premise.

<a name="analytic-complexity-checkpoint"></a>
<a name="deferred-eml-questions"></a>

### What changes with a principal logarithm?

In [principal EML](../mathematics/eml/principal-power-domains.md) a single gate combines exponential and subtraction of a principal logarithm. The only scalar leaf is one. For positive iteration depth $n$, a disk centred at one supports $z^{2^n}$ exactly up to and including radius $\pi$. A fixed radius below one admits a stored budget logarithmic in $n+1$. When zero is interior, the lower bound of order $n/\log(n+2)$ needs the named [multiplicity estimate](../../lean/CRT/Analytic/EML/LogBound.lean#L85).

At radius one, zero lies on the boundary. The inverse powers have a logarithmic construction. For positive powers, [final-gate cancellation and finite counting](../../lean/statements/eml.md#radius-one-boundary-growth) restrict what a constant-one program can do. The asymptotic most-index conclusion is a paper deduction. The optimal growth rate at this radius remains open. A stronger result would have to control the residual order beyond those cancellations.

## Boolean observation and sharing

The principal gate hides a choice of branch in the definition of the operation. In Boolean circuits all gates are single-valued. Here the danger lies in discarding intermediate terms because they vanish from the output.

Can a representation hide the reason for a **saving**? On bits charge one per stored binary AND, with XOR, constants and fanout free. An unrestricted circuit can feed earlier products to later ones. A one-layer circuit forms all products from affine functions of the input. If all outputs are quadratic, it is tempting to retain only quadratic information throughout.

Yuki Obuchi’s [Six AND Gates Beat Seven](https://github.com/ObuchiYuki/quadratic-mc-gap/blob/4710c44a4e0547301ba35d7cdf67b02c31c40bca/README.md) gave the earlier example with six inputs and five quadratic Boolean outputs. With free XOR the minima are **six ANDs unrestricted and seven in one layer**. CRT proves both minima for a different map.

For a quadratic, polarisation keeps the mixed terms and forgets affine corrections. In [the comparison](../mathematics/boolean-sat/quadratic-sharing.md#comparing-the-two-examples), the 31 nonzero combinations of CRT’s outputs have polar ranks two, four and six with counts 3, 20 and 8. Obuchi’s transcribed data give 3, 16 and 12. Invertible output mixing permutes combinations. Affine tails vanish under polarisation and invertible input changes act by congruence. The mismatch rules out affine equivalence of these data. This uses finite replay and a paper argument. The [Lean statements](../../lean/statements/boolean-sat.md) concern CRT’s map.

<a name="targeted-obstruction-tests"></a>

### Why throwing away high degrees costs a gate

In [CRT’s circuit](../mathematics/boolean-sat/quadratic-sharing.md#do-quadratic-outputs-always-admit-an-optimal-one-layer-circuit), three products supply a prefix. Three further products contain the same high-degree part. Adding one anchor product to each of the other two cancels it twice and leaves the two desired quadratic corrections. The high direction disappears from the answers but was available to the computation.

Each parallel product contributes one decomposable alternating form, called a wedge. Five independent targets would fill a five-gate store, leaving no room for a higher degree. Such a tight store flattens, and the wedges inside the target fail to span it. Even a sixth parallel gate can add only one direction. The [two translated wedge tests](../mathematics/boolean-sat/chronological-defect.md#two-tests-for-every-extension) exclude generation in every such extension. This rules out a redesign of the whole bank.

A failed replacement test by itself is much weaker. A [cubic example](../mathematics/boolean-sat/chronological-defect.md#a-chronological-obstruction-to-the-local-criterion) defeats a common anchor but admits an equal-cost bank. For one ordered pencil [the construction covers every offset](../mathematics/boolean-sat/chronological-defect.md#all-offsets-of-this-ordered-cubic-pencil). Even disagreement between [whole and translated tests](../mathematics/boolean-sat/quadratic-sharing.md#linear-tests-from-quadratic-equations) can coexist with equal costs of three, as the [five-input plane](../mathematics/boolean-sat/chronological-defect.md#full-system-disagreement-on-five-inputs) shows. The [one-extra-gate analysis](../mathematics/boolean-sat/chronological-defect.md) removes high *operands* while allowing high *products*. Its exclusion of a cubic with a linear exterior factor also uses a paper argument.

### How many outputs are needed?

A [finite enumeration](../mathematics/boolean-sat/quadratic-sharing.md#five-input-comparison-finite-computational-evidence) excludes savings through five inputs, subject to the correctness of the computation. The least number of independent outputs remains unknown. In particular the [reported gap in the pair argument](../mathematics/boolean-sat/quadratic-sharing.md#attribution-and-limits) concerns the proof of a claimed equality. It supplies no counterexample to that equality.

For [quadratic pairs](../mathematics/boolean-sat/quadratic-sharing.md#when-can-a-pair-save-a-product), grouping parallel gates by whether they serve the first output, the second or both reduces the price to three scalar costs. At scalar saturation Walsh elimination forces flattening. Away from saturation, [collective extraction](../mathematics/boolean-sat/quadratic-sharing.md#why-do-three-columns-require-nine-ands) and [prescribing rows](../mathematics/boolean-sat/quadratic-sharing.md#can-nonlinear-sharing-beat-three-ands-per-column) exploit restrictions that make selected products constant. For the order-three pencil this gives three gates per column at every width.

For [cubic pencils](../mathematics/boolean-sat/quadratic-sharing.md#how-much-does-a-cubic-pencil-cost) a forecast of fifteen gates as a lower bound on 24 pins was conservative. Counting overlap inside the intersection raises it to sixteen. The parallel minimum is eighteen. On twelve pins both independent grid selection tests failed, yet the predicted nine gates are necessary. A fixed suffix has to work [across different slices](../mathematics/boolean-sat/quadratic-sharing.md#why-two-cubic-columns-need-nine-ands). Can that compatibility constrain the surviving unused dimensions on 24 pins?

## Complexity bridges and literature

A comparison of costs needs more than a common description of the objects. The Boolean example gives a way to distinguish three levels of comparison.

* **A common language.** Spaces of possible readouts organise both complex polynomial programs and binary circuits. But repeated Boolean variables satisfy $x^2=x$. The complex high-coefficient obstruction need not survive this reduction.
* **A reusable argument.** Projecting a space of solutions and asking for simultaneous lifts works both for interface corrections and for [translated wedge tests](../mathematics/boolean-sat/quadratic-sharing.md#measuring-disagreement-by-simultaneous-lifts). We still have to identify the spaces and verify the equations in each problem.
* **A proved transfer.** For [ordered XOR–AND circuits](../mathematics/boolean-sat/quadratic-sharing.md#do-quadratic-outputs-always-admit-an-optimal-one-layer-circuit), compilation to traces and synthesis back preserve attainable AND counts, including the one-layer restriction. Free affine readouts absorb the discarded terms, and repeated uses point to one stored gate. Invertible affine changes have cost-preserving maps in both directions. This transports the minimum. Padding by unused inputs and constant outputs preserves it too, but tells us nothing about additivity for two copies.

The [arithmetic comparison for pointed EML](../evidence/README.md#certified-external-results) has different endpoints. The construction from arithmetic needs costed attainable scalars. Extraction permits arbitrary complex constants under the stated arity and degree bounds. Integer output coefficients alone do not supply cheap scalar witnesses. Comparing these jet loci with arithmetic border complexity also requires a choice of coefficient space and closure. The [external permanent certificate and adapter](https://github.com/barriecooper/eml-theory/issues/24) remain separate requirements for a conditional transfer involving the permanent.

Likewise [bounded machine simulation](../mathematics/execution/native-post/README.md) supplies an encoded construction and source-level charges. A bit-time bound needs costs for representation, generation and execution. A [SAT solver](../mathematics/boolean-sat/README.md) with a supplied small interface leaves the cost of finding that interface open. Neither construction decides P versus NP.

The [focused audit](../evidence/README.md#foundational-literature-audit) covers compositional diagrams, limits and constraint problems. Cellular sheaves suggest a language for local agreement, quiver representations for relations between paths, and geometric complexity theory for orbit closures of bounded-cost outputs. The missing ingredient in a comparison may be a map of domains, a presentation of the same witnesses or a bound on that map. Which of these matters is easier to see in a prediction that can fail.

<a name="predictions-to-test-next"></a>

## Outcomes and open predictions

### Which changes of representation preserve a solution?

Two implementations may agree today and disagree after the next request. For deterministic labelled runners the [continuation prediction](../mathematics/incidence/feedback.md#which-data-must-survive-a-charged-step) uses **every** finite continuation. Compare legal words, results, observations and cumulative charges. With additive cancellative charges, comparing a word with its one-step extension recovers the increment. Taking residual behaviours therefore gives a common quotient that respects individual steps.

The hypotheses matter. Erasure can preserve a sum while changing price. Two branches with equal squares can have different permissions. Even two behaviours can need a full-dimensional linear packet. For [several roots](../mathematics/incidence/feedback.md#can-several-roots-share-one-implementation) in a fixed implementation with state-local eligibility, the optimum counts the union of eligible concrete orbits. Reconstruction also requires agreement at shared endpoints. A depth-one family already contains the minimum hitting-set problem.

Why does decomposition sometimes predict a saving and sometimes fail? For [feedback](../mathematics/incidence/feedback.md#when-can-local-optima-use-a-shared-runner), suppose restriction and gluing are exact, minima are attained and costs add across the cut after the fixed middle charge is removed. Equality with the sum of local minima holds precisely when local minimisers can share one licensed runner. With [priced switching](../mathematics/incidence/feedback.md#when-does-switching-pay), two nonempty opposite constant blocks instead pay the least of the switch fee and the two lengths under the specified tariff. Changing the allowed transition changes the optimum.

The [rational pivot problem](../mathematics/incidence/observable-geometry-and-resources.md#finite-rational-pivot-covers) offers a test for cheaper validation. In a system of equations with one unknown, any nonzero coefficient determines a candidate answer. The checked validator compares all pairs of equations. Can checking against the first nonzero pivot replace all pairs with a linear number of rational checks while rejecting all-zero pivots and inconsistent readings? A stability bound would additionally need a pivot margin. A bit bound would have to track operand growth.

### From vertical samples to finite steps

An exact consistency check cannot tell us how far apart two possible answers must be before we can distinguish them in noisy data. The [conditioning test](../mathematics/incidence/probe-recovery.md#which-full-rank-measurement-survives-noise) separates rank and price from noise amplification. The [vertical stencil](../mathematics/incidence/probe-recovery.md#a-network-diagnostic-without-symmetry) measures **first variations** at spatial heights $0,h,2h$ with $0\lt h\le 1$. Weights $(1,-2,1)$ cancel any affine drift. A unit quadratic coefficient in the height variable then gives $2h^2$. With one Euclidean error ball of radius $\delta$, zero and one are distinguishable exactly when $2\delta\lt 2h^2/\sqrt{6}$. Increasing the spacing helps here.

Does that prescription survive **finite parameter steps**? Spatial spacing and step size play different roles. On [one marked two-gate path](../mathematics/incidence/witness-coefficient-tangents.md#how-far-should-the-network-move), the quadratic coefficient at step $t$ is $ct+bt^2$, with $|b|\le 1$, arbitrary affine nuisance in height and known zero baseline. Take eight raw readings at heights between zero and two, allowing one Euclidean error ball of radius 0.1 for all eight. At heights 0, 1, 1, 2 per sign, steps $+1$ and $-1$ cancel the even term and distinguish slopes 0 and 0.2. No single common positive step up to one guarantees this. Differencing reduces bias but dividing by small steps amplifies error.

With [bounded moving slots](../mathematics/incidence/witness-coefficient-tangents.md#what-if-the-moving-slots-are-bounded) even the best heights change. For quadratic motion, unit bounds on slope, step and slot displacement, both affine slots fixed and the same noise budget, all eight readings go at height two, four per sign. The [checked kernel and schedules](https://github.com/barriecooper/computational-representation-theory/issues/433#issuecomment-8132780446) have a narrower scope than the paper design regimes. With integer counts, [moving the site](../mathematics/incidence/witness-coefficient-tangents.md#when-should-the-sample-locations-move) can beat every rounding on the fractional support. [Counting signs](../mathematics/incidence/witness-coefficient-tangents.md#what-does-unknown-curvature-cost) explains when pairing becomes globally optimal.

Symmetry suggests another way to cancel a nuisance term. In [equivariant experiments](../mathematics/incidence/probe-recovery.md#can-symmetry-replace-a-reverse-step) a complete forward orbit reaches the noise floor where one signed channel can suffer a uniform loss at odd budget. The [character bound](../mathematics/incidence/probe-recovery.md#choosing-six-measurements-by-character) measures abstract capacity. The [permitted seeds](../mathematics/incidence/probe-recovery.md#when-two-free-orbits-see-the-same-directions) determine which copies are actually seen. Even a successful rank prediction may miss conditioning.

For [noisy truncated multiplication](../mathematics/incidence/regular-pencils.md#which-fourier-radius-survives-noise) one row of an inverse matrix specifies how to combine noisy samples to recover a coefficient. Its norm controls error amplification. [Arbitrary nodes](../mathematics/incidence/regular-pencils.md#can-other-nodes-beat-the-fourier-grid) on one common circle cannot beat regular angles under the stated caps, yet unequal radii can beat that budget.

What if the uncertainty is itself measured by an energy? On a [weighted path](../mathematics/incidence/grounded-recovery.md), eliminating unread vertices predicts where to put a third sensor. Making one edge longer moves the unique two-read optimum. A single read leaves a tie. Subdivision preserves the minimum energy on the old sites, but a new query can see more, and a slower selector can leave too little time to use both readings. The distinction between visible information and the cost of a particular representation now affects a purchase.

Does a static trace still suffice after one step? For [heat on a variable mesh](../mathematics/incidence/heat-atlas.md) it can lose a temperature that affects the next answer. Intersecting the kernels of successive observations gives the least linear state for a finite horizon. Once that intersection stops shrinking, the state itself admits an update. Even then, paying to choose among schedules helps only for some job mixes.

## What remains open

The same distinction between *possible* and *purchasable* observations leads back to the opening question. A family of sensors ordered by price need not give nested information. Along one execution the events distinguishable from successive answers form a filtration. A probability law on those events is additional data. Under the [expected-read model](../mathematics/incidence/stopped-risk.md) a free lottery can spend six reads on one run in six. What if we also [price randomness](https://github.com/barriecooper/computational-representation-theory/pull/471#issuecomment-8204042846)? Any decision using at most a fixed number of independent fair bits has dyadic probability, so it cannot toss the exact one-sixth coin using those bits alone. What approximation is best at each cap? What changes if the number of bits is bounded only in expectation?

Other questions ask exactly where the comparison breaks.

* **Geometry and approximation.** Which features of a mesh energy belong to the represented object, and which to the chosen embedding? What changes under deformation of the diagram ideal? The [escape examples](../mathematics/incidence/escape-loci.md) distinguish pointwise contraction from a uniform gap and show how averaging can lose rank. A useful comparison needs specified metrics and control of the witness ranks.
* **Decomposition.** Do the graded bounds suffice for paired approximation when several cycles compete for the same spare vertices?
* **Feedback.** Can the [solver comparison](../mathematics/incidence/feedback.md#which-section-solver-fits) go beyond tree recognition while charging for construction and indexed lookup and preserving the decoded choices?
* **Observation.** How much of a [change of observer](../mathematics/incidence/observer-sharing.md#what-does-changing-the-observer-cost) fits a fixed shared product budget? [Filtered observer changes](../mathematics/incidence/observer-sharing.md#which-local-observers-can-share-one-program) can synchronise independent scalar charts at the maximum local cost, while tuples can require the sum. With [dependent charts](../mathematics/incidence/observer-sharing.md#what-must-cross-an-overlap) even rectangular completion can enter. For [stable sharing](../mathematics/incidence/observer-sharing.md#how-much-leakage-can-sharing-tolerate) a bound on hidden leakage also matters. Which common separators or [response caps](../mathematics/incidence/monitor-coupling.md#where-does-instability-go-when-we-save-products) give a sharp price?
* **Complexity.** Can a pair of quadratic Boolean outputs ever save a gate through sequential sharing? A single saving would settle existence. A proof of equality would have to account for all possible intermediate degrees and every redesign of the prefix.

The shared square makes the general issue visible in miniature. An observer of values is entitled to forget which copy supplied a factor. To predict the cost of a change, we must know whether we can still choose those factors independently, what has to agree, and what it costs to make it agree.

<a name="researcher-decisions-and-provenance"></a>
<a name="commission-and-review"></a>

[Research decisions](../../ROADMAP.md#current-decision-map) · [Commission and review](../contributing/README.md#commission-and-review) · [Evidence and proof status](../evidence/README.md#claim-dependencies)
