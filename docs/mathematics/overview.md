# Mathematics at a glance

Suppose two calculations give the same answer on every input. Can we substitute one for the other? It depends on what the next step needs. A shared intermediate value may save work. A single recorded bit may hide the inputs yet make a prediction cheaper. Even two programs with the same price can react differently when we adjust them.

[Which messages can we safely discard?](incidence/wire-quotients.md) On any finite-dimensional wire over a field with all state preparations and symmetric pairing tests, remove the directions that pair to zero with everything. The resulting linear maps agree exactly when no surrounding diagram can tell them apart. New tests can change this decision. In a two-coordinate example, each test is affordable at four but preserving all the readings costs five.

How far can one observation reach? To [recover a value anywhere](incidence/mesh-access.md), first find where the reader can go. Then include every query close enough to a reachable site in the metric controlling field variation. For arbitrary Lipschitz fields a successful adaptive strategy must read at least one such site even when all replies are zero. Covering the queries this way predicts a change of design between a boundary strip and a punctured disk. Choosing a starting point adds a separate communication cost.

Consider [transport along different routes](incidence/transport.md). For any reversible linear connection on a graph, the loop differences tell us exactly what a route-independent message must forget. To keep computing, it must also forget every future image of those differences. If the required observations see even one such image, no reusable message can satisfy both demands.

What would it cost to fix the connection? With separately editable chords and a fixed tree, count the independent scalar channels needed to correct each map. Project the differences onto what the affordable tests can see. Their ranks add up to the least repair cost. The first budget at which this sum is positive buys evidence of disagreement in the specified comparison menu. A square with a delayed read illustrates the threshold.

[When should we pay to learn where to look?](incidence/causal-refinement.md) A signal can improve an estimate or redirect the last query towards the histories with most uncertainty. A causal simulation preserves the old stopped record. Changing the continuation can lose that record, but the two benefits still separate before the last query. A reliability flag tests the difference. Changing the law reverses the purchase even with the same answers and fees. Relative likelihood bounds protect the decision on an interval.

[What does randomness cost?](incidence/fair-bits.md) With a fixed cap on independent fair draws, any adaptive reader is a uniform list of deterministic readers for purposes of expected reads and risk. The actual draw bill depends on when it stops. If gain requires completing a costly task, matching the best free lottery can force a specific probability of even starting. For six signs, two bits can tie a noisy sensor and three can beat it. Recovering the free lottery’s full performance requires unbounded worst-case draws but just two in expectation.

Start with [sharing](#can-two-computations-share-work), try [buying information](#which-sensor-should-we-buy), then ask [which changes are possible](#what-does-it-cost-to-keep-a-repair-direction). In each case specify what we keep, what we may do with it and what we pay for.

## Can two computations share work?

In the [shared square](introduction.md), a single multiplication supplies two inputs to the next gate. If two pieces use the same intermediate value, their internal choices must agree where they meet. [Gluing assignments](incidence/presentations-and-gluing.md) makes that condition precise. Counting a shared operation once can give a much smaller cost than expanding it at every use.

For a sharper test take bits, make XOR and constants free, and pay once for each AND. In a **parallel** circuit each AND takes combinations of the original bits and constants. In an **ordered** circuit it may also use earlier products. If the outputs only contain terms of degree at most two, why pay to form terms of higher degree? Because they can cancel. Yuki Obuchi gave the earlier [six-input, five-output example](boolean-sat/quadratic-sharing.md#do-quadratic-outputs-always-admit-an-optimal-one-layer-circuit). For [CRT’s distinct map](boolean-sat/quadratic-sharing.md#comparing-the-two-examples), six ordered ANDs suffice and are necessary. Every parallel solution needs at least seven, and seven work.

Does that saving survive with just two outputs? This remains open in general. In one [family of pairs](boolean-sat/quadratic-sharing.md#how-much-does-a-cubic-pencil-cost) each column takes two triples of bits. Sum their dot products for one answer. For the other, first apply the same fixed linear change to the second triple in each column. On two columns (twelve input pins) both prices are nine. On four (24 pins) the parallel price is exactly 18 and the ordered price lies between 16 and 18 inclusive. [Lean bounds](../../lean/statements/boolean-sat.md#cubic-pencils-on-binary-pins) cover all allowed circuits. [Replaying example circuits](../evidence/README.md#boolean-costs) checks the constructions.

## Which sensor should we buy?

Sharing a product upstream can change what a buyer can afford downstream. Predict the product of six independent fair signs, scoring a prediction by its mean squared error. The fine package offers the six signs and a separate independent error sign that is negative with probability 1/4. The coarse package supplies just the product multiplied by that error sign. Each costs three. Choose before seeing the data, with five units to spend. Abstaining gives zero as the prediction and one as the loss.

With free decoding the fine package wins outright. Its full record, or **transcript**, determines the target and even the coarse bit. The bit alone leaves both answers possible. Now pay one to emit a prediction chosen from 0, ±1/2 and ±1 and one per coordinate read, with the budget binding on every path. **Buy the coarse bit.** Why can no clever choice of the first fine address match it?

Only one read fits. Flip an unread target sign. The reader sees the same answer, the state is equally likely and the target changes sign. Paired this way, the best prediction is zero, with loss one. With the supplied bit the target agrees three times in four. Predict half the observed sign for loss 3/4. Both predictions are allowed codes. The buyer cannot manufacture that bit in a single fine read. [Supplier and reader rules](incidence/conditional-risk.md#what-the-supplier-sells)

What if only the **average** number of reads must be at most one? A fixed decision tree either stops immediately or pays for its first read on every run, leaving no room for a second read with positive probability. But a free independent lottery **within the chosen purchase** can fund a complete six-sign scan one time in six and return zero otherwise. This is optimal for the fine package. Every completed scan costs at least six reads and every unfinished history still has the sign pairing. The loss is 5/6. At the original error rate the noisy bit still wins.

Keep the same five predictions (0, ±½ and ±1). Now increase the odds q of disagreement (probability of disagreement divided by probability of agreement). At both settings below, half the observed sign remains the allowed prediction nearest to the conditional mean. It costs 1/4 in squared error on agreement and 9/4 on disagreement.

At odds **7/17** the best noisy prediction is half the sign. It ties the fine lottery at loss 5/6. Allowing any real answer would give the noisy reader [119/144 by returning the conditional mean](incidence/stopped-risk.md). At **5/11** the noisy loss rises to 7/8 and the fine package wins. Withdraw the seed at those same odds and the noisy package wins again. [Changing the law](incidence/stopped-risk.md) derives the switch. The finite stopping and purchase results are checked in Lean. Selecting the law by entropy minimisation is a prose argument. [Imports, reviews and replays](../evidence/README.md#reproduce-the-sensor-decisions)

At the same 5/11 odds, give the reader a capped supply of fresh fair bits. Two allow a tie. Three permit a strict fine win by stopping early on some observed signs. [The intermediate cap](incidence/fair-bits.md#the-intermediate-cap) explains why the error coordinate cannot do better at two.

Without a probability law, a bound on variation can still guide the purchase. On a [line with unequal resistances](incidence/grounded-recovery.md), changing one edge moves the best installation for two reads. Even a reader that chooses the next address after seeing the first value cannot improve the bound. Charging for finding the right pair can change the choice again.

What if the temperature on the line evolves? A hidden vertex can leave the least energy unchanged and still alter the next reading. On a symmetric mesh a program can keep only the mean once it has reported both temperatures. [Heat on variable meshes](incidence/heat-atlas.md) shows when the saved steps cover the price of choosing a schedule.

The distinction between what a record contains and what an allowed operation can extract also matters in algebra. Start by specifying how much of a product we want to retain.

## How many products does multiplication need?

Multiply two complex polynomials and keep the first $n$ coefficients, with $n\ge 1$. If affine combinations are free, the [exact answer](incidence/observable-geometry-and-resources.md#truncated-multiplication) takes $2n-1$ products. With just $n$ products we can approach that answer in any fixed coefficient box retaining all quadratic terms. The saving has a price. At fixed $n\ge 2$, the [best error](incidence/regular-pencils.md#sharp-full-coefficient-error) with integer coefficient cap $M$ is asymptotic to $(nM^3)^{-n/(n-1)}$.

## When do several outputs fit the same budget?

Each stored product may contribute to several answers. Here keep only coefficients that mix two groups of inputs, ignoring terms within either group. Arrange those coefficients in a matrix per answer, with one row per input in the first group and one column per input in the second. For [two matrices of even size with an invertible combination](incidence/regular-pencils.md), change coordinates so that combination becomes the identity. The fewest products allowed by rank suffice exactly when the other matrix is diagonal in some basis with entries repeated in pairs. [Larger families](incidence/regular-pencils.md#the-generated-algebra) can pass every pairwise test and still fail together.

## Which pieces occur repeatedly?

To understand repetition, picture a diagram of finite-dimensional vector spaces and linear maps along arrows. Such a diagram is a **representation**. A line can be preserved by all the maps without having a preserved complement. To count copies that do split off, fix a nonzero piece that cannot itself be split as a direct sum of smaller pieces. Pair maps into the representation with maps back, respecting all the arrows. Over the complex numbers, take the trace of each round trip on the piece divided by its total dimension. The rank of this pairing gives the [multiplicity](incidence/summands.md#why-the-rank-counts-copies). The count is intrinsic. Choosing the copies calls for actual inclusions and projections.

This use of classical Krull–Schmidt theory has a [computational test](incidence/summands.md#read-a-diamond-from-arrow-equations). Solve the arrow equations in both directions to count a specified four-register diamond inside a larger diagram, without first decomposing it. A cost calculation needs more. For example, [restricting a minimum mixed product budget](incidence/regular-pencils.md#restriction-and-recombination-at-minimum-cost) uses projectors in the algebra generated by the normalized matrices. Commuting with those matrices alone does not put a projector in that algebra.

## Which maps come from diagrams?

A **probe** is a test object whose maps into a representation we can observe. Can we reconstruct a transformation from its effect on all these tests? A [reconstruction argument](incidence/probe-presentations.md#recovering-arrows-without-a-section) builds the source from sums of probes and their direct summands, then imposes relations. If every probe map to the source lifts before imposing the relations, compatible linear responses determine a unique arrow. This works even without a single linear choice of lifts respecting the diagram.

What if the arrow must implement a particular operation? An ordered diagram substitution sends vertices to vertices and preserves operand positions and outputs. Composing a function with the substitution gives its **pullback**. A recovered linear map can respect the operations of following each input port and fix the outputs yet lie outside even the span of pullbacks. Conversely an average of two pullbacks can preserve the outputs without being a single substitution. With outputs present, fixing them requires the coefficients to sum to one.

**Can all rows use the same coefficients?** Two consumers of the same two leaves might agree on each leaf separately while one always sees equal values and the other always sees different values. Three methods locate what must agree.

* On a [join tree](incidence/port-rows.md#test-without-listing-substitutions), group each consumer with its operands. Prune choices without partners, then match the weights on whole shared tuples. This criterion transfers to the recovered probe map.
* For [unary and binary Boolean constraints](incidence/boolean-moments.md), cycles are allowed. Given the full solution set, remove impossible entries, match total weights and identify equal or complementary variables. Compare singleton weights and repeated induced pairs jointly. This uses Boolean closure properties in place of a tree.
* For [affine bit observations](incidence/affine-tables.md), compare restricted sign characters when two is invertible. In characteristic two the signs coincide. Use relations among squarefree products of bits instead.

The [Fano calculation](incidence/affine-tables.md#the-seven-line-control) keeps all seven leaf rows and seven ordered parity consumers. The checked family theorems identify the row rank with the dimension spanned by the constant, leaf bits and observed pair products. They also prove all-ones cancellation in characteristic two above four solutions. **By deduction**, the eight Fano solutions give rank eight when two is invertible and seven in characteristic two. In the latter case the visible functions span $1,a,b,c,ab,ac,bc$, missing $abc$. [Dot’s observation in the review](https://github.com/barriecooper/computational-representation-theory/pull/340#pullrequestreview-6400765774) identifies the binary kernel line with the classical Berman correspondence for Reed–Muller codes. The [exterior-square formula](incidence/affine-tables.md#a-quadratic-consequence-for-all-such-diagrams) is likewise a deduction. These ranks measure information in the rows. They give no lower bound on the cost of every program.

## What does it cost to keep a repair direction?

A missing observation can also be a missing control. Fix a **marked** program, meaning we specify which parameters may change, which occurrences move together and which outputs we measure. Can we correct a requested error within a bound on the size of those changes?

For [common lifts](incidence/summands.md#ordered-repairs-for-a-marked-extension), chosen invariant splittings of the kernel and quotient separate unrestricted linear corrections by ordered pairs of pieces. Adding their squared errors requires compatible orthogonal measurements. Sharing a parameter can couple choices again.

In [three banks of squaring gates](incidence/repair-budget.md#three-actual-banks), vary gains $a,b,c$ with the readouts fixed. The response is $(a+b,tC(b+c))$ for a fixed linear map $C$. Cancel the first output and write $u=b+c$. Free gains deliver $u$ at minimum Euclidean norm $`\sqrt{2/3}\,\|u\|`$. Tying $a=b$ forces both to zero and raises the price to $`\|u\|`$. All directions survive, yet a fixed budget reaches a smaller ball. Tying $a=c$ instead forces $u=0$. The limiting repair theorem predicts the residual for these actual banks as $t$ tends to zero through nonzero values with budget $R/|t|$, $R\gt 0$. This measures gain changes in the specified implementation.

Even measuring the first response to a change can miss the answer. In a [two-edge cycle](incidence/repair-budget.md#a-forest-driving-a-gain-cycle) charge the two upstream gains, with their copies tied. The edge factors $1+t$ and $1-t$ have product $1-t^2$. Change the return factor to $1/(1+t)$. The derivatives at zero agree with the old ones, but the product now stays exactly one. For the unit target with equal coordinates, give the gains Euclidean budget $R/t^2$. In the first system the limiting error falls to zero at $R=2$. In the second it stays one for every positive $R$. [The second-order law](../research/programme.md#second-order-repair) explains why cancelling the visible error first matters. This prediction concerns the specified wiring and measurements. It gives no guarantee for an arbitrary implementation or an external physical system.

## Can a solution be extended or varied?

The square of an input extends through zero even when a [recipe requiring its reciprocal](transformations/specialization-certification.md) fails there. Two optimal programs for the same output can also [respond differently to small changes](incidence/witness-coefficient-tangents.md).

Relations between paths can change when a parameter is set to zero. [A four-register example](incidence/diamond-column-homology.md#scalar-extension-across-the-exceptional-quotient) uses homology to detect the resulting failure of exactness.

Lifting solutions through successive powers of a polynomial connects this question to product counts. [Kernel dimensions](incidence/regular-pencils.md#testing-all-centers) detect whether a regular pair of even-sized matrices attains the rank bound in the limit. For a [map of polynomial modules](incidence/diamond-specialization.md#reflection-detects-splitting) with finite-dimensional source, tracking **which** vectors lift detects whether the map has a module left inverse.

## Does a cheap local recipe work everywhere?

Local choices of logarithm let a ranked circuit compute $z^8$ in two gates near any nonzero complex input. One circuit on the whole punctured plane needs three. The [analytic circuit guide](eml/README.md) specifies the gate set and explains why changing the local recipe cannot close the gap.

A collection of recipes covering a domain is an **atlas**. Using it requires choosing a valid recipe for the input. [Rational equations](incidence/observable-geometry-and-resources.md#finite-rational-pivot-covers) separate the number of charts from the work of validating a choice and [controlling error](incidence/folding-and-sections.md#sequential-error-and-precision-sensitive-dispatch).

Can a change of coordinates make a computation cheaper? [Transport across covers](incidence/moving-frame.md#what-must-the-new-charts-carry) carries every compatible choice along maps that preserve the labelled ports. The general budget comparison needs a price for implementing the map. For a finite system with one predecessor per site, renaming the sites and their owners preserves local occupancy and the count of incoming words. Requiring rectangular regions changes the question. For the [open diagonal shift](incidence/moving-frame.md#which-regions-can-we-afford), counting where a dependency enters a rectangle gives a bound at every size on how much moving access a communication budget forces.

## How much disagreement is unavoidable?

On a cycle, a nonzero total discrepancy prevents exact matching. For total discrepancy $s$ and positive edge lengths summing to $L$, the [smallest possible maximum discrepancy per unit length](incidence/folding-and-sections.md#restricted-graph-sections-and-uniform-subdivision) is $|s|/L$. Refining a graph can preserve the obstruction while changing its measured size. [Energy and elimination](incidence/folding-and-sections.md#finite-dimensional-hodge-and-schur-comparisons) explain how stability depends on the metric and the constraints.

## What happens when an output feeds back?

A state fed back as input must reproduce itself. In [quadratic feedback](incidence/feedback.md#complex-branches-and-actual-descent), two local states have the same squared displacement. That value can be reported globally even when no continuous state can be chosen. This is the [square-root obstruction](introduction.md#from-one-input-to-a-whole-domain) again. Failure of one state choice still leaves open the cost of other recipes. That is why the logarithm example needs a classification of all cheaper circuits.

## What information must a solver or a machine keep?

Return to the sensor. Two histories with the same present prediction might permit different next reads. For a machine, [comparing every legal continuation](incidence/feedback.md#which-data-must-survive-a-charged-step) can distinguish states even when the current answer agrees. That test charges the steps a machine takes. The sensor calculation instead averages loss over a specified law. Each comparison needs its own assumptions.

[Boolean satisfiability](boolean-sat/README.md) illustrates how pieces of a formula can share just the assignments on their boundary. [Observed execution](execution/README.md) asks when a machine can skip generating event data without affecting a requested result. These bounds concern specific models and costs. They leave open whether efficient verification implies efficient solution (P versus NP) and the algebraic complexity question VP versus VNP.

## Read further

[Connections with existing mathematics](comparisons.md) compares the models and their limits. The [subject directory](README.md) leads to worked proofs and the [glossary](terminology.md) explains the vocabulary.
