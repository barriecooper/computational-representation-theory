# When does sequential Boolean sharing save ANDs?

Can it be cheaper to compute a term of degree four and cancel it twice than to compute five quadratics directly? The answer depends on what the outputs share. We first examine a saving of one gate, then ask how much of the mechanism can survive with just two outputs.

Work over the binary field. Let $A$ be the span of the polarizations of a tuple of quadratic truth tables, $d$ its dimension, $s$ the minimum chronological AND count and $p$ the minimum with affine operands. Free affine readout is shared across the tuple. Write $ij$ for the product of coordinates $i,j$ or its polar wedge when discussing classes.

**A strict saving requires $d < s < p$, a register of degree at least three and $p ≥ d+2$. If $A$ contains no nonzero rational wedge it requires $s ≥ d+2$ and $p ≥ d+3$.** Here a wedge is the polar form of a product of two linear forms over the binary field. The [tight-store argument](#why-a-tight-chronological-store-flattens) explains why every saving needs room for a temporary higher degree.

[Chronological defect and cancellation](chronological-defect.md) studies the first possible budget above dimension. The [pair bounds](#when-can-a-pair-save-a-product) and the [five-input calculation](#five-input-comparison-finite-computational-evidence) constrain different sides of the problem.

## Do quadratic outputs always admit an optimal one-layer circuit?

**No.** Yuki Obuchi’s [Six AND Gates Beat Seven](https://github.com/ObuchiYuki/quadratic-mc-gap) gives a quadratic Boolean map with six inputs and five outputs. With free XOR, one and fanout, the minimum number of shared binary ANDs is **six unrestricted and seven in one layer**. The [25 November 2026 source](https://github.com/ObuchiYuki/quadratic-mc-gap/blob/4710c44a4e0547301ba35d7cdf67b02c31c40bca/README.md) states both minima before [CRT’s investigation](https://github.com/barriecooper/computational-representation-theory/issues/377). See the [reported DOI](https://doi.org/10.5281/zenodo.24525440) and the [source record and transcription](https://github.com/barriecooper/computational-representation-theory/issues/423#issuecomment-8121026317).

CRT proves the same two minima in Lean for a [different map](#comparing-the-two-examples). Its shared high-degree product explains the saving. Two equations exclude **every** competing six-gate parallel bank. Obuchi reports Lean/Mathlib proofs of all four bounds. The external development and archive date are unverified here. The comparison establishes neither absolute priority, first formalisation nor independent discovery.

### Replay the example

Read bits in order $x,y,z,a,b,c$ with $x$ most significant. Addition means XOR and multiplication means AND. In output order zero through four the target is

```math
\begin{aligned}
u &= x(y+z), & v &= (x+a)z, & w &= ay, \\
q_3 &= yz+xa+b(x+y+z+a)+c(z+a)+z+a, \\
q_4 &= xz+xa+ya+bx+c(x+a)+x.
\end{aligned}
```

Store $u,v,w$ once in each circuit. Return them directly and append the two readouts below. Parentheses group free XOR trees. Each product on a new line names one shared wire.

```text
Chronological                      Parallel
A = u+v+b                          S = (y+z)(x+a)
B = u+w+c                          L = (x+y+b+c)(z+a+b)
H = A B                            R = (x+a+b)(x+c)
P = (A+z+a)(B+x+y+z+a)             D = b c
T = (A+x+a)(B+x)                   C = u+v+S+D
return P+H, T+H                    return C+L+z+a+b, C+R
```

Run `python3 docs/mathematics/boolean-sat/circuit-check.py` at the root. The [binary evaluator](circuit-check.py) checks all 64 rows against the expanded formulas, gate depths 111222 and 1111111, individual output depths, constants and a dead product fed by a cancelling XOR. It checks these listings only.

**Why six works.** The nonquadratic part of $AB$ occurs three times. Adding the anchor to each shifted product cancels that part separately. The two surviving corrections exploit the same prefix. **Why fewer fail.** The polar target has dimension five. At equality every stored class belongs to it and quadratic registers flatten. Its own decomposable wedges fail to span it. Even a six-product parallel cover would have to span a one-dimensional extension by an outside wedge. Two combinations of Plücker equations rule out generation in every such extension. See the [proof and certificates](chronological-defect.md#six-chronological-gates-versus-seven-parallel). In [#384](https://github.com/barriecooper/computational-representation-theory/pull/384) a particular extension fails but a different outside wedge gives three gates in both models.

### Why the counts transfer

[Ordered syntax](../../../lean/CRT/Boolean/Quadratic/XAG.lean) uses a finite list of named binary products. At a new gate, `none` names its result and `some` keeps an old name. Read any name repeatedly. For a finite DAG, take any topological order and inline XOR nodes recursively until reaching inputs, one or stored products. This may duplicate free work. It preserves each AND node once, including unused ones, and all AND path lengths because an XOR takes the maximum of its branches. Conversely expand the trees into binary gates and connect equal names to one producer. This graph argument is informal. The ordered syntax onwards is checked in Lean.

* `compile` maintains membership of the polar table of each eligible wire in the prefix span. By `readout` peel off a scalar multiple of the newest product repeatedly. The residue is affine by `modulo_affine`. In restricted mode a deep product cannot reach a permitted output, even through an XOR with itself. Spend its slot on zero times zero. Depth-zero expressions have zero polar table.
* `synthesize` builds affine forms from coordinate coefficients, one and binary XOR (zero is one XOR one). In restricted mode it rebuilds both operands from inputs even if their original descriptions used cancellations. The prefix is common to all readouts. Thus even bounding every stored gate gives the same attainable counts as bounding output paths. The proof allows arbitrary input and output labels with finite inputs. Take finite output labels for finite graphs.
* `exact_iff` holds at every count and `budget_iff` pads with unused zero products. `least_iff` transfers a witness and a universal lower bound together, without postulating a minimum. [CircuitGap](../../../lean/CRT/Boolean/Quadratic/CircuitGap.lean) specializes it to `circuit_gap` using `Separation.six_vs_seven`. Its `constants` and `cancellation` check the boundary cases.
* [Transport](../../../lean/CRT/Boolean/Quadratic/Transport.lean) substitutes an affine input map into every register. `matrix` allows output mixing plus affine functions of the new input. One reduction transfers feasibility in one direction. `coordinates` uses inverse maps and translations, and `padded` projects then inserts zeros. Hence `family n m` has the same minima on $6+n$ inputs and $5+m$ outputs. This adds no independent difficulty. It proves neither increasing savings nor additivity across copies.

<a name="source-verdict-on-27-december-2026"></a>

### Which definition of one layer matters?

In [Boyar–Find v3, 22 February 2018](https://arxiv.org/pdf/1407.6169), printed p. 4 and §4 p. 19, and the [SDU manuscript](https://findresearcher.sdu.dk/ws/portalfiles/portal/141816342/Multiplicative_Complexity_of_Vector_Valued_Boolean_Functions.pdf), the question concerns a whole vector of outputs. Under the [reported conventions](https://github.com/barriecooper/computational-representation-theory/issues/423#issuecomment-8121026317), six versus seven settles universal optimality. Transferring a particular nonlinearity bound requires a separate argument.

Unbounded XOR over a finite set expands into a binary tree, including a direct wire for a singleton and one XOR one for the empty sum. Conversely collect each free tree into one XOR, cancelling repeats. At depth one the bottom layer forms affine operands, the middle takes their products and the top mixes them with bypassed inputs and one. This uses the usual free affine bypass convention. A strictly adjacent-layer graph forbidding bypass requires additional justification. The reported equivalence with degree at most two concerns availability at a given cost. For instance an AND of a product with itself still computes that product but has two ANDs on a path.

| Reported convention or possible reading | Match and verdict |
| --- | --- |
| Arbitrary vector of degree at most two over the binary field | One counterexample suffices. Each coordinate has degree two. If homogeneous ANFs are required, remove the displayed linear tails for free in both directions. |
| Binary AND counted once, free XOR and one | `Gates.count` and `Expr`. Repeated references permit copies and fanout. Even without one these two listings work and the stronger lower bounds survive. |
| Simultaneous outputs, shared intermediates | `Realizes` uses one prefix and pointwise equality at every label. Separate bills per coordinate would lose the comparison. |
| XOR / AND / XOR (reported §4) | `Expr.depth` counts ANDs only. An XOR–AND–XOR presentation with arbitrary XOR width gives the same bound by regrouping. Ordinary binary graph depth or unbounded AND fan-in needs a different translation. |
| Every intermediate has degree at most two | Same minimum seven. The span of quadratic registers stays quadratic, so `Trace.flatten` applies. Conversely a single layer has only quadratic or affine wires. |
| Only final degrees bounded | Six in both classes for this target. Such a condition alone is automatic for any circuit computing the given vector. |

### Comparing the two examples

The same [replay](circuit-check.py) uses the five one-based supports in the [source transcription](https://github.com/barriecooper/computational-representation-theory/issues/423#issuecomment-8121026317). On 100000 CRT returns 00001 and the transcription returns 00000. Form all 31 nonempty sums in each case and evaluate their polar tables on basis pairs. Each list contains 31 distinct nonzero tables. The spans share just one nonzero table in these coordinates. Count rank by taking the binary logarithm of the size of the row span.

| Source | Rank 2 | Rank 4 | Rank 6 |
| --- | ---: | ---: | ---: |
| CRT | 3 | 20 | 8 |
| Obuchi transcription | 3 | 16 | 12 |

**No invertible affine coordinate equivalence exists for these data.** An invertible output change permutes the nonzero combinations. Affine corrections disappear and translating a quadratic input adds at most an affine correction. The linear input change acts by congruence on each polar matrix, preserving rank. Thus the sufficient transport in `coordinates` cannot identify these witnesses. The obstruction uses finite replay and a paper argument, independent of the Lean proof of CRT’s minima.

Obuchi’s [extensions](https://github.com/ObuchiYuki/small-open-problems/tree/main/problems/quadratic-maps-and-count-below-one-level) report an example with eight inputs, costs seven and eight and no rank-two element, and two disjoint copies with unrestricted cost at most twelve and one-level cost fourteen. Those are external claims beyond padding. The [pairs note](https://github.com/ObuchiYuki/small-open-problems/tree/main/problems/mirwald-schnorr-pairs-theorems) challenges Theorem 4.5 and identifies a proof gap in Theorem 4.6. A proof objection does not disprove pair equality. The [image test](#which-substitutions-protect-a-readout) below examines the proposed argument under explicit hypotheses.

The [tensor description of the parallel optimum](#attribution-and-limits) clarifies why the distinction between binary and infinite fields matters. A [comparison of the two questions](https://github.com/barriecooper/computational-representation-theory/issues/387#issuecomment-7960966377) gives additional source context.

## When can a pair save a product?

**The unrestricted question remains unresolved here.** For a pair with three equal scalar prices $k$, every chronological solution using at most $k+1$ gates can be flattened. A strict saving would need at least $k+2$ gates and a still more expensive parallel optimum. The [five-output gap](#do-quadratic-outputs-always-admit-an-optimal-one-layer-circuit) uses no assertion about pairs.

**Choose the comparison class first.** The [five-output separation](#do-quadratic-outputs-always-admit-an-optimal-one-layer-circuit) is an exact count for ordered XOR–AND circuits with free affine operations. The [three-column proof](#why-do-three-columns-require-nine-ands) now excludes eight even for unrestricted sequential gates. A [mixed border witness](../incidence/regular-pencils.md#can-the-separate-edge-survive) instead permits limits over the complex numbers. In that setting even matching character and Hilbert data leave a construction to find. Neither notion of cost supplies a lower bound for the other here.

### Buy three scalar parts

Write $w(q)$ for half the polar rank of a quadratic function, including zero for an affine function. This is also the minimum length of a wedge sum for its polar table. Symplectic splitting constructs a cover, and a scalar readout selects a subset of its wedges. Conversely a sum is a cover. The [scalar rank bound](../../../lean/CRT/Boolean/Quadratic/Scalar.lean) applies even to chronological circuits. The [pair formula](../../../lean/CRT/Boolean/Quadratic/PairCost.lean) is

```math
p(f,h)=\min_{g}\bigl(w(g)+w(f+g)+w(h+g)\bigr).
```

Take all quadratic $g$. This ranges over every alternating common table by [realize](../../../lean/CRT/Boolean/Quadratic/Polarization.lean). Group the products in a parallel presentation by their two readout coefficients. Discard 00, put 11 into the common part, and leave 10 and 01 private. In the Lean induction a shared product changes the candidate common part and cancels in both private sums. Conversely join the three banks, using the common bank twice and adding affine corrections for free. Idle products fill spare slots. `Pairs.minimum` proves attainment and [circuit_budget](../../../lean/CRT/Boolean/Quadratic/PairFrontier.lean) states the equivalence at every conventional budget via `XAG.budget_iff`. A dependent pair modulo affine terms has at most one nonzero class. Compute it once and read both outputs, using zero products if both are affine.

Each useful product appears in exactly two of the three readouts $f,h,f+h$. Put $L=w(f)+w(h)+w(f+h)$. Then $L\le 2p$. A candidate with price equal to the rounded-up half of $L$ certifies optimality. For even $L$ this means simultaneous equality in all three scalar triangle inequalities. The bound alone can miss the cost. For $13+24,15+26$ all three prices are two, yet all 32,768 choices of the common alternating table give cost at least four. See the [paper argument](#small-budgets-and-examples-paper-deductions) and the replay below.

### Why a tight chronological store flattens

[Rigidity](../../../lean/CRT/Boolean/Quadratic/Rigidity.lean) uses the [Walsh identity](chronological-defect.md#walsh-elimination-and-the-rank-flag) with an external phase. At each step the maximum absolute correlation over available shifts can at most double. Start with an affine bound and double the bound at every gate. If a positive final bound is attained, the extremal shift is unique modulo affine terms and the whole store admits a parallel realization.

Indeed, at zero gates all shifts are affine. An extremizer after a gate must use the new product since the old bound is half as large. Write it as $u+ab$. Equality in the four-term estimate forces every old branch to be extremal. By induction $u,u+a,u+b$ have the same polar table. Both operands are affine. Any second extremizer also uses this product and has an old extremal residue, proving uniqueness at the new step. This argument makes no independence or intermediate degree assumption.

For a store of length $s$ containing a quadratic $q$ of price $s$, take the phase to be $q$. Every affine shift has absolute correlation at most the input count divided by $2^s$ by `bias_rank_lt`. The shift $q$ itself attains full correlation. Hence `rigid` flattens the entire store. In particular any parallel upper bound within one gate of any scalar price settles equality for the tuple. This covers pairs with an output of price at most one in any output basis, in arbitrary dimension.

There is a second test. One of the three combinations predates the last gate, since at least one coefficient of that gate is zero among the three. If all prices are at least $s-1$, the prefix is tight and flattens. A nonquadratic last product cannot contribute to a quadratic readout over that prefix. Otherwise the entire store is quadratic and `Trace.flatten` applies. Thus [last_gate and gap](../../../lean/CRT/Boolean/Quadratic/PairFrontier.lean) require any strict saving at count $s$ to satisfy

```math
\max(w(f),w(h),w(f+h))<s,\qquad
\min(w(f),w(h),w(f+h))+2\le s<p(f,h).
```

The converse feasibility implication always follows by forgetting the restriction. `circuit_comparison` proves both directions for every budget when the parallel upper bound is within two of the smallest price. These are existence statements. They do not change the syntactic depths of an original graph.

### Three restrictions and the four-bit family

[LocalTrace](../../../lean/CRT/Boolean/Quadratic/PairRestriction.lean) permits any gate whose product agrees with a prefix readout on the kernel of some linear functional. If one operand is affine, take its level through zero and multiply the other operand by that constant. The other operand can have arbitrary degree. Even two nonlinear operands can qualify, for instance when they are identical.

For each available function measure the minimum codimension of a subspace through zero on which it becomes affine. Work backwards, replacing the newest product by the same prefix correction in both readouts. Among the three combinations either zero or two change. For each changed combination intersect its own witnessing subspace with the kernel, paying at most one dimension. The three subspaces need not agree. This proves a sum bound of twice the gate count. At the end apply the isotropic rank bound to the requested quadratics. Thus `local_bound` gives $L\le 2s$ even for this larger class.

In each column of four bits $a,b,c,d$ buy $ac,bd,(a+b)(c+d)$. Add the first to the second and to the third to obtain $ac+bd,ad+bc+bd$. Sum corresponding outputs over $j$ disjoint columns. Probing the four coordinate directions of one column forces every radical vector to vanish there for each nonzero combination. [Blocks.prices and bounds](../../../lean/CRT/Boolean/Quadratic/PairBlocks.lean) prove full rank $4j$, price $2j$ for each combination and

```math
\min(3j,2j+2)\le s_{\rm unrestricted}\le
s_{\rm local}=p=3j.
```

The upper bound uses an actual shared bank. The unrestricted lower bound combines the last-gate test with the perimeter. The costs coincide through two columns, including the empty family. The [collective argument](#why-do-three-columns-require-nine-ands) below settles three columns. The [prescribed-row proof](#can-nonlinear-sharing-beat-three-ands-per-column) below gives the exact unrestricted price at every width.

**Where the extension fails.** Raw grouping of chronological products keeps their earlier dependencies. It supplies neither separate scalar programs nor a quadratic common part. Replacing every product locally also fails. After buying the four disjoint monomials, the product $(12+34)(56+78)$ retains degree four on every linear hyperplane in eight bits. Every old readout restricts to degree at most two. This defeats the gate lemma even allowing arbitrary prefix corrections. It gives no example requiring that gate for a quadratic pair. A general proof still needs a common quadratic within budget or another way to establish the same inequality. Even an unrestricted perimeter bound alone would leave the six-input example above to explain.

### Which substitutions protect a readout?

Let $D(q)$ be the image of the polar map. [PairGeometry](../../../lean/CRT/Boolean/Quadratic/PairGeometry.lean) proves that a displacement $v$ annihilates these rows exactly when $q(x+v)+q(x)=q(v)+q(0)$ for all $x$. Exact invariance additionally requires the right side to vanish. A linear substitution whose displacements annihilate the rows preserves the polar table by `protect`, hence the function up to a free affine correction. This sufficient condition is stronger than preserving the table by an arbitrary isometry.

Put $D=D(f)$, $B=D(h+g)$ and $U=D(f+g)\cap B$. For a complement $W$ of $U$ inside $B$, arbitrary reassignment of the coordinates in $W$ while fixing $D$ requires $W\cap D=0$. This is sufficient on paper by extending bases in the dual. A particular reassignment need only respect the relations on the overlap. Fixing $U$ too requires testing against $D+U$.

* `every_complement` says every such complement avoids $D$ exactly when $D\cap B\subseteq U$. A vector witnessing noncontainment can be extended to a complement.
* `adapted_complement` says some complement avoids $D$ exactly when $\dim(D\cap B)\le \dim U$. Extend a maximal subspace avoiding both. If it does not complement $U$, its sums with $U$ and with $D\cap B$ are both proper in $B$. Two proper subspaces cannot cover $B$.

[Obuchi’s objection](https://github.com/ObuchiYuki/small-open-problems/tree/main/problems/mirwald-schnorr-pairs-theorems) concerns [an image assertion on pp. 323–324 of Mirwald–Schnorr](https://github.com/barriecooper/computational-representation-theory/issues/425). Which inclusion actually follows? Adding $g$ preserves the joint span with $D(g)$ by `joint_image`. If $D(g)\cap B=0$, the projection modulo $D(g)$ is injective on $B$, but neither inclusion between the two intersections follows. If also $D(f)=D(f+g)\oplus D(g)$, then $U\subseteq D\cap B$. The reverse inclusion still needs justification.

Take $f=12+34$, $g=12$ and $h=12+(1+3)(2+4)$, where numbers denote coordinate forms. The residual planes are spanned by 3 and 4, and by $1+3,2+4$ respectively. Both miss the shared plane. Both sums with it are direct and fill the dual. Yet $U=0$ and $D\cap B=B$. Swapping $f$ with $f+g$ reverses the failed inclusion under disjointness alone. This tests the displayed hypotheses only.

More generally if all three polar maps are nondegenerate and a nonzero shared table splits both images directly, the residual images have equal dimension strictly below the full dimension. They cannot agree because their sum contains $D(f+h)$. Thus $U$ is proper in $B$ while $D$ is full. Even the adapted criterion fails. Changing binary output basis only permutes the three full images. A simultaneous substitution fixing both full row spaces is the identity. This rules out arbitrary coordinate reassignment under those conditions. It neither excludes more tailored substitutions nor refutes equality. Indeed the four-bit example has equal minima.

### Evidence and boundary

Run `python3 docs/mathematics/boolean-sat/pair-check.py`. The [independent replay](pair-check.py) evaluates zero through three columns, affine offsets, dependent pairs and all six ordered bases for one column. It checks the image example, minimizes over six-bit alternating tables for the indicated pencil and extracts the ANF on each of 255 hyperplanes by binary Möbius inversion. These are finite controls. The linked Lean theorems establish the dimension-independent bounds.

The [source record](https://github.com/barriecooper/computational-representation-theory/issues/425) also describes [Obuchi’s one-sided inequality and block test](https://github.com/ObuchiYuki/small-open-problems/tree/main/problems/one-sided-circuits-quadratic-pairs), a failed unrestricted proof step and a reference to an ANIMA six-variable one-layer result. The numerical maximum attributed to Theorem 4.5 is separate from the pair equality attributed to Theorem 4.6. Journal wording, the original decomposition assumptions, external proofs, priority and present openness are unverified here.

## How much does a cubic pencil cost?

**Two cubic columns on twelve pins cost exactly nine shared ANDs.** The [simultaneous slice argument](#why-two-cubic-columns-need-nine-ands) excludes eight even with nonlinear feedback.

**On 24 pins, every ordered circuit needs at least 16 ANDs. A parallel circuit uses 18, the least possible in one layer.** Whether 16 or 17 suffice when later gates can read earlier products remains open here. The initial forecast required at least 15. The extra exclusion comes from counting the directions where the two polar images overlap.

[Issue #462](https://github.com/barriecooper/computational-representation-theory/issues/462) · [Lean statements and executable reader](../../../lean/statements/boolean-sat.md#cubic-pencils-on-binary-pins) · [Independent checks](cubic-check.py)

In each of $j$ columns take binary triples $x,y$. Sum $x^T y$ for the first output $f$ and $x^T C y$ for the second output $h$, where

```math
C(a,b,c)=(c,a+c,b),\qquad C^T(a,b,c)=(b,c,a+b).
```

Write $n=6j$. The ordered cost lies between $4j$ and $\lceil 9j/2\rceil$, with the upper endpoint exact for parallel circuits. At width zero both costs vanish. At width one both are five. The [last-gate test](#when-can-a-pair-save-a-product) would flatten any four-gate solution at scalar price three, contradicting the parallel lower bound. Count each shared binary AND once. All affine operations and readouts are free. Previous products may enter either operand with arbitrary cancellations and intermediate degrees.

### The relative action

Write $B_f v=P(f)(v,-)$ and similarly for $h$. The first polar map swaps the two triples when we identify rows with coordinate vectors. The second sends $(x,y)$ to $(Cy,C^T x)$. Thus $B_h=JB_f$ for the row action $J=\mathrm{diag}(C,C^T)$ applied in each column. Its transpose on inputs is $T=\mathrm{diag}(C^T,C)$. Substitution gives $C^3=I+C$, hence $J^3=I+J$. In particular $J$ and $I+J=J^3$ are invertible, with $J^{-1}=I+J^2$. All three nonzero output combinations have polar rank $6j$ and scalar price $3j$. On 24 pins the scalar test gives 12, and the last-gate test raises this to 14. The earlier order-three test would require $J^2=I+J$, impossible here since the two irreducible polynomials are coprime. The local and parallel perimeter arguments give 18 only under their extra hypotheses.

The lower bound works on any binary input space with $B_f$ invertible and $B_h=JB_f$ satisfying the cubic identity. In general define $T$ by $(J l)(v)=l(Tv)$ for every covector $l$. Symmetry gives $B_f T=B_h$ by testing against all input directions. No block decomposition of the circuit is required.

### Choose rows before counting dimensions

Use the [prescribed fibre](#a-fibre-with-prescribed-rows) with the cut at the end. Fix the operand representatives first. Both raw rows together across the gates span the dual, by injectivity of $B_f$. For **any** choice of one row per pair, some affine slice with direction $U$ and codimension at most the gate count $s$ freezes those rows and every product. Identical pairs at distinct gate indices can receive different choices. A selected operand already constant at one forces us to pin the other operand, which still costs at most one equation. All readouts become affine there. Therefore both polar forms vanish on $U$ paired with itself.

We can force the annihilator $A$ of $U$ to satisfy

```math
A+JA+J^2A=V^*.
```

Here is the selection argument in a form that also applies to other actions. Suppose an enlargement $L$ of row subspaces contains its argument, preserves sums and always has dimension divisible by a fixed $d\ge2$. Then $L$ is monotone. Write $r(P)=\dim L(P)/d$. Given $p$ pairs spanning the dual, allow a shortage $b=p-n/d$. This is a nonnegative integer since the full space is closed and $n\le 2p$. For each subset $S$ of indices with span $P_S$ of all available options require

```math
r(P_S)+b\ge \lvert S\rvert.
```

Initially deleting an index costs at most two binary dimensions in the raw span. This proves the inequalities, including for the empty set. Shrink one pair to a singleton. If both choices fail, let $R,S$ be violating subsets for the respective choices, both containing the changed index $i$. Write $P,Q$ for their spans after the respective shrinks. Their sum contains the original span on the union. Their intersection contains the original span on the intersection with $i$ removed. By the dimension formula and monotonicity,

```math
\lvert R\rvert+\lvert S\rvert-2 \ge r(P)+r(Q)+2b
\ge \lvert R\cup S\rvert+\lvert R\cap S\rvert-1.
```

This is impossible. After shrinking all pairs, the full-set inequality gives the required span. No gate expression changes during this argument.

For the cubic, take $L(P)=P+JP+J^2P$. This space is invariant. Modulo any invariant subspace, a vector outside adds three dimensions together with its two turns. Indeed the seven nonempty sums of the three vectors are successive powers of $J$ on the vector in some order. None vanishes in the quotient because the inverse is a polynomial in $J$. Starting at zero and adjoining orbits proves divisibility by three, including for the zero space.

One turn alone can fail. Pair each of the three left coordinate rows with the corresponding right row. Three choices give at most one row on one side, and that row with its first turn cannot span three dimensions. Six of the eight choices span with two turns. This tests the selection problem on raw rows and makes no claim that such a list computes the pair.

### Count the overlap twice

Put $a=\dim A$, $u=\dim U=n-a$, $B=B_f U$ and $D=B_h U=JB$. Isotropy puts $B+D$ inside $A$. Let $E$ consist of the directions $v$ in $U$ with $Tv$ also in $U$, and put $e=\dim E$. Then

```math
E=(A+JA)^\perp,\qquad B\cap D=B_h E,\qquad 2u-e\le a.
```

Here the perpendicular means annihilation by rows. The middle equality follows from $B_h v=B_f(Tv)$ and injectivity. If the first hull is full then $e=0$, already giving $2u\le a$ without an order-three law. In the [order-three case](#can-nonlinear-sharing-beat-three-ands-per-column) both images even lie in $A\cap JA$ because $J^{-1}=I+J$. For a general action the additional containment needed is $J^{-1}B\subseteq A$.

With two turns giving full span, no nonzero $v,Tv,T^2v$ can all lie in $U$. Thus $E$ and $TE$ are disjoint inside $U$ and $2e\le u$. This yields $5u\le 2n$ and the forecast $5s\ge 3n$.

**The same overlap also enlarges the intersection.** Certainly $D\subseteq A\cap JA$. For $v\in E$ the inverse turn of $B_f v$ is $B_f v+B_h(Tv)$, which lies in $A$. Thus $B_f E$ also lies in the intersection. It is disjoint from $D$, since $B_f v=B_h w$ with $w\in U$ would put $w,Tw,T^2w$ in $U$. The deficiency of the sum cancels exactly.

```math
2a=\dim(A+JA)+\dim(A\cap JA)\ge (n-e)+(u+e)=n+u.
```

Hence $3u\le n$ and **$3s\ge 2n$**. The proof uses only one prescribed slice. A plane in the left triple of a single column is jointly isotropic, has full annihilator closure and attains $3u=n$. Its intersection with its turn is a line since there is no invariant plane. So even $2e=u$ is attainable. This geometry cannot by itself exclude four gates on six pins, though the last-gate argument does.

### Longer chains

Let $H_i=A+JA+\cdots+J^i A$. Its annihilator consists of directions whose starting vector and first $i$ turns stay in $U$. Each increase in dimension is at most the first increase $u-e$, since $H_{i+1}=A+JH_i$ and $A\cap JH_i$ contains $A\cap JA$. If $H_m$ is full then $u\le m(u-e)$. This bounds overlap without an inverse recurrence.

A stronger result uses $m=k+1$ turns with $k\ge1$. Suppose that whenever a row and its first $k+1$ turns belong to a subspace, so does its inverse turn. Let $Z$ annihilate $H_k$. For $v\in Z$, the first $k$ input turns remain in $U$. Thus $B_f v$ through turn $k+1$ lie in $A$, the last by the second polar form. As above $B_f Z$ and $D$ are disjoint in $A\cap JA$. A nonzero predecessor in $U$ would survive through $k+1$ turns. Consequently

```math
n=\dim H_k+\dim Z\le a+k(a-u),\qquad (2k+1)s\ge(k+1)n.
```

Indeed each of the $k$ increments is at most $a-u-\dim Z$. The checked circuit implication requires the integral rank law for selection and the inverse condition. The cubic discharges both in Lean at $k=1$.

For an irreducible binary polynomial of degree $d\ge3$ annihilating $J$, take $k=d-2$. Here is the **paper** specialization. The quotient of the polynomial ring by the irreducible polynomial is a field acting by evaluation at $J$. The powers from zero through $d-1$ span this field over the binary field, so closing a subspace under them is its field span. Each field basis vector contributes exactly $d$ binary dimensions. This proves the integral rank law and the inverse condition, giving $(2d-3)s\ge(d-1)n$. A direct sum of irreducible degrees two and three has invariant subspaces of dimensions two and three, so no common divisor works. Two identical order-three blocks with the identity above the diagonal have orbits of dimensions two and four. Indeed the quadratic evaluated on this action is the off-diagonal identity, with square zero. Degree-four growth fails here although units of two still work by filtering by the invariant first block. The identity on a plane already fails selection for one spanning pair because either choice spans only a line. Failure of a rank hypothesis alone need not imply failure of selection.

### A shared upper bound and independent checks

Use three banks of products. XOR the shared bank with each separate bank to obtain the two outputs, as in the [common-part formula](#when-can-a-pair-save-a-product). The entries below are pairs of decimal masks on the concatenated left and right triples respectively. A mask takes parity on its specified bits. Bit zero is the first coordinate and the second column begins at bit three.

| Columns | Shared | First only | Second only |
| --- | --- | --- | --- |
| One | (1,1) | (2,2), (4,4) | (4,2), (3,5) |
| Two | (1,17), (8,8), (38,2) | (4,6), (32,34), (17,16) | (3,21), (34,18), (24,40) |

To check the identities add the outer products of the two mask vectors in each required bank. The shared and first-only sum gives the identity, the shared and second-only sum gives one or two diagonal copies of $C$. Cross terms cancel. Pair off columns and use the first row for a leftover. The upper cost $9\lfloor j/2\rfloor+5(j\bmod 2)$ meets the rounded parallel perimeter. At 24 pins use the double bank twice and XOR corresponding readouts. No additivity of minima is assumed.

Run `python3 -B docs/mathematics/boolean-sat/cubic-check.py`. The [control](cubic-check.py) reduces modulo the cubic independently, checks all 64 single and 4,096 double inputs, and tests the transpose, scalar ranks, fallback and selection. It enumerates each subspace once by its unique reduced echelon basis, choosing pivot columns and all permitted entries to their right. Testing basis pairs suffices by alternating bilinearity. Of 2,825 subspaces there are 1, 63, 147 and 9 jointly isotropic spaces of dimensions zero through three respectively. Only the nine three-spaces lose full closure. Among the planes, 84 have zero overlap and 63 have overlap one. No circuit exclusions rely on this enumeration.

Generating the bank uses linear work and storage in indexed instructions, with logarithmic bits per index. Replay uses linear work per input and at most linear storage in bits, or a constant number of accumulators and block wires when streamed. Full replay would take $2^{6j}$ rows. The fixed block checks suffice by composition. The echelon census is exponential in the square of the dimension if scaled up. It streams bases and materializes spans only for the current small case. Selection proves existence. Testing all prescriptions would take up to $2^p$ rank checks.

### Which prescriptions extend?

Suppose the fixed prefix choices span $P$ and $I$ indexes the remaining pairs. Count occurrences separately, even when their two rows repeat. With $P_S$ the span of both options in $S$, a completion with full cubic closure exists exactly when

```math
\dim L(P+P_S)+3\lvert I\setminus S\rvert\ge n\qquad(S\subseteq I).
```

Each excluded index can contribute only one orbit, proving necessity. For sufficiency use the same two failed shrinks with $C(Q)=L(P+Q)$. It preserves sums, and the normalized inequality adds a fixed demand $n/3$ on the left and allowance $\lvert I\rvert$ on the right of the test $\lvert S\rvert\le\dim C(P_S)/3$. Both constants occur twice and cancel in the contradiction.

On twelve pins four independent chosen rows give at least six dimensions after closure by divisibility. With four pairs left, only the full set and the four triples need checking. The targets are twelve and nine respectively. If the starting closure has dimension nine, only the full-set test remains. At six, two independent orbits modulo that closure must be available at distinct indices. Both tests matter in the [replay](cubic-check.py). Requiring identical choices at repeated pairs could lose a completion. Two copies each of $(1,64)$ and $(8,512)$ need opposite choices within each duplicate pair to span with two turns, packing consecutive six-bit columns.

The extension theorem concerns rows. The [fibre construction](#a-fibre-with-prescribed-rows) supplies compatible levels separately. At $4j$ gates every full-closure clearing has $u=2j$ and $a=4j$ by the count above. The direct sum already exhibited therefore exhausts the intersection,

```math
A\cap JA=B_f E\oplus B_h U.
```

Each of the nested cuts must spend a dimension. A cheaper step cannot be recovered later. This applies even if the actual pins span more than the selected rows, as can happen when an operand is forced to one. To exclude eight gates we use a different simultaneous consequence that keeps the same **suffix** across many slices.

## Why two cubic columns need nine ANDs

[Issue #464](https://github.com/barriecooper/computational-representation-theory/issues/464) · [Lean proof map](../../../lean/statements/boolean-sat.md#cubic-pencils-on-binary-pins) · [Replay](cubic-check.py)

The [wire quotient comparison](../incidence/wire-quotients.md#the-one-column-cubic-pair) varies one cubic column and asks which states its two polars hide in every diagram. The gate bound below needs a single compatible space across restrictions.

**Every binary quadratic pair on $n=2s+4$ inputs with three nonsingular scalar polars costs at least $s+5$ shared ANDs when $s\ge4$.** This puts the cost at least three above the individual scalar price. There is no hypothesis on the turn. At $s=4$ the [nine-product bank](#a-shared-upper-bound-and-independent-checks) attains the bound. For $j\ge3$ the earlier cubic bound $4j$ is already at least $3j+3$.

### One suffix for all slices

Suppose $4+s$ gates suffice, padding if needed. Parallel realization is impossible since $3(s+2)\gt 2(4+s)$. [Cut after four products](#cut-after-four-products). The short branch loses at most three dimensions and leaves all three scalar prices at least $s-1$. The last-gate theorem would give a parallel suffix, contradicting $3(s-1)\gt 2s$.

The other branch gives independent raw row pairs $(l_i,r_i)$ and a region $D$ where all four products are zero. The operands there are represented by $l_i+c_i,r_i+d_i$ in the sense that these formulas hold on the earlier zero region. At each step impose one equation

```math
l_i=c_i,\qquad r_i=d_i,\qquad l_i+r_i=1+c_i+d_i.
```

In the third case the operands are complementary. The two fresh axes adjust the offset while preserving earlier equations. Every choice yields a nonempty translate $x+W$ in the same $D$, of dimension $2s$. The four-product correction bank for quadratic errors vanishing on $D$ is unchanged. This use of XOR is local to the grid.

Fix a subspace $Z$ of input directions as follows. Begin with the entire space. At each suffix gate the two operand differences between points of $D$ separated by a current direction are given by fixed linear forms. This holds initially because prefix readouts are affine on $D$. Intersect with their two kernels. The product difference now vanishes, so every new readout again has a fixed linear increment on the smaller space. This induction uses the same gate expressions throughout and imposes no degree bound. At the end $\dim Z\ge n-2s=4$.

For **every** test slice, $Z\cap W$ lies in its common polar radical. Indeed the output difference along such a direction is constant throughout that translate. If even one intersection is zero, each suffix step must have lost two dimensions within that slice. Both operand increments at each step can then be prescribed freely. The [lifting proof](#lift-the-whole-readout-space) gives a parallel bank on $D$ and the shared correction bank completes it globally. Consequently every choice must meet $Z$ nontrivially. This argument only needs the common directions constructed from the trace. The full radical might be larger.

### A missing scalar on each pair

Write $\Delta_i(z,y)=l_i(z)r_i(y)+r_i(z)l_i(y)$. If all four determinants vanish, each pair of projections spans at most a line, so one of the three choices kills both projections. Thus whenever $z\in Z$, both polar pairings with $y$ vanish in this situation.

On the axis where $y$ changes only pair $i$, each scalar pairing on $Z$ times that axis is either zero or $\Delta_i$. To see this, fix $z$. The functional on $y$ vanishes on the determinant kernel, hence is zero or the determinant over the binary field. The two alternatives define subspaces of $Z$, whose union covers it. One must be all of $Z$, since a sum of vectors exclusive to opposite sides would belong to neither. Choose as the colour of $i$ one of $f,h,f+h$ that is zero on this axis. There is always such a choice. By independence one can split any $y$ into these coordinate changes and an untested direction. Hence a scalar polar pairing vanishes if all determinants outside its colour vanish.

Call a pair active if its projection of $Z$ is nonzero. Delete all pairs of a single colour. The remaining active projections still distinguish all of $Z$, since a vector killed by them pairs to zero with every input for that nonsingular scalar. There are at least three active pairs, since deleting even one must leave at least four binary dimensions. With four active pairs some colour occurs twice. With three, every colour occurs once. Either way deletion shows $\dim Z=4$.

Select one independent test on $Z$ per active pair. Here are the subset checks for the same shrinking argument in units of one, with ranks modulo $Z^\perp$. Write $t$ for the number of active pairs. The full family has rank four. Every nonempty proper subfamily of size $b$ has rank at least one by activity and at least $4-2(t-1-b)$ by first deleting one outside pair for free. Together these give rank at least $b$ for $t\le4$. Shrinking leaves independent tests using the two original options. With four active pairs this would make $Z\cap W=0$.

### Why three active pairs are impossible

Keep independent tests on the three active pairs and choose either row at the inactive pair. For each scalar $q$, take $z\in Z$ detected by its missing pair's test alone, possible by independence. Then $z\notin W$ but $B_q z$ kills $W$. Indeed every other pair has vanishing determinant between $z$ and each $y\in W$.

The restricted radical maps injectively under $B_q$ into $W^\perp$ and misses $B_q z$. Thus its dimension is strictly below four. Since the restricted polar rank is even, it is at least $2s-2$. All three scalar prices on **this same slice** are at least $s-1$, which again forces the impossible parallel suffix. This rules out every ordered history at the proposed budget.

### A grid that defeats both geometric tests

Pack each column in six bits, low triple first, with the second column starting at bit six. Use row masks $(1,64),(4,256),(3,192),(16,1024)$. These eight rows are independent. The first three planes use only left pins, with rows respectively $p(u),J^2p(u),J^3p(u)$ for binary two-vectors $u$, where $p$ places the bits at positions zero and six. For any three selected lines in these coordinates choose $u,v,u+v$ in the respective lines with $(u,v)\ne(0,0)$. Three homogeneous equations on four bits suffice. The selected span $A$ contains both

```math
b=p(u)+J^2p(v),\qquad Jb=p(u)+J^3p(u+v).
```

The first row is nonzero. Its inverse image under $B_f$ uses only the right pins in positions zero and two of each triple, so is killed by every selected row including the fourth. Thus the common radical always survives. This is a grid, and the preceding theorem excludes it as part of an eight-gate solution.

The replay uses all four offset pairs and checks all $3^4$ choices. It compares actual radical sets by direct differences of the translated truth tables and by the two polar rows. The dimensions of $A\cap JA$ and of the radical are $(1,1)$ in 72 cases, $(3,2)$ in six and $(3,3)$ in three. No circuit exclusion depends on enumeration. For $m$ planes, generating a choice costs $O(m)$ indices. The direct check scans $2^n$ inputs per choice and at most $2^{2(n-m)}$ pairs of slice points, retaining one slice and its row span. The extension control compares all subsets with all binary completions on 64 fixed instances. Each test uses binary elimination on at most twelve pins. For $p$ remaining indices these two enumerations each cost at most $2^p$ rank checks with polynomial working space.

## Can nonlinear sharing beat three ANDs per column?

**No. Four columns need twelve ANDs, and every width $j$ needs exactly $3j$.** The two outputs are the sums of $ac+bd$ and $ad+bc+bd$ over disjoint columns. Each AND has two inputs and is charged once, even when both outputs use it. XORs, constants and affine readouts are free. Gates can use earlier products of arbitrary degree. In each column buy $ac,bd,(a+b)(c+d)$, then add the first product to the second and to the third. This proves the upper bound. The lower bound permits mixing all columns at every gate.

[Issue #460](https://github.com/barriecooper/computational-representation-theory/issues/460) · [Checked statements and reader](../../../lean/statements/boolean-sat.md#the-exact-column-price) · [Independent replay](pencil-check.py)

### A restriction chosen for the outputs

The previous [three-column proof](#why-do-three-columns-require-nine-ands) sought enough fresh directions after a prefix to flatten the remaining computation. Instead take the cut at the very end and **prescribe which linear forms the restriction must freeze**. Constant product values make every readout affine on that slice. A count of the directions on which both polar forms vanish then prices the original circuit.

Work over the binary field on an $n$-dimensional input space $V$. For quadratic outputs $f,h$, let $B_f x=P(f)(x,-)$ and likewise for $h$. Suppose $B_h$ is injective and for a linear map $J$ on the dual,

```math
B_h=JB_f,\qquad J^2=I+J.
```

Then **every** chronological realization with $s$ ANDs satisfies $4s\ge3n$. There is no scalar price assumption or restriction to a marked realization. For the columns, pull forms back by applying $(u,v)\mapsto(v,u+v)$ on both halves of each column. Substitution gives the two identities. Testing the four pins per column gives injectivity. With $n=4j$ the bound matches the construction, including $j=0$. Equivalently, the pair is the sum of products in the four-element field written in two binary coordinates. This proof addresses the stated binary circuit cost.

### A fibre with prescribed rows

Choose one expression for each operand as a linear form in the original inputs, an offset and a sum of earlier registers. Call the two input forms at a gate its **raw rows**. On points giving the same earlier product values, the difference of either operand is exactly its raw row on the input difference. A fibre here is a set with common values of all the products under consideration. There are two useful quantifier orders.

1. Fix the expressions **before** choosing any rows. Their combined rows span the dual. Indeed translating by a vector killed by every row fixes the first product, then all later products by induction. Every readout has constant difference along this vector. It belongs to the common polar radical and hence is zero. This works for any jointly essential store, meaning no nonzero direction gives constant differences for all available wires.
2. For **any** prescription of one row per pair, there is a translate $x+U$ of codimension at most $s$ on which all products and all prescribed rows are constant. Begin with the entire input space. On the current translate, both operands are affine. If the prescribed one varies, set it to zero by one equation. If constant, fix the other at its current value, again costing at most one equation. Either way the product is constant. The smaller translate preserves every earlier condition.

The second rule is important. Consider $g_1=x_0x_1$, $g_2=x_2x_3$, $g_3=(1+x_0+g_2)(x_3+g_1)$, prescribing the first operand row each time. The first two zero choices force the last selected operand to one. Pinning the other operand works. Demanding three simultaneous zero levels fails.

The formal proof uses equality of previous product values as a relation on pairs of points. The [readout step](../../../lean/CRT/Boolean/Quadratic/Programs.lean) peels off the latest product, leaving an older representative with a single common slope on all fibres. Thus it does not need a canonical expansion or independence of stored functions. The indexed version numbers gates in reverse order. The earlier set formulation follows by choosing the same option on identical ordered row pairs. Every occurrence still pays a gate.

### Why one row per pair is enough

For a row space $C$ put $\widehat C=C+JC$. This is closed under $J$. Each new orbit has binary dimension two modulo a closed space unless it contributes nothing, since the induced turn has neither a kernel nor a nonzero fixed vector. Closed dimensions are even. We need a choice whose closed span is the whole dual, even for dependent raw pairs.

Here is the allowance version of the [linear Hall argument](#choose-a-slice-that-keeps-all-directions-visible). For a set $I$ of $p$ pairs spanning the dual in total, put $d=p-n/2$. It is a nonnegative integer. Write $C_T$ for the span of both options at indices in $T$. Require for every $T\subseteq I$

```math
\dim\widehat C_T+2d\ge2|T|.
```

This holds initially because omitting $p-|T|$ pairs loses at most $2(p-|T|)$ binary dimensions. Shrink one pair to a singleton, retaining the inequalities. To see that some choice works, a failed first choice at $i$ gives a violating subset containing $i$. Removing $i$ leaves a tight subset whose closed span contains that first row. Otherwise the dimension jump of two would suffice. A failed second choice gives another tight subset. Their union is tight by the dimension formula, since the intersection of the closed spans contains the closed span of the intersection of indices. The allowance cancels in this comparison. Both options now lie in the closed span of the union, contradicting the original inequality after inserting $i$. Repeat to the end. Taking $T=I$ gives full closed span. At zero allowance this recovers the earlier selection lemma.

Apply the prescription to this selection. Put $A=U^\circ$, the annihilator of the resulting directions, and $a=\dim A$. The selected rows lie in $A$, so

```math
a\le s,\qquad A+JA=V^\vee.
```

This step absorbs arbitrary row dependence. There is no need to preserve a grid when an operand is already constant.

### Counting in the intersection

Being affine on $x+U$ makes both restricted polars zero on $U\times U$, since translation cancels from quadratic polarization. Hence $B_f U$ and $B_h U$ lie in $A$. Both also lie in $JA$, since $B_h=JB_f$ and $B_f=J(B_f+B_h)$.

**The two images are disjoint except at zero.** Suppose $B_f u=B_h v$ for $u,v\in U$. The map $B_f$ is injective by the assumptions, hence surjective onto the dual. Writing an arbitrary form as $l=B_f z$, symmetry gives

```math
(Jl)(v)=(B_h z)(v)=(B_h v)(z)=(B_f u)(z)=l(u).
```

For $l\in A$ the last value is zero. Thus $v$ is killed by $JA$ as well as $A$, so $v=0$ and then $u=0$. This argument uses only the spanning condition for disjointness. Isotropy was needed for containment. Consequently

```math
2(n-a)=\dim(B_f U+B_h U)\le\dim(A\cap JA)=2a-n.
```

Thus $4s\ge4a\ge3n$. At equality every step of this construction must spend a dimension, and the images exhaust the intersection. For one column a line attains the quarter bound. The plane $c=d=0$ is common isotropic too, but the annihilator is already closed under the turn, so it fails the spanning test. Merely finding a large common isotropic space would not prove the result.

Free invertible affine changes of input transport the slice and conjugate the turn on covectors. Affine output corrections do not change the polars. An invertible binary output change permutes the three nonzero combinations, whose maps are $B_f,JB_f,J^2B_f$. Depending on their order the new turn is $J$ or $J^2$. More directly, the [circuit reductions](../../../lean/CRT/Boolean/Quadratic/Transport.lean) in both directions preserve the entire set of feasible costs. The concrete family theorem uses the original pins indexed by row and column and both affine readouts. It lower-bounds the actual gate count. For a budget formulation one can pad a shorter trace **up** with unused gates.

### What happens to the missing directions?

For the original proposal at $r\ge8$, cut after $m$ gates of a padded $r+3$ trace with $n=2r$. On an independent grid the [chosen slice](#choose-a-slice-that-keeps-all-directions-visible) has zero common radical and dimension at least $2r-m$. This covers twice the suffix length ${s}^{\prime}=r+3-m$ as soon as $m\ge6$. The shared error bank and affine substitutes come from the same grid window. At six the parallel perimeter would give $3r\le2(r+3)$, impossible for $r\ge8$.

On any cleared slice of dimension $N$, start with all directions. At each suffix gate intersect the previous surviving space with the kernels of the two operand increments on it. The increments are constant in the base point and linear in the direction. This keeps every stored wire quiet, meaning its difference is constant. The drop $d_i$ lies between zero and two. The final survivors $Z$ lie **inside** the common radical of the restricted quadratic outputs. Therefore

```math
\sum_i(2-d_i)=2s^{\prime}-N+\dim Z,\qquad \dim\mathrm{rad}_{\rm common}\ge N-2s^{\prime}.
```

One may use the dimension after quotienting by the common radical in the full-drop test. If that dimension reaches $2s^{\prime}$, every drop is two and [the same lift](#lift-the-whole-readout-space) applies provided the window hypotheses hold. At cuts five and four the independent branch allows total deficiencies at most one and two. This bounds the number of exceptional steps but places no bound on how many later gates can reuse a high wire. The two-gate example $x(xy+z)$ still refutes automatic affine-operand inference one direction short.

For the short six-gate alternative, codimension at most four leaves all three prices at least $r-4=s^{\prime}-1$, so the last-gate test and perimeter exclude it. At codimension five there must be a surviving nonzero direction, forcing both its polar rows into the annihilator. Moving offsets alone cannot remove a polar radical. The prescribed-fibre proof handles this possibility without asserting that this particular annihilator avoids a whole orbit or has an error bank. It chooses constraints throughout the trace and **allows** the intersection, then prices its dimension.

The nonlocal quartic still defeats gate-by-gate replacement. The [five-output separation](chronological-defect.md#six-chronological-gates-versus-seven-parallel) escapes this bound on pairs. The argument gives a gate lower bound from two linked forms and does not flatten all readouts of the store. No unrestricted perimeter theorem, universal pair equality, direct-sum law or historical priority follows.

### Independent checks and cost

Run `python3 -B docs/mathematics/boolean-sat/pencil-check.py`. The [replay](pencil-check.py) compares the nine- and twelve-gate masks with polynomial reduction on all 4,096 and 65,536 rows. Across 20,160 ordered four-bit bases with two redundant rows added, elimination and direct subset sums agree on every selection. All lists have a spanning choice, although 8,640 individual choices fail. For all 67 subspaces of one column, joint radical sizes from direct tests agree with elimination. The fifteen lines attain the dimension bound, and five common isotropic planes fail the spanning hypothesis. These finite checks also exercise the forced-one branch. The exclusion is analytic and checked in Lean.

For explicit affine operands stored as dense masks, a prescription takes one bit per gate. A translate and row basis for its direction space take at most quadratic storage in $n$. To find a prescription by exhaustive choice, allow $2^s$ trials, each testing the selected rows and turns by binary elimination. Once a prescription is known, maintain a translated basis, processing each operand using the earlier constant gate bits. Evaluate one new constraint and perform at most one elimination per gate. With dense bit operations, $O((n+s)^3)$ work and $O((n+s)^2)$ bits suffice to check the row ranks, levels and polar containments for given tables and a marked circuit. This certificate checks the restriction. It does not certify that an arbitrary circuit computes the claimed functions. Full row replay for the indexed construction uses $2^{4j}$ rows and $O(j)$ wire operations and working bits per row. The circuit itself uses $O(j)$ indexed instructions. The all-circuit lower bound needs no search over circuits.

## Why do three columns require nine ANDs?

**Eight ANDs cannot compute the pair, even with arbitrary feedback from earlier products.** Each scalar output costs six. Sharing saves three of the twelve gates one would pay for separate implementations. The three products per column [above](#three-restrictions-and-the-four-bit-family) are already optimal. This is a statement about all ordered circuits with free affine operations, including constants, cancellations and arbitrary affine readouts.

[Lean theorem map and executable example](../../../lean/statements/boolean-sat.md#nine-ands-for-three-columns) · [Independent replay](pencil-check.py) · [Investigation](https://github.com/barriecooper/computational-representation-theory/issues/458)

More generally, write $s$ for the unrestricted minimum for these two outputs. Then

```math
2j+3\le s\le 3j\qquad(j\ge3).
```

The lower bound comes from a theorem about a pair of quadratic functions $f,h$ whose three nonzero combinations all have price $r\ge6$ on $2r$ bits. Write $B_f x=P(f)(x,-)$ and likewise for $h$. Suppose a linear map $J$ on the input dual satisfies

```math
B_h=J B_f,\qquad J^2=I+J.
```

Then the pair needs at least $r+3$ ANDs. The column pair has $r=2j$. Apply the turn $(a,b)\mapsto(b,a+b)$ to each of the two halves of every column. Its pullback on linear forms is the required $J$, by substitution in the polar tables. Equivalently, one column multiplies two elements of the four-element field in the basis $1,w$ with $w^2=1+w$. Everything below works over the binary field.

### Why a single backward step is inconclusive

A circuit with one gate of scalar slack can already have live cubic signals. For the sum of $r\ge2$ disjoint products replace the second product $xy$ by the sum of $uy$ and $(u+x)y$, where $u$ is the first product. This costs $r+1$. The original quadratic readout survives, but no affine-operand bank can reproduce the whole store.

Even the [Walsh elimination](chronological-defect.md#walsh-elimination-and-the-rank-flag) branch keeping half the correlation need not agree for two active readouts. Take independent balanced bits $a,b$, each a spare input plus three disjoint products on its own seven inputs. For the three phases $ab,ab+a,a$ the first two both have absolute bias $1/2$ in units of the input count. Of the four corrections $0,a,b,a+b$ only zero keeps at least $1/4$ for the first, and only $a$ does so for the second. Allowing affine shifts still leaves every nonzero difference at absolute bias at most $1/8$ by its polar rank. This disproves automatic simultaneous choice with the third correction fixed. These phases need not be quadratic. This obstruction to a proposed induction gives no circuit saving.

### Cut after four products

Suppose a circuit uses $r+2$ products, padding if needed. There are $s'=r-2$ products after the cut. A slice means a translate of a linear subspace. It **clears** the prefix if every available wire is affine there.

**Short slice.** If at most three affine constraints clear the four gates, the remaining circuit realizes both restricted outputs on the same slice. Each price drops by at most the codimension. Indeed an isotropic subspace from an optimal scalar implementation on the slice is still isotropic in the original space, since translation disappears under polarization. Each price is therefore at least $r-3=s'-1$. By the [last-gate theorem](#why-a-tight-chronological-store-flattens) the restricted pair flattens. Its perimeter would satisfy $3(s'-1)\le2s'$, impossible for $s'\ge4$.

**Independent pairs.** Otherwise maintain a region $D$ where the registers so far are all zero, initially the entire input space. With previous registers set to zero the next two operands are affine. Call their linear parts the raw rows. Keep the points where the two bits are not both one. Every new pair of raw rows must add two independent linear forms.

To see this, at the first dependence some nonzero combination of the new rows lies in the span of earlier ones. In each earlier pair fix the contribution to this relation. To kill the product, fix a single bit at zero, or the XOR of both at one. For a zero contribution just fix the first bit at zero. Independence makes all the prescribed levels consistent. On this slice one of the two new operands or their XOR is constant, possibly zero. Their product is affine since one is constant or they are equal or complementary. Each later gate up to the cut costs at most one more constraint, by fixing an affine operand on the current slice. This would give the excluded short slice.

Thus the four pairs define a region $D$ of three allowed cells per pair with the other coordinates free. Any quadratic vanishing on $D$ is a linear combination of the four **raw** products. For the last pair, add the four corner values in the independent bit directions. Their sum is the polar pairing of those directions, independent of the base point. The other three values vanish when the earlier conditions hold. Subtract this one coefficient times the last raw product and continue backwards. The same four gates cover the errors in every output.

### Choose a slice that keeps all directions visible

Select one linear form per pair so that the four choices and their four turns under $J$ are independent together. Fix each chosen affine operand at zero. The resulting slice lies in $D$ and has dimension $2r-4=2s'$. Write $A$ for the span of the chosen rows. If a direction $x$ in the slice annihilates both restricted polar maps, then $B_f x,B_h x\in A$. Hence $B_h x\in A\cap JA=0$. Full rank forces $x=0$. This **common** radical condition does not require either individual restriction to be nonsingular.

Here is the selection proof, a binary form of the linear Hall argument. Close each subfamily's span $P$ under the turn by taking $P+JP$. This costs at least two dimensions per index in total because the original rows were independent. A new vector outside a closed subspace supplies two independent directions modulo it. Otherwise the induced turn would have a fixed vector or a kernel, contrary to $J^2=I+J$. In particular closed dimensions are even.

Shrink each pair to a singleton while maintaining the subset bounds. If keeping the first row fails, some subfamily excluding this index is tight and already contains that row in its closed span. Indeed a strict surplus is at least two, and a new orbit would itself add two. A failed second choice similarly gives another tight subfamily. Their union is tight by the dimension formula for a sum, since the intersection of the closed spans contains the closed span of the common indices. Adding the disputed index to the union gives no growth, contradicting the bound before shrinking. This proves the selection rule. In the [replay](pencil-check.py), re-pairing the same eight rows makes only four of sixteen selections retain all eight dimensions.

### Lift the whole readout space

Here is the collective extraction criterion for any output count. Split after $m$ gates, with $s'$ gates left. Suppose every prefix wire agrees with an affine function on a set $D$, and one parallel bank of size $m$ covers all quadratic errors vanishing on $D$. Suppose also that on some affine slice clearing the prefix, the quadratic outputs have zero common polar radical and the slice dimension is at least $2s'$. Then a parallel bank of size $m+s'$ suffices on **all inputs**.

Start with all directions of the slice. Keep a space of directions along which every available wire has constant first difference on the slice. Along these directions its increments are linear in the direction. At a new gate with operands $a,b$, intersect this space with the kernels of their two increment forms. Their product is unchanged along the surviving directions. Every final survivor is in the common radical. Thus each gate must lose exactly two dimensions. In particular one old direction flips $a$ alone and another flips $b$ alone.

Maintain two statements on the larger region $D$.

1. Any wire affine on the slice agrees on $D$ with a free affine wire.
2. All wires quadratic on the slice agree on $D$ with readouts of a single parallel bank, with one slot per gate processed after the cut.

Indeed a new readout using the latest gate has the form $u+ab$ with $u$ old. Differencing along the first flip gives $b$ plus a constant, and along the second gives $a$ plus a constant. Neither derivative is constant because the other flip changes it. This proves the first assertion by induction. If the readout is quadratic on the slice, both operands are affine there, hence have free substitutes on $D$. Use their product in the new slot. The old remainder $u$ is now quadratic on the slice too. If no such readout occurs, leave the slot idle. This proves the second assertion simultaneously, even for stores containing arbitrary higher degrees. For globally quadratic outputs, subtract these substitute readouts. Each error is quadratic and vanishes on $D$, so the same $m$ correction gates finish the construction.

Apply this with the four raw pairs. A parallel solution at $r+2$ would have $3r\le2r+4$, impossible. This proves the lower bound. Free invertible affine input changes pull back the entire construction and preserve the polar ranks. Affine output offsets disappear and an invertible binary output change permutes the three combinations up to offsets. Thus the decision applies in every such coordinate system. The count charges every stored AND once. Generating an equivalent bank or finding the cuts is a separate task.

### Which hypotheses matter?

In a formal polynomial ring the terms of degree above two form an ideal, so discarding them preserves the quadratic calculation. In the Boolean quotient even $x(xy)=xy$. Discarding the old quadratic wire before this gate would give the wrong answer. A square-free monomial already involving three distinct variables cannot lose one of them by further multiplication. The danger is the degree drop relative to **formal** multiplication before reduction. Computing coefficients alone supplies no budget for realizing the resulting simultaneous readout.

* The disjunction of the all-quadratic register test and this criterion strictly enlarges the former test. The criterion permits high wires and requires no local correction for each product. Take four disjoint products, put $u=12+34$, $v=56+78$, buy $H=uv$ and $P=u(v+1)$, then buy $ij$ on two fresh bits. Output $H+P+ij,v$. The prefix through $P$ clears on the four-pair zero region, and its error bank needs only four slots, padded to six. Fix the first eight bits at zero. The last two directions are essential. Yet $H$ fails the [local test](#three-restrictions-and-the-four-bit-family) on every linear hyperplane. This witness illustrates extraction, with no optimality claim. The [defect test](chronological-defect.md#prefix-spaces-and-the-chronological-test) instead counts independent high residues. One can repeat this prefix on disjoint inputs for arbitrarily many independent residues, keeping the same two fresh bits.
* The dimension threshold is sharp for the operand inference. With $p=xy$ and the second gate $x(p+z)$ the two outputs are $xy,xy+xz$. Their common radical is zero, yet the second operand is nonlinear. Here three directions replace the required four. The bank still flattens, so the sufficient criterion is unnecessary in general.
* Dropping the dimension requirement altogether would falsely flatten the [five-output example](#do-quadratic-outputs-always-admit-an-optimal-one-layer-circuit) with empty prefix and full input region. The six inputs are jointly essential, but six gates would require twelve directions. The pair enters our proof in the last-gate perimeter test and the two polar maps used to find the slice. The lifting lemma itself handles tuples.
* The previous two-column minimum remains six. The six-input pair $13+24,15+26$ still has perimeter lower bound three and parallel cost four. Neither universal perimeter nor general pair equality follows. The independent four-gate cut alone leaves eleven versus twelve at four columns. The [global restriction](#can-nonlinear-sharing-beat-three-ands-per-column) above resolves it. A short four-gate cut at eleven can leave seven gates and prices as low as five. The last-gate argument no longer forces equality. Also the guaranteed twelve-dimensional slice falls short of fourteen directions.

Run `python3 -B docs/mathematics/boolean-sat/pencil-check.py`. The [reader control](pencil-check.py) independently reduces binary polynomial products and replays the nine-gate masks on all 4,096 inputs. It checks the selection example, a 37-column evaluation matrix with four hidden coefficients, nonlocal cancellation and the Walsh branch conflict. The construction for $j$ columns generates $3j$ gates in linear time and storage in indexed instructions, with a logarithmic number of bits per index. Row replay takes linear work and at most linear storage in bits for wires. Full truth-table replay takes $2^{4j}$ rows, streamed here. Dense bit masks in the fixed example would require quadratic bit storage if scaled up. To construct the proof slice for a given independent prefix, test at most sixteen choices by binary elimination on eight rows of length $4j$, linear work and storage in $j$ for this fixed cut. Enumerating both choices per index at a variable cut would be exponential in the cut length. The small rank checks use binary elimination. No exclusion depends on enumerating circuits.

The lower bounds above allow arbitrary intermediate degrees. To see why this matters, return to the general comparison. What prevents a circuit from beating the parallel price as soon as it reuses one product?

## Why an independent quadratic gate flattens

The key [Lean argument](../../../lean/CRT/Boolean/Quadratic/Cells.lean) concerns actual functions. Suppose $f,g,h=fg$ are quadratic (degree at most two), and $h$ is independent of the earlier store modulo affine terms. The four joint fibre indicators are

```math
h,\quad h+f,\quad h+g,\quad 1+f+g+h.
```

All four are non-affine since $f,g$ are available. For each indicator choose directions $a,b$ on which its polarization is one. Its parity on every translate of their plane is odd, so it occupies at least a quarter of the space. The indicators partition the space, forcing equality for each, even though their chosen planes can differ. In particular each translate for $h$ contains exactly one hit. At $x$ both differences $h(x+a)+h(x)$ and $h(x+b)+h(x)$ are one precisely when $h(x)=1$. Their product is $h$ itself and both are affine.

This proves more than membership in a span. Replace each independent gate by that single parallel product. A dependent gate adds no class and can be padded by zero. [The trace induction](../../../lean/CRT/Boolean/Quadratic/Programs.lean) preserves the full available space. If $s=d$, dimension forces that space to equal $A$, so every register is quadratic even without a degree restriction on the program. Thus $s=d$ exactly when the wedges **in** $A$ span it. If there are no nonzero such wedges, the first useful gate supplies a wedge outside $A$. At budget $d+1$ this accounts for all possible extra dimensions, again forcing quadratic registers. See [the two threshold theorems](../../../lean/CRT/Boolean/Quadratic/Frontier.lean).

## What is being measured

The preceding reduction lets us compare circuits in the space of polar forms. A spanning question remains. Which parts of that space can a single parallel product supply?

[Code](../../../lean/CRT/Boolean/Quadratic/Code.lean) stores each AND once in chronological order. A wire starts with a binary linear functional plus a constant and adds selected earlier registers. Any linear functional on coordinate inputs is an XOR of selected bits by expansion in the coordinate basis. A conditional coefficient is a fixed bit of the program. The evaluator uses binary multiplication and addition, with the AND row of CRT's Boolean interpreter and XOR checked in Cells. The existing ranked DAG charges all non-input gates and lacks a primitive XOR. Expanding XOR there as AND/OR/NOT would change the budget. This narrow adapter preserves truth values without identifying the two counts. There is no claim of a full native Post compiler or a running time bound.

Polarization $P(f)(x,y)=f(x+y)+f(x)+f(y)+f(0)$ is linear on **all** truth tables. Its kernel consists exactly of affine functions. Membership in the current polar span therefore recovers a wire, by peeling off the newest coefficient recursively. The code equivalence holds for each budget in both modes. [ANF](../../../lean/CRT/Boolean/Quadratic/ANF.lean) identifies the quadratic difference condition with square-free degree at most two. Monomials multiply by union. On graded basis symbols overlap kills the product and disjoint union has positive sign in characteristic two. In the original ring $x^2=x$. In particular dropping higher degrees before multiplication can lose lower-degree contributions, unlike the homogeneous product analysis in [CRT's complex tuple model](../../../lean/CRT/Algebraic/Deformation/Lifting/JointQuadraticResources.lean).

[Polarization](../../../lean/CRT/Boolean/Quadratic/Polarization.lean) constructs a representative for every alternating form by a strict triangular sum. Translation disappears and linear substitution pulls the form back. The [parallel equivalence](../../../lean/CRT/Boolean/Quadratic/Wedges.lean) gives $p$ as the least number of binary decomposable wedges whose span **contains** $A$. Inclusion immediately gives monotonicity in either mode, and equal required spaces give identical budgets. Invertible input changes transport both directions by substitution.

[Restriction](../../../lean/CRT/Boolean/Quadratic/Restriction.lean) keeps the level of the left operand through zero, losing at most one dimension per gate by rank-nullity. All registers become affine on the same subspace. On any translate this condition for a quadratic output is precisely vanishing of its form on the direction space. Consequently $s$ bounds the minimum common isotropic codimension and half the rank of every member of $A$. For a single output [scalar splitting](../../../lean/CRT/Boolean/Quadratic/Scalar.lean) attains half-rank. The upper bound removes a paired product and enlarges the radical by at least two dimensions. The lower bound maps an isotropic subspace into its annihilator. Zero rank costs zero, and adjoining an unused variable preserves rank. Pivot choices are existential. This is the classical Mirwald–Schnorr formula.

### Linear tests from quadratic equations

[QuadraticTests](../../../lean/CRT/Boolean/Quadratic/QuadraticCore.lean) starts from Mathlib’s [QuadraticMap](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/QuadraticForm/Basic.lean). Think of its values as a column of equations. For example, the classical Grassmannian relations say that the four-index Pfaffians of a decomposable alternating form vanish. We need only this implication, which follows by expanding the minors of two rows. No external sufficiency or priority claim enters the proof.

Suppose every allowed generator is a zero of $Q$. In a candidate space $E$ form

```math
B(x,y)=Q(x+y)+Q(x)+Q(y),\qquad
J_E=\mathrm{span}\{B(x,y):x,y\in E\},\qquad
\delta_E(x)=Q(x)+J_E.
```

The quotient removes exactly the failure of additivity. Since $k^2=k$ for binary scalars, `delta` is linear. Over larger characteristic-two fields the same argument gives scalar multiplication twisted by squaring. The polar map alone forgets squares. For instance $Q(x)=x^2$ on the binary line has zero polarisation but nonzero test.

By `universal`, a fixed linear combination of equations restricts linearly precisely when its coefficients annihilate $J_E$. It then factors through the quotient by the unique lift of that ambient functional. Different lifts from different ambient functionals can agree on the image of the test. By `generated`, generation forces the test to vanish, including on the zero space. Vanishing alone supplies no generators. For example the zero equation permits a generator class containing only zero. By `transport`, compatible linear changes carry the discarded space to its image. Invertible changes of input and equation coordinates therefore preserve the test up to isomorphism. Dropping equations can lose information.

**One new direction.** Let $E=T+\langle s\rangle$ with $s$ outside the target and $Q(s)=0$. Bilinearity and the zero diagonal give $J_E=J_T+B(s,T)$ by `extension_cross`. Instead retain the smaller quotient and compare two linear maps on $T$.

```math
D(t)=Q(t)+J_T,\qquad R(t)=Q(t)+B(s,t)+J_T=Q(s+t)+J_T.
```

Internal generators lie in the first kernel. The target parts of the remaining generators lie in the second. Their sum must fill $T$ for generation. Indeed adding the outside line cannot recover any missing target direction. For actual wedges this is [`Separation.reject_kernels`](../../../lean/CRT/Boolean/Quadratic/Separation.lean), which also allows the zero direction. It takes a proper kernel sum, extends a nonzero annihilator to the ambient tables and invokes `reject`.

By `rows`, the annihilator of the kernel sum is exactly the intersection of the dual row spaces. A common nonzero row may use two different coefficient vectors. By `same`, insisting on the same coefficients recovers precisely the whole-extension test, since those coefficients must kill every mixed value. This compares linear tests for the supplied equations. Even a common kernel containing a point need not certify its decomposability. Only a generating bank gives a parallel upper bound, and a chronological witness separately needs legal earlier operands.

### Measuring disagreement by simultaneous lifts

[RowGap](../../../lean/CRT/Boolean/Quadratic/RowGap.lean) compares the two kernels inside the same target. Write $A=\delta_T$ and $C(t)=B(s,t)+J_T$ in the equation quotient, and put $R=A+C$. The target parts invisible to the whole test form $H$, and the separate kernels sum to $K$.

```math
H=A^{-1}(\mathrm{im}\,C),\qquad
K=\ker A+\ker R=A^{-1}(A(\ker R)).
```

Indeed `whole_apply` uses the mixed values discarded in the larger quotient. For the second equality, two vectors with the same image under $A$ differ by an element of its kernel. On $\ker R$ the two maps coincide by binary addition. Consequently $K$ lies in $H$. As $Q(s)=0$, the whole test already vanishes on the extra line and the translated equation tests actual target parts. Replacing the outside zero by any other zero in its coset preserves $C$ by `representative`, since the change is a target cross term.

**The missing lifts.** A common value may have one preimage under $A$ and a different one under $C$. It has a simultaneous lift precisely when it belongs to $A(\ker R)$. The isomorphism `gapEquiv` sends the class of $t$ to the class of $A(t)$.

```math
H/K\;\cong\;(\mathrm{im}\,A\cap\mathrm{im}\,C)/A(\ker R).
```

Changing representatives adds a value with a simultaneous lift. Conversely any representative mapping to such a value already lies in $K$. Every common value comes from some element of $H$, proving surjectivity. In finite dimensions the gap is the dimension of the intersection minus the dimension of the simultaneous values. By duality this is also the number of extra independent rows available with separate coefficients.

* **Equal rows** occur exactly when all common values lift simultaneously (`agree`). In particular disjoint images suffice. If either map is zero the gap vanishes.
* **Different decisions** require more. The whole test must be silent, so the image of $A$ lies in the image of $C$, and some internal value must lack a simultaneous lift (`silent_iff`). Both tests may reject despite unequal row dimensions.
* **Binary lines** force agreement. In a target line the only nonzero input must serve both lifts. In a one-dimensional equation quotient take lifts of its unique nonzero value. If neither already works for both maps, each maps to zero under the other map, so their sum works (`line_source` and `line_target`).

The full system on at most four inputs has at most one four-subset. Thus the [five-coordinate plane](chronological-defect.md#full-system-disagreement-on-five-inputs) is minimal in input count and target dimension for disagreement of these tests. This paper deduction concerns tests of an extension, independent of circuit minimality.

### Which discrepancies occur on the diagonal?

For arbitrary fields use $A-C$ in the translated kernel. On common values put $d(w)=[x-y]$ whenever $Ax=w=Cy$. By the [two-row calculation](../incidence/common-sections.md#what-individual-tests-miss) this is linear, and it vanishes just when one input lifts both copies. The first arrow takes the class of $x$ to that of $Ax$.

```math
\frac{A^{-1}(\mathrm{im}\,C)}{\ker A+\ker(A-C)}
\cong \frac{\mathrm{im}\,A\cap\mathrm{im}\,C}{A(\ker(A-C))}
\cong \mathrm{im}\,d \subseteq X/(\ker A+\ker C).
```

Here $X$ is the common source. In the binary setting subtraction equals addition, so [binary_apply](../../../lean/CRT/Boolean/Quadratic/CorrectionGap.lean) computes the original `gapEquiv` followed by the diagonal embedding. Spanning of the two homogeneous kernels forces agreement without a dimension bound. The five-input full system therefore has a proper sum. Conversely two coordinate inclusions of the same binary line into the plane have zero kernels and only zero in the common image. Agreement can miss an entire discrepancy dimension.

These comparisons concern the tests on a fixed presentation. Agreement alone certifies neither generation nor minimum cost over presentations. The [four-coordinate example and classification question](https://github.com/barriecooper/computational-representation-theory/issues/383#issuecomment-7957732408) about both tests vanishing despite failure of generation are a **paper lead**.

## Small budgets and examples (paper deductions)

**Through three ANDs, arbitrary input dimension (independent illustration of a classical case).** The scalar and dimension-tight theorems leave only three gates and $d=2$ in this argument. Mirwald–Schnorr Theorem 4.6 claims to cover this case without an AND budget restriction. Discard redundant gates. If the third is the first nonquadratic register, the quadratic part of the store is exactly the first two classes. Otherwise suppose the second register $t$ is nonquadratic. Write the first product as $z=ab$ and the next as
$t=(c+αz)(e+βz)$, with affine $a,b,c,e$ and at least one of $α,β$ nonzero. The last product is
$(u+γz+δt)(v+ηz+θt)$ with affine $u,v$. The quadratic classes in the store are exactly $A$, containing $z$ and a combination of the last product with earlier registers.

If the six affine linear parts are independent, use the affine functions themselves as coordinates. The cubic part of $t$ is $ab(αe+βc)$. Terms containing $u$ or $v$ times this cubic cannot cancel against earlier registers or terms independent of those coordinates. Thus $θ=δ=0$. The cubic terms $uz,vz$ then force $η=γ=0$ and no $t$ correction is possible. This already gives a parallel pair. Otherwise all classes factor through at most five linear coordinates, hence have rank at most four. Use one product for $z$ and at most two for a complementary output. This rules out a strict saving in every case.

**Through four inputs, arbitrary output dimension.** In dimension four the Pfaffian is $Q(x)=x_{12}x_{34}+x_{13}x_{24}+x_{14}x_{23}$. Its zeros are precisely wedges including zero by alternating rank. If $A$ contains a nonsingular $a$, choose a coordinate wedge $w$ pairing to one with $a$ under the polar of $Q$ (use the complementary coordinate of any nonzero entry). Then $w,a+w$ are singular and span a hyperbolic plane. In $A+⟨w⟩$ split off that plane. Each nonsingular vector in its orthogonal complement becomes singular on adding $a$. Thus the extension is generated by wedges and $p≤d+1$. Otherwise all members are already wedges. Lower dimensions follow by rank. The checked threshold result now gives $s=p$.

* For $12,13$ the hyperplane $x_1=0$ gives isotropic codimension one, but two outputs require two ANDs. The sequential product $(12)x_3$ illustrates a genuine cubic intermediate. Multiplying $12$ by $x_1$ instead gives a redundant register.
* For $12+34,12+13+24$ all three nonzero classes have rank four. The parallel products $12,34,(x_1+x_4)(x_2+x_3)$ suffice. Two are impossible by the tight criterion. This saves one over separate scalar minima. The plane spanned by the first and fourth coordinate vectors is common isotropic, so dimension, isotropic codimension and maximum half-rank all give only two.
* For $13+24,15+26$ again every nonzero class has rank four and $x_1=x_2=0$ is common isotropic. **Four ANDs are necessary even sequentially.** If three wedges covered this plane they would be independent, all outside it, with all three pairwise sums its nonzero elements. For a rank-four sum of two wedges the image of the polar map is the span of their four factors. The three images here are spanned by $1,2$ and respectively the pairs $(3,4),(5,6),(3+5,4+6)$ of coordinate covectors. Any two images intersect in just $⟨1,2⟩$. Each generator must therefore be the same wedge $12$, impossible. The wedge-free theorem independently excludes a sequential saving. Four edge products suffice. This pencil illustrates the gap between the elementary lower bounds and actual cost, not an unresolved sequential-versus-parallel case.

### Reproduction

Run `python3 docs/mathematics/boolean-sat/wedge-check.py`. This independent finite control enumerates spaces by adjoining every outside vector, deduplicating only by equality of the full set. It tests generation by all internal wedges and, if necessary, after adjoining each outside wedge. Every cover of dimension one higher must contain such a generator. Counts for input dimensions zero through four are 1, 1, 2, 16 and 2825. In dimension four, 28 lines, 266 planes and 175 three-spaces need an extra wedge. All others attain dimension. The two displayed pencils are also tested individually, including all 651 nonzero six-input wedges for the second. This is a geometry search combined with normalization, not an enumeration of chronological circuits. The next search uses a different reduction.

### Five-input comparison (finite computational evidence)

Run `python3 docs/mathematics/boolean-sat/five-inputs.py` with Python 3.10 or newer. The result is **no strict sequential saving on five inputs**, conditional on this ordinary Python enumeration. It is separate from the kernel-checked general thresholds. The argument uses the following reductions.

1. Write the dual input space as four coordinates $H$ plus the last covector $z$. Encode alternating forms in ten bits, first the six pairs within $H$ in lexicographic order, then the four pairs with $z$. For each output space project to the first block, with image $B$ and kernel $z∧K$. The remaining datum is an arbitrary linear map from $B$ to $H/K$, recording the second block modulo the kernel.
2. Enumerate all projected spaces up to invertible changes of the four coordinates. Elementary transvections generate the binary general linear group by row reduction, including swaps by three additions. Orbit traversal acts on whole reduced row spaces. Enumerate every $K$ for each projection representative. Replacing each of the first four covectors by itself plus a multiple of $z$ translates the graph map by contraction with the four multipliers, reduced modulo $K$. Setting pivot bits of this shift space to zero selects exactly one representative per translation coset. These are invertible substitutions in either program model. No claim of unique representatives for the full group is needed.
3. Weight each case by projection orbit size times the size of the translation space. Counts agree dimension by dimension with the Gaussian binomial recurrence, totalling 229,755,605 spaces. For each of 1,543,652 tested cases, generate the internal wedge span $G$ and try up to two successive outside wedges. For one added wedge $w$, internal generators together with those $a$ in the old space for which $a+w$ is a wedge must span the old space. This is necessary and sufficient since $w$ is available. The largest observed excess over dimension is two.
4. Excess at most one is settled by normalization at dimension. Excess two with $G=0$ is settled by the one-extra-gate theorem. The remaining 26 representatives belong to one orbit of size 7,440 under five-coordinate transvections. Its representative has rows encoded by decimal integers 64, 388, 514, 257. Here $d=4$, $G$ has dimension one, and $p=6$.
5. A five-gate saving would need a nonquadratic register. The final space must be $A$ plus that one class. Its quadratic part is exactly $A$, so the quadratic prefix flattens inside $G$. The first nonquadratic gate must therefore be a product available from inputs and $G$. Enumerate every such product modulo $A$ to get 196 possible final spaces. **Do not grant the reduced product as a register.** For each candidate restart with just $G$, then close under all products lying in that candidate, taking spans after each round. This contains every chronological prefix by induction. A full closure would also give a program by selecting independent products round by round.
6. The closure uses 32-bit truth tables. All representatives vanish at zero. Operand constants can be removed because the difference in the product is an available affine combination of the two operands and a constant. Reducing modulo input linear functions is therefore exact. Equal operands give only a previous class, and operand order does not matter. The final closure dimension is two in 28 cases and three in 168 cases. None reaches five.

Together the computations through five inputs and the [two six-input examples](#comparing-the-two-examples) locate the first input size for a saving, subject to the finite exclusions. The output dimension is a separate question. Free affine readout reduces dimension two to a pair, so a lower bound of three independent classes remains conditional on pair equality. For CRT’s map, [`Separation.six_vs_seven`](../../../lean/CRT/Boolean/Quadratic/Separation.lean) proves both exact minima. [Two translated wedge tests](chronological-defect.md#two-tests-for-every-extension) exclude every change of parallel basis.

## Marked incidence

The small-input exclusions concern all programs. A different use of the same polar data starts with one chosen subspace and asks how it can move.

For each form, its evaluation on pairs of basis vectors of $U$ is its pairing with their Plücker bivectors. Equivalently every contraction of the volume multivector by the form vanishes (expand in a basis of $U$, with the condition empty below dimension two). These linear incidence equations cut the common isotropic locus on the Grassmannian. [Incidence](../../../lean/CRT/Boolean/Quadratic/Incidence.lean) checks graph representatives of maps from $U$ to $V/U$, existence and independence of lifts, and the coefficient
$B(φu,v)+B(u,φv)+D(u,v)$
for a moving form with perturbation $D$. Fixed lifts form the kernel on representatives, modulo maps into $U$. For moving forms the obstruction is the class of the restricted perturbation modulo the image, in the ambient evaluation table. This uses the same linear lifting principle as [marked product deformations](../../../lean/CRT/Algebraic/Deformation/Lifting). An infinitesimal lift need not integrate, and extension-field solutions need not be binary points or binary programs.

For a graph with separate edge forms, an independent vertex set gives an isotropic coordinate space. Conversely row-reduce any isotropic basis. Its pivot vertices are independent since an edge between pivots would evaluate to one on the corresponding rows. Thus maximum dimension is the independence number (paper argument). Separate outputs cost exactly the edge count by independence of their classes. Compressed readouts are where the geometry can constrain sharing.

## Attribution and limits

The [source comparison](https://github.com/barriecooper/computational-representation-theory/pull/304#issuecomment-7765983975) situates the binary model in the following literature. The [pair objection](#comparing-the-two-examples) qualifies the use of the second pair theorem.

* R. Mirwald and C. P. Schnorr, [The multiplicative complexity of quadratic boolean forms](https://doi.org/10.1016/0304-3975(92)90235-8), Theoretical Computer Science 102 (1992), 307–328 ([publisher full text](https://www.sciencedirect.com/science/article/pii/0304397592902358)). Theorems 3.4–3.6 give the scalar theory, including optimal one-level circuits and the half-rank formula. Theorem 4.4 characterizes when two forms admit sharing and provides an algorithm to find a useful shared product. The floor of $3n/4$ is contradicted by the [six-input lower bound](chronological-defect.md#literature-and-limits), which requires at least five ANDs. The exact source wording and rounding remain to be verified. No replacement numerical formula is asserted. **Theorem 4.6 claims equality of unrestricted and one-level AND minima for every pair of quadratic forms, for any number of inputs.** In our model any required space of dimension at most two reduces to such a pair (or a scalar or affine output) by free affine readouts. Excluding all pencils on this basis is conditional on resolving the [proof objection](#comparing-the-two-examples). The examples above remain useful independent CRT deductions about sharpness of lower bounds.
* Section 5 of Mirwald–Schnorr poses the arbitrary-output comparison and notes the one-level reduction for computations without higher-degree intermediates. Theorem 5.2 identifies the one-level minimum with minimum tensor rank modulo symmetric slice additions. Indeed, a product of linear forms has rank-one coefficient tensor in each output slice, and polarization removes symmetric additions; the induced generators are the rational decomposable wedges of our cover criterion. This is a direct antecedent of the quotient/lifting geometry studied in CRT, not a separate new complexity model. Our checked four-cell argument, trace transport and threshold consequences provide an independent formulation and proofs; we do not claim priority for the general quadratic-only normalization principle.
* J. Boyar and M. G. Find, [Multiplicative complexity of vector valued Boolean functions](https://findresearcher.sdu.dk/ws/portalfiles/portal/141816342/Multiplicative_Complexity_of_Vector_Valued_Boolean_Functions.pdf), Theoretical Computer Science (2018), §4, reiterate the scalar/pair claims and the arbitrary-output finite-field question, contrasting the infinite-field quadratic-circuit theorem of Strassen. Their coding-theoretic bounds for quadratic circuits offer another potential comparison with rational wedge covers.

Further leads for later comparison, not independently audited or dependencies of this work:

* G. Morse, [Unrestricted Boolean Multiplicative Complexity of Four-Term Binary Polynomial Multiplication: Rational Places, Hasse Jets, and the Failure of Nonlinear Feedback](https://arxiv.org/abs/2608.30238) (2026), reports a Lean-backed nine-AND unrestricted lower bound using chronological flags, defect, rational places and Hasse jets. This is especially relevant to our filtered lifts and marked deformation geometry; its claims and formal statements need independent review before reuse.
* [MF-165 in the Slop Dealer Research index](https://slopdealer.com/research/papers/) reports an exhaustive check for three-dimensional quadratic spaces on at most five variables. This is overlapping computational evidence to compare, not an externally verified claim or a CRT dependency.
* [Bei et al.](https://arxiv.org/abs/1904.03950) and [Qiao](https://arxiv.org/abs/2408.09963) remain leads for alternating spaces and graph incidence from [the standing discussion](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7713204214).

Exact priority of the checked threshold consequences and five-input comparison remains unverified. The CRT proofs use no imported literature assumptions. The small-budget analysis, examples, Plücker and graph arguments above are paper results. The five-input check is independently reproduced computational evidence, not Lean certification.
