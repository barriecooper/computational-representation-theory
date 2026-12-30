# What do probes recover?

For actual perturbed outputs see [finite-step network design](witness-coefficient-tangents.md#how-far-should-the-network-move).

A two-dimensional shear already distinguishes three questions. Can we see a map by testing it on lines? Can we reconstruct vectors from a larger test object? Can we still do so after retaining only maps between multiplicity spaces? The answers here are **no, yes, no**.

[Statements](../../../lean/statements/incidence.md#probe-reconstruction) · [Evidence](../../evidence/2026-12-17-probes.md) · [Starting point](summands.md)

| Information kept | What it determines | Hypothesis |
| --- | --- | --- |
| All probe maps and their relations | Arrows out of a resolved object and its linear realization | A finite split identity |
| Residue multiplicity spaces | Arrows modulo the categorical radical | Also use separated probes with local residues |
| Ordered correction coordinates | Permitted repairs | Carry the joint policy and differential along |

[Presentations and port maps](probe-presentations.md) extend arrow recovery to nonsplit cokernels and test a genuine intertwiner against ordered substitutions.

## A finite identity in place of sums

Work over a field $k$ in a linear category $C$. Use a small family $P_i$ with **every** ambient arrow between probes. Lean takes small Hom spaces and allows larger object universes. Put $h_X(i)=C(P_i,X)$, contravariant by precomposition. Full linear Yoneda takes all objects when size permits. An arrow between old objects is recovered by evaluating its natural transformation on the source identity. Linearizing an ordinary diagram category first freely spans each Hom over $k$ and extends composition bilinearly. That changes the arrows. Extending a realization linearly can further identify combinations with the same action. Neither step supplies execution or cost semantics for sums.

A resolution consists of finitely many rows $r_j:X\to P_{t_j}$ and columns $c_j:P_{t_j}\to X$ with $\sum_j c_j r_j=1_X$. This expresses a retract in the additive hull, including repeated labels. For a linear natural family $b:h_X\to h_Y$ set

```math
g=\sum_j b_{t_j}(c_j)r_j,\qquad
gf=\sum_j b_i(c_j r_j f)=b_i(f)\quad(f:P_i\to X).
```

The middle step uses naturality for $r_j f$. Conversely postcomposition by $g$ returns $g$ under recovery. Only the source needs a resolution. This checked inverse works without choosing a sum object in $C$.

## Which images are diagrams?

On an available finite biproduct $A$, take $r_j c_l$ equal to the identity on the diagonal and zero off it. Then $h_A$ is the sum of representables by the columns formula $f\mapsto(r_j f)_j$ with inverse $(u_j)\mapsto\sum c_j u_j$. Both commute with precomposition by associativity and distributivity. For $e^2=e$ the pointwise range equals $`\{f:ef=f\}`$ and precomposition preserves it. In coordinates the projector has entries $r_j e c_l$. For **resolved** $A,Y$, this image is naturally isomorphic to $h_Y$ iff there are $q:A\to Y$ and $s:Y\to A$ with $sq=e$, $qs=1_Y$. Indeed recover inclusion and projection through the proposed isomorphism, then use faithfulness on each source. The converse sends $f$ to $sf$ with inverse $u\mapsto qu$. With full Yoneda this tests every old candidate. With restricted probes an unresolved summand invisible to all probes can be added without changing a presheaf.

**Paper extension to missing sums.** In the additive hull use finite lists and rectangular matrices. A formal projector $E$ on a list of probes has image represented by a resolved old $Y$ exactly when there are old arrows $s_i:Y\to P_i$, $q_j:P_j\to Y$ satisfying

```math
s_i q_j=E_{ij},\qquad \sum_i q_i s_i=1_Y .
```

Here indices denote occurrences. Apply the preceding recovery argument to each inclusion component out of $Y$ and Yoneda to each projection component out of a representable. Conversely those equations give the natural inverse maps. For all old candidates one can use the full presheaves on $C$. Splitting every such formal projector gives the Karoubi completion of the additive hull of the probes, realized as retracts of finite sums of representables. General linear presheaves can be larger, as an infinite-dimensional vector space over the one-object category $k$ shows.

## Balanced reconstruction

For a covariant linear realization $F$, form the direct sum over all probes of $C(P_i,X)\otimes_k F(P_i)$. Divide by the span of

```math
(fa)\otimes v-f\otimes F(a)v,\qquad
a:P_i\to P_l,\quad f:P_l\to X,\quad v\in F(P_i).
```

The terms occupy slots $i,l$ respectively. This coend represents balanced bilinear families by linear extension and quotient descent. Evaluation sends $[f,v]$ to $F(f)v$. Its inverse on a resolved object is

```math
x\longmapsto\sum_j[c_j,F(r_j)x].
```

Evaluation of this sum gives $x$. In the other order slide each $r_j f$ to obtain $\sum_j[c_j r_j f,v]=[f,v]$. Thus the inverse is independent of the resolution. Postcomposition on generators commutes with evaluation and hence with the inverses between resolved objects. Only the expansion is finite. The restricted Hom presheaf can have infinite support.

In [#330's action category](summands.md) objects carry indexed operators and arrows are all simultaneous intertwiners. The realization forgets the operators. The block identities supply the resolution. For finitely many orthogonal bricks, cross maps vanish and every endomorphism is scalar, so tensor bilinearity already enforces every slide. Flipping factors identifies the coend with the old tensor sum even before resolution. With a presentation its evaluation is therefore an isomorphism. No inner product enters.

## A map lost twice

Use the actual shear block $B$ with $N(x,y)=(0,x)$ and the zero-action line $L$. Every map $L\to B$ lands in the bottom axis. The head $B\to L$, $(x,y)\mapsto x$, is surjective but has no intertwining section. Line probes see the head as zero and their evaluation misses $(1,0)$. Using $B$ itself resolves $B$. Omitting balances now leaves the nonzero raw tensor

```math
N\otimes(1,0)-1_B\otimes(0,1)
```

in the evaluation kernel. For example apply the functional taking the second coordinate of $a(1,0)$ times the first coordinate of $v$ on $a\otimes v$. The slide for $N$ kills this tensor. Meanwhile the vector projector onto the first coordinate fails to commute with $N$. It has no intertwiner lift.

For a less full diagram realization a projector requires an **idempotent** preimage and a splitting by allowed arrows through an old object. For a specified target splitting require those arrows to realize the specified maps up to an isomorphism of the splitting object. A lift of a linear map alone need not be idempotent without faithfulness. Even an intertwiner splitting needs a separate diagram lift.

## What multiplicities remember

This part only needs a preadditive category. For each probe $W$ supply a surjection $\rho:\mathop{\mathrm{End}}\nolimits(W)\to D$ of unital rings to a division ring detecting units by nonzero residue. Use operator multiplication. Thus the kernel consists of the nonunits and is the Jacobson radical. Define $\mathop{\mathrm{rad}}\nolimits(X,Y)$ by invertibility of $1_X-gf$ for every $g:Y\to X$. The swap identity gives inverse $1+f(1-gf)^{-1}g$ for $1-fg$. Together with factoring out a unit in the addition test, this gives the two-sided additive ideal laws.

The checked model of the quotient is the image of the test map

```math
C(W,X)\longrightarrow D^{C(X,W)},\qquad
f\longmapsto (g\mapsto\rho(gf)).
```

Its kernel is exactly the radical. If any residue is nonzero then $gf$ is invertible and changing $g$ makes $gf=1$. Conversely zero tests give residue one for every $1-gf$. Precomposition acts on the **right** by $\rho(a)$, implemented as left scalars over $D^{\mathrm{op}}$. Postcomposition $f\mapsto bf$ on classes is evaluation at $gb$ on tests. It preserves identities and composition. Write the space as $M_W(X)$.

Assume distinct labels have only radical maps between them. For resolved $X$ and arbitrary $Y$, the checked surjectivity and equality criterion give

```math
C(X,Y)/\mathop{\mathrm{rad}}\nolimits(X,Y)
\ \cong\ \prod_i\mathop{\mathrm{Hom}}\nolimits_{D_i}(M_{P_i}(X),M_{P_i}(Y)).
```

Indeed choose lifts $b_j:P_{t_j}\to Y$ of the prescribed images of $[c_j]$. The arrow $\sum b_j r_j$ realizes every matrix since $r_j f$ is either radical or acts by a residue scalar. Conversely a map inducing zero takes each $c_j$ into the radical, so expansion by the rows makes the map radical. This kernel argument needs no separation. The same expansion shows that matching columns span each space and labels outside the finite resolution give zero. The quotient identification is natural by the action laws. Choosing lifts or bases upstairs has no such guarantee.

**Essential image (paper deduction).** With finite sums, the resolved subcategory modulo the radical realizes exactly the finite-support families of finite-dimensional right spaces up to isomorphism. Each probe gives one regular right module at its own label by surjectivity of the residue, and zero elsewhere. The construction preserves biproducts by the inclusion and projection equations. Take as many copies as the dimensions of the requested spaces. Without sums restrict to families actually attained.

For a small Hom-finite additive idempotent-complete $k$-linear category take one representative per indecomposable isomorphism class. Here is why the hypotheses suffice. Nontrivial splitting strictly decreases finite endomorphism dimension on each child by the diagonal corner embeddings. Thus decomposition terminates. For an indecomposable, an endomorphism has minimal polynomial a power of $t$ or prime to $t$, since mixed factors would give a nontrivial polynomial idempotent by Chinese remaindering. It is nilpotent or invertible. For a nonunit $a$, every $ba$ is a nonunit by finite dimensionality, hence $1-ba$ is invertible by a finite series. This puts every nonunit in the radical and gives the division quotient. Between distinct representatives a composite cannot be a unit since a split inclusion into an indecomposable is an isomorphism. These deductions need no finite-length assumption on an ambient abelian category. Lean takes residues, separation and resolutions as data.

For complex simultaneous actions `agree` identifies the kernel in [the earlier pairing](summands.md) with this categorical test via units of the commutant. The actual quotient carries postcomposition and its complex dimension counts matching indecomposable blocks. Only this comparison uses the earlier normalized trace and split scalar result. In general keep right division dimension. Upstairs one balances right Hom against the left action of the entire endomorphism ring on $F(W)$, together with cross relations. Downstairs a tensor over $D$ requires a left $D$-module. On the shear $N$ is radical but $F(N)\ne0$, so this action cannot descend. The radical quotient forgets a map needed even to impose the displayed balance.

## Which repairs survive?

Let $d:H\to E$ be linear and $S$ an allowed subspace. A particular attainable discrepancy $d(h)$ stays attainable iff $h\in S+\ker d$, by subtracting a permitted lift. Consequently

```math
d(S)=d(H)\quad\Longleftrightarrow\quad S+\ker d=H .
```

The checked criterion works over commutative rings. For [ordered endpoint blocks](summands.md), let $T$ cut a correction into cells and $R_p$ cut a discrepancy. Then $R_p d=d_p T_p$ and the rows jointly detect equality. A discrepancy $z$ is permitted exactly when **one** tuple $u\in T(S)$ solves $d_p u_p=R_p z$ for every pair. Separate solvability suffices for all $z$ precisely under the displayed criterion. Projecting $T(S)$ to individual cells can erase sharing.

More generally transport requires invertible changes on corrections and errors intertwining the differential and carrying the whole allowed subspace. A coend isomorphism on objects alone gives none of these policy data. Corrections can be arbitrary linear maps, beyond the intertwiner category. Equal images give equal residual-only infima in fixed error charts. Budgets require comparing images of balls with the actual norms. For $d(x,y)=x$ and $S$ the diagonal, Euclidean minimum lift cost increases from $|x|$ to $\sqrt{2}|x|$. See [#326's bounded comparison](repair-budget.md). The second-order question there remains open. No gate or all-witness bound follows.

## Choosing six measurements by character

Suppose six scalar readings cost the same however we place them. Can their symmetry rule out a design before we evaluate anything? For the [coefficient differential](witness-coefficient-tangents.md#what-can-a-finite-batch-detect), **yes**. Two triples must miss an alternating change. Six points in one free orbit have room for it, yet the seed still matters.

### What the character predicts

Let a finite group act linearly on finite-dimensional complex spaces $V,W$. Choose any finite family of pairwise inequivalent simple representations $S_i$. Write $d_i=\dim S_i$. Count copies by the dimension of the space of equivariant maps from the simple. For the source this is

```math
m_i=\dim\mathrm{Hom}_G(S_i,V)
=\frac{1}{|G|}\sum_{g\in G}\chi_V(g)\chi_{S_i}(g^{-1}).
```

Use $n_i$ for the corresponding target count. An equivariant observation $T$ acts on each space of copies by postcomposition $B_i(f)=T\circ f$. Then

```math
\dim\ker T\ \geq\ \sum_i d_i\max(m_i-n_i,0).
```

One missing type suffices. If $\sum_i d_i m_i=\dim V$, the exact nullity is $\sum_i d_i\dim\ker B_i$, and some intertwiner attains the lower bound. No target exhaustion is required.

Here is why. Evaluate a column of maps on a chosen basis of each simple and add the results. Maschke splitting and Schur's lemma make those columns independent. Indeed a nonzero simple embedding splits, and composing with a retraction kills other types and gives scalars on its own type. Testing a putative relation this way separates the basis coefficients. The kernel therefore contains independent columns built from the block kernels. Rank-nullity on each block gives the inequality. Exhaustion makes evaluation an isomorphism, so these columns give the whole kernel. We can then transport any prescribed blocks back to the source, choosing injections or surjections for maximum rank. The bases and the maximizing maps involve choices. The postcomposition maps and their ranks are intrinsic.

This is classical complex representation theory, formalised in `Incidence.Spectrum`. In [the residue calculation](#what-multiplicities-remember) of #331, passage to the quotient could lose a radical arrow. Here the full blocks retain the map, while the character alone forgets its blocks. With trivial actions as in the [common-section comparison](common-sections.md), the deficit reduces to ordinary dimension counting. Neither a projector nor an abstract optimal intertwiner supplies permission to alter a marked program.

### Where to put the probes

Set $z=-x-y$ and let $S_3$ permute the three coordinates by inverse indexing. Use the sign and symmetric polynomials

```math
D=(x-y)(y-z)(z-x),\qquad P=xyz.
```

The [marked program](../../../lean/CRT/Algebraic/Observation/CubicProgram.lean) computes the first two factors of $D$ as one product, multiplies by the third, then computes $xy$ and multiplies by $z$. It reads $P$ at baseline. Hold every operand fixed and vary the final coefficients of registers 2 and 0 in newest-first order. Optionally vary the constant too. Applying the existing `J` and evaluating gives $a+bD+cP$, with $a=0$ for the original pair. The coefficient action changes $b$ by the sign and fixes the other entries. The polynomial image carries the corresponding pullback action by the cubic transformation laws. Independence follows from joint detection below, so no invisible quotient is needed. There is no assumed action on the ordered multiplication stages.

| Character | Identity | Swap | Three-cycle |
| --- | ---: | ---: | ---: |
| Class size | 1 | 3 | 2 |
| Trivial | 1 | 1 | 1 |
| Sign | 1 | −1 | 1 |
| Sum-zero plane | 2 | 0 | −1 |
| Two natural triples | 6 | 2 | 0 |
| Regular | 6 | 0 | 0 |
| Original pair | 2 | 0 | 2 |
| With constant | 3 | 1 | 3 |

A permutation trace counts fixed positions. One triple gives 3, 1, 0. Removing its constant line gives the plane. In the regular action only the identity fixes anything. For example the sign count for two triples is $(6-3\cdot2+2\cdot0)/6=0$. For a free orbit it is $6/6=1$. Pairing with all three rows gives respectively $(2,0,2)$ and $(1,1,2)$ in trivial, sign, plane order. The sources give $(1,1,0)$ and $(2,1,0)$.

At scale $s=1,2$ the permutations of $(s,s,-2s)$ give three distinct positions, indexed by the exceptional coordinate. Its stabiliser fixes that index. The values $P=-2s^3$ distinguish the triples and $D=0$ throughout. In fact **every** intertwiner from the original pair to this target kills the nonzero direction $(1,0)$ by the missing sign type.

For seed $v$, a batch indexed by group elements reads $a+b \mathrm{sgn}(g)D(v)+cP(v)$. Relabelling acts by left translation on indices. Subtract the swap reading from the identity reading to get $2bD(v)$. Their mean gives $a+cP(v)$. Thus the sign direction survives exactly when the coordinates are distinct, which makes the orbit free. A collision fixes a transposition. On the original pair full detection requires both $D(v)$ and $P(v)$ nonzero.

| Six readings | Seed values (D, P) | Raw rank ceiling | Character ceiling | Attained |
| --- | --- | --- | --- | --- |
| Two triples | (0, −2), (0, −16) | 2 / 3 | 1 / 2 | 1 / 2 |
| Orbit of (1, 2, −3) | (20, −6) | 2 / 3 | 2 / 2 | 2 / 2 |
| Orbit of (0, 1, −1) | (2, 0) | 2 / 3 | 2 / 2 | 1 / 2 |

Entries give original / enlarged ranks. The supplied original predictions hold. Our [extra prediction](https://github.com/barriecooper/computational-representation-theory/issues/393#issuecomment-7973868084) underestimated the enlarged control. Although its symmetric cubic vanishes, its constant and alternating columns remain independent. The equal-character control isolates a seed failure.

**Selection rule.** For complete group batches on the enlarged slice, require some nonzero alternating value and two distinct symmetric values. Otherwise the sign is lost or the constant cancels the single symmetric value. Conversely two distinct rows $(1,P(v))$ separate the trivial copies and one contrast recovers the sign. One orbit always fails. The two free examples together suffice. Repeating a location adds no information. This minimum counts orbits under the stated rule, with no claim of minimum scalar cost across mixed designs.

The core bounds, sharpness, tables, actions on slots and readings, kernel tests, attained ranks and selection rule are [Lean results](../../../lean/statements/incidence.md#probe-reconstruction). The pullback interpretation and collision converse here are paper deductions. [Integer minors](cubic-check.py) independently replay the examples. This is a design decision for one slice. The [network audit](https://github.com/barriecooper/computational-representation-theory/issues/387#issuecomment-7959536964) uses a 25-point grid for a different recovery question. Smaller proposed designs need their own restrictions checked. No network symmetry, global identifiability, conditioning or runtime conclusion follows.

## When two free orbits see the same directions

A six-point orbit can determine four coefficients out of six. A second disjoint orbit can add either two or **zero**. [Issue #395](https://github.com/barriecooper/computational-representation-theory/issues/395) asks how to choose before building the observation matrix.

### Restrict the seeds first

Let a finite group act on a finite-dimensional complex source $V$. A seed functional $L_i$ gives the readings $L_i(g^{-1}v)$ with left translation on the group index. For a simple $S$ of dimension $d$ use the small map

```math
B: \mathrm{Hom}_G(S,V) \longrightarrow \prod_i S^{\ast},\qquad
f \longmapsto (L_i \circ f)_i .
```

At the identity these are precisely the restrictions of the sampled copy. Conversely every reading on that copy is obtained by applying the corresponding restriction to $g^{-1}s$. Thus the kernel of the induced block is exactly the kernel of $B$. [SeedStack](../../../lean/CRT/Algebraic/Observation/SeedStack.lean) proves this and sums the nullities weighted by simple dimensions when the source character counts exhaust the dimension. For $m$ copies alone, nullity is $d(m-\mathrm{rank}(B))$ and rank is $d \mathrm{rank}(B)$ by rank-nullity. Choosing copy inclusions as a basis and a basis of the simple writes each seed as a block with $d$ rows and $m$ columns. Changing bases preserves rank.

Any subgroup fixing the functional forces its rows into the fixed dual space. For equivariant point evaluations the point stabiliser is one such subgroup. The functional can have more symmetry, for example the zero functional is fixed by the entire group. [SeedGain](../../../lean/CRT/Algebraic/Observation/SeedGain.lean) proves the sum of these fixed dimensions must reach the multiplicity even for a single selected type. For unrestricted functionals on a direct sum of copies, one may prescribe each restriction separately and fill successive rows with distinct coordinate covectors on the multiplicity space. This paper construction reaches the smaller of $m$ and the total row capacity, also for prescribed invariance under each seed's subgroup by using bases of its fixed dual.

For a restricted pool, take the sum of the allowed row spaces. Full recovery on that type is possible exactly when the sum fills the multiplicity dual, provided the selected seeds may be taken together. Indeed the annihilator is the intersection of their kernels. For an old stack $A$ and proposed stack $B$, the checked theorem `marginal` computes the gain as the rank of $B$ restricted to the kernel of $A$. Dually this is the dimension of the new rows modulo the old ones. Repeating an index can increase nominal capacity but contributes zero gain. These are linear algebra deductions and a selection test, without a claim that greedy selection minimises cost.

### A marked six-dimensional differential

Use the standard permutation plane $x+y+z=0$ and three independent coefficient vectors $a,b,c$ in that plane. Put $Q=x^2+y^2+z^2$ and subtract $Q/3$ from each squared coordinate to obtain $w$. The reading is

```math
a\cdot v+b\cdot w(v)+Q(v)c\cdot v .
```

The bilinear dot product has Gram matrix with diagonal 2 and off-diagonal 1 in the first two coordinates, hence determinant 3. There is no conjugation. The [marked program](../../../lean/CRT/Algebraic/Observation/PlaneFeatures.lean) stores the three squares, then $Qx,Qy$. Its final affine form varies only along the specified six directions. The common centring term cancels against the zero-sum coefficient. The linear and cubic terms use the dependent third coordinate. The formula follows from the [coefficient differential](witness-coefficient-tangents.md#the-coefficient-differential). Simultaneous permutation preserves the readings. Only the slice needs this action, and the successful design proves independence already before evaluation.

The three inclusions give independent intertwiners and character pairing counts exactly three. [Design.loss](../../../lean/CRT/Algebraic/Observation/PlaneBudget.lean) specialises the stack theorem. Via the invertible Gram matrix the seed columns are $v,w,Qv$. [PlaneRows](../../../lean/CRT/Algebraic/Observation/PlaneRows.lean) also checks the kernel directly by four permutations. The first minor is $D/3$ in the alternating convention above. A free seed therefore supplies the rows $(1,0,Q)$ and $(0,1,0)$ up to row operations. Its invisible coefficients are $(-Qc,0,c)$. Another point kills this entire plane precisely when it is nonzero and has different quadratic value. The origin contributes nothing.

For $(s,s,-2s)$ the centred square equals $-sv$. Each nonzero scale supplies the row $(1,-s,6s^2)$. Three distinct nonzero scales suffice by interpolation. Any two scales admit a nonzero quadratic vanishing at both, even if zero is also sampled. [PlaneDesign](../../../lean/CRT/Algebraic/Observation/PlaneDesign.lean) checks these arguments, including arbitrary extra labels.

| Representatives | Distinct points | Standard copies in target | Stacked rank | Actual rank |
| --- | ---: | ---: | ---: | ---: |
| A = (1,2,−3) | 6 | 2 | 2 | 4 |
| A and −A | 12 | 4 | 2 | 4 |
| A and (0,1,−1) | 12 | 4 | 3 | 6 |
| One triple at scale 1 | 3 | 1 | 1 | 2 |
| A and that triple | 9 | 3 | 3 | 6 |
| Triples at scales 1, 2, 3 | 9 | 3 | 3 | 6 |

The two free pairs have identical target characters and identical individual ranks. Negation changes the unordered coordinate set but preserves 14 as the quadratic value. The replacement has value 2. The mixed design uses 14 and 6. The table combines the checked selection, rank and character results with rank-nullity and the following orbit count.

**Distinct-point cost.** On paper, delete the origin and keep one representative per orbit. This preserves injectivity because translating a representative merely permutes its readings. Three distinct coordinates give six permutations. Otherwise a nonzero point has a unique repeated value and three possible exceptional positions. Hence distinct orbits are counted exactly once in the reduced budget of six per free representative and three per scale. The checked `budget` theorem requires at least nine points, or twelve with free seeds only. The mixed and free pairs attain these bounds. Three triples tie the mixed point minimum but use three batches instead of two. Sampling all group indices costs six readings per batch even for a triple. Arbitrary scalar linear probes need only six independent readings by dimension. None of these counts measures execution time, conditioning or global identifiability.

[Exact replay](plane-check.py) enumerates permutations and expands each Eisenstein entry into its rational multiplication matrix, doubling rank. In particular the free point consisting of the three cube roots of unity has quadratic value zero. It still gives rank four, unchanged by adding the origin, and gives six with a nonzero triple. This complex control is independent computational evidence. The [statement index](../../../lean/statements/incidence.md#probe-reconstruction) separates the Lean results. The next section tests restrictions on which seeds can be selected together.

## Buying whole orbits

[Issue #397](https://github.com/barriecooper/computational-representation-theory/issues/397) asks for the cheapest full recovery on the marked slice above. Maximising rank under a spending cap is a different objective. Here an offer is a labelled batch. Identical readings can have different labels, prices or permissions.

### Why the price scan works for triples

For a subset $S$ of the pool let $K_S$ be the simultaneous kernel and $r(S)$ the actual observed rank. [BatchRank](../../../lean/CRT/Algebraic/Observation/BatchRank.lean) gives zero at the empty set, monotonicity, submodularity and the exact increment

```math
r(S \cup \{i\})-r(S)=\mathrm{rank}(F_i|_{K_S}).
```

Here $F_i$ is the whole batch. As more offers are taken, the kernel shrinks, so gains decrease weakly. For complete scalar orbits, `weighted` computes this rank as the sum of the seed stack ranks multiplied by their respective simple dimensions under source exhaustion. Repeated labels and zero readings need no exception. These statements hold on the full subset lattice even if only some combinations are permitted.

On one isotypic component divide by the simple dimension. If every singleton now has rank at most one, this is a linear matroid. A nonzero batch row space is a line, so choose one spanning row for it and use zero for a loop. The resulting vector family has exactly these subset ranks. [BatchGreedy](../../../lean/CRT/Algebraic/Observation/BatchGreedy.lean) checks exchange and the following certificate with natural prices.

Scan the independently available offers by increasing price, accepting precisely positive gains. Each acceptance adds one. A skipped offer stays dependent on the final purchases no dearer than itself by diminishing returns. These two scan invariants give the cardinality and prefix hypotheses of `complete` and `cheapest`. Thus the purchases span the pool. At every price threshold a spanning competitor needs at least as many purchases above it, since its cheap rows lie in the span of the cheap accepted rows. Sum those counts over integer thresholds to compare costs. Ties may be scanned in any order. Full recovery requires that the pool itself span the source.

[TripleOffers](../../../lean/CRT/Algebraic/Observation/TripleOffers.lean) checks that on repeated-coordinate offers the original differential has exactly twice the scalar row rank on **every** subset. This transfers the price rule to complete triples. A free batch can supply two multiplicity directions. The rank function is then a representable polymatroid on offers. Selling its rows separately would change the permitted purchases.

### A strict greedy failure

Take A and B at scales 1 and 2. Let C be the free seed $(-2,-11,13)/7$. Its entries sum to zero, are pairwise distinct and have squared sum $294/49=6$. This equals the value on A, while B has value 24. The character counts alone would allow AC to recover all three copies. The blind coefficients $(-6z,0,z)$ survive for every plane vector $z$.

| Purchased labels | Multiplicity rank | Actual rank | Additive bill |
| --- | ---: | ---: | ---: |
| Empty | 0 | 0 | 0 |
| A | 1 | 2 | 2 |
| B | 1 | 2 | 4 |
| C | 2 | 4 | 5 |
| AB | 2 | 4 | 6 |
| AC | 2 | 4 | 7 |
| BC | 3 | 6 | 9 |
| ABC | 3 | 6 | 11 |

The initial gains per price are $1/2,1/4,2/5$. After A the remaining ratios are $1/4,1/5$. Thus density greedy strictly buys A then B and still needs C. [OrbitTariffs](../../../lean/CRT/Algebraic/Observation/OrbitTariffs.lean) checks the actual ranks, comparisons, blind direction and optimum. Under distinct-point prices 3, 3, 6 the first choice is a three-way tie. A forces B next, B first allows either A or C, and C first forces B. ABC and BAC cost 12 while BC and CB cost 9. This tie analysis is a paper calculation independently replayed below.

### A guarantee despite overlap

For independently available offers and positive additive prices, density greedy costs at most three halves of any spanning comparison list on this plane. [PlaneDensity](../../../lean/CRT/Algebraic/Observation/PlaneDensity.lean) uses the exact factor two and the dual plane dimension. [DensityCover](../../../lean/CRT/Algebraic/Observation/DensityCover.lean) proves the underlying two-row bound. The checked scan relation compares cross products and requires positive gain until the pool rank is reached. Such a move exists whenever that rank is still missing, since otherwise every remaining label stays redundant.

Order a comparison cover once. After each greedy prefix charge each comparison item by its price multiplied by 0, 2 or 3 according as it adds zero, one or two units **after its predecessors** and the prefix. The charge drops telescope. If its residual contribution falls from $x$ to $y$, the weight falls by at least $2(x-y)/x$ for positive $x$. The greedy price per unit is at most this comparison item's price divided by $x$. Summing the drops in contribution gives exactly the new greedy gain because the comparison list spans. Thus the potential pays twice every greedy price and starts at most three times the comparison bill.

This is the two-unit case of the classical harmonic bound for integer submodular cover. Compare [Wolsey, An analysis of the greedy algorithm for the submodular set covering problem](https://research.dial.uclouvain.be/entities/publication/a81e631b-bc8e-46b6-8630-dce8b3469c16). The linked record returned HTTP 403 here. No external theorem or novelty assertion enters the proof.

### Exact selection with permissions

Rotate each repeated-coordinate seed to put its exceptional coordinate last. This only permutes the group indices of a complete batch. Keep the original labels, prices and permissions, even for duplicates. The origin is allowed. [OrbitCertificate](../../../lean/CRT/Algebraic/Observation/OrbitCertificate.lean) proves the following test on this reduced interface.

1. Enumerate unordered pairs containing a free point and a nonzero point with different quadratic value. Either order may witness the test.
2. Enumerate triples of distinct nonzero repeated-coordinate scales.
3. Keep permitted candidates and compare their actual prices. An empty list certifies infeasibility. Otherwise the least price is optimal, and all tied candidates can be retained.

Indeed a successful set with a free seed contains a qualifying pair by `select`. Without one, the two-root obstruction forces three distinct nonzero scales. Each candidate works by the converse or interpolation. No proper subset works. These give exactly the inclusion-minimal successes. The checked `affordable` equivalence is at every inclusive budget. It requires permission to survive deletion and cost never to rise on deletion. Supersets may tie when extra labels are free. A prerequisite or a rebate for adding an item can invalidate this reduction.

There are at most $\binom{n}{2}+\binom{n}{3}$ candidates on $n$ labels. This counts subsets only. Rotation, deduplication, arithmetic, equality, permission tests and pricing have separate costs. Lean gives a classical certificate over complex inputs. Enumeration is executable with decidable exact data as in the rational replay.

**Shared resource test.** Add D at scale 3 with price 6. Suppose a protocol needs calibration permissions activated once per campaign. A uses keys 6 and 7, B uses 8 through 11, C uses 0 through 4 and D uses 0 through 5. The union tariff preserves all singleton prices. Under independent billing BC is optimal at 9 even in the larger pool. Under union billing CD costs 6 and BC still costs 9. Any successful set must contain two of B, C, D since AB, AC and AD all fail. This proves the lower bounds by monotonicity. Lean checks both optima and union monotonicity. As in [shared retained states](https://github.com/barriecooper/computational-representation-theory/issues/375), the counted object is a union. Here it consists of permissions. No reuse of arithmetic at different input points is assumed.

[Exact replay](tariff-check.py) builds the actual rational point readings from permutations. It checks all 64 subsets after adding a rotated duplicate and the origin, all 4096 rank comparisons for submodularity, the tied point-price paths and the two optima. The [statement index](../../../lean/statements/incidence.md#probe-reconstruction) links the general results and transfers.

## Which full-rank measurement survives noise?

Two batches can cost the same, recover all six coefficients exactly, and differ by a factor of 58 in worst-case error. In the [marked differential](#a-marked-six-dimensional-differential), take all permutations of $(0,1,-1)$ and its multiple by $r$, with $0\lt r\le2$. Retain both labels even at coincidence. Use the sum of squared moduli of twelve readings and the sum of three **ambient** plane norms squared. For example $(1,1,-2)$ costs six squared units.

If data error has norm at most one and coefficient error must be at most one, choose $r=2$ over $r=1.01$. Both have rank six and cost two free batches. Only the first guarantees the tolerance, even allowing nonlinear reconstruction.

### How to measure a copy

Let $T:V\to W$ intertwine finite-dimensional unitary complex representations of a finite group. Taking adjoints and replacing the group element by its inverse makes $T^*$ equivariant. For copies $f,g:S\to V$ of a simple of dimension $d$, Schur's lemma gives

```math
f^*g=[f,g]I_S,\qquad
[f,g]=\frac{1}{d}\sum_j\langle f e_j,g e_j\rangle
     =\langle f u,g u\rangle
```

for an orthonormal basis and any unit vector $u$. Thus unit copies are precisely isometric embeddings. The block $Bf=T^*Tf$ is positive since $[f,Bg]=[Tf,Tg]$. Use the conjugate Gram matrix of postcomposition in orthonormal copy coordinates. A nonorthogonal chart needs both metric matrices.

Evaluate one copy per basis direction and sum. Cross terms vanish between inequivalent types by Schur and between different directions of one type by the scalar identity. Source and output energies are sums of $[f,f]$ and $[f,Bf]$ respectively. This gives an isometry onto the represented subspace. Equality of counted and actual source dimensions makes it onto. Then the extreme squared gains are the extreme block eigenvalues over nonempty types. Each level contributes its block multiplicity times $d$, by counting kernels after shifting by that level. Zero recovers the earlier nullity formula. A partial list still gives trial directions and upper bounds for least gain. A global floor needs control of omitted types.

For scalar seeds $L_i$ put $\ell_i=L_i f$. Summing sample pairings over labels gives an invariant form by reindexing. Its diagonal on unit vectors is constant. Sum over the simple basis to compute that constant. Every group translate of the basis remains orthonormal, so Parseval gives

```math
d\sum_{i,g}|\ell_i(g^{-1}u)|^2=|G|\sum_i\|\ell_i^*1\|^2.
```

The Riesz vector has the ordinary dual norm by Cauchy–Schwarz with equality in its direction for a nonzero functional. Polarization gives the stack Gram times $|G|/d$. Averaging over the group divides by $|G|$. Counting distinct points once divides each seed term by its stabiliser size. For weighted readings sum weights on repeated points first. Arbitrary weights can break invariance and couple types.

### From gain to error

Write $E=(\ker T)^\perp$. On nonzero $E$ compactness gives a unit minimizer of gain $\sigma\gt 0$. For every $x\in E$ and every $y$ within $\delta\ge0$ of $Tx$, project $y$ onto the range and invert there. Contraction gives error at most $\delta/\sigma$. At zero data both opposite minimizers scaled by that radius are possible. The triangle inequality forces at least that error on one for every rule. This proves exact absolute minimax error. A relative condition number also involves the largest gain.

If $E$ is zero, output zero with zero loss. On the original source a nonzero kernel gives least gain zero and unbounded error even without noise, by scaling invisible inputs. At coincidence the least positive gain is two although the full least gain is zero.

### Why the rate is quadratic

The centered square $(-2,1,1)/3$ is perpendicular to the unit-scale seed and has squared norm $2/3$. Linear and cubic covectors are parallel with ratio two. Scaling gives powers one, two and three. The factor $6/2$ predicts the square channel $2(1+r^4)$ and the following block, each repeated twice.

```math
B_{11}=6(1+r^2),\quad B_{12}=B_{21}=12(1+r^4),\quad B_{22}=24(1+r^6).
```

An independent Lean expansion through the five-product witness, its allowed slice and labelled observations gives

```math
6\|a+2c\|^2+6r^2\|a+2r^2c\|^2+2(1+r^4)\|b\|^2.
```

The block determinant is $144r^2(r^2-1)^2$. At one the large level is 60, the blind plane is $(-2z,0,z)$ and rank falls from six to four. Dividing by the large level gives **48/5 per disappearing level**, correcting the proposed 96/5, which counts both. With $h=r-1$ the determinant has relative linear term $3h$ after removing the quadratic zero and the large level has relative term $156h/60$. The relative correction $0.4h$ predicts slightly better recovery above coincidence than just below.

For the checked squeeze put $D=2r(r^2-1)$ and $C=\max(1+r^2+4(1+r^6),3D^2)$. The first term is the unscaled trace and the second protects the square channel. A sum of squares for the adjugate bound and trial plane $(-2rz,0,z)$ give

```math
\frac{6D^2}{C}\le \sigma_{\min}^2
\le\frac{24(r-1)^2(1+r^4)}{1+4r^2}.
```

Both sides divided by the squared gap tend to $48/5$. Write $p$ for the six linear readings of $z$. On the blind plane the derivative is $(0,4p)$. Its diagonal half lies in the old range and the remainder $(-2p,2p)$ is orthogonal to every old reading. This gives squared norm $48\lVert z\rVert^2$ for source cost $5\lVert z\rVert^2$. Observation splits at first order and energy at second order. The nonzero projection rules out tangential second repair.

The [real ordered comparison](relative-hodge.md) obtains frames from Mathlib. For source dimension $n$, ascending zero-based index $i$ reads decreasing singular index $n-1-i$, retaining source zeros for wide maps. The complex calculation proves the squeeze and projection directly. There is no checked field conversion here. On paper a complex orthonormal eigenbasis gives two real directions per vector by adjoining its imaginary multiple, so each complex double level counts four times over the reals.

### A network diagnostic without symmetry

For the [binary witnesses](witness-coefficient-tangents.md), restrict first-output tangents to $(0,y)$. The square gate derivative contains a factor of the first coordinate, both baseline registers vanish, and only an affine readout survives. Constant and input readout slots supply any intercept and slope. The mixed witness has an actual lift of $y^2$. Measure at $0,h,2h$ with $0\lt h\le1$. The contrast $(1,-2,1)$ annihilates affine nuisance and returns $2h^2$ per unit quadratic coefficient.

The nearest residual for the quadratic is $h^2(1,-2,1)/3$. Its norm is $d_h=2h^2/\sqrt{6}$. Divide the contrast by $2h^2$ for coefficient error at most $\delta/d_h$. Opposite coefficients with the best affine corrections attain the lower bound. For binary discrimination of zero versus one with arbitrary nuisance, the closed noise tubes are disjoint exactly for $2\delta\lt d_h$. At equality the midpoint is ambiguous. At $h=1$ and $h=0.1$ the distances differ by a factor of 100. With radius 0.01 on $[0,2]$ only the separated stencil guarantees discrimination. The earlier one-quarter threshold used componentwise errors at unit spacing. These are measured first variations. Finite parameter steps need independent control of higher terms and noise after differencing.

### Evidence and scope

Run [the SymPy replay](conditioning-check.py) with Python and SymPy 1.14. It constructs rows in an orthonormal ambient basis, checks the full Gram matrix exactly, then fits the stencil by least squares. The [preregistered comparison](https://github.com/barriecooper/computational-representation-theory/issues/401#issuecomment-8092505210) survives.

| Scale | Rank | Least squared gain | Worst error for unit noise |
|---|---:|---:|---:|
| 0.99 | 6 | 0.000955801 | 32.35 |
| 1 | 4 | 0 | unbounded on the original source |
| 1.01 | 6 | 0.000963483 | 32.22 |
| 2 | 6 | 3.267090491 | 0.5532 |

The [checked statements](../../../lean/statements/incidence.md#conditioning-and-recovery) cover Schur reduction, labelled stack energy, orthogonal synthesis, shifted multiplicities, minimax recovery, real ordering, the complex squeeze and projection, and the network responses with coefficient bounds. Dual norm interpretation, polarization, weight changes, eigenvalue expansion, realification, affine slot sufficiency and binary tube interpretation are paper arguments. The raw comparison is experimental. The unitary identities and minimax principle are classical. The transfer to these marked measurements and the resulting decisions are the application.

## What does robust recovery cost?

Two complete batches can determine all six coefficients exactly. With total Euclidean noise of radius $12\sqrt{2}$ and required coefficient error at most one, even **110 batches fail**. Buying 98 at scale one and 13 at scale two works. If a seller instead offers individual bounded real readings, the same design still wins at **666 readings**, even against buyers who can choose every angle separately.

[Lean statement guide](../../../lean/statements/incidence.md#robust-observation-prices) · [Exact replay](robust-check.py)

### Fix the signal before shopping

Let $X$ be the whole finite-dimensional signal space with a fixed inner product. A subspace can serve as X if signals are restricted to it in advance. No unknown nuisance component outside X is allowed in this model. An offer is a labelled linear map $D_i$ with a fixed data metric and a price. A purchase is a permitted finite set of labels. Distinct labels can buy identical maps, each charged once. The stacked observation has squared norm equal to the sum of squared output norms.

For every signal x and all data y with $\lVert y-Dx\rVert\le\delta$, require $\lVert F(y)-x\rVert\le\varepsilon$. The estimator F may be arbitrary. With positive radii the [exact test](../../../lean/CRT/Algebraic/Observation/FixedRisk.lean) is

```math
\sum_{i\in S}\lVert D_i x\rVert^2\ge\tau\lVert x\rVert^2
\quad\text{for every }x,\qquad \tau=(\delta/\varepsilon)^2.
```

The [earlier minimax calculation](#from-gain-to-error) applies after proving injectivity on X. A nonzero kernel would allow arbitrarily large opposite signals producing the same data. For an injective stack the least singular direction gives opposite signals whose noisy observations both equal zero. Projection onto the range followed by inversion attains the matching bound. Using each stack's own kernel complement instead would let an empty purchase change the question.

The zero space needs only the constant zero estimator. With zero noise, injectivity is necessary and sufficient for any finite nonnegative tolerance. With positive noise and zero tolerance only the zero space works. We exclude negative radii. [RobustMarket](../../../lean/CRT/Algebraic/Observation/RobustMarket.lean) gives an inclusive budget test and a least feasible price or infeasibility for a finite pool. Permission can depend on the entire set. Ordinary tariffs are nonnegative, although the finite minimum argument even allows signed costs. There are at most $2^N$ subsets of N labels. This is a mathematical decision criterion over real forms, with no claim of an executable real comparison oracle.

### What makes a purchase impossible?

For complete equivariant offers use fixed unitary actions and a separated list of simple types. For each simple choose one unit vector e. Vary f over **all** maps intertwining that simple with the source, including arbitrary combinations of repeated copies. [unitBlocks](../../../lean/CRT/Algebraic/Observation/PurchaseBlocks.lean) replaces x by f(e) in the test above. The inequality is necessary on each listed type. It is sufficient when the simple dimensions times their multiplicities sum to the source dimension. Schur's lemma makes evaluation at one unit vector sufficient, and orthogonal synthesis sums the result over a basis of each simple. Thus the purchased Gram forms add on each multiplicity space. A simple of dimension d repeats its levels d times. Keeping only the separate diagonal copy tests could miss cancellation. All group labels, including stabilizer repetitions, enter a complete batch. An arbitrary subset of scalar readings need not be equivariant.

A failure certificate needs much less. Pick test signals $z_j$ and nonnegative weights $w_j$ satisfying $\sum_j w_j\lVert z_j\rVert^2=1$. Score offer i by $q_i=\sum_j w_j\lVert D_i z_j\rVert^2$. Every successful purchase has total score at least the floor, even if the test directions span only a small part of X. Thus a strict upper bound on all affordable permitted scores excludes every estimator. With nonnegative allowances and rate, a [price certificate](../../../lean/CRT/Algebraic/Observation/FramePrice.lean) follows without subset enumeration.

```math
q_i\le a_i+\lambda p_i
\quad\Longrightarrow\quad
\tau\le\sum_i a_i+\lambda B
\quad\text{for any successful budget }B.
```

One can charge the entire score of each free label to its allowance. Positive rate and equality at a feasible permitted design certify its least price. For m tests the additive certificate uses m evaluations per offer, plus the primal gain check. This argument uses neither deletion of redundant rank witnesses nor diminishing returns of the weakest level.

### Why these two radii?

Use the [marked differential](#a-marked-six-dimensional-differential). The complex signal consists of three zero-sum triples a, b, c. [PlaneRisk](../../../lean/CRT/Algebraic/Observation/PlaneRisk.lean) embeds all six coordinates into nine ambient coordinates once and for all. Each plane uses the metric of the triple, whose chart matrix has diagonal entries 2 and off-diagonal entries 1. At a real scale between zero and two, a unit-price batch reads all six permutations of the seed $(0,s,-s)$. The [energy identity](../../../lean/CRT/Algebraic/Observation/PlaneEnergy.lean) gives

```math
6s^2\lVert a+2s^2 c\rVert^2+2s^4\lVert b\rVert^2.
```

Test $(-6u,0,u)$ for unit u. With $x=s^2$, the squared response per unit signal energy is $24x(x-3)^2/37$. Since $4-x(x-3)^2=(4-x)(x-1)^2$, every scale contributes at most $96/37$, with equality only at one or two. [RayDual](../../../lean/CRT/Algebraic/Observation/RayDual.lean) therefore requires at least $111k$ batches for squared floor $288k$, for every positive integer k.

At $98k$ and $13k$ copies respectively, the linear and cubic block divided by k has rows (900, 3672) and (3672, 22320). The quadratic level is 612. Subtracting the required floor times the source energy leaves exactly

```math
k\left(612\lVert a+6c\rVert^2+324\lVert b\rVert^2\right).
```

This [completion](../../../lean/CRT/Algebraic/Observation/RayPrimal.lean) proves attainability for complex signals. Equality in the dual bound forces every batch to be a contact. Perturb the first component to $(-6+h)u$. The excess is a nonnegative quadratic in h vanishing at zero, so its linear coefficient vanishes. With m small and l large batches the resulting equation is $-96m+192l+6912k=0$ using a plane vector of squared length two. Together with the total it [forces the allocation](../../../lean/CRT/Algebraic/Observation/RayEquality.lean). [batchPrice](../../../lean/CRT/Algebraic/Observation/RayPrice.lean) applies to a labelled pool containing a permitted copy of this design even when other scales are available. No integer interpolation between these budgets is assumed.

### Why can individual angles do no better?

Now charge one per scalar reading. Allow **any fixed finite list** of real plane points v with squared ambient length $q\le8$. The marked formula uses a bilinear dot product. Only on real points can we identify its quadratic with the Hermitian squared length in this argument. Test the same weak combination along the two perpendicular triples (0,1,−1) and (2,−1,−1), normalizing the signals by their respective lengths and giving each half the weight. [RealProbe](../../../lean/CRT/Algebraic/Observation/RealProbe.lean) computes the score directly from the five-product readout.

```math
\frac{q(q-6)^2}{74}\le\frac{16}{37},
\qquad 32-q(q-6)^2=(8-q)(q-2)^2.
```

The two directions remove the angle from the score. No symmetry of the competitor was used. [scalarPrice](../../../lean/CRT/Algebraic/Observation/ScalarPrice.lean) proves that exactly the budgets at least $666k$ work at the stated floor. Moreover [radialCounts](../../../lean/CRT/Algebraic/Observation/ScalarEquality.lean) forces $588k$ readings at squared radius two and $78k$ at eight. This uses the same perturbation after taking the angular trace. The proof does not determine individual angles or address complex probe placement or adaptive designs.

**Which designs are covered?** A marked list of orbit offers fixes the available batches. The radial lower bound here also tests arbitrary real directions subject to the stated bounds. It does not force a unique angular placement. For a different question, estimating only the low coefficients in the presence of an unknown tail, [the inverse row test](regular-pencils.md#a-row-test-for-arbitrary-measurements) separates nuisance and reading error. A full-signal Gram floor alone would miss the target restriction.

### What changes when errors can repeat?

Double the complete 111-batch design. Under one radius-24 ball and tolerance one, the floor rises from 288 to 576 and the verdict changes from failure to success. Under independent absolute bounds of 24 per reading, the adversary can erase both signs of the same weak signal on both copies. In general [repeatBox](../../../lean/CRT/Algebraic/Observation/RepeatNoise.lean) proves equivalence for any nonempty collection of identical repeats. Ignore the extras in one direction and repeat the same corrupted data in the other. These deterministic conventions have different uncertainty sets.

**Independent replay.** [robust-check.py](robust-check.py) evaluates each chronological register, perturbs the final readout and builds the source form by polarization. It checks the degree-six generalized characteristic polynomial at seven exact values and verifies the six eigenvectors. The levels are 288, 612 and 22932, each twice. The designs with counts (1,1) and (97,13) both have rank six yet fail the floor 288. The reduced shifted two-by-two determinant in the latter case is −58752. Rational off-ray tests and the repeated-error example check the normalization. These finite controls supplement the continuum proofs.

**Context.** The lower frame inequality, E-optimal design criterion, least-eigenspace test and invariant averaging are established methods. Compare Kiefer, *Optimum Experimental Designs* (1959) and *General Equivalence Theory for Optimum Designs (Approximate Theory)* (1974), and Pukelsheim and Studden, *E-optimal designs for polynomial regression* (1993). The transfer here starts with the allowed differential of a fixed program, fixes the inherited source metric, and certifies exact integer purchases against the specified competitors. Changing coordinates without transporting the metric can change the answer.

## Can symmetry replace a reverse step?

Buy one forward reading from each of three channels. With $\omega$ a nonreal cube root of unity, the noiseless outputs at input $z=c$ are

```math
F_j(z)=\omega^j z+\kappa\omega^{2j}z^2,\qquad j=0,1,2.
```

Multiply reading $j$ by $\omega^{-j}$ and average. The linear terms agree and the quadratic terms sum to zero. With one joint Euclidean noise ball of radius $\sqrt3$, the worst absolute error is one. For $|c|\le2$ and $|\kappa|\le1$, **even three signed readings from one channel cannot guarantee error below 1.01**. The distinction is access to different phases. Here is how to predict it and how to tell when it disappears.

### What survives a change of path?

Take finite-dimensional complex representations of a finite group, with a fixed base point translated to zero. Use a holomorphic second jet, or simply a polynomial, with equivariant observer $F$ and invariant Hermitian metrics. Average positive forms over the group if the metric is a design choice. A prescribed noise metric must actually be checked. With the constant removed, write $F(z)=Lz+Q(z,z)+o(\Vert z\Vert^2)$ where $Q$ is symmetric and equals half the second differential. For real time and $z(t)=tv+t^2a+o(t^2)$ the first two coefficients are

```math
Lv,\qquad La+Q(v,v).
```

Thus acceleration is $2a$. For the exact quadratic map on the truncated path the remaining terms are $2t^3Q(v,a)+t^4Q(a,a)$. Substituting $t=s+\lambda s^2$ adds $\lambda Lv$ to the second coefficient. The class of $Q(v,v)$ modulo the image of $L$ survives both choices. Orthogonal projection gives its minimum-norm representative. For an immersion with a Euclidean ambient metric this is half the normal acceleration. With a kernel there need not even be a well-defined form on observed velocities. For example $F(x,y)=(x,y^2)$ distinguishes lifts of the same first coefficient at second order.

The mesh and action constrain which maps are allowed. They do not supply an embedding, a metric, an evolution law, a sampling operator or a preferred lift. The [repair calculation](#which-repairs-survive) also discards an image, for a different purpose. The [eight-reading experiment](witness-coefficient-tangents.md#what-does-unknown-curvature-cost) has spatial terms $tcy^2$ and $t^2by^2$ proportional at a common step. No spatial projection there separates them. That coefficient describes a chosen path. Unrestricted $a$ likewise adds the entire velocity image to the nuisance at a common nonzero step. Distinct step sizes can change the stacked images. Higher-order remainders require their own bounds before a jet prediction becomes a finite-step guarantee.

### Which copies must be observed?

After sampling, let $L:W\to Y$ denote the actual velocity map and $N$ the linear span of unwanted observations. In characteristic zero, polarization gives the span of $Q(v,v)$ as the image of the induced map from $\mathrm{Sym}^2 W$. Include all permitted acceleration images and other drift. With $P$ orthogonal projection onto $N^\perp$, a linear decoder satisfying $DL=I$ and $DN=0$ exists exactly when $PL$ is injective. Indeed such a decoder factors through the quotient. Conversely invert there on the velocity image and extend linearly.

For nonzero $W$ and injective $PL$ the least gain and optimal amplification are

```math
\sigma^2=\lambda_{\min}(L^*PL),\qquad \|D\|_{\min}=1/\sigma.
```

The projected least-squares inverse achieves the bound. A unit minimizing direction forces it by applying the decoder to its projected image. For arbitrary additive nuisance and unrestricted velocities, noise radius $\delta$ gives exact error $\delta/\sigma$ even against nonlinear decoders. Cancel the tangent-to-nuisance component with an allowed nuisance vector and use opposite velocities of length $\delta/\sigma$ along that direction, cancelling the residual with noise. If injectivity fails, scale a hidden velocity arbitrarily. A zero velocity space costs zero, as does zero noise in the injective case. These lower bounds require the stated freedoms. A bounded or tied family can have much smaller risk.

Equivariance at the fixed point makes $L$ and the symmetric-square map intertwiners by comparing coefficients and polarizing. For a character $\chi$ of $W$, the symmetric-square character at $g$ is $(\chi(g)^2+\chi(g^2))/2$ by summing unordered eigenvalue products. Use the character inner product to locate possible common types. If $L$ is injective and the nuisance has disjoint types, Schur's lemma gives separation and invariant metrics make the two images orthogonal. For a cyclic eigenline of weight one the square has weight two. This predicts a forward contrast before optimizing any steps.

With overlap write the actual maps on the copies of each simple $U$ as $A_U,B_U$ for velocity and nuisance. Test

```math
\mathrm{rank}[B_U\ A_U]-\mathrm{rank}(B_U)=\dim\mathrm{Hom}_G(U,W).
```

Indeed the projected map on that block is the identity on $U$ tensored with the projected copy map. Its kernel dimension contributes $\dim U$ times the copy nullity. Take the smallest eigenvalue over the projected copy Grams in orthonormal copy coordinates, using the [copy metrics](#how-to-measure-a-copy). For two identical output characters, place velocity at $(1,0)$ and nuisance at $(0,1)$, $(1,0)$ or $(2,1)$. The squared gains are one, zero and one fifth with identical character data. This occurs for genuine quadratic jets already with trivial actions on a scalar source and $Q(z,z)=z^2$ times the specified column.

Check sampling separately. A complete orbit at a common step carries the shift action. Restricting to a subgroup requires decomposing again. A lone channel has no such cyclic shift and both columns can coincide. A partial list or unequal step assignment requires a new intertwining check or direct Gram computation. The [network stencil](#a-network-diagnostic-without-symmetry) illustrates why rank alone cannot price that loss.

### Which lists reach the floor?

Mark a complex input wire prepared at $z=tc$ by the experiment, a fixed phase multiplier, a square gate and an affine readout with shared unknown weight $\kappa$. The input and intermediate wires are inaccessible. Equivalently fan out the input and its square with the displayed phase weights. Rotation by $\omega$ shifts channel $j$ to $j+1$ modulo $q$ because $\omega^q=1$. For a primitive root and odd $q\ge3$ these are distinct channels. The proof of cancellation needs only a nontrivial unit root. The parameter is invariant under rotation, fixed within a hypothesis and free to change between hypotheses.

Charge one preparation and one scalar complex read for each of $n$ predetermined queries, including repeats. A negative real step needs reverse access and costs a full reading. Zero baseline is known algebraically and costs no query. Generating the whole orbit has no discount. A device supporting arbitrary phase preparation on one channel can emulate the orbit at the same scalar cost. A device exposing internal wires or charging for a whole array at once defines another experiment.

Put $x_i=t_i\omega^{j_i}$ with $0\lt |t_i|\le1$, and $r=\delta/\sqrt n$ with $0\lt r\lt S$, $K\gt0$. The observation is $x_ic+\kappa(x_ic)^2$ plus noise with squared norm at most $nr^2$, for $|c|\le S$, $|\kappa|\le K$. Every decoder pays at least $r$ since $c=\pm r$, $\kappa=0$ can both give zero data. The floor is attainable exactly when

```math
|t_i|=1\quad\text{for every }i,\qquad
\sum_i t_i^3\omega^{j_i}=0.
```

The sum is the column correlation $\sum_i\overline{x_i}x_i^2$. At unit magnitude it equals $u=\sum_i x_i$. Use $\sum_i\overline{x_i}y_i/n$ on the raw data $y$. Its norm is $1/\sqrt n$ and the quadratic response vanishes. In the independent relaxation the squared projected gain at unit magnitudes is $n-|u|^2/n$. The [fixed-list minimax construction](witness-coefficient-tangents.md#price-one-list-first) also prices bounded independent discs of radii $S,KS^2$ and the joint ball. This gives an upper bound for the tied model. To prove necessity we must return to actual gates.

Set $d=\kappa c$ and $E(d)=\sum_i |x_i(1+x_id)|^2$. A short step gives $E(0)\lt n$. Otherwise if $u\ne0$, take $d=-h\overline u$ with $h=\min(Kr/|u|,1/n)$. Then

```math
E(d)=n+n|d|^2+2\Re(ud)=n-(2h-nh^2)|u|^2\lt n.
```

In either case choose $r\lt s\le S$ sufficiently close to $r$ that $s^2 E(d)\le nr^2$. Use $(c,\kappa)=(s,d/s)$ and $(-s,-d/s)$. Each uses one legal shared weight, the signals are opposite, and a single noise vector per hypothesis cancels the entire list. The common output forces error at least $s$. If $K=0$ the moment constraint disappears. At $r\ge S$ zero decoding already attains $S$ by the same opposite-input test. At zero noise the strict perturbation argument does not apply.

### What does symmetry save?

A forward full orbit sums to zero by the geometric series. For three channels the sole real relation among $1,\omega,\omega^2$ is their sum, by taking imaginary parts after eliminating $\omega^2$. Hence forward counts must agree. With signed access the positive counts minus negative counts must agree across channels. A missing channel defeats any nonempty forward purchase at the floor. Repeating complete orbits works. One opposite pair works even on one channel, and so do repeated pairs at any even budget. Signed multichannel access always includes the forward choices.

For odd $n=q$ on one channel absorb its unit phase into $c$. Even the closed cube of real steps including zero has no balanced unit list by parity. At each list the strict inequality $s^2E(d)\lt nr^2$ holds at $s=r$ for some $|d|\le Kr$. This union of open sets contains the product of the singleton radius and the compact cube. The tube lemma gives one larger $s\le S$ valid for the entire cube with a list-dependent $d$. Thus even the infimum over signed single-channel schedules exceeds the floor.

For the opening example let $H=3-\sum t_i^2$. If $H\ge1/4$ use $d=0$. Otherwise $1-|t|^3\le3(1-t^2)/2$ gives $|\sum t_i^3|\ge1-3H/2\gt1/2$ by rounding to three signs. Choose $d$ of magnitude $1/6$ opposite that real sum. The cross term saves at least $1/6$ and the quartic term costs at most $3/36$. Thus $1.01^2 E(d)\lt3$ in both cases. At equal cost the three phases avoid reverse access and the odd-budget loss. The comparison does not price an extra phase generator.

Run `python3 phase-check.py` here for [exact rational controls](phase-check.py). The script computes in the cubic-root field, evaluates both opposite gate arrays for losing lists and tests saturating noise for winning ones. Six of 27 ordered forward triples and twelve of 216 signed triples win. This finite replay includes short steps and two full orbits. Checking one list with supplied phases and applying the row each take linear arithmetic in the list length. The control enumerates only the displayed bounded grids. See the [theorem and proof status table](../../../lean/statements/incidence.md#equivariant-jet-experiments).

## What does changing the observer cost?

Suppose the target is $x^8$ on the complex line. A supplier offers either $(x,0)$ or $(x,x^8)$. Both reveal $x$. With free affine operations and a charge of one for each shared binary product, the second saves **exactly three products** in decoding. Buy the upgrade for two extra units if products and purchases use the same currency. If you must manufacture the extra wire yourself, those three products reappear.

There is also a geometric difference. Near one, centre both coordinates and subtract eight times the first from the second in the graph presentation. Its first derivative now agrees with the padded line, but the second coordinate starts with $28h^2$. Which part of such a quadratic signal can a change of observer erase?

### The mixed restriction

Use the [half-Hessian convention](#what-survives-a-change-of-path). Work at zero in finite-dimensional complex spaces. Write a pointed observer from $W$ to $Y$ as $(L,Q)$ and the next from $Y$ to $Z$ as $(A,B)$, recording the derivative and a symmetric bilinear coefficient. Substitution through degree two gives

```math
(A,B)\circ(L,Q)=(AL,AQ+B(L,L)).
```

Here $B(L,L)(v,w)=B(Lv,Lw)$. The identity is $(I,0)$. With a third pair $(C,D)$ either grouping gives $CAL$ and $CAQ+CB(L,L)+D(AL,AL)$. For a path with coefficients $v,a$, the new second coefficient is $ALa+AQ(v,v)+B(Lv,Lv)$. Passing to $Z/\mathrm{im}(AL)$ removes the first term. The induced **linear** map from $Y/\mathrm{im}(L)$ sends $[y]$ to $[Ay]$. The correction $[B(Lv,Lv)]$ has to be added separately. A lossy $A$ can kill a normal direction and enlarge the velocity kernel. For example, projecting $(x,xy)$ to the first coordinate deletes the entire second component.

Fix $L$, put $K=\ker L$ and $N=Y/\mathrm{im}(L)$, and denote the quotient by $\pi$. Allow all target second jets $(I,B)$. Two normal coefficients are equivalent **exactly when they agree on $K\times W$**. Indeed, for $F=Q_2-Q_1$ the equation is

```math
\pi F(v,w)=\pi B(Lv,Lw).
```

Necessity follows by setting $Lv=0$. Conversely choose a linear $R:Y\to W$ with $LRL=L$ by splitting onto the image and extending. Replace $v$ by $RLv$, then $w$ by $RLw$. Both differences belong to $K$, so symmetry and the assumed restriction preserve the left side. Take $B(u,z)=F(Ru,Rz)$. This also works for data given only in $N$ by first choosing a linear section of $\pi$. The classification concerns normal coefficients. Equality of the full coefficients would require the same test before applying $\pi$.

For a finite group with $L,Q_i$ intertwining, replace $R$ by the mean of $\rho_W(g)R\rho_Y(g^{-1})$. Each summand still splits the image. Reindexing gives equivariance, so the same criterion works with an equivariant correction. With a group-stable complement $W=K\oplus V$, the residual space is

```math
\mathrm{Hom}_G(\mathrm{Sym}^2 K,N)\oplus
\mathrm{Hom}_G(K\otimes V,N).
```

Indeed the restriction gives these two blocks. Reflect the mixed block by symmetry and set the remaining block to zero to extend any pair. Thus disjoint irreducible supports of both source blocks from $N$ suffice for vanishing. The splitting is a choice, the restriction itself is canonical. As in the [copy test](#which-copies-must-be-observed), shared types only allow a map. Actual coefficients decide it.

* For injective $L$, choose $B=-Q(R,R)$ to cancel even the full coefficient.
* For $(x,y)\mapsto(x,xy)$, the kernel is the second axis. All its squares vanish, but the normal value at $(e_2,e_1)$ is $1/2$ in the second coordinate. The obstruction survives.
* For an invertible target derivative $A$, first identify the two normal spaces via $A$. The same test applies after that identification. If $L$ is held literally fixed and derivatives may vary, also take orbits under the induced action of $AL=L$. A source change $(P,D)$ gives $(LP,LD+Q(P,P))$. For invertible $P$ it transports the restriction by $P$ and the acceleration term drops out. This is also why time reparametrization with unit derivative leaves the old normal class unchanged.

The formal inverse of $(A,B)$ is $(A^{-1},-A^{-1}B(A^{-1},A^{-1}))$. The polynomial representative is locally invertible by the inverse function theorem. A global polynomial inverse need not exist, as $z+z^2$ on the line shows. Reimposing flat geometry in the new coordinates changes the experiment. If instead the ambient connection and metric are transported, the covariant acceleration transforms by $A$ alone. In new coordinates the transported connection at the point contributes $-2B(v,v)$ on the pair $Av,Av$, cancelling the second derivative of the coordinate change. A fixed noise ball also needs its own transport. The [phase comparison](#can-symmetry-replace-a-reverse-step) held its channels, nuisance ties and noise convention fixed throughout.

### Three thresholds for a target

For nested sets of individually affordable tests $T_b$, write $x\sim_b y$ when every such test agrees. Larger budgets refine the partition and induce surjections onto earlier quotients.

1. **Determination.** The target $f$ is constant on these classes. Equivalently it factors through the image of the full observation. Define the factor using any representative. Equality on fibres makes the choice immaterial.
2. **Acquisition.** One jointly affordable transcript determines $f$. If each coordinate belongs to $T_b$, this implies determination at $b$ and above.
3. **Charged return.** A bought transcript admits an allowed decoder. Keep purchase and decoder budgets separate, or specify their exchange rate before adding them.

For $d\ge1$ independent complex coordinates priced one each, take no informative test for free and only the individual coordinates as primitive tests. The whole family determines the sum at one. A joint transcript needs all $d$ since changing any omitted coordinate alone changes the sum. Free affine readout then suffices. Offering the sum itself at one leaves the generated algebra unchanged and cuts joint acquisition to one. With either catalogue the all-tests quotient at one is already equality.

Let $D_o(f)$ be the least number of products to compute $f$ from supplied $o$, infinite if impossible. If $p$ can be jointly produced from $o$ for $a$ products, and conversely for $b$, then

```math
D_o(f)\le a+D_p(f),\qquad D_p(f)\le b+D_o(f).
```

Append the second program to the first and substitute the available affine outputs. Each stored product stays available. The conversion is paid once across the tuple. Further sharing can make either inequality strict. Correctness is required only on the attainable inputs. This is the [polynomial transport](../../../lean/statements/incidence.md#polynomial-transport-and-blow-up-charts) argument with promises. It gives bounds for intrinsic minima using actual witnesses, without equating a stored implementation with a minimum. The [interface quotient](feedback.md#how-much-must-a-receiver-remember) likewise separates visible distinctions from their price. Here no evolution or coherent choice of future representatives is assumed.

### A sharp power family

Set $m\ge1$, $n=2^m$, $p(x)=x^n$. The observations $o(x)=(x,0)$ and $g(x)=(x,p(x))$ generate the same polynomial algebra since both include $x$. The global shears $H_c(x,y)=(x,y+cp(x))$ have inverse $H_{-c}$ and $H_1o=g$. Near $x=1+h$ the aligned second wire is

```math
(1+h)^n-1-nh=\binom n2 h^2+O(h^3).
```

Subtracting this exact polynomial in $h$ is itself a global shear tangent to the identity. Indeed dividing the aligned wire by $\binom n2$ gives the **same second jet for every m**, while the exact product cost below is unbounded. The affine alignment and nonzero scaling are reversible for free in this tariff. They need not preserve a Euclidean noise ball.

Use finite straight-line programs with arbitrary complex constants, free affine operations and unlimited reuse of earlier products. Count each binary product in the shared bank once. No division by inputs, branching, tables, free nonlinear preprocessing or approximations. This is a per-instance exact arithmetic count. Coefficient encoding, precision, uniform generation and parallel depth are separate questions.

After $k$ products all affine readouts have total degree at most $2^k$ by induction. If any such decoder works on $o$, precompose with the free padding $(z,w)\mapsto(z,0)$. Its output equals $z^n$ on the whole complex plane, hence as a polynomial. Thus $k\ge m$. Repeated squaring attains equality, using the same register twice at each stage. Projection from $g$ costs zero. Every nontrivial global shear costs exactly $m$ as well, by restricting its second output to $y=0$ and scaling back. On the promise alone, erasing the second wire costs zero. Producing $g$ from $o$ costs $m$ since projection after production would decode the target.

For example price either marked pair as a single purchase at one, with no free informative tests. In both catalogues determination and acquisition cost one. With unit product charge the total return costs are $1+m$ and one. If the graph costs an extra $a$ instead, choose the upgrade for $a\lt m$, tie at equality, and compute locally above it. Charging its actual production removes the decoding saving. The shear example and the sum example thus separate different thresholds.

On a [computational atlas](folding-and-sections.md#what-a-local-price-buys) these inequalities apply on each domain with a common promised state and usable local conversion. A global tariff must also account for locating the domain, failed tests, transition data and dispatch. Gluing a single decoder requires compatible outputs on overlaps and an allowed assembly procedure. Uniform bounds on the required witnesses and any accuracy losses must be proved before comparing filtrations across a family.

### Which noise is being priced?

Fix a complex Euclidean ball of radius $\epsilon\gt0$ and absolute target error. If noise is added to $o(x)$ and the entire observation is pushed through $H_1$, the feasible sets are exactly $H_1(o(x)+\mathrm{Ball}_\epsilon)$. Inverting the shear recovers the old experiment pointwise. Both unrestricted minimax risks agree. In particular $x=1\pm\epsilon$ can give the same reading $(1,0)$ before and $(1,1)$ after transport. Half their target separation is at least $n\epsilon$ by binomial expansion. Recomputing the power wire has not created a new sensor.

Now add **fresh** noise after selecting the coordinates. Linearize at one, subtracting the base values. For target $nh$ and two sensors $(h,dh)$ the exact risk against arbitrary estimators is

```math
\frac{n\epsilon}{\sqrt{1+d^2}},\qquad
\widehat{nh}=\frac{n(z_1+dz_2)}{1+d^2},\quad d\ge0.
```

Cauchy–Schwarz gives the upper price. Opposite real $h=\pm\epsilon/\sqrt{1+d^2}$ can both read zero, giving equality. Padded data have $d=0$, the graph has $d=n$. Reading the power alone costs $\epsilon$ in error, by projection and the opposite perturbations $h=\pm\epsilon/n$. Thus both wires improve even on the power wire locally. For the eighth power the squared errors in units of $\epsilon^2$ are 64, $64/65$ and one respectively.

Here are two checks on the nonlinear interpretation.

* On $|x-1|\le2\epsilon$, for fixed $n$ as $\epsilon$ tends to zero, the tangent formulas give the leading risks with error $O(\epsilon^2)$. Use the same rows with the base values restored. Taylor errors are uniformly quadratic there. For a matching lower bound take the opposite tangent displacements scaled by $1-C\epsilon$. Their noiseless observations differ from the base by at most $(1-C\epsilon)\epsilon+O(\epsilon^2)$. A sufficiently large fixed $C$ permits both to read the base. Their target separation gives the claimed leading constant.
* On the **whole line**, the fresh graph risk is exactly $\epsilon$, even with both wires. Projection suffices. For any $0\lt a\lt\epsilon$ choose positive real states $(R\pm a)^{1/n}$ for large $R$. Their first coordinates approach each other while the powers stay $2a$ apart, so the midpoint of the two noiseless graphs is feasible for both. Let $a$ increase to $\epsilon$. For the padded observer states $R\pm\epsilon$ instead have unbounded power separation and identical possible readings. The transported experiment inherits this infinite risk.

Run `python3 observer-check.py` here. The [rational replay](observer-check.py) checks mixed terms on a basis, centres full polynomials by shared squaring, tests the shear inverses, prices and opposite perturbations. The [proof map](../../../lean/statements/incidence.md#changing-the-observer) distinguishes Lean theorems from the nonlinear and geometric arguments.

## Which local observers can share one program?

Suppose nine complex coordinates arrive with a promise. Only a window of five consecutive coordinates may be active. You want half the sum of their squares and nobody tells you the window. **Buy three products.** Add coordinates with the same residue modulo five, giving five sums. Pair the first four sums and square the last. Each pair costs one product because $(a+ib)(a-ib)=a^2+b^2$. Only one coordinate in each residue can be active. Conversely the first five coordinates alone force polar rank five, and each product can supply at most two ranks. An unrestricted nine-coordinate sum costs five. The saving comes from knowing the permitted supports, without branching on them.

[Lean statements and boundaries](../../../lean/statements/incidence.md#filtered-observer-changes) · [Exact controls](observer-sharing.py) · [Commission](https://github.com/barriecooper/computational-representation-theory/issues/443)

### Read the joint price from the local data

Work over the complex numbers. A register holds the product of two affine combinations of inputs and previous registers. Constants, affine operations, readout and fan-out are free. Intermediate degrees and depth are unrestricted within the product budget. Padding by zero products makes a budget of $k$ equivalent to exactly $k$ slots. This measure excludes sensing, dispatch, coefficient precision, storage and stability. A selector or a nonlinear decoder is a separate resource.

Let $v_j$ be the visible input directions. On $t v_j$ require output $t^2 f_j$ for every complex $t$, with $f_j$ a vector. The chart label is hidden. Three questions give different tests.

1. **Determination.** A set-theoretic decoder exists exactly when equal visible inputs have equal requested outputs. In particular zero directions require zero readings, and replacing a direction by $a$ times itself must scale the reading by $a^2$.
2. **Existence of one polynomial.** Form the matrix with rows indexed by directions and columns by unordered input pairs, with entries $v_{jp}v_{jq}$. Each requested scalar trace must belong to its column space. Indeed these are exactly the evaluations of homogeneous quadratics. The extraction argument below proves necessity even for arbitrary degrees. On the four directions $(1,0),(0,1),(1,1),(1,-1)$ the scalar readings $0,0,0,1$ agree at all intersections. The first three force every quadratic coefficient to vanish. No global polynomial works.
3. **Joint acquisition.** Let $R$ be the row space of the output-by-direction table. Let $D$ be the space of traces of linear forms on the directions. Write $a\odot b$ for componentwise multiplication. The exact budget test is

```math
R\subseteq\mathrm{span}\{a_1\odot b_1,\ldots,a_k\odot b_k\},
\qquad a_s,b_s\in D.
```

This test uses only the supplied directions and readings. For finite data it is a finite system of polynomial equations in the factors and a common readout matrix. With rational or algebraic input one can decide complex feasibility by ideal membership of one, using the Nullstellensatz. No fast general solver is claimed. Enumerating budgets through the number of quadratic monomials suffices after the existence test. Separate affordable tests need not be jointly purchasable. If only a function of the readings is required, specify its decoder and optimize for that function.

**Why arbitrary register banks obey the test.** Restrict any output polynomial to one ray and take its coefficient of $t^2$. The result is its homogeneous quadratic part evaluated at the direction. For a multiplication of two earlier affine readouts the second component is

```math
(ab)_2=a_0 b_2+a_1 b_1+a_2 b_0.
```

Only the middle term can add a generator to the common quadratic span. Constants and higher-order cancellation therefore cannot defeat the bound. Conversely lift each pair of linear traces, multiply once and apply the common readout. This uses the existing CRT [shared quadratic normal form](../../../lean/CRT/Algebraic/Deformation/Lifting/QuadraticRank.lean). The extra step here is eliminating all unspecified output coefficients on the promised set. The same observer need not have the desired values off that set.

For a finite experiment, more than $\max(2,2^k)$ distinct scales per direction suffice for the same feasibility decision at budget $k$. A product bank of size $k$ has degree at most $2^k$, so univariate interpolation forces the full ray identity. This sufficient count need not be minimal. At scales zero and one alone, $t^2=t$ permits a free linear readout. A jet constraint, exact agreement on a ray and agreement on arbitrary finite data must therefore be distinguished.

### What does a curved input already supply?

On the path $tv_j+t^2w_j$, prescribe a pointed observer with derivative $A$ on the whole input space. Require second output $T_j$ only through linear coordinates $P$, for instance a quotient by a nuisance subspace. Use the preceding test on the **residual**

```math
f_j=P(T_j-Aw_j).
```

This is an equivalence at every budget. Substitution into any output polynomial gives second coefficient $Aw_j+H(v_j)$ where $H$ is its quadratic part. Projecting this part is free. Conversely lift the residual output by a fixed linear section on the image of $P$, then add $A$ as the linear part. This preserves the product count and the prescribed derivative. There is no assumption of a split input or an injective velocity map.

In the [observer change formula](#what-does-changing-the-observer-cost), use $v_j=Lx_j$ and $w_j=Q(x_j,x_j)$. Taking all velocities and quotienting by the tangent image tests normal corrections. Repeated visible directions must agree on residuals. In particular prescribing a quadratic correction that vanishes on the kernel alone misses mixed terms. For $(x,y)\mapsto x$, the correction $xy$ vanishes on the kernel but takes different values at $(1,0)$ and $(1,1)$. For independent visible directions any trace extends linearly by completing a basis. The joint price is then exactly $\dim R$. Use a basis of $R$ and one common second factor equal to one on each direction. Fewer products cannot span the rows. On coordinate axes this is the ordinary rank of the residual matrix. For example, with identity derivative and full output, requesting column $e_j$ on axis $j$ costs $n$ when $w_j=0$ and zero when $w_j=e_j$. The input carrying these second coefficients must itself be purchased or supplied.

Restriction or repetition of directions preserves feasibility. Invertible linear input or output recoding preserves price by free substitution in both directions. For successive changes with derivatives $L,A$ and quadratic terms $Q,B$, the new term is $AQ+B(L,L)$. Replay the second bank on linear images of the inputs, keep the first bank and add the outputs. Costs add as an upper bound. A full intermediate jet suffices for composition. A quotient alone needs a decoder insensitive to the discarded coordinates. Dropping a nonzero second coordinate and then asking for that coordinate gives an immediate failure. A separately charged exact conversion instead uses [shared substitution](../../../lean/CRT/Algebraic/Observation/Transcript.lean) on the actual image.

The jet construction leaves higher terms unconstrained. Squaring $t+t^2$ yields the requested second coefficient one but also a cubic and a quartic. In fact no polynomial in $t+t^2$ recovers $t^2$ exactly for every $t$, since zero and minus one have identical input. Even identical jets can hide the [power wire costs](#what-does-changing-the-observer-cost). None of the rank arguments controls worst-case error under fresh noise or says that an internal implementation respects a group action. Averaging several banks requires charging for their products. In particular an invariant corrected output need not have invariant factors.

### When is the largest local budget enough?

Suppose finitely many charts have linear block maps $P_c$ which fix the directions of chart $c$ and kill those of all other charts. Direct sums have this property. **A scalar global program costs exactly the maximum local price.** More generally a tuple fits $k$ precisely when each chart admits $k$ local product traces using the same output mixing matrix.

To prove necessity, restrict one common dictionary. For sufficiency, write the first factor in slot $s$ on chart $c$ as $a_{cs}$. Use $\sum_c a_{cs}P_c$ as the global first factor and do the same for the second. All cross terms vanish on the promised union. Read out with the common matrix. For a scalar, absorb each local weight into its first factor and pad with zeros. For tuples the weights cannot generally be absorbed. On $n$ independent axes the local outputs $t^2 e_j$ each cost one product but jointly cost $n$ by the rank law. Returning the same fixed nonzero vector times $t^2$ everywhere costs one.

The block hypothesis is stronger than pairwise trivial intersection. The four-line failure above shows why. Refining a cover without changing its union or revealing labels cannot change the single-program price. A [dispatched atlas](folding-and-sections.md#computational-atlases-and-charged-dispatch) can exploit labels only under its own permissions and must pay for selection and assembly. In an increasing family, a uniform local bound can coexist with escaping single-program costs. This is a separation of filtrations in the sense of [escape loci](escape-loci.md), without a claim about convergence in a new topology.

### When observing pairs forces extra products

For scalar data minimize the rank of a complex symmetric matrix $M$ subject to $v_j^T M v_j=2 f_j$. The price is half that minimum rounded up, or infinite if inconsistent. A product has symmetric polar rank at most two. Conversely a symmetric matrix of rank $d$ admits a congruence diagonalization into $d$ squares over the complex numbers, paired as in the opening example. This classical linear algebra argument uses transpose, not conjugate transpose.

Measure the axes and $e_i+e_j$ for the edges of a loopless graph. Read half the sum of squares on each ray. These constraints say $M_{ii}=1$ and $M_{ij}=0$ on edges. Nonedges are free. More generally the pair reading minus the two axis readings specifies the corresponding off-diagonal entry. Every feasible quadratic completion also works on each entire measured coordinate plane. Hence strengthening the promise from rays to those planes leaves the price unchanged.

A clique forces an identity minor. A proper coloring supplies a matrix with a one in each row at its color and zeros elsewhere. Its product with its transpose is feasible. More generally any assignment of bilinear unit vectors orthogonal on edges works. For the width $c$ window graph with $1\le c\le n$, join coordinates at positive distance below $c$. The first $c$ form a clique and residues modulo $c$ give a coloring. The exact global price is $\lceil c/2\rceil$. Each individual pair plane costs one. For $c=n$ this gives unbounded global price despite uniform local cost, full overlap agreement and an explicit global polynomial.

**Clique size can underestimate.** One product fits exactly the bipartite graphs. If the factors have coordinate values $a_i,b_i$, then $2a_ib_i=1$. The edge equations imply $a_i/b_i=-a_j/b_j$. The sign of the first nonzero real or imaginary part two-colors the vertices. The converse follows from the coloring construction. A five-cycle therefore costs two despite having no triangle.

**Coloring can overestimate.** The [reader control](observer-sharing.py) uses the standard four-dimensional Kochen–Specker parity construction (the 18-vector argument of Cabello, Estebaranz and García-Alcaine). Enumerate the 24 rays with entries zero or signed one, support size one, two or four, and first nonzero entry positive. Among their orthogonal tetrads the script extracts nine with each of eighteen rays used twice. Join vertices in each selected tetrad. Four colors would put each color in nine positions, impossible because each vertex appears twice. Yet normalizing the real vectors supplies a four-column code, and one tetrad forces rank four. Two products suffice where grouping by colors requires at least three. Joining $h$ copies with all cross edges gives a clique of size $4h$, a matching code in orthogonal blocks, and at least $5h$ colors. Thus the true price is $2h$ while the color prescription needs at least $\lceil5h/2\rceil$. This uses the parity obstruction as a design test, with no inference about physical observables.

Run `python3 docs/mathematics/incidence/observer-sharing.py` from the repository root. The script checks exact integer orthogonality before normalization, binary incidence elimination, rational ranks and the adverse cases. It tests at most $\binom{24}{4}$ candidate tetrads and 32 binary and 243 ternary cycle labelings. These are offline computations. The window implementation needs linear many additions and no chart lookup. A dense rank computation on an $m$ by $n$ trace table uses $O(mn\min(m,n))$ field operations, separate from online products and from bit complexity.

## What must cross an overlap?

Two inputs $x,y$ are shared. One chart adds $u$ and asks for $xu$. The other adds $v$ and asks for $yv$. Both answers vanish on the overlap. **Buy two products.** Replacing the second request by $xv$ reduces the bill to one, via $x(u+v)$. The local ranks and overlap matrices have stayed identical. What changed is which combinations of shared coordinates a private probe can detect.

[Proof map and Lean reader](../../../lean/statements/incidence.md#overlap-budgets) · [Rational replay](overlap.py) · [Investigation](https://github.com/barriecooper/computational-representation-theory/issues/445)

Use the [same register model](#read-the-joint-price-from-the-local-data) with a single scalar output. Each bag of coordinates $B_i$ supplies a complex symmetric matrix $A_i$. Check agreement on intersections first. Promise all scalar multiples of axes and within-bag pair sums, with reading $x^T A_i x/2$ in that bag. Transpose is bilinear throughout. The previous completion theorem prices every eligible program, even one with cancellations at high degree. A symmetric completion of rank $d$ costs $\lceil d/2\rceil$ products by diagonalization and pairing squares. Conversely $k$ products permit rank at most $2k$. This also prices the stronger promise of arbitrary inputs supported inside one bag. The rays give necessity and the synthesized quadratic agrees throughout each bag. No label, test of support, or charged dispatch is available.

### The calculation for one common separator

Assume a nonempty finite family covers the coordinates, with common part $S$ and otherwise disjoint bags. Read the separator rows of each bag and join them across columns, keeping shared columns once. Let $r_i$ be their rank inside bag $i$, $r$ their joined rank and $a_i$ the rank of the bag. Then the minimum completion rank and minimum product count are

```math
D=\max_i\{a_i+2(r-r_i)\},\qquad
K=\max_i\{\lceil a_i/2\rceil+r-r_i\}.
```

Thus the maximum local price $L$ works exactly when every loss $r-r_i$ fits in $L-\lceil a_i/2\rceil$. The surcharge is $K-L$. Losing one relation consumes two dimensions, so a spare dimension from an odd local rank alone cannot cover it. An invertible separator gives $r_i=r=|S|$. Singular separators can also be free, as for the repeated probe above. Empty separators recover independent scalar sharing.

**Lower bound.** Restrict all row vectors of a symmetric completion to the columns of one bag. Write $R$ for the rank of the bag rows before restriction. On the nested spans of separator, bag and all rows the dimensions lost are respectively $r-r_i$, $R-a_i$ and $\mathrm{rank}(M)-R$. The last identity uses transpose symmetry. Each loss is the dimension of intersection with the same kernel, so both larger spans lose at least $r-r_i$. Add their losses. This proof also applies to any measured bag and fully visible separator rows in a larger pattern.

**Odd rank control.** Share $x$. Ask for $y^2/2$ on $(x,y)$ and $xz$ on $(x,z)$. The first bag has rank one and loses one relation. The second has rank two. The joint rank is three and the price rises from one to two. Now add $w^2/2$ to the second request on $(x,z,w)$. The same rank three suffices via $(y+w)^2/2+xz$. The larger local budget now absorbs the loss. A minimal vector realization of the first bag kills $x$. Even dimension two cannot keep it nonzero there. The global program must allow that bag a larger ambient space than its own optimum requires.

### A tree criterion and the matching construction

Order bags with a root first. Each later bag has an earlier parent containing every previously seen coordinate of the child. Use the following test at dimension $d$ (take $d=2k$ for a budget). Let $V_i$ be the formal coordinate space on bag $i$ and $N_i=\ker A_i$. Choose **one** subspace $K_i$ per bag with

```math
K_i\subseteq N_i,\qquad
a_i+2(\dim N_i-\dim K_i)\le d.
```

On every parent edge require equal inverse images of the two chosen spaces under the coordinate inclusions of the separator. These conditions are necessary and sufficient. A bottom-up implementation sends the set of possible inverse images to the parent. Retain a local choice only if its restriction belongs to every child message, then project the surviving choices to the parent separator. A leaf has only the local test. Induction identifies survivors with extendible choices on that subtree. At the root test nonemptiness and backtrack for witnesses. The sets can be infinite.

**Why these states?** Factor a completion of rank at most $d$ as the Gram matrix of vectors in $\mathbb C^d$ with the standard dot pairing, using congruence diagonalization and padding. On each bag the map taking formal coordinates to vectors has actual kernel $K_i$. Its image has a regular part of dimension $a_i$ and radical dimension $t=\dim N_i-\dim K_i$. After removing the regular part, that radical lies in its own orthogonal complement, forcing $2t\le d-a_i$. Conversely the quotient by any permitted kernel embeds with precisely this cost. Take an orthonormal basis for its regular part and use disjoint pairs of remaining standard vectors $e+if$ for its radical basis. Their span is totally isotropic. All nonzero diagonal coefficients can be normalized over the complex numbers.

**Fixed witnesses.** On a separator equal kernels make the assignment of corresponding vectors a well-defined bijection of spans. Equal Grams make it an isometry. Gram equality alone fails even for $0$ versus $(1,i)$ in a plane. Padding the two fixed lists never repairs that failure. Rechoosing a realization can.

Here is the isometry extension argument (the symmetric bilinear case of Witt's lemma). Choose an orthonormal regular basis and radical basis $u_j$ in the first span and transport both by the specified map. In each ambient regular complement choose partners $v_j$ with $\langle u_i,v_j\rangle=\delta_{ij}$, possible by independence and nonsingularity. Replace each partner by

```math
v_j-\tfrac12\sum_l \langle v_l,v_j\rangle u_l .
```

The partners now pair to zero with one another and retain their dual pairings. The enlarged spaces are nonsingular with identical basis Grams. Complete both by orthonormal bases of their nonsingular complements. The resulting ambient orthogonal map extends the specified map even for a degenerate separator. Compose each child alignment with the parent's frame. Running intersection ensures consistency on all earlier entries, proving sufficiency. Conversely global vectors supply compatible states. This argument uses classical form theory. The budget decision comes from combining its state constraints with the shared program test.

**Finish the common-separator formula.** Inside the formal space on $S$, let $T_i=N_i\cap V_S$ and $T=\bigcap_i T_i$. Their codimensions are $r_i$ and $r$. Choose a complement of $T_i$ in $N_i$ and add $T$ to that complement to form $K_i$. These choices all restrict to $T$ and retain exactly $r-r_i$ radical dimensions. The tree construction realizes them at $D$. This gives synthesis using only local linear algebra, including when some probes vanish.

**Where parent transport stops.** On the five-cycle of edge bags with identity edge Grams, every edge has a plane realization with trivial kernel. Each adjacent match is possible. In a plane the next unit vector must lie on the unique perpendicular line, forcing alternation and contradicting the closing edge. Three coordinate directions suffice by coloring the cycle. A coordinate disappearing and returning invalidates the induction. See the [checked cycle price](../../../lean/statements/incidence.md#filtered-observer-changes).

### Different separators can encode an entire completion problem

Take a central bag on $S$ with zero form. For each private coordinate $z_j$ use a leaf meeting the center on a subset $S_j$, asking for $z_j\sum_{i\in S_j} b_{ij} x_i$. Every leaf fits one product. Form the rectangular table with entries $b_{ij}$ on these subsets, leaving all other cells free. **The price is its minimum completion rank.** Equivalently, find the smallest space $W$ of linear forms on the hub whose restrictions contain every requested column on its own subset. Once $W$ is fixed these are independent linear systems. A basis and coefficient vectors constitute a certificate.

Indeed, any symmetric completion has shape

```math
\begin{pmatrix}0&B\\ B^T&C\end{pmatrix}.
```

Its hub rows have rank $\mathrm{rank}(B)$ and restrict to zero on the hub. The nested loss argument forces at least twice this rank globally, whatever private block $C$ is chosen. Conversely take $C=0$. A factorization $B=UV^T$ gives one product per column pair by multiplying the corresponding linear forms on $x$ and $z$ and summing. The column span is the certificate $W$. Lean pads the table with zero columns on the hub and records cross entries in the hub-to-private orientation only. No unspecified cross entry has to be zero.

With full visibility this gives an ordinary rank computation. Use one probe per hub axis, with the identity table. Then $n$ products are necessary and sufficient, a gap of $n-1$ for positive $n$. Keep every probe pointed along the first axis instead and a single product works. Both designs have identical bag dimensions, local ranks and separator Grams. If the readout can be designed, sharing a low-dimensional space of forms saves products. If all independent readings are required, rearranging the bank cannot save them.

**A conflict despite running intersection.** Let each leaf read two hub coordinates $i,j$ with coefficients $(1,s)$, $s\ne0$. A one-dimensional $W$ requires a generator with $w_j=s w_i$ and both entries nonzero. Thus multiply gains along each cycle, inverting on reverse traversal. Price one for a nonempty edge family is equivalent to every cycle product being one. Necessity follows by cancellation. For sufficiency propagate from a nonzero root on each component, then scale per column. When this fails, two products always work. Label the vertices by distinct scalars and interpolate each pair of readings by an affine function of that label. The constant and label vectors span a common space.

For three hub coordinates take gains $1,1,-1$ around a triangle. The **bag tree is a star**. The cycle lives among constraints on the center. Any two leaves fit one product together. In ambient dimension two each leaf forces its unique separator relation, since its rank already fills the plane. The center could meet each such condition separately by mapping to an isotropic line. No single kernel meets all three. The interpolation construction gives price two. This distinguishes simultaneous choice from the failure of running intersection above.

**Change the observer.** On paths with first and second coefficients $v_j,w_j$, prescribe derivative $L$ and test one quotient coordinate $P$ of the second coefficient $y_j$. Apply the table test to $P(y_j-Lw_j)$ when those residuals are the hub readings on the indicated directions. For example let $L$ copy the first input into the first of two output coordinates and vanish in the second. Let $P$ select the first, and choose $w_j$ with first entry equal to the negative of the matched-probe reading on direction $v_j$. Requiring zero second output in the selected coordinate now costs $n$ products despite the constant target. Setting all curvatures to zero makes that target free. This prices the prescribed jet only. The tuple problem still requires common readout coefficients.

Deleting tests can only lower or preserve price. Splitting bags while retaining the same measured pairs preserves it, even if the new cover loses the tree property. Adding cross readings can obstruct a previously feasible space. Offline, elimination computes the common-separator formula and checks a proposed basis by solving for each leaf. For a general mask even these tree instances contain arbitrary rectangular rank completion. One can impose vanishing minors on unknown entries, without any efficiency claim. Online only register products count.

Run the [exact replay](overlap.py) with Python 3. It compares a supplied completion with the bound from measured entries, checks identity probes through size nine and tests all 729 absent or signed edge patterns on four vertices. Exhaustive sign assignments and products on even subgraphs agree. One empty pattern costs zero, 392 cost one and 336 cost two. Rational interpolation checks the two-product construction. These finite controls do not certify general complexity or floating-point stability.

## How much leakage can sharing tolerate?

Three hub inputs $x_i$ have three private probes $z_j$. Probe $j$ normally sees only the prefix through $j$. It should read $x_j z_j$ there. Each earlier coordinate may contribute at most $1/4$ in magnitude. A single later coordinate can leak in at amplitude $1/16$, with the same output tolerance. Assume the hub quadratic is exactly zero.

**Buy two products.** Use

```math
(x_1-4x_3)(z_1-z_3/4)+(x_2+x_3)(4z_1+z_2).
```

The mixed table has rows $(1,0,-1/4)$, $(4,1,0)$ and $(0,1,1)$. The largest reverse entry is four. A single product would force a reverse entry of at least sixteen. Its leakage would reach one. Below we turn this into a decision on **60 scalar readings** for every candidate using at most two products. With exact prefixes the same task costs three.

[Lean reader and proof map](../../../lean/statements/incidence.md#stable-sharing) · [Exact replay](stable-sharing.py) · [Commission](https://github.com/barriecooper/computational-representation-theory/issues/448) · [Original predictions](https://github.com/barriecooper/computational-representation-theory/issues/447#issuecomment-8147498233)

### What the singular construction certifies

The [tree criterion](#a-tree-criterion-and-the-matching-construction) and [common-separator price](#the-calculation-for-one-common-separator) now have Lean proofs. The checked construction extends a partial realization directly. Represent each bag by a subspace of one finite coordinate space $V$, with a projection onto it. Pad its form $A$ by that projection. Write $K$ for the desired actual kernel inside $\ker A$. For a nonsingular symmetric target of dimension $d$ the test is

```math
\dim V+\dim\ker A\le d+2\dim K.
```

The realized image needs $\dim V-\dim K$ dimensions and its radical needs $\dim\ker A-\dim K$ partners. Padding is harmless. Projecting a solution first kills the extra coordinates, and restricting a padded solution gives a witness on the bag.

To extend, first add missing kernel directions with image zero. If a vector $u$ in the current radical detects a new direction $x$, solve the prescribed pairings of $x$ with the current image. The functional descends because the killed vectors belong to the kernel. Adding a multiple of the image of $u$ changes the square by twice that multiple times $A(u,x)$ while keeping all old pairings fixed. The new image is independent since it pairs nontrivially with the radical.

Otherwise the current radical lies in the global kernel of the form. The domain so far and its orthogonal complement span the source. Take an orthogonal direction of nonzero square if possible. The dimension test leaves a nonzero square in the target complement modulo its radical, and complex rescaling matches the square. If only null directions remain, the test leaves at least two dimensions modulo that radical. Take one vector of nonzero square and an independent orthogonal vector there. A linear combination has square zero and remains outside the old span. This proves extension even for prescribed vectors on a degenerate overlap. For equal-dimensional nonsingular spaces and zero kernel it also yields the needed isometry extension.

Splice the extended map with the previous map on the sum of their domains. The parent condition makes the full intersection agree. The formal test compares every pair of intersections using the same kernel per bag. The common-separator construction maximizes those kernels with the shared invisible space fixed. The Lean program transfer assumes covered coordinates and all ordered within-bag pairs, including the diagonal. Opposite orientations must agree. Transporting already chosen vectors can still fail as in the [zero versus isotropic example](#a-tree-criterion-and-the-matching-construction).

### Prefix data and the price of a hidden response

Work over the complex numbers with transpose pairing. Use one hidden-label bank, free affine combinations, arbitrary intermediate degrees and $k$ product registers. Extract the degree-two homogeneous part $Q$ of the output polynomial. The mixed entry $B_{ij}$ is the coefficient of $x_i z_j$. Require the entire hub block to vanish. The private quadratic block is unrestricted. Calibrate $B_{ii}=1$ exactly. Bound $|B_{ij}|$ by $\varepsilon$ for $i\lt j$. Write $H$ for a cap on $|B_{ij}|$ for $i\gt j$. These last entries belong to the actual program even when the observer never sees them.

The prefix leaves have different separators. Use the [null hub](#different-separators-can-encode-an-entire-completion-problem). The polar matrix has rank at most $2k$ by quadratic extraction. Its hub rows restrict to zero on the hub, so the separator loss forces $\mathrm{rank}(B)\le k$. Conversely a rank factorization gives one product per column pair with both pure blocks zero. The checked implementation embeds the directed table, adds its transpose and compiles the homogeneous quadratic by the exact polar rank theorem. This controls **every** eligible program in the lower bound and supplies real registers in the upper bound.

At zero tolerance every completion is unit lower triangular. Each leaf alone costs one, yet their shared response space must have dimension $n$. At any positive tolerance take $B_{ij}=t^{j-i}$ for $0\lt t\le\min(1,\varepsilon)$. This outer product works without a reverse cap. Rank one forces $B_{ij}B_{jl}=B_{il}$ by a two-row minor. Propagation from the first column forces $1\le\varepsilon^{n-1}H$. Taking $t=\varepsilon\le1$ attains equality.

### Every intermediate budget

Fix $1\le k\lt n$ and $0\lt \varepsilon\le1$. Put $D_n=2^n n!$. The checked rejection inequality is

```math
1\le D_n\max(1,H)^k\varepsilon^{n-k}.
```

Subtract the strict upper part of the table. The determinant becomes one. Expand by multilinearity in the rows, choosing an original row or a correction at each position. A term with more than $k$ original rows vanishes by dependence. For each surviving term every permutation product has at least $n-k$ factors bounded by $\varepsilon$. The rest are bounded by $\max(1,H)$. Sum over permutations and row choices. This coarse constant suffices for the exponent. Below $\varepsilon=D_n^{-1/(n-k)}$ the unit floor is inactive for feasible caps.

For synthesis number the nodes from zero. Let $p_i$ be the polynomial of degree below $k$ taking value one at $i$ and zero at the next $k-1$ cyclic nodes. Multiply the corresponding linear factors and normalize at $i$. Use ordinary integer labels after wrapping. Set

```math
C=\max_{i,j}|p_i(j)|,\qquad B_{ij}=t^{j-i}p_i(j),\qquad 0\lt t\le1.
```

Evaluation factors through $k$ monomials. The diagonal scalings preserve that bound. The leading $k$ rows and columns are unit lower triangular. Surviving upper entries have $j-i\ge k$, and surviving lower entries have $i-j\le n-k$ because the zero window wraps. Thus the two caps are $Ct^k$ and $C/t^{n-k}$. Lean accepts any uniform bound $C\ge1$ and also constructs one from a sum. Set $t=(\varepsilon/C)^{1/k}$. The cap is at most $C^{n/k}\varepsilon^{-(n-k)/k}$. Together the inequalities pin down the growth of the infimum for fixed sizes, without assuming a minimizer. The constants depend on both sizes. Dividing the indices into independent integer blocks can lose the fractional exponent when $k$ does not divide $n$.

The [border phenomenon](observable-geometry-and-resources.md#shared-products-mixed-coefficients-and-border-escape) occurs after restricting the observation. Full rank-limited tables form a closed set, but their visible prefixes can approach unattainable data while hidden responses escape every finite cap. A fixed slot bound also bounds all responses by continuity on a compact parameter box. This gives no sharp slot exponent. The [sharp W height bounds](observable-geometry-and-resources.md#sharp-height-bounds-and-paired-border-directions) concern full coefficient error against a bound on individual slots. Here rescaling factors inversely changes their heights at fixed response. Polynomial interpolation, matrix factorization and coefficient precision are offline costs.

### Test the decision on finite values

Choose the largest rival budget $b$ before measuring and fix $N\gt \max(2,2^b)$ for everyone. For each of the $N$ roots of unity $s$, measure the output $f$ on the private axes and on all indicated pairs. For each pair form the contrast

```math
f(s(a e_i+u_j))-f(su_j),
```

where $e_i$ is a hub axis and $u_j$ a private axis. Take $a=1$ on and above the diagonal and $a=\eta\gt 0$ below. The diagonal contrast must equal $s^2$ exactly. Every other contrast must have modulus at most $\tau$ at every phase. This is a maximum error on differences, with one forbidden input active at a time.

Multiply by $s^{N-2}$ and average. The [cyclic character sum](regular-pencils.md#which-fourier-radius-survives-noise) selects degree two because each product at most doubles total degree. Here the grid avoids aliasing by covering the entire eligible degree range. The Fourier radius analysis for truncated multiplication instead balances wrap and noise. The private term cancels and the exact hub promise removes the pure hub term. What remains is $aB_{ij}$. Each raw reading error of modulus at most $\rho$ costs at most $\rho$ in a single averaged statistic and $2\rho$ in a contrast. Exact calibration still needs exact information. No small-noise inference of equality is implicit.

The survey uses $N(n^2+n)$ raw scalar outputs with private axes reused. A two-phase alternative samples independent roots on the two active coordinates and takes weight $(1,1)$, using $N^2n^2$ pair readings before any reuse. It selects the mixed coefficient directly. The common-phase survey gives an exact **existence** test. Passing forces the coefficient bounds, and a homogeneous synthesis from any feasible table passes every phase. A particular high-degree witness can fail the survey despite acceptable quadratic coefficients.

If the hub promise is not supplied, apply the same weight-two statistic to hub axes, sums of two distinct axes and doubled axes, plus the origin, then polarize. This literal implementation of the calibration test adds $N(2n+n(n-1)/2)+1$ raw readings, reusing the origin and reversed pairs. Homogeneity also lets one infer doubled axes and the zero value from the axis statistics alone, reducing the extra cost to $Nn(n+1)/2$. In the opening example $N=5$ and the exact hub is supplied. The optional reduced calibration adds 30 readings. Insufficient support aliases degrees two and $N+2$. Already $xz-(xz)^2$ vanishes on the unit pair at both signs and on both axes, despite unit mixed coefficient. Four corner values cannot generally determine that coefficient.

### How much forbidden input is safe?

The finite test is equivalent to rank at most $k$ with $\varepsilon=\tau$ and $H=\tau/\eta$. Thus for $0\lt \eta\le\tau\le1$,

```math
\eta^k\le D_n\tau^n.
```

For $\eta\gt \tau$ the unit floor instead rules out feasibility once $D_n\tau^{n-k}\lt 1$. The construction supplies $\tau=Ct^k$ and $\eta=t^n$, hence permits leakage up to $(\tau/C)^{n/k}$ by the same homogeneous witness. The threshold has order $\tau^{n/k}$ at fixed sizes. For one product the exact condition is $\eta\le\tau^n$. At three inputs and tolerance $1/4$ this means at most $1/64$. The opening decision therefore gives an alternative intervention if the product count cannot increase.

### Why the hub guarantee matters

Allow every hub polar entry magnitude at most $\delta\gt 0$, leaving the private block free. Now the exact mixed criterion is $\mathrm{rank}(B)\le 2k$. Necessity follows by taking a submatrix. Factor $B=L^T R$ with $2k$ rows after padding. Use the quadratic

```math
\tfrac12(tx_L+t^{-1}z_R)^T(tx_L+t^{-1}z_R),
\qquad x_L=Lx,\quad z_R=Rz.
```

The mixed table is unchanged. The hub block scales as $t^2$, the private block as $t^{-2}$. Pair the squares to realize the output with $k$ products. Thus at exact prefixes any positive allowance cuts the price to $\lceil n/2\rceil$. For $2k\lt n$ the coefficient law uses $2k$ in place of $k$. This assertion concerns coefficients. The weight-two component of a common-phase contrast now contains an extra pure hub term of magnitude at most $a^2\delta/2$. Remove it using an additional hub-axis measurement or use independent phases.

**A guard restores the exponent.** Cap every private polar entry at $H\ge1$ too and require $\delta\le\varepsilon\le1$. Swap the two column blocks of the polar matrix. Zero the hub block and subtract the strict upper errors in the mixed block and their transposes in the other copy. Every correction costs at most $\varepsilon$ per entry. The resulting block triangular determinant is one. The same perturbation argument gives

```math
1\le D_{2n} H^{2k}\varepsilon^{2(n-k)}.
```

The original synthesis has zero private and hub blocks. Hence the guarded coefficient exponent matches the exact-hub exponent. A reverse cap alone misses the private escape. The next section treats the caps independently.

Run the [standard-library replay](stable-sharing.py) with Python 3. It checks all 512 binary specifications on two triples sharing two coordinates by polynomial gcd of minors in the missing entry. It independently solves Vandermonde systems for 315 scaled tables through size fifteen, expands all row choices in 45 small cases, and checks aliasing, the intervention and private escape. These are exact arithmetic controls alongside the general proofs.

## Where does instability go when we save products?

Two physical input ports can have different tolerances. A design that makes the first port quiet can overload the second. On the [binary network below](#which-binary-monitor-should-we-buy), allowing polar entries of size $1/2$ and $1$ buys a one-product monitor. Tightening the first limit to $1/4$ requires two products. Keeping one product by doubling the second limit requires raw range at least four on a single calibration pulse.

[Proof status and Lean example](../../../lean/statements/incidence.md#independent-response-caps) · [Commission](https://github.com/barriecooper/computational-representation-theory/issues/450) · [Replay](redistribution.py)

### What a product buys

Work over the complex numbers. The quadratic component of one output in fixed coordinates has the form

```math
Q(x,z)=\tfrac12 x^T A x+x^T B z+\tfrac12 z^T D z,
\qquad M=\begin{pmatrix} A&B\\ B^T&D\end{pmatrix},\qquad M^T=M .
```

Use ordinary transpose throughout polarization. The $m$ by $n$ mixed table $B$ is prescribed. A budget $k$ counts shared multiplication slots with free affine operations. Taking the degree-two part through each slot adds at most one product of linear forms to the span of previous quadratic parts, hence at most two to the output polar rank. Conversely a symmetric form of rank at most $2k$ is a sum of at most $2k$ squares by congruence, and $u^2+v^2=(u+iv)(u-iv)$. Pad with zeros as needed. Thus completion at rank at most $2k$ tests all such programs and synthesizes an actual homogeneous output. This gives existence for a specified quadratic response. A fixed high-degree witness can still disagree away from the jet.

Write $a,d$ for norms of the pure blocks, initially maximum absolute entries. Replacing the program inputs by $(tx,t^{-1}z)$ preserves the mixed data, sends $(A,D)$ to $(t^2 A,t^{-2}D)$ and preserves rank. Between caps $(\delta,P)$ and $(\delta',P')$ with positive first limits and $\delta P\le\delta'P'$, choose $t=\sqrt{\delta'/\delta}$. Hence the only positive-cap parameter is the product. Rescaling two factors of one gate reciprocally leaves its output unchanged and cannot do this.

For fixed coordinates and norms define the **price** to be the infimum of $ad$ over completions, infinity if empty. Let $r$ be the mixed rank.

* For $r\le k$ the zero pure blocks work. Conversely if either block vanishes, restricting to an invertible mixed minor of size $r$ gives an invertible $2r$ square by swapping block columns. Thus a zero cap needs $r\le k$, even with the other port unrestricted.
* For $r\gt 2k$ even the submatrix fails. Otherwise factor $B=L^T R$ through $2k$ coordinates and use the square sum above. One unrestricted port and any positive cap on the other suffice.
* For $k\lt r\le 2k$ both norms are positive. Balance them to $\sqrt{ad}$ along a minimizing sequence. Bounded closed balls are compact here and rank limits are closed by minors. The minimum exists and is positive by the zero-block test. Rescale to fit any positive caps whose product covers it. This argument also applies to compact sets of allowed mixed tables.

A useful alternative to searching programs is a **common kernel test**. In the intermediate case range over subspaces $K$ of dimension $m+n-2k$. Take columns of $\binom XY$ to be a basis. For this fixed choice solve two independent linear problems in symmetric matrices,

```math
AX=-BY,\qquad DY=-B^T X .
```

Discard inconsistent choices. Multiply the least attainable norms and minimize over $K$. This is exactly the price because the equations place the same space in the kernel, and every eligible completion supplies such a space. For entries, each inner minimum is convex. For example a complex linear functional $f$ on the first equation gives the bound $|f(BY)|$ whenever the sum of the absolute coefficients of $f(AX)$ in the independent triangular entries of $A$ is at most one. This is sharp for the chosen space by taking a norming functional for the quotient norm on the image of $A\mapsto AX$ and extending linearly. A certificate for just one space cannot exclude a cheaper kernel.

### Pairing the singular directions

[Dot's argument, relayed by the researcher](https://github.com/barriecooper/computational-representation-theory/issues/450#issuecomment-8156145274), gives the exact Euclidean operator price. The same pairing also gives an exact Frobenius price. List the positive singular values in decreasing order, allowing ties. Put $d_0=2(r-k)$ in the intermediate regime and define

```math
c_i=\sigma_{r-d_0+i}\sigma_{r+1-i}\quad(1\le i\le d_0),\qquad
L=\max_i c_i,\qquad S=\sum_i c_i .
```

| Metric on both pure blocks | Minimum product |
| --- | --- |
| Euclidean operator | $L$ |
| Frobenius | $S$ |
| Maximum entry in the given bases | Between $S/(mn)$ and $L$ |

For example $(9,4,2,1)$ and $k=2$ cost nine in operator product. Treating each direction separately would pay 81. At $k=3$ only the final two directions need pairing, costing two. The corresponding Frobenius prices are 34 and four.

**Reduction.** For $B=U\Sigma V^{\ast}$ with full unitaries, use $C=\mathrm{diag}(\overline U,V)$ and $C^T M C$. The mixed block becomes $U^{\ast} B V$. Both norms and rank are preserved. Compress to the first $r$ coordinates on both sides. Restriction and projection contract both norms and cannot raise rank. Conversely pad an active solution with zeros and undo the congruence. In the full kernel, a vector could live entirely on an unused channel. After compression each projection of the kernel is injective since the active diagonal $T$ is invertible.

**Operator obstruction.** Nullity is at least $d_0$. In that kernel require $y$ supported on the first $r-d_0+i$ coordinates and $x$ on the first $r+1-i$. These delete at most $d_0-i$ and $i-1$ dimensions from the same space. A nonzero pair survives, with both components nonzero. From $Ax=-Ty$ and $Dy=-Tx$,

```math
\sigma_{r-d_0+i}\|y\|_2\le\delta\lVert x\rVert_2,\qquad
\sigma_{r+1-i}\lVert x\rVert_2\le P\|y\|_2 .
```

Multiply and cancel. Selecting the two projected vectors independently would leave no reason for these equations to hold.

**Frobenius obstruction.** Take a $d_0$-dimensional subspace of this kernel. It is the graph of an isomorphism between its two projections. Its singular bases supply orthonormal lists $x_j,y_j$ with $(x_j,t_j y_j)$ in the kernel and $t_j\gt0$. Summing squared lengths on these lists and using Cauchy gives

```math
\|A\|_F\|D\|_F\ge
\Big(\sum_j t_j^2\|Ty_j\|_2^2\Big)^{1/2}
\Big(\sum_j t_j^{-2}\|Tx_j\|_2^2\Big)^{1/2}
\ge\sum_j\|Ty_j\|_2\|Tx_j\|_2\ge S .
```

For the last step each length dominates the average of the singular values with weights the squared coordinate moduli, by RMS versus mean. Extend each list to a unitary basis. Its squared moduli give a doubly stochastic matrix, a convex combination of permutations. Indeed the positive support has a matching covering all rows by Hall's criterion, since each set of rows sends its total mass into at least as many columns. Subtract the smallest selected entry along this permutation and renormalize the remainder until exhausted. Expanding both averages now gives a mixture of pairings of two lists of distinct indices. Each minimum uses the smallest $d_0$ values on both sides. Opposite order minimizes their dot product since swapping two concordant pairs saves the product of the two differences.

**Synthesis.** Leave the first $r-d_0$ directions purely mixed. On the tail use reversal $J$ and diagonal $T_0$ of the tail. For operator caps take $A=\delta J$ and $D=T_0 J T_0/\delta$. The latter is weighted reversal of norm $L/\delta$. For the Frobenius optimum take both blocks equal to $\mathrm{diag}(\sqrt{c_i})J$, symmetric since the weights agree under reversal. Each squared Frobenius norm is $S$. In either construction $D=T_0 A^{-1}T_0$ there, so elimination gives total rank $2(r-d_0)+d_0=2k$. Balance as necessary.

### What survives in the given coordinates?

An entry is bounded by the operator norm. Conversely the Frobenius norm of an $m$ square is at most $m$ times its maximum entry. This proves the table and strengthens the immediate necessary bound $L/(mn)$ from the review. Apply the lower test also to every mixed submatrix with its own dimensions and singular values, since the corresponding principal restriction preserves the caps.

**The dimension loss is real.** For $B=I_n$ and $n=2k$, the top equations already have rank $n$, so the bottom equations follow from them. Substituting $z=-Ax$ forces $DA=I$. A diagonal entry gives $1\le n\delta P$. The symmetric Fourier matrix $F_{ab}=\exp(2\pi i ab/n)$ with zero-based indices has inverse $\bar F/n$ by geometric summation. These attain $1/n$, whereas the operator price is one. This proves the reviewer's control.

In fact for $B=I_n$ and $d_0=2(n-k)$ dividing $n$, the entry price is exactly $d_0/n^2$, including intermediate budgets. Write $n=d_0 s$. Take $A=F_{d_0}\otimes {\bf 1}_{s\times s}$ with an all-ones second factor and $D=\bar A/(d_0 s^2)$. Then $DA$ projects onto vectors constant on each group, of dimension $d_0$. The kernel consists of $(x,-Ax)$ for exactly those vectors. This attains the Frobenius lower bound. For example at $n=4,k=3$ the price is $1/8$.

Even identical singular lists can give different entry prices. With $k=1$, embed $I_2$ in four coordinates per side by zeros. Its active minor forces $1/2$, attained by padding. Instead embed each active coordinate as the normalized constant vector on a separate pair. Congruence by this real isometry halves every active entry in each pure block, yielding $1/8$, optimal by $S/16$. Both mixed tables have singular list $(1,1)$. This shows precisely why a free unitary change of the experiment would change the tariff.

### How much reverse leakage can one product tolerate?

For the preceding normalized prefix task use positive error $\varepsilon\le1$, reverse cap $H\ge1$, $k\le n$. If $\delta P\le\varepsilon H$ move the caps to $(\varepsilon,H)$ and apply the guarded determinant bound. Zero caps use the exact-hub rank test. Thus the earlier powered lower bound and the zero-pure construction still give the same fixed-size exponent under this guard.

For two prefixes write $B$ in rows $(1,u),(v,1)$ with $|u|\le\varepsilon$, $|v|\le H$. For any invertible square mixed block saturating rank, substituting $z=-B^{-1}Ax$ as above forces $DB^{-1}A=B^T$. Thus $\det A\det D=(\det B)^2$. In dimension two each pure determinant costs at most twice its squared entry cap. The resulting bound also holds trivially when the mixed determinant vanishes,

```math
1-\varepsilon H\le |1-uv|\le 2\delta P .
```

For $H=\varepsilon+2$ and $\varepsilon H\le 1$ this is exact. Take $u=\varepsilon,v=H$ and

```math
A=\begin{pmatrix}1&1\\1&-1\end{pmatrix},\qquad
D=B^T A^{-1}B=\frac{1-\varepsilon H}{2}
\begin{pmatrix}1&-1\\-1&-1\end{pmatrix}.
```

Elimination gives rank two. Rescale to the desired caps. At $\varepsilon=1/10,H=21/10,P=1$ the precise first cap is $79/200$. At $39/100$ buy a second product, which realizes the identity with both pure blocks zero. Both first limits exceed the prior guard $21/100$. Equivalently, at the threshold even a slight tightening of reverse leakage rules out one product by the lower bound.

For arbitrary $\varepsilon H\lt1$ the entry price lies between $(1-\varepsilon H)/2$ and $1/2$ using the identity. The operator price is $1-\varepsilon H$ by the product of the two singular values, attained at the two positive limits. For $\varepsilon H\ge1$ take $uv=1$ within the box and pay zero. The full entry frontier away from the sharp slice remains open.

### Which binary monitor should we buy?

**Experiment fixed before synthesis.** Use the [marked binary network](../../../lean/CRT/Algebraic/Deformation/Results/Minimal.lean) with registers $a(a+b),ab$ and readouts $a^2,ab$ by subtraction and direct wiring. Monitor the second output at the zero operating point. Two independent two-channel complex perturbation harnesses feed the same pins in opposite order, $a=x_1+z_2,b=x_2+z_1$. Think of distinguishing interactions between two sources of disturbance from responses already present with just one source. Unit pulses and sums of at most two pulses per port, including repeats, are legal within $\lVert x\rVert_1,\lVert z\rVert_1\le2$. Common complex phase rotations preserve these ranges. The target observable is the centered interaction of actual values,

```math
T(x,z)-T(x,0)-T(0,z)+T(0,0)=x_1z_1+x_2z_2,\qquad T(x,z)=(x_1+z_2)(x_2+z_1).
```

Use the four unit mixed pairs for exact reference calibration. A surrogate receives the four channels separately, returns one scalar and has the same affine and product permissions for every budget. It must reproduce those interactions in the measured quadratic component and keep the two solo polar tables below independent entry caps. The caps are design limits on unwanted solo output of the monitor. They need not equal the network's own solo responses. Reproducing the entire marked map or restricting the rival to the two summed pins would be different tasks.

**Acquisition.** At each direction $v$ measure five raw values $p(\omega^j v)$ for $0\le j\lt5$ with $\omega=\exp(2\pi i/5)$. Average against $\omega^{-2j}$ to get $q(v)$. Every rival through two products has degree at most four. Character orthogonality therefore gives exactly its quadratic component. For each pair of the four channel axes use

```math
q(e_i+e_j)-q(e_i)-q(e_j)+q(0).
```

Compare mixed entries with the measured reference and apply the solo limits to the other entries, including diagonals. At degree two these specify the full polar table, hence also the simultaneous mixed response on arbitrary vectors. The synthesized homogeneous witnesses reproduce it by ordinary finite centering at every input. For a general rival, higher terms can change unfiltered finite contrasts. Two phases would alias a fourth power into the quadratic reading.

Charge nine reference readings once (four pairs, four axes and origin). For each candidate, four singles, four doubles and six distinct pairs take 70 readings, plus one origin reused across phases, hence 71. The origin may be elided when its zero harmonic contribution is imposed analytically. These are counts for this protocol, without an optimal sampling claim. A product slot is charged per evaluation, so one full candidate sweep uses 71 or 142 slots at budgets one or two, before external metering arithmetic. Reference acquisition and phase combinations are common. A fresh ordinary centered query uses four evaluations with a reusable origin and reusable singles when inputs repeat. Exact complex constants, unbounded affine coefficients, readout storage and analog range have no exchange rate here. Report a frontier.

**Decision and raw check.** The reference table is $I_2$. The original second gate itself has unit off-diagonal solo entries on both ports. Its unit product of caps is suboptimal. Two slots give $x_1z_1+x_2z_2$ with zero solo response. With one slot, put $G=A$ from the signed prefix construction. The threshold design takes $A=sG,D=G/(2s)$ for $s\gt0$. In fact with $(u,v)^T=x+Gz/(2s)$ the monitor is

```math
\frac{s}{2}\big(u+(1+\sqrt2)v\big)\big(u+(1-\sqrt2)v\big).
```

| First limit | Second limit | Minimum slots | Peak required on the doubled first private pulse at minimum slots |
| --- | --- | --- | --- |
| $1/2$ | $1$ | 1 | 2 |
| $1/4$ | $1$ | 2 | 0 |
| $1/4$ | $2$ | 1 | 4 |

At equality every one-slot rival satisfies

```math
1=\lvert (DA)_{11}\rvert\le\delta(\lvert D_{11}\rvert+\lvert D_{12}\rvert)\le 2\delta P=1.
```

Thus $\lvert D_{11}\rvert=P$. The extracted solo value at $2e_1$ has magnitude $2P$, and no weighted average here exceeds the largest raw magnitude. Homogeneous synthesis attains this at every phase. In fact on either solo port of radius two the homogeneous output is bounded by twice its cap by expanding the quadratic. The peak claim in the table concerns one pulse. A safe bound for the entire homogeneous survey is $\max(2\delta,2P,1+(\delta+P)/2)$ by the unit mixed pulses.

As $s$ decreases the centered answer stays fixed, yet the doubled private pulse costs $1/s$. At $s=1/2$ the raw unit mixed pair on channel one reads $7/4$, the solo readings $1/4,1/2$. Radial clipping at magnitude one before subtraction yields $1/4$ instead of one, also after phase extraction. If the private calibration channel cannot exceed two at first cap $1/4$ and second cap two, buy the second slot. No tighter contrast processing repairs that one-slot range violation.

**Errors and simultaneous use.** In the absence of clipping, modulus error $\rho$ per raw reading gives at most $\rho$ per phase average and $4\rho$ per polar entry, or $3\rho$ with the zero term imposed. With independent reference errors bounded by $\rho$ too, allow $8\rho$ in a mixed comparison. Reuse correlates errors. These worst-case bounds require no independence. Equality decisions assume exact calibration. A conservative rejection also survives noise. If the true mixed entries are within $\eta\lt1/2$ of identity then $|\det B|\ge (1-\eta)^2-\eta^2=1-2\eta$. Thus one product still requires $2\delta P\ge1-2\eta$. For a zero measured mixed residual and observed solo maxima $1/4,1$ at $\rho=1/1000$, even inflating both maxima by $4\rho$ fails this necessary test at $\eta=8\rho$. Near equality a noisy pass alone cannot certify exactness.

Solo pulses one axis at a time miss off-diagonal effects, as the original gate demonstrates. Entry limits imply $\lvert x^TAx\rvert\le\delta\lVert x\rVert_1^2$ and $\lvert x^TBz\rvert\le\lVert B\rVert_{\max}\lVert x\rVert_1\lVert z\rVert_1$. For unit **Euclidean** balls, imposing a bound on $\lvert x^TAx\rvert$ in every simultaneous direction is equivalent to the operator bound for symmetric $A$. Polarize with $x+y,x-y$ and use the parallelogram identity for two unit vectors to bound $|x^TAy|$. Its supremum is the operator norm by complex duality. The converse is Cauchy's inequality. Thus the one-slot cutoff becomes one, and the first row of the table now requires two slots. The same thresholds apply to twice the solo quadratic output at unit radius. Specify the radius and the factor of two.

### What moves with the observer?

For separate linear changes $x=Su,z=Tv$ the tables become $S^TAS,S^TBT,T^TDT$. Invertible changes carrying the norms and admissible sets along preserve feasibility. Fixed Euclidean tariffs allow unitary changes. Fixed entry tariffs allow permutations and unit phases. General changes inflate entry caps by at most the squares of the largest absolute column sums, with reverse estimates from the inverses. Output gain multiplies both norms and mixed data by its modulus in size. Recalibrate accordingly. Mixing the two ports changes which effects are called pure. Projecting away the private port can hide arbitrarily large response. A nonlinear input change with quadratic term also feeds the output's linear jet into the quadratic part. It needs separate subtraction or a vanishing linear jet.

Here reciprocal scaling is available internally through affine wiring of the surrogate. A physical attempt to obtain it by increasing a stimulus can violate radius, gain or clipping limits. Even for a variable surrogate, bounds on intermediate values or register coefficients can exclude the balancing step. Factor height depends on the chosen decomposition, whereas the polar table depends only on the output. Neither finite-precision rounding costs nor native runtime follow from slot count.

For a family at fixed dimensions and budget, a common pair of positive caps works with separately chosen banks exactly when its product covers the supremum of prices. This does not supply one bank or a continuous choice. For example $B=tI_2$ costs $|t|^2/2$ at one slot, finite pointwise and unbounded over positive $t$. Nonattainment can also enter through missing data. Tables with diagonal one, upper entry $1/t$ and reverse entry $t$ have rank one and zero pure price. As $t$ grows the observed upper error tends to zero. No finite reverse entry gives rank one at zero error. This is escape in an omitted mixed channel, compatible with attainment for each fixed complete table.

Run `python3 -B docs/mathematics/incidence/redistribution.py` from the root. Exact ranks and matching comparisons use integers and fractions. The phase, clipping and noise controls use floating point with explicit slack. Next seek the full two-prefix entry frontier. The determinant test forgets the singular directions relative to the input pins, and the fixed-coordinate examples show that their orientation can set the bill.

## When does an optimal coupling buy a program?

A relaxed minimization can answer two different questions here. For singular values it gives the **exact product of two Schatten costs**, for every exponent. For fixed wires it can recommend a plane that no affordable program can use. On four coordinates per port the difference changes a two-product purchase to three.

[Commission](https://github.com/barriecooper/computational-representation-theory/issues/452) · [Checked statements and reader](../../../lean/statements/incidence.md#variational-prices) · [Replay](variational-check.py)

### A return map and a common plane

Keep the [scalar block convention](#what-a-product-buys), including complex transpose symmetry, free affine wiring and arbitrary intermediate degrees. The mixed table $B$ has shape $m$ by $n$ and rank $r$. For invertible square $B$, the [researcher's conservation question](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-8156719658) has a precise answer. Eliminating the second coordinate in the polar kernel gives

```math
y=-B^{-1}Ax,\qquad Rx=x,\qquad R=B^{-T}DB^{-1}A .
```

Projection to $x$ and this reconstruction are inverse. Hence $\mathrm{rank}(M)+\dim\ker(I-R)=2r$. Every bank with $k$ products forces at least $2(r-k)$ **independent fixed vectors**. Algebraic eigenvalue multiplicity alone would be insufficient. At saturation $r=2k$ this forces $R=I$.

Under $S^TBT=B$ the pure blocks become $S^TAS,T^TDT$. Substituting $B^{-1}S^T=T^{-1}B^{-1}$ and its counterpart for $B^T$ conjugates the return to $S^{-1}RS$. This preserves all closed powers up to similarity. Reciprocal scalar scaling fixes the operator itself. General changes can alter metric prices, as the complex shear in the replay shows. Different banks need only satisfy the fixed-space bound. For instance at $B=I_3,k=2$ take $A=I_3,D=\mathrm{diag}(1,1,t)$. Every $t$ fits and the third eigenvalue varies. For rectangular or singular data compress by any two frames yielding an invertible mixed minor of size $r$. Congruence cannot increase rank, so the bound survives. The full kernel can have extra silent coordinates. No canonical return on the original spaces follows.

**Exact variational domain.** Choose a plane of dimension $\max(0,m+n-2k)$ with independent stacked columns $(X,Y)$. For each choice price the symmetric extensions $AX=-BY$ and $DY=-B^TX$ separately. Their joint feasibility is equivalent to a program whose kernel contains that plane, since the equations force the rank bound and the polar construction realizes it. Every eligible program supplies such a plane by nullity. Right multiplication of both frames by one invertible matrix preserves independence and both equations.

For $HU=V$, symmetric $H$ exists exactly when $\ker U\subseteq\ker V$ and $U^TV$ is symmetric. Necessity follows by substitution. Split the kernel and image of $U$ to choose $G$ with $UGU=U$, so $VGU=V$. Then

```math
H=VG+(VG)^T-G^TU^TVG
```

is symmetric and multiplies $U$ to $V$ because the last two terms cancel there. In particular for two injected projections the only condition left is symmetry of $X^TBY$. This gives the feasibility test **before** optimizing any pure tariff. Without injectivity check both kernel inclusions too.

Discard empty fibres. In each nonempty fibre a norm achieves its minimum by restricting to a bounded sublevel set. Multiply the two independent minima, then minimize across planes. The preceding [balancing and compactness argument](#what-a-product-buys) gives global attainment for a fixed feasible table even if optimal extensions vary discontinuously with the frame. In the positive regime the mean $(a^2 t^4+b^2/t^4)/2$ for norms $a,b$ is minimized at $t^4=b/a$, with value $ab$. With just one norm zero and the other positive this scalar orbit has infimum zero without a minimizing positive scale. The global zero price occurs at $r\le k$, and $r\gt2k$ gives an empty problem. The [escaping prefix example](#what-moves-with-the-observer) illustrates another failure of attainment when some data are omitted.

### One coupling for every Schatten price

Let $k\lt r\le2k$, $d=2(r-k)$ and $h=r-d$. Write $\sigma_1\ge\cdots\ge\sigma_r\gt0$ for the active singular values and $c_i=\sigma_{h+i}\sigma_{r+1-i}$ for $1\le i\le d$. With the usual unnormalized Schatten norms the answer is

```math
\min_{\mathrm{rank}(M)\le 2k}\|A\|_{S_p}\|D\|_{S_p}
=\left(\sum_{i=1}^d c_i^{p/2}\right)^{2/p}
\quad (1\le p\lt\infty),\qquad
\min\|A\|_{\mathrm{op}}\|D\|_{\mathrm{op}}=\max_i c_i .
```

The powered statement even holds for $0\lt p\lt1$, without a norm triangle inequality. The [operator argument from Dot](https://github.com/barriecooper/computational-representation-theory/issues/450#issuecomment-8156145274) and the earlier Frobenius calculation are the maximum and sum cases. For $(9,4,1,1)$ and $k=2$ the pairs give $(9,4,4,9)$, hence prices 100, 26 and 9 at $p=1,2,\infty$.

**Transport calculation.** Following the [researcher's coupling question](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-8156958882), allow a nonnegative matrix of mass $d$, each indexed row and column of capacity one. The two supports can vary. With supports fixed to the final $d$ positions all these marginals equal one there. Divide by $d$ for probability marginals and multiply expectations by $d$ for sums. Ties retain their indices.

For any leading rectangle of size $u$ by $v$, at most $2r-u-v$ mass lies outside, hence inside there is at least $\max(0,d-2r+u+v)$. Tail reversal meets every such bound. For decreasing nonnegative row and column scores expand each as a nonnegative combination of prefix indicators by successive differences down to zero. Multiply and sum against the plan. The rectangle bounds prove simultaneous optimality for every additive product score, including the two lists of $\sigma_i^{p/2}$. At each paired rectangle $u=h+i,v=r+1-i$ at least one unit occurs. Its largest occupied product is at least $c_i$, proving bottleneck optimality. These lower arguments also allow excess mass. They are combinatorial and do not yet price arbitrary banks.

**Which plans lift?** A selected active kernel plane has two injective projections. Singular bases for the isomorphism between them give columns $(X,Y\Lambda)$, with $X,Y$ orthonormal lists and $\Lambda$ positive diagonal. The associated plan is

```math
W_{ij}=\sum_{\ell=1}^{d}|X_{i\ell}|^2|Y_{j\ell}|^2 .
```

Bessel gives the capacities. Conversely a plan arises this way from a selected plane in an affordable kernel exactly when it has such a factorization with $X^T\Sigma Y\Lambda$ symmetric, by the extension test. This asserts containment, with no guarantee that this particular lift minimizes cost. For an exact kernel of that dimension one can also choose the first extension invertible. Indeed, in a basis beginning with $X$, its prescribed columns are independent. Diagonalize their leading symmetric block by congruence, eliminate the nonsingular part and pair each remaining zero direction with an independent complementary coordinate using the full column rank. Set the free complementary block to zero on these partners and identity on the remainder in the resulting coordinates. This is nonsingular. Then take $D=\Sigma A^{-1}\Sigma+N$ with symmetric $N$ having kernel exactly the image of $Y$ (congruence of a zero and identity block). Elimination gives precisely the chosen plane.

* A matching of size $d$ forces every column pair to be on single axes, since its nonnegative outer product is supported on a matching. For edges $i_\ell\mapsto j_\ell$ the cross matrix has entry in position $(u,\ell)$ exactly when $i_u=j_\ell$. This support must be symmetric. Thus edges meeting another at a shared index must form loops or two-cycles. Edges with both ends outside the overlap are unrestricted. Symmetric support suffices by taking positive axes and scales $1/\sigma_{j_\ell}$ so every nonzero cross entry is one. On equal supports precisely the involutions lift.
* At four equal values all 24 permutations optimize and only 10 lift. Even the symmetric fractional plan with a fixed fourth index and weight one half off diagonal on the first three fails. The fourth unit mass forces one common fourth axis by equality in the row capacity. On the triple each pair of column supports must be disjoint to keep the diagonal zero. Each of the three column pairs therefore contains a singleton. One frame has at least two singleton columns and hence is a permutation up to phases. The other would need squared moduli one half off diagonal up to column order, impossible since two columns intersect at exactly one nonzero entry.
* Convex averaging of implementations is unsafe even for the same optimal plan. Negate both pure blocks of the balanced witness. This preserves rank and costs by congruence with scalars $i,-i$. Averaging the two polar tables leaves rank $2r$.

### Why every bank pays the coupling price

**Compression and synthesis.** Take the thin decomposition $B=U\Sigma V^{\ast}$. The port maps $\overline U,V$ compress by ordinary transpose congruence. The reverse maps $U^T,V^{\ast}$ reconstruct the mixed table. Both directions contract on each side of a pure block, so no singular value increases, using zeros beyond the smaller dimension. Indeed a subspace on which a composed map expands lengths by at least a positive factor maps injectively through the first contraction to a space of the same dimension on which the middle map expands at least as much. Apply singular min-max. Thus one may work with the positive diagonal. The Gram eigenbasis gives these frames even with ties, dividing by singular values only on the active part.

On the first $h$ coordinates use zero pure responses. On the tail both pure blocks are the reversal with weights $\sqrt{c_i}$. Symmetry follows from paired equal weights. The private rows there are multiples of corresponding hub rows. Total rank is $2h+d=2k$ and the two squared singular profiles are the $c_i$ padded with zeros. Pair the congruence squares of the resulting symmetric form to implement it. This one output attains all the claimed prices together.

**A stronger obstruction.** For any subset $I$ of the tail positions with cardinality $l$, and decreasing pure singular lists $\alpha,\beta$, every active completion satisfies

```math
\prod_{i\in I} c_i\ \le\ \prod_{j=1}^{l}\alpha_j\beta_j .
```

Here is a direct proof of the weak log-majorization required in the [commission](https://github.com/barriecooper/computational-representation-theory/issues/452). It avoids differentiating a matrix power.

1. Inside the kernel choose a $d$-plane. Both projections are injective. Let $F_i$ require the first projection supported through $h+i$ and $G_i$ the second through $r+1-i$. They have dimensions at least $i$ and $d+1-i$ by counting the discarded coordinates.
2. Shrink to an $l$-plane meeting every selected $F_i$ in dimension at least the number of retained indices through $i$ and every selected $G_i$ in dimension at least the number from $i$ onward. To delete one index, keep a nested subflag realizing the earlier requirements on the left. Grow it by one vector at each earlier level inside the available intersection. Do the same in reverse for later levels on the right. Together these span at most the current dimension minus one. Take a hyperplane containing both. Each other requirement drops by at most one, exactly the permitted loss. Iterate. Coincident flags cause no problem.
3. Call the two projected planes $E,H$, and their graph isomorphism $C:E\to H$. The flag dimensions imply that the singular values of $\Sigma$ restricted to $E$ dominate the selected first factors in decreasing order. Indeed at selected index number $j$ there are at least $j$ independent directions spanning a space with that minimum length gain. A direction orthogonal to the first $j-1$ Gram eigenvectors survives. Apply the same argument in reverse on $H$ for the second factors.
4. For an injection on an $l$-plane let its volume be the product of its singular values, equivalently the square root of its Gram determinant. The equations $A|_E=-(\Sigma|_H)C$ and $D|_H C=-\Sigma|_E$ cancel the volume factor of $C$ on multiplication. Thus the two restricted pure volumes multiply to the two mixed volumes' product. Restricting the domain bounds each pure volume by the product of its first $l$ singular values. Combine with step 3.

Sort $c$ in decreasing order for the largest-subset tests. Logarithms give prefix inequalities through the positive tail. For $q=p/2\gt0$, apply the tangent inequality for the exponential at each $q\log c_i$ with argument $q\log(\alpha_i\beta_i)$. Sum. The linear correction is nonnegative by summation by parts because the weights $q c_i^q$ decrease. Thus

```math
\sum_i c_i^q\le\sum_j(\alpha_j\beta_j)^q
\le\left(\sum_j\alpha_j^{2q}\sum_j\beta_j^{2q}\right)^{1/2}.
```

Zero padding only contributes zero. This is the lower bound in exactly the powered units used in Lean. Taking the positive root gives the stated prices.

**Two independent checks on the argument.** In the graph singular frames, $AX=-\Sigma Y\Lambda$ and $DY=-\Sigma X\Lambda^{-1}$. For $1\le q\le2$ the plan score with entries $\sigma_i^q\sigma_j^q$ is bounded above by the sum of products of the corresponding powered column lengths of $\Sigma X,\Sigma Y$, by the power mean inequality. The graph scales cancel. Cauchy and convexity of the power with exponent $q$ on squared lengths bound this by the right side above, using Bessel in the Gram eigenbasis. This also works with excess nullity. It proves the earlier Frobenius conjecture independently. The frame upper bound reverses its Jensen direction below one, while the column estimate loses its direction above two.

The proposed partial-isometry route also works. Write $P=(AX)(DY)^{\ast}=(\Sigma Y)(\Sigma X)^{\ast}$. Leading singular products are operator norms of exterior powers, by SVD on orthonormal wedge bases. Submultiplicativity bounds those of $P$ above by the corresponding products for $A,D$. For the lower comparison restrict $P$ to the range of $\Sigma X$. There $(\Sigma X)^{\ast}$ is invertible onto the parameter space and has the same positive singular values as $\Sigma X$. Both rectangular factors have singular values at least the corresponding smallest $d$ active values by the codimension bound. Use as first flag the leading right singular spaces of this restricted adjoint. For the opposite flag pull back the leading right singular spaces of $\Sigma Y$ by that adjoint. Step 2 gives a common $l$-plane. On its image the second factor has the required opposite gains. Volumes multiply under composition on these planes, proving the lower comparison. This verifies the proposed intermediate inequality separately on paper. The direct Lean proof bypasses it.

### Which monitor planes can a bank realize?

**Permissions.** Fix two physical ports $x,y$ with $N=2m\gt0$ complex wires each. Signals are simultaneous, with total squared Euclidean energy one. The signed harness $J(u,v)=(v,-u)$ is fixed. A differential monitor returns $y-Jx$ and a second monitor returns $y+Jx$. Penalize their squared lengths with weights $a\ge b\ge0$. A direction is silent for a candidate bank when its **whole polar action** vanishes. Merely making its quadratic value zero leaves possible interactions with other pulses. Require every silent direction to have weighted loss at most the specified cap per unit energy. This models a scalar interaction sensor whose blind directions must be safe according to two independent physical readouts.

Initially demand the mixed table $I_N$, with no pure caps, and pay $m$ products. In the recodable variant a known orthogonal adapter $B=cI+sJ$ acts on the second physical port before the logical identity interaction, with real $c^2+s^2=1$ and $s\ge0$. Keep both monitors on the original pins. This changes the required physical mixed table to $B$. It is a permitted design intervention only where the logical labels can be reassigned. For immutable labels compare extra slots on the original table below.

**Relaxation.** As in [relative Hodge comparison](relative-hodge.md#moving-planes), stack response maps with square-root weights. Their Gram sum is a positive operator. Its kernel is the common kernel of the positive-weight responses, by summing squared lengths. The worst Rayleigh quotient on an unrestricted plane of prescribed dimension is minimized by the bottom spectral subspace. Intersect any candidate with the complement of the lower eigenvectors. The sum on an orthonormal frame is minimized by the same plane, since the squared overlaps with the eigenbasis lie between zero and one and total the dimension. Here

```math
\mathcal E(x,y)=2b(\|x\|^2+\|y\|^2)+(a-b)\|y-Jx\|^2 .
```

The two orthogonal graphs $y=\pm Jx$ carry eigenvalues $2b,2a$. The relaxed $N$-plane price is $2b$, or $2Nb$ in aggregate. If $a\gt b$ only the first graph reaches that floor in dimension $N$. With $b=0$ and $a\gt0$ it is exactly invisible. Positive $b$ removes exact silence for the monitors, and leaves a quantitative low plane. These claims concern the monitors. The bank can still have an exact kernel.

**What the wiring costs.** Every saturated bank has kernel $By=-Ax$ because the upper equations already use all $N$ rank slots. With $z=By$ and $L=a+b-(a-b)s$, expand the loss using $BJ=cJ-sI$,

```math
\mathcal E(x,y)=L(\|x\|^2+\|z\|^2)
+\tfrac12(a-b)c(\|z-Jx\|^2-\|z+Jx\|^2)
+(a-b)s\|z+x\|^2 .
```

Take the $N$ probes $x=e_i,z=-Ae_i$ from the **same** graph. The signed middle terms sum to zero because $A$ is symmetric and $J$ skew. Summing the cap inequalities therefore forces a cap at least $L$. Choosing $A=D=I$ gives $z=-x$, the middle contrast vanishes in each direction since $J^{\ast}=-J$, and the final term vanishes too. Rank is $N$ because $B^TB=I$. Thus $L$ is exact. In particular the relaxed optimum is purchasable at saturation exactly when $a=b$ or $s=1$.

For identity wiring even the **orthonormal** aggregate is fixed at $N(a+b)$. For a stacked orthonormal kernel basis $(X,Y)$, put $F=-A$, so $Y=FX$. Then $XX^{\ast}=(I+F^{\ast}F)^{-1}$ and $YX^{\ast}=F(I+F^{\ast}F)^{-1}=(I+FF^{\ast})^{-1}F$ is symmetric by transposition. Its trace pairing with the skew monitor vanishes. This justifies the aggregate claim without treating the coordinate graph probes as orthonormal.

**Buying more products with the pins fixed.** At $2b\le R\lt a+b$ the exact identity-wiring criterion is

```math
4k\ge 3N .
```

Projection of the kernel onto its first-coordinate image $U$ is injective since $y=-Ax$. Its dimension is at least $2N-2k$. If this exceeds $N/2$, it contains a nonzero $x$ and $x'=J\bar x$. Indeed the conjugate turn preserves real dimension, and $U$ and its image must intersect. Turning twice gives $-x$. The two cross terms in the loss cancel because $(x')^TAx=x^TAx'$. Adding both cap tests forces $R\ge a+b$. This works even if the pure matrices and directions are complex.

For the matching lift use two groups of $m$ wires on each port and

```math
A=\begin{pmatrix}0&I\\I&I\end{pmatrix},\qquad
D=\begin{pmatrix}0&I\\I&0\end{pmatrix},\qquad B=I_N .
```

The equations force exactly $x=(u,0),y=(0,-u)=Jx$. Thus rank is $3m$ and pairing squares uses $\lceil3m/2\rceil$ products. Removing one diagonal correction leaves an extra conjugate pair in the kernel. This intervention changes nullity. If the contract also requires $N$ silent directions, buying slots this way fails that contract. For $R\lt2b$ every nonzero kernel fails, so full rank is required and $N$ products with zero pure blocks suffice. At or above the midpoint $m$ slots are necessary by mixed rank and sufficient by the identity design.

**Choose before search.** Take four wires per port, weights five and one, cap three. The two-slot relaxation says two units of loss. Compare complete implementations using identical monitoring and calibration.

| Allowed wiring | Products | Least worst loss at that purchase | Verdict |
| --- | --- | --- | --- |
| Fixed identity | 2 | 6 | Reject |
| Fixed identity | 3 | 2 | Buy if labels are fixed |
| Rotation with $s=3/5,c=4/5$ | 2 | $18/5$ | Reject |
| Rotation with $s=4/5,c=3/5$ | 2 | $14/5$ | Feasible |
| Signed turn | 2 | 2 | Buy if signed reassignment is free |

A two-slot adapter needs $s\ge3/4$. With no recoding the extra product suffices. An orthogonal remapping that also rotates the monitor would change the comparison. The same loss formulas apply at all even sizes. The intervening prices come from orientation to the admissible graphs, even though all these mixed tables have identical singular values.

**Separate charges.** These are source counts per scalar bank evaluation with free affine operations. The chosen saturated output is $\frac12\sum_i(x_i+(By)_i)^2$, paired into $m$ products. The enlarged lift uses $\frac12(x,y)^TM(x,y)$ factored by congruence once during synthesis. Elimination takes cubic scalar arithmetic and quadratic storage in $N$, with exact complex constants and at most $2k$ dense linear factors. Per evaluation a generic realization uses at most $4Nk$ coefficient multiplications and as many additions before $k$ gate products and their sum. If implemented separately, a dense pair rotation costs $2N$ real-coefficient multiplications on complex values and $N$ additions, while the signed turn is $N$ routes and $m$ sign changes. Count that stage once if not folded into the factors.

For independently measured matrices, at most $1+2N+N(2N+1)$ directions suffice for origin, all singles and all unordered pairs including doubles. For the four-wire comparison use nine phases per nonzero direction for every rival through three slots, as in [finite extraction](#which-binary-monitor-should-we-buy). That is 397 raw scalar evaluations per bank, reusing singles and origin. Exactly known polynomials need no acquisition. The physical monitor takes $2N$ complex readings per test direction with the same signed harness reused. A full kernel frame of size $l$ needs $2Nl$ such readings to form the compressed Gram matrix. Use an orthonormal basis or include its Gram denominator. This costs order $Nl^2$ arithmetic and a Hermitian eigenproblem of size $l$. A finite set of small coordinate losses by itself does not certify the worst simultaneous direction. These counts assume exact calibration. Small perturbations can remove polar null directions, and a Rayleigh cap on the exact kernel gives no uniform cap on almost-null directions without a positive gap. No runtime or precision equivalence is assumed.

Run `python3 -B docs/mathematics/incidence/variational-check.py` with SymPy and NumPy. The replay compares indexed partial matchings, tests the failed tied lifts, changes transpose to adjoint, averages optimizers, reconstructs entire monitor kernels and tests the partial-isometry bounds on separately generated complex banks. The [approximate test](#which-near-silent-directions-are-safe) below distinguishes gain-dependent transfer from structural obstructions. The [general two-prefix problem](#how-much-reverse-leakage-can-one-product-tolerate) remains open.

## Which near-silent directions are safe?

**Keep four directions, buy two products and a signed turn** if reassignment is permitted. With the [same two physical monitors](#which-monitor-planes-can-a-bank-realize), a third product on fixed pins cannot do this job. Even the old rotation with sine $4/5$ can miss the cap. The decision depends on what gets tested between singular directions.

[Commission and checkpoints](https://github.com/barriecooper/computational-representation-theory/issues/454) · [Proof map and reader](../../../lean/statements/incidence.md#near-silent-directions) · [Independent replay](quiet-check.py)

### The contract before optimization

Fix $N=2m\gt0$ complex wires per port, one scalar output, free affine operations and at most $k$ shared products. Use the [polar convention](#what-a-product-buys). For the full mixed table $B$ the matrix $M$ has rows of blocks $(A,B)$ and $(B^T,D)$, with $A,D$ symmetric, and rank at most $2k$. This is an equivalence with an actual program, including arbitrary intermediate degrees. The response tests interaction with **every** second probe at the operating point. A small scalar quadratic value in one direction alone says little about this.

Fix the signed turn $J$ above and weights $a\gt b\ge0$. On a unit pair $u=(x,y)$ put

```math
p=y+Jx,\qquad d=y-Jx,\qquad
E(u)=2b+(a-b)\lVert d\rVert^2=2b+2(a-b)\lVert P_-u\rVert^2 .
```

Here $P_-$ projects onto the expensive graph $y=-Jx$. Its orthogonal complement is the cheap graph $y=Jx$. For arbitrary length multiply the constant term by $\lVert u\rVert^2$. All gains use Euclidean norms and adjoints. Complex transpose still governs the program. Between $2b$ and $2a$ write $\rho=(R-2b)/(2(a-b))$ for the permitted expensive mass.

1. Fix wiring permission, budget, retained complex dimension $1\le l\le N$, threshold $\tau\ge0$, loss cap $R$ and an error model. Choose the bank. Fixed pins require $B=I$. Where permitted, an adapter changes $B$ while leaving the monitor and units fixed. The broader pricing comparison allows any unitary $B$.
2. A field response $W$ may differ from the design $M$ by at most $\epsilon$ in operator norm. This ball allows arbitrary linear response errors after synthesis. It need not preserve rank, symmetry or the mixed table. A known exact implementation takes $W=M$. Separately a survey estimates the true program matrix by $\widehat M$ within $\delta$. Measurement uncertainty does not change the actual bank.
3. For each allowed field response require at least $l$ directions together, then test **every** unit $u$ with $\lVert Wu\rVert\le\tau$. The retained plane may depend on the response. Our robust constructions even exhibit a common plane.

| Test | Requirement |
| --- | --- |
| Selected plane | Some $l$-plane passes both bounds on its whole unit sphere. |
| Low band | The right singular subspace for gains at most $\tau$ has dimension at least $l$ and passes the loss cap throughout. Include all ties. |
| Whole cone | Require the same dimension and test the loss on all residual-small unit vectors. This is the purchase contract. |

The band has the largest possible dimension at the response cutoff. Project a response plane onto it. A nonzero vector killed by this projection would have strictly larger gain, by expansion in a right singular basis. This is the complex analogue of the [ordered energy test](relative-hodge.md#moving-planes). The last requirement implies the second and the second implies the first. Both reversals fail below. At zero cutoff the last two coincide with whole-kernel safety and retention. Without a dimension floor, an empty test could pass.

### Transfer from a known or measured response

For a response $T$ let $K=\ker T$. Assume $\lVert Tz\rVert\ge g\lVert z\rVert$ on $K^\perp$ with $g\gt0$. Take the smallest positive singular gain if there is one. For $\lVert T-U\rVert\le\delta$, $\lVert Uu\rVert\le\tau$ and $\lVert u\rVert=1$,

```math
\lVert P_{K^\perp}u\rVert\le h=\min(1,(\tau+\delta)/g).
```

Indeed $T$ kills the kernel part and the triangle inequality bounds the rest. A linear monitor with norms at most $c,L$ on the two summands therefore has reading norm at most $c+Lh$. If $K$ shrinks from $K_0$, the squared distance splits into the old active energy and the energy in $K_0\cap K^\perp$. The [relative Hodge identity](relative-hodge.md) charges both to the same residual budget. This extends the [repair picture](repair-budget.md) to a guard.

For a sharper angular test let the largest expensive projection on the unit kernel be $\sin\alpha$, $0\le\alpha\le\pi/2$. The expensive projection on the cone is at most $\sin(\min(\pi/2,\alpha+\arcsin h))$. Normalize the nearby kernel projection and use the triangle inequality for spherical angles to the cheap space. If the projection vanishes use the trivial bound one. Equality occurs in a real two-dimensional section with gain $g$ on the orthogonal direction. A zero response has no active part. A zero kernel with $\tau+\delta\lt g$ fails retention.

For testing from an estimate, certify the dimension at $\tau-\delta\ge0$ and the whole-cone cap at $\tau+\delta$, both on the estimate. A failure of dimension even at the larger cutoff or a bad vector at the smaller cutoff certifies rejection. Otherwise refine or report uncertainty. This follows from the two pointwise inclusions, so neither a subspace gap nor continuity of a chosen basis is required.

A gap **does** matter to a claim about the band itself. Singular gains move by at most $\delta$ by the same plane test in both directions. If the old low and high groups end at $s$ and start at $t$, with $s+\delta\le\tau\lt t-\delta$, the count is fixed. For an angle bound put $G=T^\ast T$ and $\widehat G=U^\ast U$. Compress the identity $G-\widehat G$ from the new low to the old high space. For their overlap map $X$ it gives $G_H X-X\widehat G_L=C$, with $\lVert C\rVert\le(2\lVert T\rVert+\delta)\delta$. Integrate $e^{-vG_H} C e^{v\widehat G_L}$ from zero to infinity. Differentiating the corresponding expression with $X$ in place of $C$ proves the integral is $X$, hence

```math
\lVert X\rVert\le\frac{(2\lVert T\rVert+\delta)\delta}{t^2-(s+\delta)^2}.
```

This bounds the sine of the largest angle. An expensive mode of gain $\tau$ can leave the band under an arbitrarily small increase. The scalar diagonal pair $(0,\tau)$ with the second coordinate expensive gives a jump of one in projector norm. Scaling a positive gain down to the threshold also shows why the kernel estimate cannot be uniform without a lower gain or another obstruction.

### What fixed pins forbid

**A margin even for a selected plane.** Suppose $l\gt N/2$ and the tested table is within $\epsilon$ of a symmetric completion with mixed block $I$. Every such plane satisfies

```math
a+b-R\le (a-b)(\tau+\epsilon).
```

There is no uniform gain hypothesis. A mixed-block error of norm $\epsilon$ alone costs the same radius on the stacked table, since the transpose has the same norm. Even with unrestricted pure blocks one may keep their actual symmetric values and pay just this mixed error.

Take two vectors $u,v$ of the plane, not both zero, with $p_v=\overline{Jp_u}$. This imposes $2N$ real linear conditions on $4l$ real parameters. Write $v=(z,w)$. Skewness gives

```math
p_v^T Jp_u-d_v^T Jd_u=2(z^T y-w^T x).
```

The real part of the left side is at least half the sum over both vectors of $\lVert p\rVert^2-\lVert d\rVert^2$, by Cauchy and $\lVert p_v\rVert=\lVert p_u\rVert$. That sum is at least $2(a+b-R)(\lVert u\rVert^2+\lVert v\rVert^2)/(a-b)$ by the cap. The right side equals $(z,-w)^T Mu-(x,-y)^T Mv$. Both pure blocks cancel by transpose symmetry. Its modulus is at most $(\tau+\epsilon)(\lVert u\rVert^2+\lVert v\rVert^2)$. This uses both rows, where eliminating a single row would charge an uncontrolled pure gain.

For $\epsilon=0$, $0\le s\le1$, $c^2+s^2=1$ and $c\ge0$, take $A=D=cI$ and select $y=-cx+sJx$. The two residuals are $sJx,-sJy$ and the loss per unit is $a+b-(a-b)s$. Thus the plane margin is sharp at $\tau=s$ with $N$ slots. For $c=3/5,s=4/5$ the low band is instead $y=-x$, of gain $2/5$ and loss $a+b$. At weights five and one a selected loss $14/5$ hides loss six.

**No full cheap band at any threshold.** Set $Q=P_+-P_-$ where $P_+=I-P_-$. Then $\langle u,Qu\rangle=\lVert p\rVert^2-\lVert u\rVert^2$. For identity pins,

```math
\mathop{\mathrm{tr}}\nolimits\bigl(Q(M^\ast M-\tau^2 I)\bigr)=0 .
```

Indeed $Q$ has off-diagonal blocks $-J,J$ and zero diagonal. The off-diagonal blocks of the Gram matrix are $A^\ast+D$ and $A+D^\ast$. Both are transpose symmetric, hence pair to zero with $J$ by transposing the trace.

If a band of dimension at least $N$ lies strictly below the midpoint, $p$ strictly expands it and maps it onto the whole port. For a nonzero high vector $v$, choose a low $u$ with $p_u=p_v$. Then

```math
4\lVert p_v\rVert^2\le 2\lVert u+v\rVert^2=2(\lVert u\rVert^2+\lVert v\rVert^2)
\lt 2(\lVert p_v\rVert^2+\lVert v\rVert^2).
```

Thus every high vector is strictly expensive. Sum the centered trace in a right singular basis. Low terms are nonpositive, high terms strictly negative, and at least one high mode exists. This contradicts zero. The proof tolerates ties and any product budget. It also works for another observation pair satisfying the same expansion bound and centered trace condition.

**Where the infimum goes.** With full retention the fixed-wire infimum is exactly $a+b$ for any finite $\tau$ and $k\ge N/2$. The same holds against a whole operator ball when $\epsilon\le\tau$. Use $A=tI,D=I/t$ for $t\gt0$. Rank is $N$, the kernel $y=-tx$ is neutral, and the positive gain is $t+1/t$. The angle estimate tends to the midpoint uniformly over the ball. At zero cutoff and zero error the midpoint is attained. At positive cutoff and $k\lt N$ it is **not attained**. A nonzero kernel vector has strict response slack, so must lie strictly on the cheap side at a passing midpoint cap. A neutral vector could be moved a little toward the expensive side. On the band we have weak expansion, hence weak contraction on its complement by the same argument. Now at least one kernel term in the centered trace is strictly negative. With $k\ge N$ and no error, $A=D=(1+\tau)I$ attains the midpoint since only $y=-x$ meets the cutoff.

### Which cone price is attainable?

For any unitary mixed table, every saving $k\lt N$ forces a nonzero kernel. For $0\le\tau\le\sqrt2$ every passing cap satisfies

```math
R\ge 2b+\tfrac12(a-b)\tau^2 .
```

Take a unit kernel vector $(x,y)$. Replace $x$ by $\zeta x$ and by $\bar\zeta x$ with $|\zeta|=1$, $|\zeta-1|=\tau$. The two response rows for the first test are $(1-\zeta)By$ and $(\zeta-1)B^T x$, so both tests have gain $\tau$. Their mean expensive mismatch squared is $\tau^2/2+\Re(\zeta)\lVert d\rVert^2$. The real part is nonnegative exactly in the stated range. This price persists even if the retained dimension is reduced.

**Signed synthesis.** Choose $B=J$, $A=D=I$. The first response is $Jd$, the second $d$. The kernel is the cheap graph and the gain on the expensive graph is two. Thus for any unit input

```math
E(u)=2b+\tfrac12(a-b)\lVert Mu\rVert^2.
```

The signed bank reaches the universal bound with $N/2$ products and full retention. Its band price is $2b$ for $\tau\lt2$. At any such positive threshold the whole cone costs more. Opposite cheap components can cancel on addition, leaving a purely expensive direction. For $\tau\ge\sqrt2$ the saving-budget infimum over unitary choices is the midpoint by the test at $\sqrt2$ and the escaping fixed family.

**Robust price on paper.** Take $0\le\epsilon\le\tau$ and $T=\tau+\epsilon$. The signed worst cap over the full error ball is $2b+(a-b)\min(T,2)^2/2$. It is minimax over all saving designs with unitary wiring for $T\le\sqrt2$. Indeed the original kernel still meets the response cutoff. Conversely any nominal unit test of gain $g\le T$ can be brought inside by subtracting the rank-one map taking that input to $(g-\tau)_+$ times its unit response and killing its orthogonal complement. No correction is needed at zero gain. Apply the phase lower test at $T$. For the signed design every gain from zero to two occurs by orthogonal mixing. A real symmetric extremizer in the replay uses a reflection instead of a rank-one map. These adversaries concern field errors, without an extra register restriction on the perturbation. If $\epsilon\gt\tau$, add $\epsilon$ to every singular value in a full SVD. No design retains even one direction against this ball.

**Intermediate adapters.** For the particular two-slot construction generalized to $N/2$ slots, $A=D=I$, $B=cI+sJ$, the kernel and its orthogonal complement again have gains zero and two. All kernel vectors make angle $\alpha$ with the cheap space, where $\sin^2\alpha=(1-s)/2$. This follows by substituting $y=-B^T x$. The angular upper bound is exact with $h=\min(1,T/2)$. Indeed the projection onto the cheap graph restricted to the kernel is a scaled isometry between equal dimensions. For a unit kernel vector $u$, its normalized cheap projection $v$ therefore projects back to $\cos\alpha$ times $u$. The perpendicular direction in their real plane is active. Rotate away from $v$ until the threshold or a purely expensive direction is reached. At $\alpha=0$ use any expensive unit vector. The same adversary realizes the inflated threshold. This calculation prices that particular assembly. The all-program lower test allows redesign of both pure blocks.

### What does reducing the retained dimension buy?

Assume fixed identity wiring, a cap below the midpoint and $\epsilon\le\tau$. For robust success the nominal kernel must pass, hence $4k\ge3N$ by the [exact upgrade test](#which-monitor-planes-can-a-bank-realize). When $T\lt(a+b-R)/(a-b)$, any $l\gt N/2$ fails even on the weaker selected-plane test for **every** response in the ball. At $l=N$ the nominal trace test already rules out robust success at every cutoff.

Here is a matching slot purchase for $1\le l\le m=N/2$ on an explicit positive interval. Use

```math
A=\begin{pmatrix}0&I\\I&L I\end{pmatrix},\qquad
D=\begin{pmatrix}L I&I\\I&0\end{pmatrix},\qquad L\gt0 .
```

Write $u_\pm=(x_1\pm y_2)/\sqrt2$, $v_\pm=(x_2\pm y_1)/\sqrt2$ using two groups per port. Directly adding and subtracting rows gives

```math
\lVert P_-u\rVert^2=\lVert u_+\rVert^2+\lVert v_-\rVert^2,\qquad
\lVert Mu\rVert^2=4\lVert v_+\rVert^2+\lVert 2u_++Lv_+\rVert^2+L^2\lVert v_-\rVert^2 .
```

Only $u_-$ is free in the kernel. Rank is $3m$, so buy $\lceil3m/2\rceil$ products. Minimizing over $v_+$ by completing the square gives

```math
\lVert Mu\rVert^2\ge G^2\lVert P_-u\rVert^2,\qquad
G^2=\min\{L^2,16/(4+L^2)\}.
```

Thus $T\le G\sqrt{\rho}$ suffices. Both constants are realized as ratios, by the pure $v_-$ mode or by $v_+=-2L u_+/(4+L^2)$ with $v_-=0$. For $L=3/2$ the first wins. Mix it with the free kernel to obtain every expensive mass through one. This gives the exact robust cap for this bank, $2b+2(a-b)\min(1,T^2/L^2)$. Within the two-correction family the best ratio certificate occurs at $L^2=2(\sqrt5-1)$. The phase lower bound still applies whenever this purchase saves a product. These are bounds on the general frontier. Optimal intermediate retention outside the matched slot interval remains open.

The old lift used only the correction on $A$ with coefficient one. For a real unit group vector $z$, take $(x_1,x_2,y_1,y_2)=(z,z,-z,-z)$. The squared response is one on input energy four and the loss per unit is $a+b$. Its exact kernel still costs $2b$. This is a failure of exact-kernel pricing on the original bank.

### The four-wire survey

Fix $N=4$, $a=5$, $b=1$, $R=3$, $\tau=1/2$. The unrestricted cheap plane costs two. For a known design allow $\epsilon=1/8$.

| Retained | Permission and slots | Decision before search |
| --- | --- | --- |
| 4 | Identity, two or three or more | Reject. Even the selected plane would require $3/4\le5/8$. |
| 4 | Signed turn, two | Pass. Worst loss $2+2(5/8)^2=89/32$. |
| 4 | Old $s=4/5$ adapter with unit pure blocks, two | Reject even without error. The angle $\arcsin(1/\sqrt{10})+\arcsin(1/4)$ exceeds $\arcsin(1/\sqrt8)$. |
| 2 | Original identity upgrade, three | Reject at nominal response by the mixture above. |
| 2 | Both corrections $3/2$, three | Reject at radius $1/8$. Pass if the radius is reduced to $1/64$, since $33/64\lt(3/2)/\sqrt8$. |

The last two rows are a different contract. Better measurement cannot fix a physical violation. If the radius is an uncertainty bound around an estimate of an unknown table, improved calibration can certify the redesigned bank. If the radius is a field drift allowance, the drift must actually be reduced.

**Testing an unknown program.** Promise at most three products before sampling. The true polar table is now the target. Use all singles and unordered pairs with repeats on eight pins. At every nonzero probe use nine common phases, enough for total degree at most eight. Reuse a single origin reading across phases. Take the [weight-two mean](#which-binary-monitor-should-we-buy) at each direction. Discrete orthogonality extracts the quadratic component even with affine and higher terms. Six phases would alias degree eight with two. A scalar error at most $\eta$ in complex modulus contributes at most $\eta$ to a mean. Polarization uses the pair minus both singles plus origin, so the entry error is at most $4\eta$, including repeats. Row Cauchy gives operator error at most $8\cdot4\eta$. This needs no independence. The conclusion concerns the quadratic interaction only.

With $\eta=1/512$ the survey costs radius $1/16$. Certify a pass when the estimate is within $1/16$ of the signed design. Certify a failure when it is within $1/16$ of **any** identity completion with symmetric pure blocks. For an entrywise symmetric estimate simply keep the observed pure blocks. Triangle inequalities give total radius $1/8$ in either case. Both exact centers always certify under the stated raw error. Outside these sufficient tests return inconclusive or refine. Allow any additional drift separately. Do not charge the same $1/8$ twice while using the same certificate.

**Accounts.** The common schedule uses $1+9(8+36)=397$ raw complex evaluations per candidate, at most 794 or 1191 product executions for two or three slots. The origin mean is zero when its reading is repeated. With precomputed normalized weights, 44 means cost 396 scalar multiplications and 352 additions, followed by at most 108 signed additions for 36 entries. An exact test of a distance $d$ to a reference checks positive semidefiniteness of $d^2 I-\Delta^\ast\Delta$ for their difference $\Delta$. Charge dense cubic arithmetic and quadratic storage in port width for this test and separately for congruence synthesis. Use rigorous enclosures or debit numerical error from the margin. No eigensolver timing claim is needed. The fixed monitor matrices are known. Measuring them afresh would cost eight complex readings per test direction plus a new error budget. For known polynomials no raw survey is necessary. Online charges follow the [same assembly account](#which-monitor-planes-can-a-bank-realize), including four routes and two signs for the turn. A physical dense pair rotation takes eight coefficient multiplications and four additions unless folded into the factors.

### A return spectrum that gives the wrong decision

The [conserved return](#a-return-map-and-a-common-plane) changes by similarity. The physical residual does not. With residual rows $f,g$ and invertible mixed block,

```math
y=B^{-1}(f-Ax),\qquad (I-R_B)x=B^{-T}(g-DB^{-1}f),
\qquad R_B=B^{-T}DB^{-1}A.
```

On the upper graph $f=0$ the physical residual is $\lVert B^T(I-R_B)x\rVert$ on input length $\sqrt{\lVert x\rVert^2+\lVert B^{-1}Ax\rVert^2}$. This is a direct rejection test if the direction is expensive. For a sufficient exclusion test take identity pins, $\lVert A\rVert\le c$, $\lVert D\rVert\le d$ and minimum singular gain $q$ of $I-DA$. Then $q\lVert x\rVert\le(1+d)\lVert Mu\rVert$ and $\lVert u\rVert\le\lVert Mu\rVert+(1+c)\lVert x\rVert$. Hence

```math
q\lVert u\rVert\le(q+(1+c)(1+d))\lVert Mu\rVert.
```

Eigenvalue distance can supply $q$ for a normal return. Even then elimination matters. At $A=tI,D=0$ the return is zero while the unit graph gain is $1/\sqrt{1+t^2}$.

**A second purchase.** Use two independent wire pairs, each with its own signed monitor. Keep the first pair signed as above. On the second require identity interaction and choose $A$ the negative exchange matrix and $D=\mathrm{diag}(-L,0)$, $L\gt0$. The return is a nonzero nilpotent shear with entry $L$ above the diagonal. All these returns are similar with eigenvalue distance one from unity. Both banks together cost three products by rank six, and retain two directions on the first pair. Fix weights five and one, cap three, threshold $1/16$ and field error $1/64$ on the **whole** system.

* At $L=1/10$ take $q=9/10$ by the reverse triangle inequality. The second block has gain at least $9/31$. The first controls its expensive projection with gain two. Summing squares bounds the total expensive mass by $((5/64)/(9/31))^2\lt1/8$. Buy this calibration.
* At $L=16$ the second pair alone has $x=(L,1)$ and $y=(1,L)$. The response length is one, the input length $\sqrt{2L^2+2}$ and the loss per unit $2+8L^2/(L^2+1)$. Even after adding $1/64$ the gain remains below $1/16$. Reject. The singular residual of $I-DA$ on $x$ has relative size $1/\sqrt{L^2+1}$.

No extra products are hidden in similarity. The two designs have the same mixed table and different pure blocks. Changing coefficients is a synthesis choice. The two cheap directions on the signed pair remain available under either perturbation. Unknown versions would use the same 397 readings and need tighter raw accuracy, for instance $\eta=1/4096$ for half of the new radius.

### Limits and remaining decisions

On a fixed bank the cone decreases to the kernel as the cutoff tends to zero. With exact retention this recovers the [earlier upgrade criterion](#which-monitor-planes-can-a-bank-realize) at zero. For a family retaining $l$ exact directions with common active gain $g$, the angular estimate bounds the increase in worst loss uniformly by $2(a-b)\arcsin h$ since squared sine is one-Lipschitz. Thus both infima and suprema commute with the limit. For robust retention take $\epsilon\le\tau$ as both vanish.

With fixed exact retention even the **infimum** needs no common gain. The exact price bounds below, and any fixed near-minimizer recovers its price as the cutoff shrinks. If only approximate retention is required, compactness alone need not protect the limiting kernel. For example take a direct sum of a zero cheap mode, a second cheap gain $t$, and an expensive gain $2t$, with $0\le t\le1$. Require two retained directions. At zero cutoff only $t=0$ qualifies and costs $2a$. At cutoff $\tau\le1$ take $t=\tau$. The band is cheap and the whole cone allows at most $1/4$ expensive mass, reached using the zero mode. This is a linear response counterexample to general limit exchange.

The shear family above shows failure of uniformity on actual programs even with constant nullity. Every exact kernel costs $2b$. For every positive cutoff the supremum over unbounded $L$ is $2a$, since the displayed adverse directions converge to purely expensive ones. This explains why no continuity estimate for a single optimizer can replace the all-bank obstructions.

## Can redesign replace tighter calibration?

**No at the four-wire purchase.** With identity pins, three products and two directions to retain, the cap must exceed $3.004$ for each passing design at $\tau=1/2$, $\epsilon=1/8$. The requested $3$ is below even the infimum. With the same hardware budget, reducing the radius to $1/64$ suffices for the two-correction design above. The obstruction uses the guard alone. Relinquishing one more direction does not repair it.

[Issue #456](https://github.com/barriecooper/computational-representation-theory/issues/456) · [Proof map and reader](../../../lean/statements/incidence.md#pricing-the-entire-cone) · [Independent replay](guard-check.py) · [Application to finite edits](#which-two-readings-protect-the-mixed-witness)

### What the adversary can reach

First choose the scalar program, including both pure blocks. On $N=2m$ complex wires per port its degree-two polar has the form

```math
M=\begin{pmatrix}A&I\\I&D\end{pmatrix},\qquad A^t=A,\quad D^t=D,\quad \mathrm{rank}\,M\le 2k.
```

The mixed table is prescribed. Each shared product contributes at most a symmetrized pair of first-order columns beyond inherited quadratic terms, even with arbitrary constants and higher terms. The [rank bridge](../../../lean/CRT/Algebraic/Observation/PureCaps.lean) also goes back by pairing squares over the complex numbers. All gains use the unweighted Hilbert norm on the installed coordinates.

For $0\le\epsilon\le\tau$, a common subspace of dimension $2N-\mathrm{rank} M$ survives every field perturbation of operator norm at most $\epsilon$, namely the kernel. Thus if this covers $\ell$, it remains exactly to guard the nominal cone at $T=\tau+\epsilon$. One inclusion is the triangle inequality. Conversely, given any nonzero $z$ in this cone and $T\gt 0$, take

```math
W=M-\frac{\epsilon}{T}(Mz)\frac{z^*}{\lVert z\rVert^2}.
```

The change costs at most $\epsilon$, and the field gain on this vector is at most $\tau$, including equality. At zero take $W=M$. A different field may serve each direction. The field need not be symmetric or realizable by the program. This direction of the argument needs no rank room. Without room one must also test retention. In fact for square tables the worst field raises every singular value by $\epsilon$ in a common SVD, extending the polar isometry across the zeros. The min-max principle and triangle inequality therefore require and suffice for at least $\ell$ nominal singular values at most $\tau-\epsilon$.

### One scalar for a fixed bank

For a Hermitian loss $H$ and gain square $G=M^{\ast}M$, put $f(z)=z^{\ast}(G-T^2I)z$, $h(z)=z^{\ast}(H-RI)z$. If some $f\lt 0$, the whole-cone test is equivalent to

```math
R I-H+\lambda(G-T^2 I)\succeq0\qquad\text{for some }\lambda\ge0.
```

This is the standard homogeneous S-lemma. Here is the two-vector proof used in Lean. Rescale a positive and a negative test to opposite equal magnitudes. Rotate their pair of columns until the first has zero constraint by continuity. Their sum of constraint values is invariant, so both are on the boundary. The sum of loss excesses is invariant too and hence nonpositive. Undoing the scaling gives $h(x)/f(x)\le h(y)/f(y)$ for every positive $x$ and negative $y$ in this sign convention. The supremum of the left ratios together with zero is bounded by each right ratio. Take it for the multiplier, using the original test at zero. The reverse implication is immediate. Real orthogonal mixing works on complex columns.

Consequently the worst unit loss equals the minimum over nonnegative $\lambda$ of the top eigenvalue of $H-\lambda(G-T^2I)$. A strict direction forces growth at infinity. This scalar convex minimization has an attained optimum, even at a tied cap. For a nonzero finite input space with $G-T^2 I$ positive definite the unit test is empty and every finite cap admits a multiplier. At the minimum squared gain, including zero for a singular bank, compress the loss to the bottom eigenspace. Its maximum is the infimum of the same dual expression. Indeed maximizing unit vectors as $\lambda$ tends to infinity have constraint tending to zero by bounded loss and the compressed lower bound. Every cluster point is in that eigenspace. At a sharp cap a finite multiplier exists exactly when every top vector of the compression is a full loss eigenvector there. Necessity follows from zero quadratic value for a positive semidefinite matrix. For sufficiency split off those eigenvectors. The remaining bottom block has strictly positive slack, and the complementary gain block is positive definite, so a large multiplier absorbs the cross term by the Schur complement. For $G=\mathrm{diag}(0,1)$, $T=0$ and all-ones loss, the price is one but the slack determinant is always $-1$. Bank synthesis still involves a quadratic gain and rank constraint. Neither averaging designs nor exchanging extrema is used.

### How a kernel can hide a response

For $a\gt b$ let $P$ project on the expensive graph, so that

```math
P(x,y)=\tfrac12(x+Jy,y-Jx),\qquad E=2b+2(a-b)\lVert Pz\rVert^2,\qquad \rho=\frac{R-2b}{2(a-b)}
```

on the unit sphere. Let $K$ be a nonzero kernel. For a unit active direction $v\perp K$ of gain $d\gt 0$, a unit $u\in K$, and active amplitude $0\le t\le\min(1,T/d)$, maximizing over relative phase gives precisely

```math
t^2\lVert Pv\rVert^2+(1-t^2)\lVert Pu\rVert^2+2t\sqrt{1-t^2}\,|\langle Pv,Pu\rangle|.
```

These tests exhaust the cone, including the pure kernel. The cross term can change the verdict. In the replay, take the two-correction bank with both corrections $3/2$, replacing the two off-diagonal ones in $A$ by $4/5$ and in $D$ by $5/4$. For $k_0=(5,0,0,-4)$ in the kernel and $v=(4,0,0,5)$, the two normalized vectors from $10k_0\pm3v$ have the same admissible gain but straddle $1/8$.

For $PK=0$ and $T\gt 0$ the exact requirement is $\lVert Pv\rVert^2\le\rho\max(1,d^2/T^2)$ for each such $v$ and $\rho\ge0$. The global ratio inequality with factor $\rho/T^2$ is necessary on $d\ge T$. It is equivalent throughout if the active minimum gain is at least $T$, or more generally if the stricter ratio also holds below $T$. At the sharp price this says exactly that the supremum of $\lVert Pv\rVert^2/d^2$ can be reached at $d\ge T$ (for a nonempty active sphere and positive supremum). A low-gain maximizer alone cannot be scaled **up** with kernel mass. For example at $T=1$, $G=\mathrm{diag}(0,1/1000,100)$ and $P=ww^{\ast}$ for $w=(0,1,\sqrt{99})/10$, the cap $1/8$ holds by $\lambda=1/20$, yet the second coordinate violates the ratio.

### A second test forced by the pins

Here the computational constraint enters. Regard the same space as real with inner product the real part of the complex one. Set $Fz=\overline{Mz}$, $S(x,y)=(x,-y)$ and $L(x,y)=(-\bar y,\bar x)$. Ordinary transpose symmetry makes $F$ self-adjoint. The two isometries satisfy

```math
S^2=I,\quad PS=S(I-P),\quad L^*=-L,\quad PL=LP,\quad FS=SF+2L.
```

The first four follow by substitution using the real orthogonal quarter turn. In the last, both pure terms cancel and the two identity blocks remain. The phase bound $2b+(a-b)T^2/2$ also applies to other isometric mixed blocks. It forgets this particular alignment with the monitor. The full-retention trace argument tests a whole spectral band. Here **one** kernel vector suffices and we test a second direction obtained from the dual inequality.

Suppose the guard passes at $T=5/8$, $\rho=251/2000$. A saved product gives a nonzero kernel and hence strict feasibility. The multiplier yields

```math
\lVert Py\rVert^2\le g\lVert Fy\rVert^2+s\lVert y\rVert^2,\quad g\ge0,\qquad s=\rho-25g/64.
```

Testing the kernel and its sign partner gives $s\ge0$ and $1\le4g+2s$ by addition. Round $g,s$ **up** to positive $G_0,H_0$ with $H_0\lt 1$. In the rest of this calculation abbreviate these two scalars by $G,H$. Choose $U,B\ge0$ with $U^2\ge G$ and $(1-H)B^2\ge H$. Normalize a kernel vector by its cheap part to write it as $p+q$ with $Pp=0$, $\lVert p\rVert=1$, $Pq=q$. This is possible since the kernel fraction is at most $H$, and then $\lVert q\rVert\le B$.

The expensive unit vector $Sp$ gives $\langle Sp,y\rangle^2\le G\lVert Fy\rVert^2+H\lVert y\rVert^2$. Solve $(GF^2+HI)y=Sp$, possible by strict positivity. Substitution gives $0\le\langle Sp,y\rangle\le1$. Set $x=GFy$, $e=Hy$, $X=\lVert x\rVert$, $Z=\lVert e\rVert$. Then

```math
Fx+e=Sp,\qquad HX^2+GZ^2\le GH,\qquad X\le U.
```

Write $A_0=\langle Lp,x\rangle$, $C=\langle Sp,e\rangle$. Pair $FS(p+q)=2L(p+q)$ with $x$, then expand $FSx=p-Se+2Lx$. This gives

```math
2A_0=1-C-\langle Sq,e\rangle-2\langle Lq,x\rangle,
```

```math
\lVert FSx\rVert^2=1+4X^2+Z^2-4A_0-2C-4\langle Se,Lx\rangle.
```

Since $Lp$ is cheap and unit, $A_0-1/4\le\lVert (I-P)x\rVert^2=\lVert PSx\rVert^2$ by completing a square. Apply the rounded guard to $Sx$ and eliminate $A_0$ **before** estimating $C$, leaving coefficient $1/2$ on $C$. Cauchy–Schwarz gives

```math
1/4+G\le(4G+H)X^2+GZ^2+(1+4G)BU+cZ,\qquad c=4GU+1/2+(1/2+2G)B.
```

Use the joint budget for $X^2$ and maximize $cZ-4G^2Z^2/H$. The necessary inequality becomes

```math
1/4+G\le(4G+H)G+(1+4G)BU+Hc^2/(16G^2).
```

Start at $g\ge(1-2\rho)/(4-50/64)$. Each row covers through its $G$ inclusive, starting at the preceding endpoint. The last exceeds $64\rho/25$.

| $1000G$ | $10000H$ | $1000U$ | $1000B$ |
| --- | --- | --- | --- |
| 247 | 357 | 498 | 193 |
| 265 | 291 | 516 | 174 |
| 286 | 220 | 536 | 150 |
| 312 | 138 | 560 | 119 |
| 322 | 37 | 568 | 61 |

In each row the left side exceeds the right by more than $0.00181$, checked by exact fractions. This contradicts the guard without assumptions on pure norms, multiplicities, phases, kernel tilt or a repeating design. Monotonicity excludes **all** $T\ge5/8$, $\rho\le251/2000$ for $k\lt N$. At weights five and one the earlier phase floor is $89/32$. The new floor on the infimum is $751/250$. Strict rejection at the latter cap alone does not prove a strict inequality for the infimum.

### What can be bought at half retention?

For $\ell=m$ and $k=\lceil3m/2\rceil$ the forced nullity is $m$ for even $m$ and $m-1$ for odd $m$. For odd $m$ a sufficient additional condition is rank at most $3m$, or use the singular-value test above. Rejection needs neither condition for $m\ge2$. When $m=1$ the budget saves nothing. Taking $A=D=cI$ with real $c\gt 1+T$ leaves the nominal cone empty on units, yet fails retention already at the nominal field. The saving proof does not decide the optimum in this exceptional case.

For every $m$ the [two corrections](#which-near-silent-directions-are-safe) have rank $3m$ and retain $m$. Let $d_{\ast}=2(\sqrt5-1)$ and choose $L=\sqrt{d_{\ast}}$. At $0\le\rho\le1$ this gives a pass whenever $T^2\le d_{\ast}\rho$, including equality. For the four-wire cap the achievable tolerance reaches $\sqrt{d_{\ast}/8}$ (about $0.556$), while $0.625$ is excluded. At $T=5/8$ the infimum of passing caps for the saving family is bounded by

```math
3.004\ \le\ \inf R\ \le\ 2+8(5/8)^2/d_{\ast} \quad\text{(about }3.264\text{ at the upper end)}.
```

The upper end is attained **within** the equal-correction family. Indeed for any $L\gt 0$ the ratio minimizer above has expensive fraction either one or $1/(1+4L^2/(4+L^2)^2)\ge4/5$. Its mixtures with the free kernel reach fraction $\min(4/5,T^2/G^2)$ where $G^2=\min(L^2,16/(4+L^2))\le d_{\ast}$. Thus whenever $T^2/d_{\ast}\le4/5$ the best price in this family is exactly $T^2/d_{\ast}$ in fraction units, by the matching upper certificate. This covers the benchmark. For $L=3/2$ the price in loss units is $61/18$. Sending $L$ either to zero or infinity fails at the target. The general lower proof also rules out escape by other unbounded completions. We do not identify the overall optimum or claim it is attained.

As a competing search, allow positive off-diagonal scales $c,1/c$ in $A,D$ and independent real corrections. The vector $(1,0,0,-c)$ remains in the kernel, so repeating gives legal rank at most $3m$. The [replay](guard-check.py) minimizes the top eigenvalue jointly over the three parameters and a multiplier from five seeds, with $0.1\le c\le10$ and $0\le g\le2$. The best observed fraction was about $0.15803$. One run went to corrections near $385$ and $0.008$ with fraction near $0.19531$. These local searches suggest no improvement and give no global bound. The exact rejection rests on the sign partner.

### Which two readings protect the mixed witness?

The [marked minimum network](witness-coefficient-tangents.md) already distinguishes the hidden $y^2$ coefficient and uses the diagnostic line $x=0$. Freeze the [prediction before search](https://github.com/barriecooper/computational-representation-theory/issues/456#issuecomment-8176508914). The mixed implementation computes $x(x+y)$ and $xy$, subtracts to return $x^2$ and also returns $xy$. Permit the first left factor to pick up $uy$ and the first affine readout to pick up $vy+w$. The second output is unchanged. These are three separately writable complex entries, measured with unit budget $|u|^2+|v|^2+|w|^2=1$. This is a specified calibration model on that representation. Changing the factor basis would change that budget.

The first-output error is exactly $u(xy+y^2)+vy+w$. On the diagnostic line the other two entries can mask curvature. Damage is the squared coefficient $|u|^2$, which also measures the mixed-coefficient error separately. It gives no uniform finite-input bound on an unbounded domain. For these edits the finite formula is exact because neither the other operand nor the register weight changes. Other slots can introduce higher interactions.

Use two first-output residuals at different nodes from $0,1,2$ with equal readout units. For nodes $i,j$ let $C$ have rows $(y^2,y,1)$ at those nodes. The response is their Euclidean length. The reference readings are known zeros. Allow a linear calibration error from the three coefficients to the two readings of operator norm at most $1/40$, and guard every observed gain at most $1/10$. Every field retains a complex line by dimension. The same rank-one argument works for rectangular maps, giving $T=1/8$. No raw survey is needed. If an additional additive error vector is bounded by $\eta$ on the unit tests, the sufficient nominal radius grows to $1/8+\eta$ by the triangle inequality. A fixed offset does not define a linear field or justify homogeneous rescaling.

**Buy 1 and 2.** At cap $1/8$ and multiplier two, the slack multiplied by 32 is

```math
3I+64C^*C-32\mathrm{diag}(1,0,0)=\begin{pmatrix}1059&576&320\\576&323&192\\320&192&131\end{pmatrix}.
```

Its leading minors are $1059,10281,11515$. Positive definiteness proves the guard for every phase and both nuisance terms. The endpoint rival misses $(1,-2,0)$ even without drift, giving fraction $1/5$ after normalization. Nodes 0 and 1 miss $(1,-1,0)$ with fraction $1/2$. The winning null line $(1,-3,2)$ gives only $1/14$. Testing that line alone would predict a pass even at cap $0.11$, incorrectly.

For an independent near-boundary check use $(1000000,-2486359,1193698)$ divided by its length. Its nominal gain is below $1/8$ and damage exceeds $0.1161859$. The field perturbation can bring it to the observed cone. At cap $0.116186$ and multiplier $1.53536$ the three leading slack minors are strictly positive by rational arithmetic. Thus the worst damage lies strictly between those two decimals. The scalar search and a top eigenvector suggested these numbers. The exact tests in [guard-check.py](guard-check.py) use the original evaluator, direction and determinants.

The access assumption matters. Both choices run the same two-product program twice per diagnostic, observe one complex scalar per run and compare two squared moduli added together to the squared cutoff for a unit test. That is four product executions if the marked network runs intact. The zero node could be cheaper under specialization, which is outside this comparison. Programming the three affine entries adds no shared products. Offline synthesis selects two nodes from three pairs. Analysis forms a three-column Gram matrix and checks a scalar certificate by three minors, with optional eigenvalue search for a tighter bound. Routine evaluation still uses two products. No calibration procedure, measurement of unknown slot norm, training or runtime advantage follows. The transfer changes a sensor decision under the stated access and drift assumptions. A field application would need independent evidence for those assumptions.

## Sources and scope

The [commission](https://github.com/barriecooper/computational-representation-theory/issues/331) credits the researcher's quantum $\mathfrak{sl}_2$ and $\mathfrak{sl}_3$ diagram work for the Yoneda approach. A Koszul comparison would additionally need a grading, a suitable degree-zero base, degree-one generators, quadratic relations and a proof of linear resolution exactness through the claimed degrees, including any terminal defect for almost-Koszulity. Splitting identities alone say nothing about that exactness.

Compare pinned Mathlib's [linear Yoneda](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Linear/Yoneda.lean), [ordinary density criterion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/KanExtension/DenseIff.lean) and [Karoubi construction](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Idempotents/Karoubi.lean). Our formulas give a finite sufficient test with an explicit inverse. For classical context see [Krause, Krull-Schmidt categories and projective covers, §§2–5](https://arxiv.org/pdf/1410.2822), as suggested in [#328](https://github.com/barriecooper/computational-representation-theory/issues/328#issuecomment-7801834259). Direct PDF access failed here. The deductions above are independent of that citation.
