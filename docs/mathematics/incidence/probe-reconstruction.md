# What do probes recover?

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

On an available finite biproduct $A$, take $r_j c_l$ equal to the identity on the diagonal and zero off it. Then $h_A$ is the sum of representables by the columns formula $f\mapsto(r_j f)_j$ with inverse $(u_j)\mapsto\sum c_j u_j$. Both commute with precomposition by associativity and distributivity. For $e^2=e$ the pointwise range equals $\{f:ef=f\}$ and precomposition preserves it. In coordinates the projector has entries $r_j e c_l$. For **resolved** $A,Y$, this image is naturally isomorphic to $h_Y$ iff there are $q:A\to Y$ and $s:Y\to A$ with $sq=e$, $qs=1_Y$. Indeed recover inclusion and projection through the proposed isomorphism, then use faithfulness on each source. The converse sends $f$ to $sf$ with inverse $u\mapsto qu$. With full Yoneda this tests every old candidate. With restricted probes an unresolved summand invisible to all probes can be added without changing a presheaf.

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

## Sources and scope

The [commission](https://github.com/barriecooper/computational-representation-theory/issues/331) credits the researcher's quantum $\mathfrak{sl}_2$ and $\mathfrak{sl}_3$ diagram work for the Yoneda approach. A Koszul comparison would additionally need a grading, a suitable degree-zero base, degree-one generators, quadratic relations and a proof of linear resolution exactness through the claimed degrees, including any terminal defect for almost-Koszulity. Splitting identities alone say nothing about that exactness.

Compare pinned Mathlib's [linear Yoneda](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Linear/Yoneda.lean), [ordinary density criterion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/KanExtension/DenseIff.lean) and [Karoubi construction](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Idempotents/Karoubi.lean). Our formulas give a finite sufficient test with an explicit inverse. For classical context see [Krause, Krull-Schmidt categories and projective covers, §§2–5](https://arxiv.org/pdf/1410.2822), as suggested in [#328](https://github.com/barriecooper/computational-representation-theory/issues/328#issuecomment-7801834259). Direct PDF access failed here. The deductions above are independent of that citation.
