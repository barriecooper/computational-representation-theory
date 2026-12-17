# Affine tables and the characteristic of the weights

The four even triples 000, 011, 101, 110 have three freely varying singleton marginals over the rationals once total mass is fixed. Over a field of characteristic two their three one-cell weights must sum to zero. The support and observations are identical. Only the arithmetic of the weights has changed.

[Checked statements](../../../lean/statements/incidence.md#affine-tables-and-parity-rows) · [Evidence](../../evidence/2026-12-17-affine-tables.md) · [Boolean hard support](boolean-moments.md)

## A common source for the tables

Choose an origin in a nonempty affine Boolean support. Write its points as translates by $h\in H$, where $H$ is a finite vector space over the **bit field** $\mathbb F_2$. Observation $i$ reads $y_i(h)=b_i+L_i h$ in a finite bit vector space $Y_i$. The **coefficient field** $k$ is independent of the bit field. Seek one signed vector $m:H\to k$ such that for every observation and cell

```math
t_i(z)=\sum_{h:y_i(h)=z}m(h).
```

This is the earlier finite-support `marginal` map. A zero total permits cancellations. Disconnected observations still share the same vector. With no observations the image has dimension zero. With $H=0$ and at least one observation the sole column has rank one. An empty bag reads the total. An inconsistent system admits no origin and has only the zero family, since the coefficient space on the empty set is zero.

## When two is invertible

For a bit-linear functional $a$ on $Y_i$ define the adjusted local coefficient and its frequency by

```math
c_{i,a}=(-1)^{a(b_i)}\sum_{z\in Y_i}(-1)^{a(z)}t_i(z),
\qquad q_{i,a}=a\circ L_i\in H^*.
```

**Image and rank.** Check $c_{i,a}=c_{j,d}$ whenever $q_{i,a}=q_{j,d}$, including comparisons within one observation. These are all the equations. The rank is the number of distinct $q_{i,a}$, counting zero once if anything is observed.

Substitute the marginal formula. The translation signs cancel and $c_{i,a}$ is the global unnormalized Walsh coefficient at $q_{i,a}$. Distinct bit-linear forms give distinct multiplicative characters because $1\ne-1$. Linear independence of characters and equality of the cardinalities of a finite vector space and its dual give bijective Walsh transforms. Lean uses this argument over $k$ without an inner product. Fill unobserved frequencies freely, for example by zero. Invert on $H$ and push forward. Local invertibility recovers the specified tables. Equivalently the classical inverse sums the same signs and divides by $|H|$, a power of two. Surjectivity onto the observed frequencies gives the count.

The proof constructs a supported vector even if $L_i$ is far from surjective. In particular every cell outside $b_i+\mathop{\mathrm{im}}\nolimits L_i$ must vanish. Redundant coordinates introduce additional comparisons within an observation. For coordinate bags on a subspace of a larger cube, extend local forms by zero. Two extensions restrict identically precisely when their difference annihilates $H$. Moving the origin by $h_0$ multiplies each adjusted coefficient by $(-1)^{q_{i,a}(h_0)}$, the same factor throughout its class. Hence the test is intrinsic.

## Squarefree coordinates in characteristic two

All sign characters now equal one. In any bit coordinates let $x_U=\prod_{j\in U}x_j$ with $x_\varnothing=1$. The local moment $z_{i,U}$ is the sum of the cell weights where all bits in $U$ are one. Upper-set summation is invertible by [finite triangular inversion](boolean-moments.md#why-closures-count-the-rank). The dual lower-set matrix evaluates squarefree polynomials on the cube. Its diagonal is one as well.

Expand the pulled-back products in coordinates of $H$,

```math
\prod_{j\in U}(b_{ij}+L_{ij}h)
 = \sum_D A_{i,U,D}\,x_D(h).
```

Here bit values embed by the prime field map $\mathbb F_2\to k$. Multiply monomials by union of their index sets. This implements $x_j^2=x_j$ and keeps lower terms, including constants. Lean defines the unique coefficient vector by inverse squarefree evaluation and proves the basis and multiplication rules. The general test works for arbitrary cube labellings and maps. The affine degree bound uses linear coordinates and characteristic two.

**Image and rank.** For every finitely supported coefficient family $\lambda$ require

```math
\sum_{i,U}\lambda_{i,U} A_{i,U,*}=0
\quad\Longrightarrow\quad
\sum_{i,U}\lambda_{i,U}z_{i,U}=0 .
```

The rank is the dimension over $k$ of the span of the expansion vectors. Indeed a consistent assignment of values defines a functional on that span. Extend it linearly to the whole polynomial space. Evaluation identifies this space with all functions on $H$, so the functional is integration against one coefficient vector. Invert the local moments. The checked proof uses the dual map and the annihilator of its kernel. Extension fields require no extra hypothesis.

A product of $d$ observed bits has degree at most $d$, since union adds at most the sum of the two set sizes. In $n$ global coordinates the resulting rank is at most $\sum_{j=0}^{\min(d,n)}\binom nj$ if every observation uses at most $d$ bits. This numerical bound follows by counting the basis elements. For a nonempty family of singleton observations the checked exact rank is

```math
1+\dim_k\mathop{\mathrm{span}}\nolimits_k\{h\mapsto L_i h\text{ embedded in }k\}.
```

The common mass removes the affine offsets. Every linear part vanishes at zero, so the constant direction contributes independently. On $(a,b,a+b)$ the parts span two directions and the rank is three. Away from characteristic two the three nonzero frequencies and zero give four. Reading any determining pair makes the observation injective on the four solutions, giving rank four over every field. These numerical specializations are paper deductions.

## Translation action

Translation by $u$ acts on a sign function of frequency $a$ by the scalar $(-1)^{a(u)}$. In characteristic two write $T_u$ for translation. Then $(T_u-1)^2=0$ because $T_u^2=1$. For a basis of $H$ these commuting differences generate the group algebra together with the identity. The resulting surjection from the commutative polynomial algebra on $n$ generators modulo their squares is an isomorphism by dimension $2^n$ on both sides. This is the classical modular explanation for the missing eigenbasis. The square-zero variables here are **operators**. Boolean coordinate functions instead satisfy $x^2=x$. No identification of filtrations or radical layers is needed or claimed in Lean.

## Ordered parity diagrams

Fix any family of ordered triples $p_i=(u_i,v_i,w_i)$ on a finite leaf set $V$, allowing repetitions. Use one ternary source consumer per triple and empty outputs. The target has two nullary leaves and four ternary consumers indexed by $(a,b)\in\mathbb F_2^2$, whose ordered operands are $(a,b,a+b)$. This uses all [ordered substitutions](probe-presentations.md).

Arity forces leaves to bits and consumers to consumers. The first two operand equations prescribe the consumer uniquely. The last equation imposes $x_{w_i}=x_{u_i}+x_{v_i}$. Conversely every vector in this linear solution space gives a substitution. `correspondence` proves the bijection in Lean. It uses no extra labels, and repeated positions are read literally.

Read every leaf row as a pair table via $a\mapsto(a,a)$ and every consumer row by its two-bit index. Check that decoding each table back to its vertex type returns the original row (`Shaped`). For leaves decoding uses the first bit. Shape and the table image test together ensure support, including the diagonal condition. No consumer is dropped. The read and write maps identify the row image with the complete marginal image and preserve rank. Both transform tests apply. In `moment_rows` the vanishing of the earlier [row cokernel class](port-rows.md#the-obstruction-after-recovery) is precisely shape plus the moment equations. Thus a failed relation gives a separating linear functional by subtracting the specified combination from zero. For example, in characteristic two the sum of the three leaf one-cell weights on any parity triple annihilates every solution column.

For nonempty $V$, write $f_v$ for the zero-one function reading leaf $v$ on the solution space. Over **every** field `exact_rank` identifies the row rank with

```math
\dim_k\mathop{\mathrm{span}}\nolimits_k
\left(\{1\}\cup\{f_v:v\in V\}\cup
       \{f_{u_i}f_{v_i}:i\in I\}\right).
```

The four moments of each two-bit gate table contribute precisely mass, its first two leaf functions and their product. A repeated leaf contributes only its own function beyond mass. In characteristic two, if the space has more than four solutions, `all_ones` proves that the coefficient vector one on **every substitution** maps to zero. At each row the linear map to two bits has a nonzero kernel translation. It pairs distinct points in each fibre. The choice of translation may depend on the row.

## The seven-line control

The following is a mathematical specialization of the checked family results to the [commission’s Fano configuration](https://github.com/barriecooper/computational-representation-theory/issues/339). Label points by their nonzero three-bit words, with 1, 2 and 4 the basis. Use triples $(1,2,3),(1,4,5),(1,6,7),(2,4,6),(2,5,7),(3,4,7),(3,5,6)$. Each third label is the bitwise sum of the first two.

Put $a=x_1,b=x_2,c=x_4$. The first, second and fourth equations give $x_3=a+b$, $x_5=a+c$, $x_6=b+c$. The third gives $x_7=a+b+c$. These expressions satisfy all seven equations by linearity. Hence the eight substitutions are exactly evaluations of linear functionals on the seven points.

| Coefficients | Directions seen with all fourteen rows retained | Rank |
| --- | --- | --- |
| Two invertible | Zero and all seven nonzero frequencies already occur on leaves | 8 |
| Characteristic two | $1,a,b,c,ab,ac,bc$ | 7 |

In the second line the three products come from the first, second and fourth consumers. These seven functions are independent by squarefree evaluation. Every other consumer product has degree at most two, so the cubic is missing. The all-ones coefficient vector spans the resulting one-dimensional kernel. In particular the rank loss persists with the complete consumer tables.

## A quadratic consequence for all such diagrams

**Paper deduction.** In characteristic two the leaf forms span the full dual of the solution space over the bit field. Indeed each functional extends from this subspace to the ambient leaf space by extending a basis. They therefore span all linear coordinates over $k$ after scalar extension. For solution dimension $n$ and nonempty leaves the exact rank above becomes

```math
1+n+\dim_k\mathop{\mathrm{span}}\nolimits_k\{f_{u_i}\wedge f_{v_i}\mid i\in I\}.
```

To see this, quotient the squarefree functions of degree at most two by those of degree at most one. In coordinates the product of linear forms with coefficients $a_j,b_j$ has cross coefficients $a_j b_l+a_l b_j$ for $j<l$. These are precisely the exterior coordinates in characteristic two. Diagonal terms $a_j b_j x_j$ land in the already available linear span. Independence of the squarefree basis identifies the quotient with the exterior square. This counts observed quadratic directions. It does not optimize a sequential computation.

## Scope and next question

[Tree gluing](port-rows.md) uses a running-intersection structure and support pruning. [Majority](boolean-moments.md) uses the complete Boolean solution family and its implications. Affine recovery uses an origin, a translation parametrization and the observation maps. On common domains the tests describe the same marginal image because each is necessary and sufficient. The parity example leaves the majority setting. The seven-line incidence also lacks a join tree on leaf triples, since every two lines meet once and the three lines through each point would require two distinct tree edges per point.

The span of pullbacks is a linear observation. A single substitution, an implementation and a resource bound still need separate witnesses. No probability extension, inference algorithm or gate saving follows. A proposed next question is whether the same degree-by-degree count extends to gates reading three independent bits, where cancellation of cubic terms can leave quadratic terms outside the observed quadratic span. First syzygies, general residue data, graded exactness and [second-order repair](repair-budget.md) remain separate.
