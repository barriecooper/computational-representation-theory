# Uniform preparation and transport for independent reciprocal pairs

[Topic overview](README.md)

[Issue #90](https://github.com/barriecooper/computational-representation-theory/issues/90) · [PR #83 degree profiles](admissible-block-coarsenings.md) · [PR #87 contractions](presentation-contraction-composition.md) · [PR #89 budget model](witnessed-presentation-equivalence.md)

## M1. Ordered presentations and comparison domain

Let $K$ be any unital commutative ring, $A=K[x]$, and use the boundary
slot $x$ as the clock. For $i=1,\ldots,n$ use internal slots $(u_i,v_i)$
and residual rows $(u_i-x-v_i^2,v_i-u_i^2)$ in that order. Write $y$ for
the list of pair slots, $F$ for the list of pair rows, and $J=D_yF$.
Its independent diagonal blocks are
$J_i=(1,-2v_i;-2u_i,1)$ with $\delta_i=1-4u_iv_i$.
The reading here is the ordered list $y$, so all its coordinate
projections are preserved on solutions. The relative Jacobian fixes the
clock and varies all internal slots. The reading is an observable, so
there are no reading-value rows in this complex.

Take an ordered partition $\mathcal G=(G_1,\ldots,G_m)$ of the pair
indices, with each list in increasing order, the groups ordered by their
least elements, and $1\le |G_j|\le h$ for $h\ge1$. Put
$P_j=\prod_{i\in G_j}\delta_i$, $`C_i=\prod_{\ell\in G_j\setminus\{i\}}\delta_\ell`$
for $i\in G_j$, and $P=\prod_i\delta_i=\prod_jP_j$.
Both presentations keep the original pair order and append their
reciprocal slots and reciprocal rows in pair or group order, respectively.
The singleton presentation $S$ has slots $r_i$ and rows $e_i=\delta_i r_i-1$.
The grouped presentation $G$ has slots $s_j$ and rows $g_j=P_j s_j-1$.
The common determinant-unit open has ambient coordinate ring
$A[y,P^{-1}]$ and carries the residual $F$. The coefficient ring is
still $A=K[x]$ and the relative derivatives on this open vary $y$. In any commutative $A$-algebra $B$, $P$
is a unit at $y$ exactly when every $P_j$ is a unit, equivalently when every
$\delta_i$ is a unit. Multiplying the inverse of a product by the
complementary factors gives the inverse of an individual factor. The
same argument gives the corresponding equality of principal opens before
evaluation. The consistent locus adds $F=0$ to the unit condition and
requires the reciprocal rows to vanish at the lifted points.

For $n=0$ use the empty partition, $P=1$, the empty reading and no
reciprocal slots. Empty products are $1$. An optional empty group would have
$P_j=1$, constant solution $s_j=1$, a pivot $1$ and a zero graph derivative.
It can be appended separately by a unit graph step with no charged
arithmetic beyond any explicit residual subtraction $s_j-1$. The bounds below
use partitions with nonempty groups.

## M2. Polynomial reconstruction and the based comparison

Over every $A$-algebra the formulas

```math
a_j(r)=\prod_{i\in G_j}r_i,\qquad b_i(y,s)=s_j C_i
```

send consistent points to consistent points, leaving $y$ unchanged.
In fact $P_j a_j=\prod_{i\in G_j}(1+e_i)$ and
$\delta_i b_i=1+g_j$. If $e=0$, substituting $s=a(r)$ gives
$`b_i=r_i\prod_{\ell\ne i,\,\ell\in G_j}(1+e_\ell)=r_i`$.
If $g=0$, substituting $r=b(y,s)$ gives
$a_j=s_j(P_js_j)^{|G_j|-1}=s_j$. The maps and these identities commute
with every algebra map.

Here is also a polynomial certificate on the overlap with both sets of
slots. Put $T_j=\prod_{i\in G_j}(1+e_i)-1$. In the specified order,
$`T_j=\sum_i e_i\prod_{\ell<i,\,\ell\in G_j}(1+e_\ell)`$.
Then $g_j=P_j(s_j-a_j)+T_j$ and $s_j-a_j=a_j g_j-s_j T_j$.
Also $e_i=\delta_i(r_i-b_i)+g_j$ and
$r_i-b_i=b_i e_i-r_i g_j$. Thus $(F,e,s-a)$, $(F,e,g)$ and
$(F,g,r-b)$ generate the same ideal. For a row-isomorphism certificate
use the common open. The first change of rows is triangular up to
permutation, with diagonal pivot $P_j$ on the new rows and the above
telescoping coefficients off the diagonal. The other change adds or
subtracts $g_j$ and scales by the unit $\delta_i$. Their inverses use
$P_j^{-1}$ and $\delta_i^{-1}$. Ideal equality alone would not supply
these invertible matrices on the full ambient polynomial ring.

For the scheduled based witness use the shorter route through the
common open with residual $F$. Write $Q_i=\delta_i^{-1}$ and
$S_j=P_j^{-1}$ there. The singleton rows are the normalized graph
rows $r_i-Q_i$ multiplied by $\delta_i$. The grouped rows are
$s_j-S_j$ multiplied by $P_j$. In either case this is an append
followed by an invertible row change over the open. The graph depends
on $y$ over the fixed boundary, so the local derivatives below include
the derivative of the inverse in the localized coordinate ring.

At compatible points in $B$, denote either endpoint by $E$. Let $L_E$
be its diagonal pivot on the reciprocal rows and $D_E$ the derivative
of its inverse graph, so
```math
D_S w=(-Q_i^2\,d\delta_i(w_i))_i,\qquad
D_G w=(-S_j^2\sum_{i\in G_j}C_i\,d\delta_i(w_i))_j.
```
The differential is $d_E(w,z)=(Jw,L_E(z-D_Ew))$. In the notation of
PR #87 the projection $p_E$ selects the pair slots or pair rows in
either degree. Its section $i_E$ is $(w,D_Ew)$ in degree zero and
$(f,0)$ in degree one. The contraction is
$H_E(f,t)=(0,L_E^{-1}t)$. In degree zero $H_Ed_E$ gives
$(0,z-D_Ew)$ and in degree one $d_EH_E$ gives $(0,t)$. Together
with $p_Ei_E=1$ and the displayed differential, these verify the
chain, split and homotopy equations.

The endpoint chain maps are $i_Gp_S$ and $i_Sp_G$ and the endpoint
homotopies are $H_S,H_G$, since both $p_Ei_E$ are identities.
To realize the degree-zero maps by polynomial representatives over $A$
as required by PR #89, keep $y$ and replace $a,b$ by

```math
\widehat a_j=a_j\Bigl(1-\sum_{i\in G_j}e_i\Bigr),\qquad
\widehat b_i=b_i(1-g_j)\quad(i\in G_j).
```

The corrections vanish on the respective solution functors. For an
arbitrary source direction $(w,z)$, differentiating $a_j$ at
consistency gives
```math
(D_Gw)_j+\sum_{i\in G_j}\Bigl(\prod_{\ell\in G_j\setminus\{i\}}Q_\ell\Bigr)
  (z_i-(D_Sw)_i).
```
Indeed $a_j$ restricted to the inverse graph equals $S_j$, and its
partial derivative in $r_i$ is the displayed complementary product.
At consistency $de_i=\delta_i(z_i-(D_Sw)_i)$ and
$`a_j\delta_i=\prod_{\ell\in G_j\setminus\{i\}}Q_\ell`$.
The derivative of the correction subtracts exactly the sum. In the
reverse direction $b_i$ restricted to the inverse graph equals $Q_i$.
On a grouped direction $(w,z)$ its derivative is
$(D_Sw)_i+C_i(z_j-(D_Gw)_j)$. Since
$dg_j=P_j(z_j-(D_Gw)_j)$ and $b_iP_j=C_i$ at consistency, the
correction subtracts the extra term. Thus $D\widehat a=i_G^0p_S^0$
and $D\widehat b=i_S^0p_G^0$ at the chosen points on the entire
degree-zero modules.

In degree one the chain maps select pair rows and append zero on
the target reciprocal rows. These are evaluated maps. In the ambient
polynomial rings the pullbacks of the target reciprocal rows under
the corrected representatives belong to the squares of the source
reciprocal ideals. For $\widehat a$ the pullback is
$\prod_{i\in G_j}(1+e_i)(1-\sum_{i\in G_j}e_i)-1$, whose constant
and linear terms in the $e_i$ vanish. For $\widehat b$ it is
$(1+g_j)(1-g_j)-1=-g_j^2$. Taking one source reciprocal residual out
of each term gives residual certificates with coefficients vanishing
on consistency. The pair rows are unchanged. Evaluating those
certificates therefore gives the chosen row maps. All these evaluated
identities survive base change out of $B$. The endpoint free ranks in
each degree are $2n+n$ and $2n+m$. The base blocks $J_i$ are invertible
and the reciprocal pivots are
units on the comparison locus. Thus the evaluated differentials are
invertible and the differential rank changes by $m-n$ over every
residue field.

For a nonunit control take $B=\mathbb R$, $u_1=4^{-1/3}$,
$v_1=u_1^2$, and $x=3u_1/4$. Then $u_1^3=1/4$, $F=0$ and $\delta_1=0$. There is no consistent lift, no admissible
division by the group product containing this pair and no reciprocal
Schur inverse there. Padding with pairs is unnecessary for the control:
for every $n>0$ and any partition one can repeat this pair at the same
boundary. The polynomial ambient fields still evaluate there.

## M3. Arithmetic schedules and live values

Count triples $(A,M,D)$ for additions/subtractions, multiplications
(including scalar multiplications), and admissible inversions. Constants,
unary negation, assignments and copies are free. Unit inversions are a
primitive only for the generated-input variants, under the promise
$P\in B^\times$. Over a general ring this is an arithmetic interface
with a unit-inverse oracle. No unit testing, solving $F=0$ or computing
an inverse from a concrete ring encoding is included.

### Products, reconstruction and generation

For a group of size $k\ge2$, compute prefixes and suffixes through
length $k-1$ using $2(k-2)$ multiplications, then form the $k-2$
interior complements using one multiplication each. The endpoint
complements are copies. Complete the total product with one
multiplication. This costs $3k-5$ multiplications. At $k=1$ use the
input and the constant complement $1$. Define
$L=\sum_{j: |G_j|\ge2}(3|G_j|-5)$ and let $b$ be the number of indices
in nonsingleton groups. Computing only the complements costs
$L$ minus the number of nonsingleton groups. Computing only group
totals costs $n-m$ multiplications.

| Task | Starting wires | Triple |
| --- | --- | --- |
| All single determinants | Pair coordinates | $(n,2n,0)$ via $uv,4uv,1-4uv$ |
| Group totals and complements | Single determinants | $(0,L,0)$ |
| $r\mapsto s$ | Singleton reciprocals | $(0,n-m,0)$ |
| $s\mapsto r$ | Group reciprocals and complements | $(0,b,0)$, copy on singleton groups |
| Generate both endpoints globally | Single determinants, $n>0$ | $(0,3(n-1)+n-m,1)$ |
| Generate both endpoints by group | Single determinants, $m>0$ | $(0,3(n-m),m)$ |

For global generation build prefixes of $\delta_1,\ldots,\delta_n$ at
cost $n-1$, invert the full product once, then walk backwards. Given
the inverse of a prefix of length $i$, multiplication by the prefix
of length $i-1$ gives $Q_i$, and multiplication by $\delta_i$ updates
the running inverse for the shorter prefix. This takes $2(n-1)$
multiplications. Form $s$ as products of $Q_i$. For generation by group,
run the same method within each group and keep the inverted total as
$s_j$. Empty inputs use no divisions. Supplied endpoint reciprocals
require zero divisions for either conversion. On consistent inputs the
corrected representatives use the table's reconstruction schedules.
For ambient polynomial evaluation of $\widehat a$, given single
determinants, add $(2n,n+m,0)$ to the forward schedule for the $e_i$,
group sums, subtractions from one and final products. For $\widehat b$,
given group totals and complements, first replace each $s_j$ by
$s_j(1-g_j)$, at $(2m,2m,0)$ above the reverse schedule. Both
corrected schedules are linear. Generating only the
group reciprocals, if desired, can batch-invert the group totals at cost
$(0,n-m+3(m-1),1)$ from the single determinants for $m>0$.
These alternatives include the admissible input unit condition even
when the base residuals are omitted.

### Evaluations and preparation

Use $a_i=2u_i$, $b_i'=2v_i$, $\alpha_i=-4v_i$,
$\beta_i=-4u_i$, so $d\delta_i(w_i)=\alpha_i w_{u_i}+\beta_i w_{v_i}$.
Preparing these four arrays costs $(0,4n,0)$. Prepare both endpoint
graph derivatives as two weights per pair. At $S$, square $Q_i$ and
multiply $-Q_i^2$ into each partial, for $(0,3n,0)$. At $G$, square
each $S_j$ once, multiply its negative square by $C_i$ for each $i$,
then scale the two partials, for $(0,m+3n,0)$. These counts execute the
stated gates even for $C_i=1$ in the grouped derivative schedule.
The row change and its inverse use diagonal entries already on the
determinant and reciprocal wires. Preparation of both witnesses from
a supplied endpoint uses determinant and product evaluation, one
conversion, the four arrays and these two graph derivative schedules.
Preparation from bare pair coordinates instead uses a generation
schedule in place of conversion. Pull the original reading and residual
rows through by selection.

| Task | Triple with indicated wires prepared |
| --- | --- |
| Base residual and reading | $(4n,2n,0)$, reading by selection |
| Full residual and reading, $p$ reciprocal rows at either endpoint | $(4n+p,2n+p,0)$ with pivot entries prepared |
| Apply $J$ | $(2n,2n,0)$ with $a_i,b_i'$ |
| Apply $D_S$ or $D_G$ | $(n,2n,0)$ or $(2n-m,2n,0)$ |
| Apply $d_S$ or $d_G$ | $(4n,5n,0)$ or $(4n,4n+m,0)$ |
| Either based chain map in degree zero | Cost of the target $D_E$ |
| Either based chain map in degree one | $(0,0,0)$ |
| Apply each row change or inverse at an endpoint with $p$ reciprocal rows | $(0,p,0)$ |
| Apply the source or target homotopy | $(0,n,0)$ or $(0,m,0)$ |

The two terms per pair in a graph derivative at $G$ are summed per
group with $2|G_j|-1$ additions. The full differential applies $J$ and
$D_E$, subtracts each graph output from the corresponding reciprocal
variation and scales by $L_E$. Consequently the chain-map commutation
can be scheduled in either order by concatenating the corresponding
entries. If a differential application is assembled from the opposite
endpoint, $d_E=i_E^1d_{\mathrm{base}}p_E^0+d_EH_Ed_E$, with the
second term computable directly as $(0,L_E(z-D_Ew))$. This term
carries the reciprocal variation that the based chain maps discard.
For clarity the row-map counts are for the scheduled normalized graph
route. The overlap row changes provide an alternative certificate.

The actual degree-zero derivatives of the two reconstruction maps
also admit linear arithmetic. For $Da$ use $r$ complements computed
by the product schedule at cost at most $L$, then form each weighted
sum with $(n-m,n,0)$ on prepared complements. For $Db$, within each
group differentiate the same prefix/suffix instructions, assigning one
tangent per wire, with $(1,2,0)$ added per product instruction by the
product rule. Supply the $d\delta$ directions at $(n,2n,0)$ and
differentiate the final products $s_j C_i$ by the same rule at
nonsingleton groups. Singleton reconstructions and their derivatives
copy. These schedules may evaluate at ambient inputs. The based
witness above uses compatible points.

### Ambient fields

The singleton ambient field gives pair velocities $(r_i,a_i r_i)$
and reciprocal velocity $-r_i^2(\alpha_i+\beta_i a_i)r_i$.
At $G$ let $q_i=s_j C_i$. Its pair velocities are $(q_i,a_i q_i)$
and the group velocity is
$-s_j^2\sum_{i\in G_j}C_i(\alpha_i+\beta_i a_i)q_i$.
The clock velocity is $1$. These follow from the block adjugate and
the product rule without division. On consistency, all pair velocities
are the same and the inverse graph derivatives supply the two
equivalent lifted velocities. For example the $s_j$ component of the
derivative of $a$ is the product rule for the inverse of $P_j$ along
that common velocity. Ambient conjugacy can fail even at $F=0$ and
unit determinants: over $\mathbb Q$ with two pairs at the origin and
$(r_1,r_2)=(2,3)$, the forward comparison gives $s=6$. The $u_1$
velocities before and after comparison are $2$ and $6$.

After preparing the four arrays, singleton field evaluation costs
$(n,5n,0)$ via $a_i r_i$, the sum $\alpha_i+\beta_i a_i$, and the
three multiplications in its cubic update. For the group field use
the supplied complements, reconstruct $q$ with $b$ multiplications,
form the second velocity, the sum $\alpha_i+\beta_i a_i$, and two
more products per pair for the weighted summand. The group sums use
$n-m$ additions and squaring and scaling use two multiplications
per group. The total is $(2n-m,b+4n+2m,0)$, counting the explicit
multiplication by the complement in each summand. Standalone
evaluation also pays for the called preparation, with no generation
unless the task includes choosing consistent reciprocal inputs.
The full residual and these ambient evaluation schedules use the
supplied reciprocal slots as given. The evaluated graph derivative
and contraction preparation require reciprocal consistency.

### Encoding, width and reuse

An explicit structural encoding gives $n,h$ in a header (cap $h$ at
$n$ for storage if $n>0$), the ordered index list for each group
with delimiters, and fixed layouts for boundary, pair, reciprocal,
residual, reading and directional slots. For $n>0$ the group lists
contain $n$ indices and at most $n$ delimiters. A header and binary
indices for the listed data use $O(1+n\log(n+2))$ structural bits
with capped $h$. Each base pair has a constant-size template in
the stated gate basis. Each compiled circuit above has $O(1+n)$
instructions, input and output slots with bounded arities, hence an
explicit list of gate and operand addresses uses
$O(1+n\log(n+2))$ structural bits. Runtime values in $B$ are supplied
in those slots, including the clock and any direction or residual vector.
Their encodings, when relevant, are additional. The only fixed ring
constants used are small integers interpreted through $\mathbb Z\to B$.
The unit promise is semantic and has no charged certificate-search step.

Standalone preparation, transport and evaluation can keep all
intermediate arrays and input/output vectors live using $O(1+n)$ ring
slots, including the global inversion prefixes. For repeated
applications at the same point, store $O(1+n)$ prepared values and
pay the application costs only per vector or evaluation. For $N$
applications the total is the preparation plus the sum of those
costs. Moving the point generally requires new preparation.

For a single group-major pass with point data and vector entries
available by group and outputs either indexed by pair/group or consumed
in group order, do the same schedules group by group, emit and release
each group. Excluding read-only descriptors, external input and
already emitted output, the working width is $O(1+h)$ ring slots and
$O(1+h)$ index words. Arbitrary group order within the pair stream
or the demand for a materialized pair-ordered output can require
$O(1+n)$ input or output storage for this implementation. Generated
inverses in this group pass use up to $m$ inversions. The stated
one-inversion schedule uses a global prefix buffer and a backward pass.
No one-pass, one-inversion, $O(h)$ width claim enters the bound.
Streaming repeated right-hand sides either keeps preparation or uses
an interface that can deliver those right-hand sides group by group
while the group preparation is live.

## M4. Uniform two-sided bound and profiles

For every $0\le n$, $h\ge1$ and supplied partition, the two directions
admit explicit schedules for nonlinear comparison, graph and row
preparation, both components of the chain maps, endpoint differential
applications and both homotopies. Residual, reading and ambient field
evaluation have the separate linear schedules above. The sum for one
invocation of each named task is $O(1+n)$ additions and multiplications
for either starting endpoint, since $m,b\le n$, $L\le3n$ and the
number of phases is fixed. Division costs zero from a supplied
consistent lift and at most one with global generation from bare unit
data, or up to $m$ with the groupwise schedule. These bounds hold
for variable $h$ including full grouping. Fixed $h$ makes the stated
groupwise working width constant, while the global width and total
slot lengths are linear. This is a bound for preparing a chosen
partition, with no enumeration over partitions.

In the explicit endpoint descriptions let $N_S,N_G$ denote the
respective starting sizes in words, including their $2n$ ordered pair
slots and the partition descriptor, which may be streamed. The singleton
endpoint needs the chosen partition as an additional input. In either direction
$n=O(N_E)$ and the compiled comparison uses $O(1+N_E)$ words and
arithmetic, or $O(1+N_E\log(N_E+2))$ bits for addressed structural data.
If starting size is measured in explicit structural bits, it is at
least $2n$, giving linear arithmetic and at most quasilinear additional
structural bits in that size. With fixed-width address fields on both
input and compiled descriptions, both have the same $O(1+n)$ word
bound and the addressed bits are $O(1+n\log(n+2))$. A compressed input
containing only a binary $n$ does not satisfy the explicit size
hypothesis. Arithmetic counts impose no bit bound on values in $B$.

For six pairs the following counts are multiplications, with the
exception of the dimension and degree columns. The inverse generation
column starts with supplied determinants and also uses one division.
Full-witness preparation, starting with either supplied endpoint,
adds the single determinant schedule, all four arrays, the two
graph derivative preparations and the relevant conversion to the
product work displayed in the table.

| Group sizes | Raw dimension | Raw degree over $\mathbb Q$ | Totals and complements | $r\to s$ | $s\to r$ with complements | Global generation |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| $1,1,1,1,1,1$ | 19 | 5 | 0 | 0 | 0 | 15 |
| $2,2,2$ | 16 | 9 | 3 | 3 | 6 | 18 |
| $3,3$ | 15 | 13 | 8 | 4 | 6 | 19 |
| $6$ | 14 | 25 | 13 | 5 | 6 | 20 |

For $2,2,2$, prepare both witnesses starting with the grouped lift:
$6$ subtractions for determinants and
$12+3+6+24+18+21=84$ multiplications. Apply the forward degree-zero
map at $(9,12,0)$, the reverse at $(6,12,0)$ and the two endpoint
homotopies at $(0,6,0)$ and $(0,3,0)$. A degree-one map selects rows.
The two standalone differential applications after this preparation
cost $(24,30,0)$ and $(24,27,0)$. These are counts for the displayed
schedules, which allow further sharing or removal of identity gates.
In particular when the endpoints coincide one could choose identity
maps and zero homotopies instead of the witness factored through the
common open. The characteristic-zero degree column uses the reviewed
$4\max_j|G_j|+1$ formula. It measures the ambient polynomials, and
specialization can lower it. The table makes no claim of circuit
optimality or an unrestricted dimension–degree frontier.

## M5. Literature and theorem readiness

Montgomery's *Speeding the Pollard and elliptic curve methods of
factorization*, §10.3.1, is the source for replacing two inversions
by one inversion and three multiplications. In §3.3 of *ECC2K-130 on
Cell CPUs*, Bos, Kleinjung, Niederhagen and Schwabe use one inversion
and $3(k-1)$ multiplications for a batch of $k$ in a binary field. Here the same arithmetic
uses a promised unit locus in any commutative coefficient algebra.
Product sharing
for group totals, complements and graph derivatives also pays for
explicit row and direction interfaces. Baur and Strassen's Theorem 1
bounds a shared program for a scalar rational function and its first
partials over an infinite field, in a nonscalar cost model. Here the
product rule acts on specified shared wires, scalar arithmetic is
charged, and the result includes evaluation and preparation of specific
rectangular maps over commutative rings. Baur–Strassen also count
additions and scalar multiplications in Theorem 2, still for a
scalar function and its partials over a field. Direct shell PDF
retrieval returned HTTP 403. The web index supplied the
Baur–Strassen text and the batched implementation passage, which
also identifies the section of Montgomery's original paper.
[Montgomery, original reference](https://doi.org/10.1090/S0025-5718-1987-0866113-7) · [Bos, Kleinjung, Niederhagen and Schwabe, §3.3](https://eprint.iacr.org/2010/077.pdf#page=6) · [Baur–Strassen, primary text](https://web.vu.lt/mif/s.jukna/tropical/Baur-Strassen.pdf)

The researcher accepted the reviewed independent-pair theorem with
the given fixed boundary, explicit partition, determinant-unit
promise and ring-operation model. The exact pointwise contraction
exhibits the required witness and the proof supplies its programs
uniformly. Extending it to coupled SCCs would require bounding
cross-block derivative and Schur work in the chosen sparse encoding,
including pivot admissibility and fill. No such extension is used
here. The unsuccessful ambient-conjugacy and nonunit controls
delimit the two loci on which the results apply. The accepted arguments are prose using PR #87's verified block identities.
[Re-review](https://github.com/barriecooper/computational-representation-theory/pull/91#issuecomment-7348801619) · [Acceptance](https://github.com/barriecooper/computational-representation-theory/issues/90#issuecomment-7348945915)
[Transformations reading path](README.md)
