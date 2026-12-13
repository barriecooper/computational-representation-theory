# Regular pencils and sharp approximation

The [resource model](observable-geometry-and-resources.md) distinguishes
mixed coefficients from full polynomial output. These two questions use
different observations of actual complex product programs.
[Checked statements](../../../lean/statements/incidence.md#regular-pencils-and-sharp-approximation)
give the hypotheses and source locations.

## When the rank bound is attained

A mixed slice records just the coefficients of products of one variable from
each input group. One gate contributes a matrix of rank at most two, shared
up to output weights. Border cost uses closure in coefficient space.
If some combination of slices of size $2t$ is invertible, rank forces at least
$t$ gates even in closure. For two slices, complete the invertible direction
to a basis of output directions and multiply on the left by the inverse
of the first new slice. Both operations preserve attainable costs in both
directions. The resulting pair $(I,B)$ may have dependent slices.

* Exact cost is $t$ precisely when a basis makes $B$ diagonal with each
  entry repeated in pairs. Indeed the two columns per gate must together
  form an invertible square matrix. Its inverse supplies the dual rows.
  For several outputs the **same** basis must work for every normalized slice.
* Border cost is $t$ precisely when $\det(XI-B)=h^2$ for a monic polynomial
  of degree $t$ with $h(B)=0$. Specializing the common homogeneous divisor
  and normalizing its leading coefficient gives divisibility of every
  adjugate entry by $h$. Canceling gives a polynomial matrix factorization
  of $hI$ through $XI-B$. Right remainder gives the annihilation test and
  its converse. Equivalently, constants identify the underlying vector
  space with the cokernel of $XI-B$, where multiplication by $X$ acts by $B$.

Here is a constructive proof of sufficiency. Select a factor $X-a$ of $h$
so that $q=h/(X-a)$ has $\operatorname{rank} q(B)\le 2$.
During the search write $h=pg$ and keep the rank of $g(B)$ at most twice
the degree of $p$. Try a root of $p$. If deleting its factor gives rank
greater than two, the resulting image lies in the image of $g(B)$ and
is killed by $B-aI$. Moving this factor from $p$ to $g$ therefore drops
the rank by at least three. The degree decreases and the invariant persists.
At degree one the rank bound already suffices.

Cofactor vanishing gives an eigenspace of dimension at least two.
Choose a plane in it containing the image of $q(B)$. In an adapted basis
the quotient block $D$ satisfies $q(D)=0$ and has characteristic polynomial
$q^2$. Induct on degree. For an exact paired approximation $Y$ of $D$,
choose $x$ outside its finite spectrum. A shear with block
$F(xI-Y)^{-1}$ turns the diagonal blocks $xI_2,Y$ into the upper triangular
matrix with desired corner $F$. First let $x$ tend to $a$, then pass to
the closure in $Y$. Only the resulting matrices must converge. The shear
can diverge. The paired matrices compile to actual mixed programs.

In size four a nonzero square-zero second slice has exact cost three and
border cost two. The independent collision construction cancels opposite
poles on two planes. See also the [jet profiles](diamond-specialization.md#pencil-jets).

## Testing all centers

The [intrinsic jet comparison](diamond-specialization.md#intrinsic-cycles-and-liftability)
turns the border criterion into a dimension test on the actual pencil.
Write $d_m(z)=\dim\ker(B-zI)^m$, including $d_0(z)=0$.
If the characteristic polynomial is $h^2$, let $s_z$ be the order of
$z$ in $h$. At every length the dimension is at most $2s_z$.
The maximum generalized eigenspace has precisely that dimension by
Mathlib’s characteristic multiplicity theorem. The primary spaces at
distinct centers are independent and together span the ambient space.

The border minimum is $t$ exactly when a monic half of degree $t$ exists
and $d_{s_z}(z)=2s_z$ for every $z$. To see necessity, factor
$h=(X-z)^{s_z}q$. For a primary vector killed by $(B-zI)^k$, Bézout for
$q$ and $(X-z)^k$ removes $q$ from the annihilation equation. Conversely,
dimension equality fills every primary space, so $h(B)$ kills their span.
The exact test asks for even characteristic multiplicities and saturation
at length one. Collect bases of the eigenspaces in two equally indexed
halves to obtain a paired basis. Neither test needs a Jordan basis.

## Why pairwise tests miss a joint obstruction

Take $I,E_{12},E_{23}$ in size six, indexing from one. The flattening ranks
are $3,6,6$. The intrinsic flag holds, the determinant is $x^6$ and the
adjugate entries have common divisor $x^3$ because the strictly upper
triangular part cubes to zero. Every two linear combinations have border
cost at most three, including singular and dependent pairs. Yet the two
matrix units multiply to $E_{13}$ in one order and zero in the other.
The closed adjugate commutation identity therefore excludes three jointly.
Collide two coordinate planes while keeping the third, and add the second
matrix unit separately, giving border four. For exact cost, pivot on two
independent columns of the matrix-unit output weights. Eliminating those
columns from the identity slice leaves a unit triangular matrix, requiring
three more gates. Splitting the identity into three planes attains five.

## A separating slice

Normalize by an invertible contraction. Suppose one normalized combination
$A$ has exactly $t$ distinct eigenvalues $a_i$ and each characteristic
multiplicity is at most two. This permits defective eigenvalues initially.
On this chart joint border cost $t$ implies exact cost $t$. Equivalently
one can check commutation with $A$ and the regular polynomial test for
**every** normalized direction. Commutation follows in closure from the
adjugate identity. The polynomial test on $A$ gives length-one saturation
because the half has only simple roots.

Here is why the other slices are scalar on those same planes.
For a commuting slice $B$, each eigenspace of $A$ is invariant. Choose
one eigenvector of the restricted $B$ there, with value $b_i$. For small
nonzero $x$, the numbers $u_i=a_i+xb_i$ are distinct and every matrix
$(a_i-u_j)I+xB$ for $i\ne j$ is invertible by continuity at zero.
An annihilator of $A+xB$ of degree $t$ has every $u_i$ as a root by the chosen
vectors. On plane $i$, all factors except the one at $u_i$ are injective.
Canceling them leaves $A+xB=u_i I$ there. Thus $B=b_i I$ on the entire
plane. Applying this to every output gives one paired basis and the
existing mixed compiler.

### A commuting counterexample without separation

In size four take $I,X=E_{13},Y=E_{14}$, with indices starting at one.
All products of two of $X,Y$ vanish, so all combinations commute.
Every two-output restriction has border cost at most two. Joint border
cost is exactly three by output independence and the construction below.
In particular this example fails the joint output rank bound.

Let $P,Q$ project onto the first and last two coordinates respectively.
Adding a linear combination of $X,Y$ to a multiple of $P$ uses only the
first two rows, and doing so to a multiple of $Q$ uses only the last two
columns. For two directions with identity coefficients $a,b$, perturb
$a$ if necessary to make it nonzero and use diagonal coefficient columns
$(a,b)$ and $(a,b+z)$ for $z\ne0$. Interpolate the two desired columns
of $X,Y$ coefficients in this basis. Both matrices have rank at most two,
and the resulting outputs converge even if the original directions were
singular. For the joint upper bound use $zP+X,zQ+Y,-X-Y$. Their sum
divided by $z$ gives the identity and the first two generators tend to
$X,Y$. All three rank bounds hold before taking limits. This leaves the
general repeated-character and singular cases open.

## Sharp full coefficient error

Fix $n\ge 2$. For multiplication modulo $X^n$, let $E_n(M)$ be the best
full coefficient sup error with exactly $n$ products and integer slot height
at most $M$. Both unrestricted sequential and parallel programs satisfy

$$
\lim_{M\to\infty} M^{3n/(n-1)} E_n(M)=n^{-n/(n-1)}.
$$

For $M\ge1$ evaluate both inputs at $\rho\omega$ scaled by $M$, over
the $n$th roots of unity, with $\rho=(nM^3)^{-1/(n-1)}$.
Read coefficient $k$ with weights $\omega^{-k}/(nM^2\rho^k)$.
The last weight has magnitude $M$. Only degree $k+n$ can wrap into $k$,
with factor $\rho^n$. Each ordinary monomial contributes individually.

For the lower bound normalize corrected rows by their sup norms. The
Hankel recurrence bounds the positive tail by a quantity tending to zero,
so the constant entry attains the norm. A mixed minor factors into two
wedges. Their squares are controlled by ordinary pure coefficients,
making the minor quadratic in the error $\varepsilon$. The terminal minor
then bounds the normalized last entry by
$(1+o(1))\varepsilon^{(n-1)/n}$. The smaller cross product at the pivot
is negligible. Summing the last inverse identity over the $n$ gates gives
$1\le(n+o(1))M^3\varepsilon^{(n-1)/n}+o(1)$.
The finite estimates are uniform in the gates, and the Fourier upper
bound puts minimizers in the required small-error regime.

Under the finite measurement and smallness hypotheses of `controlled_quadratic`,
a parallel program reproduces the homogeneous quadratic output exactly
with no larger error and raw slots bounded by $M+1024n^2\delta M^4$.
This leaves integer rounding and higher components unconstrained.
For nodes and weights in the closed unit disk, zero weighted moments
through degree $n-2$ and last moment $n$ force a rotated regular polygon,
unit weights with $a_j z_j^{n-1}=1$, and the Fourier inverse.

## Limits of optimal programs

Consider any sequence of unrestricted programs in this model with
integer heights $M\to\infty$ and actual errors $\varepsilon$ attaining
the displayed leading constant asymptotically. Exact minimizers give
examples by compactness. Put $r=\varepsilon^{1/n}$. Eventually $r$ is positive,
and $M^3r^{n-1}\to 1/n$, so $\varepsilon M^3\to0$.

Let $U$ be the raw readout and $A$ the corrected matrix whose rows give
quadratic products. The finite estimates give invertibility, nonzero
pivots $c_j=A_{j0}$ and $UA=I+O_n(\varepsilon M^3)$ entrywise.
Write $C=\operatorname{diag}(c_j)$ and $D=\operatorname{diag}(r^k)$,
with $0\le k\le n-1$. For $W=C^{-1}AD^{-1}$ set

$$
z_j=\frac{A_{j1}}{r c_j},\qquad
\alpha_j=\frac{U_{n-1,j}c_j}{M^3}.
$$

The pivot bound gives $|\alpha_j|\le |c_j|/M^2\le 1+o(1)$.
The sharp row estimate directly gives $|z_j|^n\le 1+o(1)$.
The recurrence gives $W_{jk}=z_j^k+O_n(r^{n-k})$ uniformly over gates.
The nodes and weights therefore have a common convergent subsequence.
Along **any** such subsequence use

$$
\sum_j\alpha_j W_{jk}
=\frac{(UA)_{n-1,k} r^{n-1-k}}{M^3r^{n-1}}.
$$

The limits are zero below the last degree and $n$ there. Moment rigidity
applies, and unit limiting weights squeeze every $|c_j|/M^2$ to one.
Only now substitute $U^{-1}$ for $A$. The entrywise correction is bounded
by $O_n(\varepsilon M^2)$ before scaling and $O_n(r^{n-k})$ afterwards.
Both normalized matrices tend to the same invertible node matrix.
Continuity of inversion gives the Fourier inverse as the common limit
of $DUC$ and $DA^{-1}C$. The subsequence may select a phase and ordering.
There is no claim of a unique global orientation, program syntax, rate
of convergence or simulation at the same integer cap.

## Sources

The researcher relayed [Dot’s independent observation](https://github.com/barriecooper/computational-representation-theory/issues/285#issuecomment-7674809639). The subsequent paper discussion developed the
[size-four argument](https://github.com/barriecooper/computational-representation-theory/issues/285#issuecomment-7675238682),
[general criterion](https://github.com/barriecooper/computational-representation-theory/issues/285#issuecomment-7675270456),
[joint example](https://github.com/barriecooper/computational-representation-theory/issues/285#issuecomment-7675282724),
[constant argument](https://github.com/barriecooper/computational-representation-theory/issues/285#issuecomment-7675300920)
and [equality analysis](https://github.com/barriecooper/computational-representation-theory/issues/285#issuecomment-7675312158).
[Issue #287](https://github.com/barriecooper/computational-representation-theory/issues/287)
also records the earlier Dot W quartic fallback. Its paper bound
$1/(32768M^{10})$ is weaker than the checked order $M^{-6}$.
Its intermediate constants remain unchecked.

[Issue #289](https://github.com/barriecooper/computational-representation-theory/issues/289)
continues the Codex paper arguments on
[direct comparison](https://github.com/barriecooper/computational-representation-theory/pull/288#issuecomment-7680703214)
and [limiting moments](https://github.com/barriecooper/computational-representation-theory/pull/288#issuecomment-7680694138).
The [new statement index](../../../lean/statements/incidence.md#intrinsic-jets-and-optimal-programs)
also covers separation and the commuting example.
