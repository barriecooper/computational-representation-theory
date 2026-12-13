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
Extracting these limits from optimal programs and proving convergence
of their rescaled readouts remain open.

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
