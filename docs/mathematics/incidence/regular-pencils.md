# Regular pencils and sharp approximation

Can two outputs share the smallest possible number of products? The first part of this note tests the matrices of coefficients mixing the two input groups. The [approximation problem](#sharp-full-coefficient-error) later in the note measures every coefficient, including unwanted terms. See the [resource model](observable-geometry-and-resources.md) for the program rules.
[Checked statements](../../../lean/statements/incidence.md#regular-pencils-and-sharp-approximation)
give the hypotheses and source locations.

## When the rank bound is attained

For each output, arrange the coefficients of $x_i y_j$ in a matrix called a **slice**. The linear combinations of two slices form a pencil. It is regular if one combination is invertible. For linear forms $a,c$ in the first group and $b,d$ in the second, the mixed part of $(a+b)(c+d)$ is $ad+cb$. Thus a gate gives two terms of rank at most one with the same output weights. Conversely this formula compiles such a pair into one gate if pure terms may be ignored. Border cost uses closure in coefficient space.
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
so that $q=h/(X-a)$ has $\mathrm{rank} q(B)\le 2$.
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

## The generated algebra

For any number of slices $T_i$ on $V=\mathbb C^{2t}$, the [joint test](https://github.com/barriecooper/computational-representation-theory/pull/290#issuecomment-7681530221) uses a single invertible combination $D=\sum_i b_iT_i$. No separating slice is needed. Let $A$ be the unital complex algebra generated by the normalized matrices $D^{-1}T_i$ on that same space. Equivalently take all
normalized directions, or span all products of the generators including
the empty word. No independence hypothesis on the output slices is needed.

At mixed border budget $t$, the algebra is commutative and $\dim A\le t$.
When $\dim A=t$, every $a\in A$ satisfies

$$
\mathrm{tr}_V(a)=2\mathrm{tr}_A(L_a),
\qquad \chi_V(a)=\chi_A(L_a)^2,
\qquad L_a(x)=ax.
$$

Here $L_a$ acts on the algebra itself. The checked formula uses its matrix
in **any** ordered basis of $A$ of length $t$. For an idempotent $e$, trace
equals image dimension by factoring through the image and interchanging
the factors. Hence $eV$ is invariant and has dimension $2\dim(eA)$.
The equality hypothesis matters. Even a scalar tuple in size four can
attain budget two with a one-dimensional algebra.

### Passing to the limit

Invertibility in the fixed direction is open. The normalized approximants
there have one paired basis for all outputs. Consequently every evaluated
word belongs to the same conjugate of the paired diagonal algebra.
An independent list of words has a nonsingular minor after vectorizing
its matrices. The same entries remain a nonsingular minor nearby. This
excludes $t+1$ independent words. The general bound also admits a direct
proof by extending linear coordinates on the limit algebra to the ambient
space and evaluating fixed polynomial expressions nearby.

At equality choose $t$ basis words. Their nearby values $v_j$ span the
whole paired algebra on paired approximants. Let $R$ read the selected
entries and let $M$ have columns $R(v_j)$. The multiplication matrix has
columns $M^{-1}R(av_j)$. This formula is continuous at an invertible
minor and recovers the products because they lie in the span. To follow
$a$ along the family one can use a fixed expression in the generators.

In paired coordinates write $Z$ for the columns of weights of the $v_j$
and $D_0$ for the decoder applied to the paired coordinate projections.
Then $M=D_0 Z$. If $a$ has weights $z$, its multiplication matrix is
$M^{-1}D_0\mathrm{diag}(z)Z$. Since $ZM^{-1}D_0=I$, its characteristic
polynomial has each coordinate factor once, while the input action has
each twice. Trace follows by cycling factors. Testing the polynomials
at every complex scalar makes the equality closed. This argument places
no convergence requirement on the diagonalizers.

### Reconstruction from embedded bases

At equality, border budget $t$ is equivalent to the following closure
condition. An ordered basis of the normalized generated algebra, viewed
as a tuple of input matrices, lies in the closure of the independent
$t$-tuples in conjugates of the paired diagonal algebra. The statement
holds for any chosen basis. In the reverse direction retain the coordinates
of each normalized slice in that basis. Apply those same linear combinations
to the approximating tuples and multiply on the left by the original $D$.
The paired compiler gives actual witnesses, and continuity recovers the
original slices. This test keeps the embedded action. Neither convergence
of abstract multiplication tables alone nor the trace tests alone have
been shown sufficient.

### Restriction and recombination at minimum cost

Write $X_i=D^{-1}T_i$. Suppose a finite family of pairwise orthogonal
idempotents in $A$ sums to the identity and each commutes with every
$X_i$. **The mixed border cost is $t$ exactly when every image has
even dimension $2s$ and its restricted tuple has mixed border cost $s$.**
The same equivalence holds for exact cost. Neither requires saturation.
In fact the proof uses only idempotence, commutation and the sum.
At the minimum, commutation follows from the paired chart limit.
In testing the converse it matters because compression drops maps between
different summands.

For any one algebra idempotent $e$, choose inclusion and projection
matrices $J,K$ with $JK=e$ and $KJ=I$. The local tuple is $KX_iJ$.
The original coefficients $b_i$ still combine these slices to $I$, so
the rank lower bound is sharp whenever $s$ products suffice. One choice
of coordinates suffices since the change to another uses fixed maps.
Zero images cost zero, the identity gives the whole normalized tuple,
and an empty decomposition requires a zero-dimensional space.

**Why restriction survives a limit.** Evaluate a fixed expression for
$e$ in nearby paired tuples $Y$, obtaining $P$ close to $e$ in the
actual matrix space. Rounding eigenvalues in a moving basis could
amplify errors. Instead work in the row-sum operator norm and put
$d(z)=z^2-z$, $C=1+\lVert I-2e\rVert$. For $P$ close enough to $e$,
minimize $\lVert d(z)\rVert$ in the algebra generated by $Y$ subject to

$$
\lVert z-P\rVert+2C\lVert d(z)\rVert\le 2C\lVert d(P)\rVert .
$$

The feasible set contains $P$ and is compact. It lies close enough to
$e$ that $\lVert I-2z\rVert<C$ and
$\lVert d(z)(4d(z)-3I)\rVert<1/2$. The cubic step
$F(z)=3z^2-2z^3$ has increment $d(z)(I-2z)$ and defect
$d(z)^2(4d(z)-3I)$. If the minimum were positive this step would stay
feasible and more than halve the defect. Thus the minimizer is an
idempotent $E$ within $2C\lVert d(P)\rVert$ of $P$. Trace gives
locally constant rank among idempotents. In the paired basis $E$ selects
whole pairs, so its rank is even. With $s$ selected pairs the fixed
compressions $KEY_iJ$ compile to $s$ mixed products with common output
weights and converge to $KX_iJ$.

**Recombination.** Approximate the blocks simultaneously, extend each
by zero using $J,K$, concatenate the product lists and multiply on the
left by $D$. The budgets sum to $t$ by trace. Exact programs use the
same construction. This proves a statement at the regular rank bound
for mixed coefficients only. General border rank additivity, singular
tuples and agreement of all output coefficients are outside its scope.

**What remains local.** Restriction identifies $eA$ faithfully with the
algebra generated on $eV$, with inverse given by zero extension. Thus
$2\dim(eA)\le\operatorname{rank}(e)$ at minimal border cost, with equality
on every block at saturation. Given primary blocks with
$eX_i-\lambda_i e$ nilpotent, exact minimality requires even block sizes
and all these differences to vanish, and those conditions suffice.
Indeed a paired diagonal algebra has no nonzero nilpotents. The result
takes the decomposition as input. Border minimality still requires the
local approximation test.

For example pad the four-dimensional fork $I_4,E_{02},E_{03}$ (indices
from zero) by an independent scalar on six coordinates. The four slices
are the two block identities and the two matrix units extended by zero.
They commute and are independent. Their span is an algebra of dimension
four, below budget five. The first projector has rank four but its corner
has dimension three, excluding border five. In contrast, in suitable block coordinates, with just the
identity and $E_{02}\oplus I_6$ the costs are **border five and exact
six**. Squaring the second slice recovers the scalar projector, so an
exact five-product witness would contradict the local square-zero gap.

[Checked local statements](../../../lean/statements/incidence.md#local-budgets)
· [Original paper argument](https://github.com/barriecooper/computational-representation-theory/pull/292#issuecomment-7682267655)
· [Commission](https://github.com/barriecooper/computational-representation-theory/issues/296).
The compact minimization proof replaces the proposed iteration.
Mathlib cites the classical commutative lifting result in the
[Stacks Project, Tag 00J9](https://stacks.math.columbia.edu/tag/00J9)
in its treatment of [lifting modulo a nil kernel](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Idempotents.lean).
Here the approximating algebras vary and small norm defect need not be
nilpotent. The separate [local radical obstruction](https://github.com/barriecooper/computational-representation-theory/pull/292#issuecomment-7682252976)
remains paper evidence.

### A commuting tuple with four independent outputs

On two four-dimensional blocks take the projectors $P,Q$ and extend
$X=E_{13},Y=E_{14}$ on the first block by zero. The four slices in that
order normalize at $P+Q=I$. The multiplication law in these coordinates is

$$
(a,b,x,y)(c,d,u,v)=(ac,bd,au+xc,av+yc).
$$

Four entry readings recover the coefficients. Thus the generated dimension
is four, and the output and two input flattenings have ranks $4,8,8$.
Successively retaining $(P,X,Y)$, then $(X,Y)$, then $Y$, then zero
gives ranks at most $4,1,1,0$. The formal determinant is $(a^2 b^2)^2$,
and $a^2 b^2$ divides every cofactor. Indeed $N=xX+yY$ squares to zero,
so multiplication by the block matrix with first block $b^2(aI-N)$
and second block $a^2 b I$ gives $a^2 b^2 I$. Each two-direction
restriction has border cost at most four by the size-four construction
and two fixed projections for the second block.

Yet $Q$ has input trace four and regular trace one. This excludes joint
border four. Adding two projections to the three-gate fork degeneration
attains **border five**. Splitting both projectors and adding the two
matrix units attains **exact six**. For the lower bound restrict to
$I,X,Y$. Two independent weight columns for the last two slices can be
eliminated in $I+xX+yY$. This remains invertible for all $x,y$, requiring
at least four further rank-two terms.

[Statement index and controls](../../../lean/statements/incidence.md#generated-algebras-and-lift-reflection)

## Sharp full coefficient error

Return to [truncated multiplication](observable-geometry-and-resources.md#truncated-multiplication). The border count says how many products suffice in the limit. The next question is how large the coefficients must become as the error shrinks. Fix $n\ge 2$. For multiplication modulo $X^n$, let $E_n(M)$ be the best
full coefficient sup error with exactly $n$ products and integer slot height
at most $M$. Both unrestricted sequential and parallel programs satisfy

$$
\lim_{M\to\infty} M^{3n/(n-1)} E_n(M)=n^{-n/(n-1)}.
$$

The limit is for fixed $n$. Slot height bounds the magnitude of each raw complex coefficient. A bit cost would require an encoding. [Formal statements](../../../lean/statements/incidence.md#full-coefficients-and-conditional-moment-rigidity) · [Lean example](../../../lean/README.md#use-the-algebra-results)

For $M\ge1$ evaluate both inputs at $\rho\omega$ scaled by $M$, over
the roots of $X^n=1$, with $\rho=(nM^3)^{-1/(n-1)}$.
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
Write $C=\mathrm{diag}(c_j)$ and $D=\mathrm{diag}(r^k)$,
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

[Related mathematics and references](../comparisons.md#pencils-and-embedded-algebras)
