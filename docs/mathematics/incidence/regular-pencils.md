# Regular pencils and sharp approximation

Can two outputs share the smallest possible number of products? The first part of this note tests the matrices of coefficients mixing the two input groups. The [approximation problem](#sharp-full-coefficient-error) later in the note measures every coefficient, including unwanted terms. See the [resource model](observable-geometry-and-resources.md) for the program rules.
[Checked statements](../../../lean/statements/incidence.md#regular-pencils-and-sharp-approximation)
give the hypotheses and source locations. For one primary block start with the [graded test](#a-graded-test-for-one-primary-block).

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
$2\dim(eA)\le\mathrm{rank}(e)$ at minimal border cost, with equality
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
nilpotent. The next test uses homogeneous polynomials on coefficient space.

### A graded test for one primary block

**In every even size from ten, two faithful actions of the same local algebra have different answers at the minimum.** They agree on the trace and characteristic polynomial of every element. The distinction comes from how the radical acts on the input space. [Issue #399](https://github.com/barriecooper/computational-representation-theory/issues/399) supplies the graded test, the original negative example and a positive deformation. The [uniform comparison](#a-separation-in-every-size-from-ten) extends that prediction.

Here is how to use the obstruction.

1. In input size $2t$, find an invertible output combination. This makes $t$ the rank lower bound. Select $t$ independent matrices, either the actual slices or a basis of the normalized generated algebra when its dimension is $t$.
2. Form the variable matrix $M(u)=\sum_i u_i T_i$. Pick a degree $m\ge 3$. Multiply its ordered three-row, three-column minors by all monomials of degree $m-3$.
3. Subtract the dimension of their span from the dimension of the forms of degree $m$. Call the result $H_m$. **If $H_m\lt t$, the minimum is impossible.** A subset of the columns gives an upper bound on $H_m$, so one can stop as soon as the inequality is decisive.

In Lean, `Graded.H T k` uses $m=3+k$. The space is the power of the coordinate span inside complex-valued functions. Its products are exactly homogeneous polynomial functions by expansion. Over the infinite field of complex numbers the coefficient and function models agree. This last identification is the usual polynomial identity principle. No choice of a monomial order enters the test.

**Why the bound survives collisions.** For actual mixed programs each product contributes the sum of two outer products with a shared output weight. The exact rank-two basis theorem gives $t$ independent low-rank generators in the slice span when the slice count, span dimension and budget are all $t$. In coefficient space they give a basis of points. The dual linear forms raised to power $m$ evaluate to the identity matrix there. All the minor multiples evaluate to zero. Rank-nullity gives $H_m\ge t$. This direct argument needs neither a regular direction nor input size $2t$.

At a limit, freeze independent minor multiples at the target. Decode them by a fixed linear left inverse. Keep the same minor indices and multipliers as all matrix entries vary. Expanding the determinants before decoding makes every decoded coordinate polynomial in the entries. The decoded columns stay independent nearby, as do the original slices by a separate open minor. An actual approximant in both open sets therefore has at least as many independent columns. Its lower bound on codimension passes to the target. This uses ordinary finite-dimensional complex closure of `tensorOfOutput`. It permits unbounded changes of eigenbasis. Counting distinct low-rank points only at the limit would miss collisions.

**Which lists can be tested?** The ordered basis criterion above uses [reconstruction](#reconstruction-from-embedded-bases), even for fewer original outputs. There is a stronger forward implication. At the regular minimum **every finite list** in the normalized generated algebra inherits border budget $t$. Express each member by a fixed algebra expression and evaluate it on nearby paired charts. All expressions use the same paired factors, so the whole list compiles together. This step needs no saturation. The graded test still needs $t$ independent resulting slices.

On a generated idempotent image of size $2s$, [restriction](#restriction-and-recombination-at-minimum-cost) preserves the regular combination. Take any $s$ generated elements there and apply common fixed left and right matrices. Independence and a failed graded test on the result exclude the global minimum. Generation and idempotence justify restriction. For recombination the projectors must also sum to the identity and commute with the normalized tuple.

On paper, an invertible coefficient substitution transports homogeneous forms and their minor subspace bijectively. Fixed invertible input factors also preserve the subspace by Cauchy–Binet in both directions. The checked transport of budgets even allows rectangular factors. These statements concern embedded matrices. An isomorphism between abstract algebras alone gives no input factors.

### Eight minors instead of a large matrix

In the [original example](https://github.com/barriecooper/computational-representation-theory/pull/292#issuecomment-7682252976), take $dI$ plus a matrix supported in the upper right block

```math
\begin{pmatrix}
a&0&x&0&0\\ 0&a&0&y&0\\ 0&0&0&-z&y\\ 0&0&z&0&-x\\ z&0&-y&x&0
\end{pmatrix}.
```

The five coordinates are independent. The scalar direction is the identity and any two radical parts multiply to zero. The table uses one-based indices in the full matrix. Column order matters.

| Rows | Columns | Minor |
| --- | --- | --- |
| 1,2,3 | 1,2,3 | $d^3$ |
| 1,4,5 | 8,9,10 | $x^3$ |
| 2,3,5 | 8,9,10 | $-y^3$ |
| 3,4,5 | 6,8,9 | $z^3$ |
| 1,2,3 | 6,7,3 | $a^2d$ |
| 1,2,4 | 6,7,10 | $-a^2x$ |
| 1,2,3 | 6,7,10 | $a^2y$ |
| 1,2,3 | 6,7,9 | $-a^2z$ |

In $t$ variables suppose these two patterns hold for every variable other than $a$. A monomial avoiding all the listed divisors either is pure in $a$ or has degree at most $1+2(t-1)$. Hence from degree $2t$ onwards at most one dimension survives. The exceptional axis has rank at most two here, so evaluation there gives exactly one. Thus **five products fail even in closure and at least six are needed**. No matching upper bound is claimed.

The independent lower-degree prediction also held. In degree nine the eight divisors leave $a^9$ and $ad^2x^2y^2z^2$. Rows 1,2,3 and columns 1,7,3 give $ad^2$, eliminating the second. Lean verifies the extra determinant. The degree-nine deduction is on paper with [exact replay](graded-check.py). The general proof from degree ten uses no enumeration.

### A positive family with the same character

Take the local algebra with unit and a square-zero radical of dimension $t-1$. In scalar and radical coordinates its law is

```math
(d,v)(e,w)=(de,dw+ev).
```

On the regular module the radical basis elements act by $E_{i0}$ for $i\ne0$. Double this module. In both embeddings at size ten the scalar is the only character value, the trace is $10d$ and the characteristic polynomial is $(X-d)^{10}$. To see the difference, look at the sum of the radical images. In the displayed example it fills the first five coordinates. In the doubled regular module it has dimension eight, four per copy. These image dimensions are paper calculations from the columns. They distinguish the modules without claiming a general decision rule.

Perturb the undoubled generators to $E_{i0}+zE_{ii}$. For nonzero $z$ the radical basis vectors remain eigenvectors and the remaining common eigenvector is

```math
e_0-z^{-1}\sum_{i\ne0}e_i.
```

Every perturbed generator kills it. On the other vectors it has eigenvalue $z$ in its own position and zero elsewhere. The inverse shear changes the sign of the correction. Doubling gives paired weights for every fixed list of combinations. The represented matrices converge linearly in $z$ although the shear may diverge. The argument includes $t=1$ with no radical. With a regular combination the lower bound matches. Fixed input factors and admissible invariant sums are covered by `RegularShear.minimum` and `blocks`.

### From marked minors to minimum cost

For a doubled tree one can **read a construction from the cubic tests**. Keep the edge axes marked, record which pairs pass the whole-line test below, then repeatedly remove a label whose remaining neighbours form a clique. Success certifies that arbitrary output lists admit the half-size mixed border budget. A regular combination makes it minimum. The test needs a promise that we have a simple oriented bipartite matrix-unit presentation. Recovering that promise for an arbitrary input pencil is a separate problem.

[Lean proof map and reader example](../../../lean/statements/incidence.md#from-lines-to-limits) · [Exact replay](branch-check.py) · [Evidence](../../evidence/README.md#primary-actions-and-graded-minors)

#### What is embedded?

Take $t\ge 1$ vertices and $m$ distinct arrows from sources to sinks. Isolates are allowed. Put

```math
N_e=E_{b_e,a_e},\qquad N(x)=\sum_e x_e N_e,\qquad A(d,x)=dI+N(x)
```

with source $a_e$ and sink $b_e$. The full list consists of the identity and each arrow, repeated on two diagonal blocks with identical coefficients. Products of arrows vanish since no source is a sink. Thus the product law is $(d,x)(c,y)=(dc,dy+cx)$, the diagonal and marked entries read the coordinates, and the generated algebra has dimension $1+m$. The radical is exactly the scalar-zero hyperplane since every element outside it is a unit. Triangular order gives trace $td$ and characteristic polynomial $(X-d)^t$ on one copy, both multiplicities doubled on two. The sum of radical images is the span of active sinks, and the common kernel is that span plus the isolated axes. Each single arrow reads its own source and hits its own sink. Take two copies of each space for the double.

For a connected graph with an edge, commuting with each unit forces column $b_e$ and row $a_e$ to vanish off the diagonal and their diagonal values to agree. Along every path these values propagate. The remaining source-to-sink rectangle is arbitrary since it annihilates the radical on both sides. An idempotent $\lambda I+B$ therefore has $\lambda^2=\lambda$ and $(2\lambda-1)B=0$, giving only zero and identity. This rules out every invariant direct sum of the single module. The singleton has only scalars and the same conclusion. The double always splits by copies. Disconnected graphs also split by components. These projections need not belong to the local algebra.

#### Reading the table

On the radical the doubled rank is twice the single rank. For labels $e,f,g$ take ordered rows $b_e,b_f$ against columns $a_e,a_f$ in copy one and row $b_g$ against column $a_g$ in copy two. The actual graded minor evaluates to

```math
(x_e x_f-N(x)_{b_e,a_f}N(x)_{b_f,a_e})x_g .
```

A support sharing a vertex has single rank at most one, so every cubic minor vanishes. For disjoint nonzero edges the cross product is zero in a graph without four-cycles. Taking $g=e$ detects the pair. Pairwise touching forces a common endpoint since an edge meeting two distinct members of a star away from their centre would join two vertices on the same side. This proves the full radical locus assertion in the square-free case. Even **with** squares, setting all other coordinates to zero kills both cross entries for disjoint edges. Hence all ordered minors vanish identically on a marked coordinate subspace exactly for subsets of stars. Enter a yes for each such two-label subspace, including the diagonal. These are projective lines for distinct labels.

The maximal cliques of the table are precisely maximal stars. Make one vertex for each, attach each label at the vertices containing it and add a fresh leaf for every missing endpoint. A singleton maximal clique needs one additional vertex, with no preferred orientation. Restore isolated vertices using $t$. Colour each component in two ways and choose the side of the sources to match the input. Vertex names, this choice and the actual input transports are extra data. For a nonempty subset of forest edges, an endpoint of a longest path is a leaf, so its edge can be peeled. Conversely the edges of a simple cycle alone have no such row. Equivalently test every nonempty principal subtable. In Lean the latter property directly gives potentials by induction. A peelable edge has an unused endpoint among the remaining labels, since neighbours at opposite ends cannot touch. Change only that endpoint after integrating the rest.

Even without labels, for square-free graphs the maximal linear spaces of the radical locus are its irreducible components. Indeed an irreducible set in a finite union of closed subspaces lies in one of them. Their vector dimensions give degrees for internal vertices. Two distinct components meet in a line precisely for adjacent internal vertices, with that line their common arrow. Subtract these internal incidences from each degree to restore leaves. A lone one-dimensional component represents an isolated edge. This recovers the abstract graph with known size, leaving the same colouring choices from the locus alone. Individual pendant axes inside a star need not be distinguished. This reasoning survives invertible radical coordinate changes and input equivalence preserving the radical identification. In the full regular presentation the singular hyperplane singles it out.

#### Counting the full quotient

Write $H_q$ for the full graded quotient in degree $q=3+k$ (Lean argument $k$). If $t\ge3$ and there is no square, with active degrees $r_v$,

```math
H_q=m+\sum_{v:r_v>0}\left(\binom{q+r_v-1}{q}-r_v\right).
```

**Lower bound in Lean.** Restrict to the union of radical stars. The entire degree piece of the minor ideal dies there, so independent restrictions give independent quotient classes. To isolate any star-supported coefficient, zero all variables outside that star and use polynomial identity over the infinite field. This works for any simple graph. Count pure powers once and mixed terms at their unique centre. Two incident edges alone give $q+1$ terms plus $m-2$ other powers, hence $q+t-2$ on a tree.

**Reverse bound on paper.** Two principal positions in one copy and one in the other give $d^3$, or $d^2x_e$ using the arrow instead of the last position. For $dx_ex_f$, border arrow $e$ by a diagonal position away from its endpoints and take arrow $f$ in copy two. The cross term would require a two-step path. The displayed ordered minor gives every $x_ex_fx_g$ with $e,f$ disjoint, even at nonzero scalar since sink and source indices differ. Every excluded monomial of degree at least three is divisible by one of these cubics. This proves equality in these degrees. The vanishing ideal already contains $d$ and disjoint quadratic products, so should not be identified with the cubic ideal. On the isolated singleton there are no nonzero cubics and $H_q=1$. On the two-vertex tree the cofactors of the double are entries of $d^3I-d^2(N\oplus N)$ by inversion and polynomial continuation. Hence $H_q=2$ although restriction to the radical gives just one.

At five vertices the star has one four-dimensional component and the path three planes. Their degree-three counts are 20 and 10 despite identical characters. More subtly, six-vertex trees with three arms of lengths $(1,1,3)$ and $(1,2,2)$ have the same degrees and thus the same counts. In the first the degree-three centre meets one other internal vertex and in the second it meets two. No coordinate change or transposition removes this distinction. Neither single action splits.

#### Integrating and compiling

Use the difference map $p\mapsto(p(a_e)-p(b_e))_e$. A cut after deleting $e$ means a side containing its source and excluding its sink, constant across every other edge. Such a cut exists exactly when deletion separates the endpoints, by taking the source reachable set. Each cut indicator integrates the corresponding unit vector. Sum them with coefficients $x_e$ for a simultaneous linear section. Conversely a primitive of a unit gives a cut by taking the level set of its source. Thus all data integrate exactly on forests. On any graph the image is cut out by all linear forms killing the differences, by linear separation. Concretely, alternating sums around cycles must vanish by telescoping. Integrate along a spanning tree per component, setting a root to zero and subtracting along arrows or adding against them. Each extra edge closes a fundamental cycle, so these conditions suffice and the choice is linear.

For example, take the five labels in order $01,02,03,41,51$ with the first digit the source. The off-diagonal yes pairs are those inside the triples $123$ and $145$ in **one-based label order**. The two triples intersect at the central edge. Add four leaves, orient as given, and set

```math
p=(0,-x_1,-x_2,-x_3,x_4-x_1,x_5-x_1).
```

Both centres branch. Add arbitrarily many leaves at either centre for an unbounded family. A star is the same construction with leaves on one side only, giving the doubled regular star or its transpose.

Put $B=\sum_e N_e$, $D=\mathrm{diag}(p)$ and $U=I+z^{-1}B$ for $z\ne0$. Then $U^{-1}=I-z^{-1}B$, $BDB=0$ and $BD-DB=N(x)$. Consequently

```math
U(dI+zD)U^{-1}=A(d,x)+zD.
```

Duplicate both factors. At vertex $j$ use columns $j$ of the two embedded copies of $U$ and rows $j$ of their inverse copies. The sum of the two outer products is the mixed slice contribution of one product, weighted in output $i$ by $d_i+zp_i(j)$. This is the paired-slice compiler. All outputs share the frames. For the example this gives six products on input size twelve. The tuples converge entrywise while the frames can diverge. Root integration costs linear time in vertices and edges per output given adjacency lists. Naive table reconstruction by grouping neighbours of each label according to mutual incidence takes at most cubic time in labels given the table. These preprocessing costs are separate from mixed product count.

Fixed left and right factors transport the upper bound. A nonsingular combination **after** transport forces at least $t$ products by the closed rank bound. The complete list has the identity. For [restriction and recombination](#restriction-and-recombination-at-minimum-cost) normalize at a regular combination. Use commuting algebra idempotents summing to one as there, with inclusion and projection realizing each image. A nonzero image of size $2s$ modelled by such a transported double inherits regularity from the normalized identity combination and costs $s$, so these local witnesses recombine. Necessity for algebra idempotents does not apply to arbitrary commuting projections such as a copy projection. This construction proves a border statement.

#### What fails on cycles?

Take the complete two-by-two rectangle plus one isolate, or a chordless hexagon plus one isolate. Respectively $t=5,7$, input sizes 10,14, independent radical dimensions 4,6 and a regular identity in each. On the square all ones give rank one before doubling, although the support is not a star. The marked table remains correct. The radical determinant relation is a binomial. In fact every radical cubic minor is zero or a multiple by a variable of this determinant by block separation, and every such multiple occurs. With the scalar cubics above this leaves $\binom{q+3}{3}-\binom{q+1}{3}=(q+1)^2$ dimensions. On the hexagon the full star description survives. On both cycles a single edge unit fails the alternating sum while the ones vector passes.

**Repair.** Split one cycle edge off its source onto the isolate. The new graph $F$ is a tree. More generally take a forest and identify sources by an idempotent vertex map $\phi$ leaving every sink with its original singleton fibre, retaining distinct edges in $G$. Write $P$ for pullback of vertex coordinates. Then $P^2=P$, $PN_F=N_F$ and $N_FP=N_G$. For $R(z)=P+z(I-P)$ we have

```math
R(z^{-1})A_F(d,x)R(z)=dI+N_G(x)+z(N_F(x)-N_G(x)).
```

For each nonzero parameter the doubled tuple is a fixed transport of a forest border witness. Take a second limit using closedness. This proves minimum cost even for the full cyclic controls. There is no need to bound the conjugators uniformly. More generally a connected active graph with $m=t-1$ has exactly enough isolates to move the source of each non-tree edge to its own new leaf, by the spanning tree edge count. This supplies the retraction on paper. Lean takes the forest and retraction as input. With several active components the isolate count may fall short. The argument gives no obstruction there.

The marked tests thus select a direct construction, and even its failure can suggest a repair. Neither the counts nor the general graded inequalities have been proved sufficient for arbitrary primary actions.

### Can the separate edge survive?

**Yes. Both full doubled lists have minimum complex mixed border cost eight.** The component incidence changes the available construction. It does not change this optimum. The [matched control](https://github.com/barriecooper/computational-representation-theory/pull/428#issuecomment-8124068236) was suggested by Dot via the researcher. [Lean proof map](../../../lean/statements/incidence.md#from-lines-to-limits) · [Exact replay](branch-check.py)

Use vertices 0 through 7, writing 21 for the unit from 2 to 1. Keep identity and all seven arrows independently on two identical diagonal blocks. The two inputs have size sixteen. No bound is imposed on the frames.

| List | Arrows | Potential rank | Border minimum |
| --- | --- | ---: | ---: |
| Path | 01, 21, 23, 43, 45, 65, 67 | 7 | 8 |
| Hexagon and edge | 01, 21, 23, 43, 45, 05, 67 | 6 | 8 |

All vertices are active. In any source fold the sinks are fixed and every target source is in the image of the idempotent, hence fixed too. The fold is the identity. The hexagon has no cut separating just 01. Thus a same-size forest fold is impossible, including after reversing either component. This is a marked obstruction only. The [checked minima](../../../lean/CRT/Algebraic/Deformation/Lifting/BranchMatched.lean) use the closed regular rank lower bound from identity against **all** witnesses. The path upper bound uses its seven cuts.

#### A coupled chart

Start with the path and temporarily add 07. Let $E_{ba}$ take $a$ to $b$. For one output, integrate along the path with its first five prescribed loads, the **negative** of the desired 05 load on 65, and zero on 67. Call this potential $p$. Write $w$ for the desired 67 load and $d$ for the scalar. For nonzero $z$ replace $p_7$ by $p_7-w/z^2$. This adds the same pulse to 67 and 07. On the auxiliary graph take all eight differences, including the forced 07. Each such list costs at most eight in closure by the compatible shear construction.

Conjugate with right factor $R=(I-E_{60})D$ and left factor its inverse. The diagonal $D$ has entries $z$ at 6, $1/z$ at 7 and one elsewhere. The inverse shear on the left adds a multiple of row zero, which vanishes on the radical. The right shear subtracts column 6 from column 0. In particular

```math
R^{-1}(E_{76}+E_{70})R=z^2 E_{76},\qquad
R^{-1}E_{56}R=z E_{56}-E_{50}.
```

The pulse gives exactly $wE_{76}$. The unpulsed 07 term shrinks by $z$. The scalar stays fixed. If $x$ denotes the requested 05 load, the entire error on one copy is

```math
z\bigl(-xE_{56}+(p_0-p_7)E_{70}\bigr).
```

Duplicate the same calculation on both copies. For each fixed outer parameter take the inner shear limit first. Both parameters and both frames are shared across the list. [Port.coupled](../../../lean/CRT/Algebraic/Deformation/Lifting/BranchCoupling.lean) proves the pulse identity and polynomial extension for arbitrary auxiliary diagrams satisfying its hypotheses. The general lemma `moving` uses closedness only on the resulting lists. A single diagonal sequence can equally be chosen by making the inner error after transport smaller than the outer parameter in absolute value.

The isolated point in the projective rank locus therefore poses no contradiction. The sink potential alone supplies its direction after the moving transport. The remaining directions need not form a basis at the limit of the normalized generators. Neither a component projector in the generated algebra nor a sum of independent lower bounds was used.

**One parameter for these eight vertices (paper calculation).** In the [review of the coupled chart](https://github.com/barriecooper/computational-representation-theory/pull/430#issuecomment-8129694529) the inner parameter is chosen as $z^3$. Let $B$ sum the eight auxiliary arrows and let $P$ be diagonal with the pulsed potential. Use $U=R^{-1}(I+B/z^3)$ on both copies. The extra error from conjugating $dI+z^3P$ is

```math
z^3R^{-1}PR=z^3P+z^2(p_0-p_6)E_{60}.
```

Indeed the shear on the two sides of the diagonal contributes the difference of entries zero and six, and the diagonal rescaling divides this entry by $z$. The only pole in $P$ is the pulse at seven, of order at most two. Both terms vanish along with the preceding outer error. This gives a single shared path for arbitrary loads on this list. The Lean proof uses successive closures. The [symbolic check](../../evidence/README.md#interface-checks-after-the-audits) concerns the displayed specialization.

In fact the isolated point is reduced on the projective chart where the 67 coordinate is one. The two copies of 67 bordered by any cycle arrow give its coordinate as a cubic minor there. Bordering by a diagonal position on the cycle gives the scalar. These seven equations have independent derivatives. Thus nearby lists have at most one rank-at-most-two direction in a sufficiently small neighbourhood of that point by the implicit function theorem. For regular minimum charts normalized at identity the independent slices span the paired projector space, so this really bounds nearby generator directions. It does not require one there. In our construction there is exactly one. The 67 output alone has only the sink potential nonzero. At fixed outer parameter its inner approximation is a multiple of a single paired projector and converges to the doubled 67 unit. This is a paper check of compatibility with the local scheme, independent of the lower bound.

#### A separate tree can provide the missing vertex

[BranchLeaf](../../../lean/CRT/Algebraic/Deformation/Lifting/BranchLeaf.lean) gives a second construction. Let row $i$ of each matrix $A$ be $d$ times the corresponding identity row. Add a vacant axis $j$ by rectangular embedding and give it diagonal $d+zw$ using one extra product for the double. For this enlarged matrix $M$ and $E=E_{ji}$, we have $EM=dE$, $ME=(d+zw)E$ and $E^2=0$. Thus

```math
(I-E/z)M(I+E/z)=M+wE.
```

This recovers the leaf as the diagonal offset vanishes. The left eigenvector condition refers to the represented list. Approximating matrices need not have that eigenvector. The Lean theorem `grow` uses a coordinate row, which suffices after a fixed basis change. Transposing both factors gives the source-leaf counterpart on paper.

For every $r\ge3$, split one source of the alternating cycle on $2r$ vertices onto an extra isolate to obtain a path. Fold back, then use that freed isolate as $i$ and attach a fresh sink. [sproutMinimum](../../../lean/CRT/Algebraic/Deformation/Lifting/BranchLeaf.lean) proves minimum for the full list given any such forest and fold, ordering the new arrow before the old list. Consequently the cycle plus an edge and the alternating path on $t=2r+2$ vertices both cost $t$. This graph instantiation is a paper argument for general $r$. The explicit eight-vertex proof above uses the original label order.

More generally, on paper, peel every active tree component down to a single vertex, then restore its leaves in reverse order. Reindexing and transposition preserve cost by transporting or transposing the actual products and taking limits. The full identity remains regular. This covers a single connected cyclic component together with any number of trees when the total arrow count is $t-1$. The resulting isolates suffice by the earlier spanning tree argument.

#### Deletion and the remaining boundary

For $m=t-1$ arrows, $c$ active components and $a$ isolates, a spanning forest has $t-a-c$ arrows. Deleting all excess therefore costs at most $t+a+c-1$ after restoration. Instead split $a$ of the excess source incidences onto the isolates, fold those back and buy the remaining $c-1$ arrows individually. The resulting bound is $t+c-1$. [forestDeletion and restore](../../../lean/CRT/Algebraic/Deformation/Lifting/BranchDeletion.lean) keep every output position. Each restored unit uses its own two outer products with the same output weights across copies, costing one mixed product. Finite concatenation commutes with passage to closure. For the matched example deleting 05 alone gives nine by `Matched.nine`.

After peeling tree components as above, only the number of cyclic components matters in this estimate. If there are $b\ge 1$ of them, the reduced graph still has one fewer arrow than vertices. Restore its deleted arrows then its leaves for total cost at most $t+b-1$. With no cycles the forest theorem applies directly. This counting argument does not decide general interactions between several cyclic components.

#### What the matched tests see

Both lists have the same scalar character and six degree-two vertices and two leaves. The graded formula above gives $H_q=(2r+1)+2r(q-1)=2rq+1$ for $q\ge3$. The lower side uses `starBound` with the star-supported monomials, and the reverse inclusion of all excluded monomials uses the paper cubic argument. The maximal radical spaces are $2r$ planes meeting in a chain versus a cycle of planes and one isolated line. The intersection pattern survives changes of radical coordinates. Naming the arrows and choosing the split require a presentation.

The path difference map has rank $2r+1$. The cycle and edge have rank $2r$, with one alternating relation supported on the cycle. Only the separate unit integrates among the individual edge loads there. This potential defect measures the direct construction, not a border cost increase. Run `python3 docs/mathematics/incidence/branch-check.py` for the exact checks. At eight vertices both counts start 19, 25, 31. The replay also tests the coupled frames and leaf identity at eight and ten vertices. Finite parameter samples do not prove convergence.

### A separation in every size from ten

For each $t\ge5$, a second construction produces a negative action in size $2t$. It uses the same algebra law as the positive family. This construction is distinct from the specified size-ten table. Use zero-based indices and coordinates $d,a,x_2,\ldots,x_{t-1}$. Again add a single upper right block to $dI$. Put $a$ at its first two diagonal positions, zero elsewhere in those two rows. Set $L_j=x_j$ for $j\ge2$ and choose $L_0,L_1$ so that

```math
\sum_j L_j=0,\qquad \sum_j jL_j=0.
```

In row $r\ge2$, column $j$, put $j^{r-2}L_j$, starting with the zeroth power one. The first three such rows on distinct columns give a nonzero Vandermonde factor times the product of the three forms. Why do distinct products suffice? For $i\ne j$, multiply the relation $\sum_l(l-j)L_l=0$ by $L_iL_j$. The term at $j$ vanishes and the term at $i$ isolates $L_i^2L_j$ modulo distinct products. Multiplying the sum relation by $L_i^2$ then isolates the cube. The two pivot rows and the zeroth moment row give $a^2x_j$. The scalar minors are immediate from the diagonal block. The same degree bound and exceptional axis apply.

[Checked statements](../../../lean/statements/incidence.md#graded-primary-tests) include the uniform separation, the original lower bound, the perturbation and the transport results. The earlier chart contraction proof, pair, flag, adjugate and flattening controls for the original example remain outside this certificate. The test gives a necessary condition. Classification, sharp negative costs, coefficient height and full-output approximation remain open here.

The method uses classical determinantal equations and graded Hilbert functions. Compare the use of fixed Hilbert data in Buczyńska and Buczyński, *Apolarity, border rank, and multigraded Hilbert scheme*, and the [embedded algebra comparisons](../comparisons.md#pencils-and-embedded-algebras). This proof works directly with mixed generators and finite-dimensional rank. It makes no literature priority claim.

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

## Which Fourier radius survives noise?

Suppose we can afford $n$ products and slots of height $M$ as above.
At $n=2$, $M=1000$, with tail bound one and absolute sample error
$10^{-12}$, can we guarantee every low coefficient to $2\cdot10^{-8}$?
**Yes.** Even the simple radius $10^{-4}$ gives at most $1.0001\cdot10^{-8}$.
The smallest permitted radius costs $0.002$ in worst error, even with
an unrestricted decoder. Here is how to choose the best radius.

**Which uncertainty set?** As in [repeated observation](probe-reconstruction.md#what-changes-when-errors-can-repeat), a joint Euclidean budget and a box give different adversaries. Here the tail and measurement error vary independently within the specified sets. At two arbitrary nodes the hidden quadratic term affects **both** interpolation rows. Reducing the square modulo the node polynomial gives slope equal to the node sum and constant equal to minus the node product. Only opposite nodes cancel the slope contribution. Keep this term even with noiseless readings. See the [arbitrary row test](#a-row-test-for-arbitrary-measurements) before transferring a Fourier optimum.

### What is observed?

Let $n\ge2$ and let $p=fg$ over the complex numbers with both degrees
below $n$. Write $c_j$ for its coefficients. Bound only the tail
$|c_j|\le H$ for $n\le j\le 2n-2$. Take $H,\delta\ge0$.
An estimator receives just the labelled values $y_j=p(r\omega_j)+e_j$
for the full set of nth roots of unity, $0\lt r\le1$, $|e_j|\le\delta$.
All other arithmetic is exact. Its loss is the largest absolute error
among the first $n$ coefficients. Factors, previous registers and noise
are unavailable. This is a [fixed target](probe-reconstruction.md#what-does-robust-recovery-cost)
with nuisance terms. A Euclidean inverse bound for a fully observed
signal would miss both the nuisance and the choice of error norm.

This polynomial model is exact. Split the linear factors of any nonzero
polynomial of degree at most $2n-2$ into two groups of size at most
$n-1$, assigning the scalar to either group. Constants and zero allow
a unit factor. Both signs are therefore legal. Imposing bounds on the
input factors could invalidate this step.

Use the same separated program as above with radius $r$. The registers
are $M^2 p(r\omega_j)$ and the weights are
$\omega_j^{-k}/(n M^2 r^k)$. Every operand slot has magnitude at most
the integer $M\ge1$. The last inverse row has largest magnitude, so
the exact height test is $n M^3 r^{n-1}\ge1$. Write
$s=(n M^3)^{-1/(n-1)}$ for the floor. Count one product per pair of
linear forms. Dense evaluation and readout also take quadratic scalar
work. Slot height counts neither bits nor the sizes of intermediate values.
The comparison charges the standard program for feasibility. An arbitrary
decoder in the lower bound need not have any such implementation.

### Why are two coordinates enough?

Read $y$ with the unscaled inverse weights. Cyclic character orthogonality
kills every exponent outside the chosen residue class. The only possible
second representative is $k+n$. Thus the error at label $k$ is

```math
r^n c_{k+n}+\frac{1}{n r^k}\sum_j\omega_j^{-k} e_j,
\qquad c_{2n-1}=0.
```

This is the classical discrete Cauchy coefficient calculation. Compare
[Bornemann on radius and conditioning](https://arxiv.org/abs/0910.1841)
for analytic differentiation and Mathlib's inverse DFT on ZMod for
the reversal and normalisation. Here the finite tail makes aliasing
exact. The earlier moment rigidity for limiting formal coefficients
does not determine a noisy radius.

The noise bound $\delta/r^k$ is attained by choosing errors proportional
to the kth character. Since $r\le1$, the last wrapped and the final
coordinate give the upper bound

```math
R(r)=\max\{W(r),D(r)\},\qquad
W(r)=H r^n+\delta/r^{n-2},\quad D(r)=\delta/r^{n-1}.
```

For the converse use either $p=W(r)X^{n-2}-HX^{2n-2}$ or
$p=D(r)X^{n-1}$. On the grid each leaves exactly a character times
$\delta$. Erase it with the opposite noise and reverse both signs.
The estimator gives the same answer at zero data. The triangle inequality
forces at least the target magnitude on one sign. This proves **exact
minimax loss**, including nonlinear rules. It gives no obstruction to
other sampling maps or to circuits with access to the inputs.

Without noise the loss on one product is $r^n\max_{j\ge n}|c_j|$.
The formal coefficient error of this program is $r^n$ because each
wrapped mixed monomial has that weight individually. Equality on a
product requires tail maximum one. A single top monomial realises it.
For $n=3$, multiplying $X+X^2$ by $X-X^2$ cancels the cubic,
whereas squaring $X+X^2$ adds two cubic contributions. With a zero
tail the entire wrap disappears. Worst product loss at $H=1$ agrees
with the formal value for this construction only.

### Three scalar tests

For positive $H,\delta$ use the nonnegative roots

```math
H b^{2n-1}=\delta(1-b),\qquad n H a^{2n-2}=(n-2)\delta.
```

Return $y=\max(s,\min(1,\max(a,b)))$. Accept an inclusive
accuracy budget $L$ exactly when $R(y)\le L$.
The first left side minus its right side increases strictly from
negative to positive on the unit interval. It equals
$r^{n-1}(W-D)$ there for positive radii. Hence $D$ decreases strictly
until the unique crossing $b$. The second difference equals
$r^{n-1}W'(r)$, strictly increasing through zero at $a$.
After crossing, $W$ decreases until $a$ if that point still lies ahead,
then increases. This proves uniqueness even if clipping lands exactly
on a threshold. At $n=2$ one has $a=0$ and the cubic alone suffices
before clipping. At $n=3,H=M=1,\delta=2$, $a^4=2/3$ implies
$a\gt 3/4$, hence $a^5=2a/3\gt 2(1-a)$ and $3a^2\gt 1$.
Balancing alone loses strictly. If $a\ge1$ choose one.

For exact samples with positive tail bound choose only $s$ by strict
increase of $H r^n$. For zero tail and positive noise choose only one
by strict decrease of $D$. If both vanish all feasible radii tie.

The floor wins precisely when both signed differences at $s$ are
nonnegative. In particular the crossing test gives
$\delta\le Hs^{2n-1}/(1-s)$, with the additional stationary test
$\delta\le nHs^{2n-2}/(n-2)$ for $n\gt 2$.
For fixed $n,H\gt 0$ as noise tends to zero,
$b\sim(\delta/H)^{1/(2n-1)}$ by the crossing equation and $a/b\to0$.
Fixed height therefore eventually gives the floor and limiting loss
$Hs^n$. If height grows enough that $s\le b$, the loss instead satisfies
$R(b)\sim H^{(n-1)/(2n-1)}\delta^{n/(2n-1)}$.
Growth alone does not specify a regime.

### Changing the uncertainty or placement

* Add absolute noise of size $\eta$ to each **scaled** register and divide
  by $M^2$. This invertible change gives $\delta=\eta/M^2$ exactly.
  Increasing $M$ now improves both the floor and the effective noise.
  With fixed unscaled noise only the floor changes. Neither models relative
  roundoff.
* For one Euclidean ball of radius $\Delta$, use $\delta=\Delta/\sqrt n$.
  The ball contains this box and Cauchy–Schwarz bounds the sum of moduli
  by $n\delta$. Those are the only two properties used, and the erasing
  characters lie on the sphere. Matching the box's maximum total squared
  energy gives identical risk. Keeping the same numerical radius as a
  per-reading bound gives a smaller effective error.
* For distinct nodes $u,v$ of modulus $r$, write $d=|u-v|$ and $s=u+v$.
  From readings $y_u,y_v$ use the line with constant
  $(u y_v-v y_u)/(u-v)$ and slope $(y_u-y_v)/(u-v)$.
  In the absence of noise, subtract $C(X-u)(X-v)$ from
  $p=A+BX+CX^2$ to get the interpolant
  $(A-Cuv)+(B+Cs)X$. Thus the hidden quadratic affects **both**
  coefficients. The noise row sums are $2r/d$ and $2/d$.
  The exact minimax loss is

```math
\max\{Hr^2+2r\delta/d,\ H|s|+2\delta/d\}.
```

To see sharpness, start with $H(X-u)(X-v)$. For the constant row add
$\delta(2uv-sX)/(rd)$. For the slope row instead add
$\lambda\delta(2X-s)/d$, where $\lambda=-s/|s|$ if $s\ne0$ and
$\lambda=1$ otherwise. The slope perturbation points along $-Hs$
when that is nonzero. Each construction has sample moduli $\delta$.
Both signs factor into permitted inputs and admit erasure to identical
data. Separate witnesses suffice for maximum-coordinate loss.
Coincident nodes hide arbitrary multiples of $X-u$.

Since $d^2+|s|^2=4r^2$, positive noise forces antipodes for equality
with the grid. At zero noise the loss is $H\max(r^2,|s|)$.
For positive $H$ a distinct pair ties exactly when $|s|\le r^2$.
For zero $H$ and zero noise every distinct pair ties.
For example at $r=H=1$ the nodes $1,i$ hide a slope of magnitude
$\sqrt{2}$ even without noise. A bound using only linear slope
perturbations misses this loss.

This compares information at fixed common radius. With positive noise
and the same radius floor, strictness also excludes any non-antipodal
winner across feasible radii. No height classification of alternative
readouts, unequal radii or higher-dimensional placement follows.

### Reproduce the decision

Run [radius-check.py](radius-check.py) with Python 3.10+ from the
[reader route](../../../lean/statements/incidence.md#noisy-fourier-design).
The three increasing differences can be bisected with rational arithmetic
after clipping. Given a positive bracket $[l,u]$ for the returned radius,
use $l$ for the growing term and $u$ for denominators to bound risk
below, then reverse roles for the upper bound. The upper endpoint is
feasible. Increase precision if the interval straddles the requested
budget. Exact equality may remain unresolved by bisection.

The [evidence log](../../evidence/README.md#noisy-fourier-design) separates
exact comparisons, sampled products and machine arithmetic. Lean proves
the fixed-radius, optimisation and transfer results, including exact two-node risk.
The small-noise asymptotics and scalar work count
are paper deductions.

## Can other nodes beat the Fourier grid?

**On a common circle, no. With unequal radii, yes.** A deterministic choice
of each successive node from earlier readings cannot improve on the best
fixed list under the same list constraints.

Here is a decision at two products and slot height one. Take tail cap one
and absolute error $1/100$ per unscaled sample. For a tolerance of $1/4$,
reject every feasible common circle, even allowing feedback. Accept the
nodes $3/5,-2/5$. Their inverse has rows $(2/5,3/5)$ and $(1,-1)$.
The constant and slope risks are $6/25+1/100=1/4$ and
$1/5+2/100=11/50$. Every entry fits the height test below.
A circle requires $r\ge1/2$, so even its constant row costs at least
$1/4+1/100=13/50$. Moving the centre preserved separation while reducing
the hidden constant. This gives a strict comparison without solving the
unrestricted placement problem.

[Lean statements and reader commands](../../../lean/statements/incidence.md#arbitrary-node-recovery) · [Independent controls](../../evidence/README.md#arbitrary-node-recovery)

### A row test for arbitrary measurements

Let $y=Vc+Wh+e$ over the complex numbers. The low signal $c$ is
unbounded. The nuisance $h$ and noise $e$ vary independently in
centrally symmetric sets. The target is the entire signal, with maximum
absolute coordinate loss. A rule sees only the labelled readings and
knows the design. If the square block $V$ is singular, scale a nonzero
kernel vector and reverse its sign. When both uncertainty sets contain
zero there is no finite guarantee.

Otherwise put $A=V^{-1}$ and $B=AW$. For caps $|h_l|\le H_l$ and
$|e_j|\le\delta_j$ accept a tolerance $L$ exactly when

```math
\sum_l |B_{kl}| H_l + \sum_j |A_{kj}| \delta_j \le L
\qquad\text{for every } k.
```

Indeed $Ay-c=Bh+Ae$. For the reverse direction, fix one row.
For a nonzero entry $a$ choose the corresponding input equal to its
cap times $\overline a/|a|$. Use zero at zero entries or zero caps.
This makes all terms nonnegative real. Take $c=-Bh-Ae$.
The observations are zero even after reversing the signs of all
three vectors. The same answer to both signals must lose at least
$|c_k|$ on one. **Add the two contributions before taking the maximum.**
Different rows may have different witnesses. The argument covers
nonlinear estimators.

For a total noise ball of radius $\Delta$ replace the second sum by
$\Delta\sqrt{\sum_j |A_{kj}|^2}$. Cauchy–Schwarz gives the bound and
the conjugate row scaled to length $\Delta$ attains it, with zero for
a zero row. Either block can use either construction. More generally
each set must supply a row bound and a witness at its positive real
endpoint for this proof. Central symmetry alone need not align the
two supporting directions. The zero-observation reduction itself
requires no such phase alignment.

### From entries to products and slots

Use $n\ge2$ labelled nodes and the [same product experiment](#what-is-observed).
Set $V_{jk}=z_j^k$ for $0\le k\lt n$ and $W_{jl}=z_j^{n+l}$ for
$0\le l\lt n-1$. Distinctness is equivalent to invertibility by
polynomial root count. Repetition loses a direction even if two noisy
measurements at that point could be compared. Split a product at degree
$n$ to get the two blocks. In reverse, assemble the polynomial from the
two independent vectors and split its linear factors over the complex
numbers into groups of size at most $n-1$. Zero and constants also fit.
This makes both invisible signs actual products with unbounded low
coefficients. It does not give a model of bounded input factors.
Formal monomial error still differs from evaluated error as above.

For $|z_j|\le1$, scale both operand forms by the integer $M\ge1$.
The actual registers equal $M^2 p(z_j)$, the inverse slots are
$A_{kj}/M^2$, and every operand entry has modulus at most $M$.
Thus the marked separated program fits exactly when
$\max_{k,j}|A_{kj}|\le M^3$. Noise of modulus $\eta$ on each register
has effective cap $\eta/M^2$. Keep this location fixed in comparisons.
There are $n$ products of linear forms, quadratic dense application cost
and, for example, cubic scalar work to precompute a generic inverse.
These counts exclude bit costs, conditioning and policy execution.
The information lower bound allows arbitrary readouts. The slot price
belongs to this implementation alone.

The columns of $B$ are the low coefficients of the remainders of
$X^{n+l}$ modulo the monic node polynomial $Q=\prod_j(X-z_j)$.
For two nodes the first column is $(-uv,u+v)$, recovering the
[corrected slope as well as the constant](#changing-the-uncertainty-or-placement).
On a regular circle the common nth power $\gamma$ gives
$B_{kl}=\gamma$ at $k=l$ and zero elsewhere. Cyclic orthogonality
gives $A_{kj}=1/(n z_j^k)$, also after rotation or permutation.
The row test becomes exactly $R(r)$ above. For arbitrary nodes there
need be no such cancellation.

### A single witness for wrap and noise

Assume $0\lt r\le1$, $|z_j|\le r$, common tail cap $H$ and box
noise $\delta$. The argument also applies to a noise set containing
that box and satisfying $\sum_j|e_j|\le n\delta$, in particular the
aggregate ball at $\delta=\Delta/\sqrt n$. Write $q_i$ for the
coefficients of $Q$. Pick $i\lt n$ maximising $|q_i|$ over lower
coefficients, put $m=\max(1,|q_i|)$ and $k=\max(i,n-2)$.
The polynomial

```math
(H/m)X^{k-i}Q
```

vanishes at every node. Its degree is at most $2n-2$ and every tail
coefficient fits. The target magnitude at $k$ is $H|q_i|/m$, at
least $H|q_0|=H\prod_j|z_j|$. Add a monomial at **that same index**
of modulus $\delta/r^k$ with matching phase, choosing any phase at
zero. Its samples can be erased. Opposite signs give the lower bound

```math
H\prod_j|z_j|+\delta/r^{n-2}.
```

If the next-to-leading term dominates, the construction uses the last
row directly. There is no need to assume the penultimate row always
has enough tail mass. The constant row separately hides $H|q_0|$
using $HQ$, to which a constant perturbation can be added.

On a common circle the product is $r^n$. The final monomial gives the
other branch $\delta/r^{n-1}$. This proves the entire Fourier lower
bound for all angles. The last reproduction identity also gives

```math
1=\left|\sum_j A_{n-1,j}z_j^{n-1}\right|
\le r^{n-1}\sum_j|A_{n-1,j}|\le r^{n-1}nM^3.
```

The last inequality uses the slot test. Thus neither branch nor the
height floor can be improved by varying the angles. Use the
[three scalar tests](#three-scalar-tests) unchanged.

### Which lists tie?

For $n\ge3$ and either cap positive, a distinct common-circle list
ties exactly when all nth powers agree. There are only $n$ roots
of that equation, so this means a rotation and a permutation of
the regular polygon. If both caps vanish every distinct list works.
For two nodes retain the additional noiseless ties described above.

**Last noise branch.** For positive noise, equality in the last-row
triangle bound makes the masses $p_j=A_{n-1,j}z_j^{n-1}$ nonnegative
real with sum one. Reproduction gives $\sum_j p_j/z_j^d=0$ for
$1\le d\lt n$. Conjugation and common modulus give the corresponding
positive moments. The matrix with entries $p_j/z_j^k$ is therefore a
left inverse of $V$. In the reverse product its diagonal forces
$n p_j=1$ and the off-diagonal geometric sums force equal nth powers.
The inscribed box proves the same necessity for aggregate equality.
This differs from a rigidity argument assuming a pointwise bound
on each normalised inverse weight from the outset.

**Wrapped branch.** Take $H\gt0$. Each row already pays at least
$\delta/r^k$ by reproducing its own monomial. If $r\lt1$, equality
forces every lower $|q_i|\lt1$, since otherwise the shifted witness
would pay $H$ in place of $Hr^n$. Set $k=n-2$. The row sum of $|B|$
therefore cannot exceed $r^n$. Applying the inverse to $X^{n-2}Q$
gives

```math
q_0=-\sum_{l=0}^{n-2} B_{kl} q_{l+2}.
```

Since $|q_0|=r^n$, every term with $|q_{l+2}|\lt1$ must have zero
response. Only the last column can remain. Smaller shifts
$X^d Q$ with $0\le d\lt n-2$ then give $q_1=\cdots=q_{n-2}=0$.
At $r=1$ use row zero instead. The first tail column already costs
$|q_0|=1$, so later columns vanish in this row. Shifts with
$1\le d\le n-2$ give $q_2=\cdots=q_{n-1}=0$.

In either case $Q=X^n+aX^k+b$ with $k=1$ or $n-1$ and $b\ne0$.
The values $x=z_j^k$ are distinct. For $k=n-1$ equality of two such
powers would also imply equality of their nth powers, hence of the nodes.
Both $|x|$ and $|ax+b|$ are fixed. If $a\ne0$, two different circles
meet in at most two points. Equivalently substitute
$\overline x=|x|^2/x$ into the squared second constraint and clear
$x$ to get a quadratic with leading coefficient $a\overline b$.
Thus $a=0$. This step explains the dimension restriction.

### Checking all three triangle rows

Write $z_j=r w_j$, $|w_j|=1$, $a=\sum_j w_j$, $p=\prod_j w_j$,
$t=|a|$. The normalised cubic is
$X^3-aX^2+p\overline a X-p$ by conjugating the unit nodes.
In original scale put $s=ra$, $b=r^2p\overline a$, $c=r^3p$.
The two columns are

```math
(c,-b,s)^{\mathsf T},\qquad (sc,c-sb,s^2-b)^{\mathsf T}.
```

The slope sum is $r^2t+r^3|1-t^2|$. Up to $t=1$ its excess over
$r^3$ is $r^2t(1-rt)$, and above one the first term alone suffices.
Add the slope noise $\delta/r$ before comparing with the last row.
At $t=0$ the triangle is regular. At $t=r=1$ the last row pays
$H(1+|s^2-b|)$ before noise and can tie in the noiseless case, as
for $1,i,-i$. The constant row then pays $2H$ before noise, settling
the apparent exception for positive tail. With only noise, use
last-row rigidity.

### What can a policy learn?

At index $j$ the policy chooses a node from the previous $j$ returned
values. It makes exactly $n$ queries, counting repetitions. The noise
vector is indexed by query, including when it has one total budget.
Take the list produced by supplying only zeros. For either sign of
any invisible product on this list, induction on $j$ forces exactly
that query and response. The estimator can use the entire transcript.
It still gives the same answer on both signs.

For centrally symmetric errors containing zero the resulting bound
on every invisible signal suffices for fixed inversion. Indeed the
negative of the inverse error is itself such a signal. In the more
general noise sandwich, restrict the converse to the inscribed box
and use the sum bound for fixed-grid attainment. Consequently it is
enough to impose the circle and marked slot constraints on the zero
path. Constant policies attain the fixed optimum even if the constraints
are required on every path. No randomness, adaptive circuit price,
extra registers or factor access are included.

### Background and scope

The calculations use classical Lagrange interpolation and row norms.
Compare W. Gautschi, *On inverses of Vandermonde and confluent
Vandermonde matrices*, for inverse estimates. The indistinguishable
data argument belongs to deterministic optimal recovery, as in
C. A. Micchelli and T. J. Rivlin, *A survey of optimal recovery*.
N. S. Bakhvalov's work on optimal linear methods over convex classes
provides context for the role of symmetry. The zero-path argument here
is direct and uses the square unbounded-signal model. These are
background leads, without a verified full-text comparison or priority
claim. The [proof map](../../../lean/statements/incidence.md#arbitrary-node-recovery)
distinguishes checked statements from computational evidence.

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
