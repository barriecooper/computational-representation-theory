# Base change for the four-product diamond

When the weights of two paths vary, setting the parameter to zero can change which paths act independently. Start with the [four-register example](diamond-quiver-invariants.md). Write $R=\mathbb C[t]$. The two initial arrows $b_L,b_R$ leave vertex $0$, and the terminal arrows $c,e$ enter vertex $3$ from $1,2$, respectively. Write $p=c b_L$, $q=e b_R$. A matrix unit is indexed by target and source, so composition reads from right to left.

## The polynomial image and its fibers

The polynomial final left operand is $`\mathrm{registerForm}_1-t\,\mathrm{registerForm}_0`$, with the earlier three stages and final right operand lifted by constant polynomials. Lean evaluates the full operand array at every $a\in\mathbb C$ and recovers the existing four-product family. The action weights are $(1,1,1,-t)$; evaluation gives the actual chronological arrow coefficients $(1,1,1,-a)$. The symbolic parameter belongs to the coefficients of the circuit. The input value $x=1$ is the earlier choice used in extracting the chronological representation.

The two actions at weights $(1,1,1,0)$ and $(1,1,1,-1)$ jointly retain all ten path coordinates over any commutative ring. Their joint image is a unital algebra with the same concatenation as the accepted complex path algebra. In particular the weighted polynomial action is an algebra homomorphism from a fixed $R$-algebra. Its kernel is precisely $R(tp+q)$. The equation on the long path is $p_0-tq_0=0$ for coefficients $p_0,q_0$, and the terminal arrow equation $t e_0=0$ forces $e_0=0$ over $R$.

For the nine-coordinate quotient the relation is $q=-tp$. The proof realizes it in a pair of matrix algebras. The first component is the actual weighted action, and the second is the restriction to vertices $2,3$ with the unweighted terminal arrow. The latter retains $e$ and factors through the relation. The quotient has a linear equivalence to four vertex, four arrow and one long-path coordinate, and it has their actual basis over $R$. Projection to the first matrix is an algebra isomorphism over $R$, and the formal first isomorphism theorem identifies the nine-coordinate algebra with the quotient of the fixed path algebra by the weighted action kernel. In its image, the basis vector $e$ is $-tE_{32}$.

Evaluation gives a surjective ring homomorphism from the polynomial quotient to the corresponding nine-coordinate complex algebra $A_a$. Its kernel consists exactly of multiples of $t-a$, with representatives lifted by constant coefficients. Lean identifies the fiber as an actual ring quotient by this evaluation kernel. In the ordinary tensor interpretation (paper), it computes $A_R\otimes_R R/(t-a)$.

Evaluating the polynomial matrices entrywise and projecting the abstract fiber to the actual action image $B_a$ give the same result. For $a\ne0$, $A_a\to B_a$ is an algebra isomorphism. At zero it is still surjective, with precisely the one-dimensional kernel $\mathbb C e$. Thus $A_0$ has dimension nine and the relation $q=0$; $B_0$ has dimension eight and loses both $e$ and $q$.

Let $I\subseteq M_4(R)$ be the polynomial image. Lean checks that the annihilator of the class of $E_{32}$ in $M_4(R)/I$ is exactly $(t)$. In particular $E_{32}$ has nonzero class and $tE_{32}\in I$. As a paper explanation, apply base change at $t=0$ to $0\to I\to M_4(R)\to M_4(R)/I\to0$. Since the matrix module is free, the kernel of $I/tI\to M_4(\mathbb C)$ is the $`\mathop{\mathrm{Tor}}_1^R(\mathbb C,M_4(R)/I)`$ term. The two-term free resolution of $`R/(t)`$ identifies this term with the elements killed by $`t`$ in the cokernel. The class of $E_{32}$ maps, up to the sign convention, to the class of $tE_{32}$ in $I/tI$. The image $I$ is itself free, and specialization fails to preserve its inclusion.

## Matrix support and path length

Lean proves equality of all $B_a$ for $a\ne0$ as subalgebras of $M_4(\mathbb C)$. Their support is the four diagonal entries and the five entries for comparable distinct vertices. These independently variable entries describe the diamond incidence algebra with the chosen index convention. For $B_0$ the sole additional condition is $m_{32}=0$. This is the path algebra of the remaining oriented tree in its matrix realization. In either case the endpoint entry $m_{30}$ survives. The equality of the nonzero images leaves intact the parameter dependence of the marked path-algebra maps and of the annihilator ideals from Issue #194.

The coordinate groups give the path-length decomposition. The homogeneous dimensions are $(4,4,1)$ for $B_a$, $a\ne0$, and for every $A_a$, and $(4,3,1)$ for $B_0$. Lean checks the product law, homogeneity in the sum of the lengths, cube zero for three positive-degree inputs, and multiplicativity and surjectivity of diagonal projection. The checked vertex matrix units and corner projection reduce the corner spaces to the supported matrix entries. The matrix support identifies the nonzero corners $e_j B_a e_i$, each one-dimensional, at the supported entries $(j,i)$. For $A_a$ the four vertex coordinates and five positive-degree coordinates give the same corners as the active diamond, including $e_3 A_0 e_2=\mathbb C e$. As a paper consequence over $\mathbb C$, the positive ideal is the Jacobson radical since it is nilpotent and its quotient is $\mathbb C^4$. The grading here counts paths in the fixed quiver.

## Source simple and dual comparison

[The continuation](diamond-column-homology.md) bundles the actual projective modules and certifies the homology of the scalar-extended source complex.

Use left columns $P_i=B e_i$. The source column has basis $e_0,b_L,b_R,p$ and the two middle columns have bases $(e_1,c)$, $(e_2,e)$. For $A_a$ the checked sequence of column coordinates is

$$
0\longrightarrow P_3(-2)\xrightarrow{z\mapsto (azc,ze)}
P_1(-1)\oplus P_2(-1)
 \xrightarrow{(v,w)\mapsto v b_L+w b_R}
P_0\longrightarrow S_0\longrightarrow0 .
$$

The middle map in these bases sends $(v_0,v_1,w_0,w_1)$ to $(0,v_0,w_0,v_1-aw_1)$. Its kernel is spanned by $(0,a,0,1)$; the head map reads the diagonal coordinate. Lean derives the columns by right multiplication by the vertex idempotents. It checks the maps by right multiplication by arrows, their compatibility with left multiplication, linearity, exactness, and the two endpoint conditions. At $a=-1$ this is the incidence algebra with all arrows represented by unscaled matrix units, and the relation vector is the difference of the two terminal paths. At $a=0$ it is the right terminal vector in $A_0$. In the actual image $B_0$, $P_2$ consists of its diagonal coordinate and the middle map is injective, $(v_0,v_1,w_0)\mapsto(0,v_0,w_0,v_1)$. Lean checks this exact shorter sequence and its left-action compatibility in coordinates.

For the paper homological interpretation each left column is a direct summand of the regular module, via right multiplication by its vertex idempotent. The simple at vertex $1$ has a length-one resolution with kernel $P_3(-1)$ generated by $c$; vertex $2$ has the corresponding resolution via $e$ when $e$ survives, and otherwise is already projective. Vertex $3$ is projective. Applying $\mathop{\mathrm{Hom}}_B(-,S_3)$ to the source resolution leaves just the degree-two one-dimensional term for the active incidence algebra and for $A_0$, and gives zero in degree two for $B_0$. These are groups over the image or family quotient algebras. The linear shifts in the simple resolutions give ordinary Koszulity by the standard criterion. Projectivity, the Ext computation and the Koszulity conclusion here are paper arguments.

Over the semisimple vertex algebra, use bimodule dual arrows with their endpoints reversed and pair a reversed path with the corresponding forward path, giving the diagonal pairing in the two length-two bases. The incidence relation $p-q$ pairs to $x-y$ against $xp^\vee+yq^\vee$, giving dual relation $p^\vee+q^\vee$. At the special family relation $q$ the orthogonal relation is $p^\vee$. These duals have dimensions $(4,4,1)$. The tree has no length-two relation, so its quadratic dual kills its only input length-two path and has dimensions $(4,3,0)$. For the paper matrix identity, let $D$ be the arrow adjacency matrix in target–source order and $L=E_{30}$. The primal Hilbert matrix is $I+sD+s^2L$; the dual transpose at $-s$ is $I-sD+s^2 L$ for the diamond and $I-sD$ for the tree. Here $D^2=2L$ or $D^2=L$, respectively, and the other positive products involving $L$ vanish. In both cases the product is $I$. This example exhibits ordinary linear resolutions and gives a calibration for a later search for failures of exactness in larger diagram algebras.

## Relation to the programme

The torsion mechanism is comparable to the earlier contracted-presentation relation $t(y-x)$. There the torsion lies in the quotient of the polynomial coordinate ring of the presentation. Here it lies in an ambient matrix cokernel for a concrete representation, while the image algebra itself is free. The exceptional point is detectable by a vanishing arrow and by the image dimension, and the two special algebras have different source homological behavior. This is structural information extracted after chronological transfer has forgotten some circuit data. It is complementary to maximal-extension and geometric-degeneration investigations, where one must likewise track what changes under specialization or enlargement. The dual calculation is a small test of the proposed algebra–coalgebra and diagram-ideal direction. The calculation leaves computational lower bounds, general diagram ideals, and larger category or derived infrastructure open.

[Thesis and researcher direction](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7454701902) · [Representation morphisms](../../research/representation-morphisms.md#specialization) · [Register quiver transfer](register-quiver-transfer.md) · [Programme](../../research/programme.md)

## Hermitian image projections and inverse sensitivity

Identify the ambient complex matrices with Euclidean coordinates
indexed by their entries. The actual image of the path action is the
coordinate subspace supported on the four diagonal slots, the four
arrow slots and the common terminal path slot. At parameter zero the
last arrow slot \((3,2)\) is removed. The resulting projection is the
entrywise mask. Its generic rank is nine and its exceptional rank is
eight, while the abstract specialized free family retains rank nine.

Along the indexed nonzero parameters \(1/(j+1)\) the image projections
are constant in the common matrix ambient. Their closed-tail locus is
the generic projection, which retains the terminal matrix unit. The
actual special projection kills that unit. Any normalized family
coordinate witness mapping to the unit has last-arrow coefficient
of magnitude \(j+1\). Both the rank loss and the inverse amplification
refer to the supplied action and its auxiliary coordinate metric, with
the polynomial parameter torsion interpreted as in the earlier
specialization comparison. [Checked statements](../../../lean/statements/incidence.md#hermitian-deformation-and-boundary-relations)


## Interacting terminal branches

The two weighted terminal arrows belong to one diamond, with a common
source, sink and terminal matrix entry. At weights $a,b$ over a
commutative ring, the actual matrix image has six free coordinates
and three further coordinates in the ideals $(a)$, $(b)$ and $(a,b)$.
The first two ideals record individual arrows. The last is their sum
because the length-two paths act on the same matrix entry. Coefficient
maps commute with the actual action, and a surjective coefficient map
induces a surjection of these image algebras.

With $a=z(z-1)$ and $b=z(z+1)$ over $\mathbb C[z]$, the polynomial
image has rank nine, and the terminal ideal equals $(z)$. Its
coordinate cokernel is $\mathbb C[z]/(z)$. The numerical image has
rank nine off $`\{0,1,-1\}`$, rank eight at $1$ and $-1$, and rank six
at $0$. At either single-arrow defect the other branch still spans
the shared terminal coordinate. At the common root both branches fail.

Over the polynomial ring the terminal kernel is generated by
$(z+1,-(z-1))$. At zero its specialization is the diagonal line,
while the numerical kernel contains the entire two-coordinate
terminal space. In particular the numerical kernel element $(1,0)$
cannot be specialized from a polynomial terminal relation.
[Shared terminal calculation](../../../lean/CRT/Homological/Quivers/Results/Diamond/SharedTerminal.lean)

## Specializing the resolution

Over a domain, let $d\ne 0$ and $au+bv=1$. The columns $(b,-a)$
and $(u,v)$ form an invertible matrix taking the row $(da,db)$
to $(0,d)$. The first column includes the relation module. Projection
to the second coordinate maps cycles onto the kernel of multiplication
by $d$ with exactly the first-column boundaries as kernel. This
comparison still works when the common factor specializes to zero.

For the diamond take $d=z$, $(a,b)=(z-1,z+1)$ and
$(u,v)=(-1/2,1/2)$. At zero the diagonal quotient is identified with
$\mathbb C$ by the difference, sending $(1,0)$ to one. This sign
convention reverses the residual row. At every nonzero point the
terminal homology vanishes.

For the full action, first evaluate the six unrestricted entries and
the three coefficients of $z(z-1),z(z+1),z$. Multiplication by the
evaluated generators then gives the actual matrix. Numerical path
relations map onto the kernel of this second step. To lift a relation
with zero obstruction, take its constant lift and subtract the image
of its free coordinates under the split section. The correction
evaluates to zero. Thus the quotient by liftable relations has
dimension three at zero, one at either single-arrow root and zero
elsewhere. Quotienting ambient polynomial matrices by the sum of
the polynomial image and matrices vanishing at the point gives
the full numerical cokernel.

[Explicit comparison](../../../lean/CRT/Homological/Quivers/Results/Diamond/TerminalResolution.lean)

### Derived specialization

Write $R=\mathbb C[X]$. A split surjection onto the presentation
coordinates lets one correct a lifted relation by the section of its
coordinate error. For nonzero polynomial diagonal entries the defect
is the space of functions on the indices vanishing at the evaluation
point. Each vanishing entry contributes one dimension, even for a
positive power of a factor. The full ambient polynomial cokernel is

$$
R^7\oplus R/(X(X-1))\oplus R/(X(X+1))\oplus R/(X).
$$

[Split correction and residues](../../../lean/CRT/Homological/Quivers/Results/Diamond/DiagonalSpecialization.lean)

Give $\mathbb C$ the action by evaluation at $z$. Mathlib's `Tor'`
derives tensor in the first argument. For an injective finite free
presentation differential, the two-term projective resolution computes
its first derived object after tensoring with this evaluation module.
The free tensor comparison intertwines the differential with the
evaluated matrix. First homology is its kernel. This also identifies
the cyclic terminal calculation with the earlier explicit homology.
[Resolution and comparison](../../../lean/CRT/Homological/Quivers/Results/Diamond/PresentedTor.lean)

For the whole action, the nine frame columns in sixteen ambient
coordinates present the actual cokernel. The specialization square
and obstruction quotient identify its first Tor object as an
$R$-module with numerical relations modulo liftable ones, carrying
the evaluation action. The complex dimensions are three at zero,
one at either of $1,-1$ and zero elsewhere. This is a comparison for
these presentations. It gives neither general exactness of evaluation
nor an identification with ordinary overlap cohomology.
[Action comparison](../../../lean/CRT/Homological/Quivers/Results/Diamond/ActionTor.lean)

## Finite jets and multiplicity

Let $R=\mathbb C[X]$, $x=X-z$ and $J_m=R/(x^m)$. The length $m$
jet keeps the first $m$ Taylor coefficients at $z$. For $m=1$ this
is evaluation. The first Tor functor computed by resolving its first
variable satisfies

$$
\mathrm{Tor}_1^R(J_e,J_m)\cong
\ker(x^e:J_m\to J_m)\cong J_{\min(e,m)}.
$$

The tensor unitor turns the differential into multiplication by $x^e$.
When $e\le m$, multiplication by $x^{m-e}$ identifies the shorter jet
with this kernel. When $m\le e$ the whole module survives. Restricting
the module equivalence to complex scalars gives dimension $\min(e,m)$.
For a finite diagonal presentation the tensor comparison acts in each
coordinate. Taking a positive power leaves the point support unchanged
but can change this jet length.
[Cyclic and diagonal calculation](../../../lean/CRT/Homological/Quivers/Results/Diamond/JetTor.lean)

### Powered interacting action

Put $w=x^e$ for $e>0$. Use the actual shared terminal weights
$w(w-1),w(w+1)$ with terminal generator $w$. Over the polynomial ring
the nine frame coordinates inject into the sixteen ambient entries.
Tensoring this presentation with a commutative algebra gives the frame
map over that algebra. The comparison uses the explicit matrix entries
on pure tensors and the frame isomorphism.

For a surjective reduction the kernel of the path obstruction consists
precisely of reductions of polynomial relations. In fact, after the
frame coordinates vanish the remaining pair $a,b$ satisfies
$(w-1)a+(w+1)b=0$. Lift just the scalar $(a+b)/2$ and multiply by
the pair $(w+1,1-w)$. This also works when the reduction has no ring
section. Quotienting relations by this liftable subspace identifies
the resulting module with the specialized frame kernel.

In $J_m$, the element $w$ is nilpotent, so $w-1$ and $w+1$ are units.
The three terminal coordinates each contribute the annihilator of
$w$. For the full ambient action cokernel $N_e$ this yields

$$
\mathrm{Tor}_1^R(N_e,J_m)\cong (J_{\min(e,m)})^3.
$$

At the centre, exponents one and two both give dimension three at
jet length one. At length two the dimensions are three and six.
This comparison is local at $z$. Changing $e$ can also move roots of
$w-1$ or $w+1$ elsewhere. The argument makes no identification with
ordinary overlap cohomology.
[Base change, path lifting and dimension](../../../lean/CRT/Homological/Quivers/Results/Diamond/JetAction.lean)

## Pencil jets

Given a polynomial-module splitting of the cokernel of $XI-B$ into cyclic
blocks of lengths $b_i$ at one center, first-variable Tor in degree one
against the jet of length $m$ identifies with the product of jets of lengths
$\min(b_i,m)$. The dimension increment from $m$ to $m+1$ counts lengths
greater than $m$. Differencing again recovers positive block counts.
For partitions $(1,1,1,1),(2,2),(3,1),(4)$ the profiles at lengths one
through four are respectively $(4,4,4,4),(2,4,4,4),(2,3,4,4),(1,2,3,4)$.
Saturation at one means the centered matrix vanishes. For multiplicity
$2s$ at that center, saturation at $s$ gives precisely the annihilation
test in the [regular pencil criterion](regular-pencils.md#when-the-rank-bound-is-attained).

Coprimality kills the off-center kernel. The comparison from Tor to
cycles commutes with augmentation-compatible chain lifts for fixed
second module when incoming boundaries vanish. Constructing arbitrary
mixed-center splittings and transporting maps through those choices
remain separate obligations. [Lean sources](../../../lean/statements/incidence.md#regular-pencils-and-sharp-approximation)

## Intrinsic cycles and liftability

There is also a direct comparison which needs no splitting. Work over a
commutative domain $R$. Suppose $P:M\to N$ is injective and $N$ is
torsion-free. Write $V=N/P(M)$ and fix $a\ne 0$. The kernel of
$P\otimes_R R/(a)$ identifies with the submodule $V[a]$ killed by $a$.
When $M,N$ are projective the two-term resolution also identifies both
with first-variable $\mathrm{Tor}_1^R(V,R/(a))$.

Every tensor here has a representative $v\otimes 1$. In free coordinates
these are just the entries of $v$ modulo $a$. A cycle gives $Pv=aw$.
Send it to $[w]$. Cancellation makes $w$ unique for fixed $v$, and changing
$v$ by $ab$ changes $w$ by $Pb$. The formula respects sums and scalars.
Conversely lift any killed class to $w$, write $aw=Pv$ and reduce $v$.
Injectivity of $P$ gives uniqueness of this preimage for fixed $w$.

For $QF=GP$, lifting with $Fv,Gw$ gives the induced maps on kernels
and cokernels. The chain lift has degrees one and zero given by $F,G$.
Composing the fixed-second-variable naturality square with the cycles
inclusion proves the formula for the categorical Tor map. Changes of
the second variable are checked on the tensor kernels themselves.
When $ra=bs$, the coefficient map sending $1$ to $r$ sends the class
of $w$ to the class of $sw$. In particular let $J_m=R/(u^m)$ with
$u\ne0$. Reduction from length $m+1$ to $m$ multiplies the killed
class by $u$. Multiplication by $u$ in the reverse jet map includes
the killed classes unchanged. This includes $J_0=0$.

A length-one cycle lifts to length $m+1$ exactly when its class belongs
to $u^m V$. Indeed any such preimage is killed by $u^{m+1}$. A square
preserves lifts, and a left inverse on cokernels reflects them. Injectivity
alone is insufficient. For a nonunit $u$, the injection $R/(u)\to R/(u^2)$
given by multiplication by $u$ comes from $F=1,G=u$ on the presentations.
The class of one cannot lift to length two in the source. Its nonzero image
can lift in the target.

For $P=XI-B$ over $\mathbb C[X]$, monicity of the determinant gives
injectivity. The constant-column comparison identifies multiplication
by $u=X-z$ with $F=B-zI$. Thus the dimension at length $m$ is
$d_m=\dim\ker F^m$. The image of length $m+1$ in length one is
$F^m(\ker F^{m+1})$. These spaces decrease, with dimensions
$d_{m+1}-d_m$ by rank-nullity. Under a supplied cyclic decomposition at
this center, the second differences above count blocks using the same
actual pencil. The four profiles above are also checked directly on
upper shifts with superdiagonals $(0,0,0),(1,0,1),(1,1,0),(1,1,1)$.
For a size-two nilpotent block together with two identity coordinates,
the first two nullities at zero are one and two, and the first at one is
two. See the [all-center test](regular-pencils.md#testing-all-centers)
and [Lean statements](../../../lean/statements/incidence.md#intrinsic-jets-and-optimal-programs).

## Reflection detects splitting

In the [pencil test](regular-pencils.md#testing-all-centers) we counted how many vectors lift. Here we need to know **which** vectors lift. A complex polynomial module is a vector space with a chosen endomorphism giving the action of $X$. A module map $f:V\to W$ intertwines the two actions $T,S$, so $fT=Sf$. At a center
$z$ put $F=T-zI$, $G=S-zI$ and define the source layer
$H_m(V,z)=\ker F\cap F^m V$. These are exactly the terminal vectors
in the [lift test](#intrinsic-cycles-and-liftability). For finite-dimensional
$V$, the following are equivalent.

* There is a linear $g:W\to V$ with $gS=Tg$ and $gf=I$.
* For every $z,m$ and every $v\in\ker F$, if $f(v)\in G^mW$ then
  $v\in F^mV$.
* The same reflection holds at the finitely many source eigenvalues and
  $0\le m\le\dim V$.

A retraction reflects witnesses by applying $g$ to a preimage. Conversely,
the [paper proposal](https://github.com/barriecooper/computational-representation-theory/pull/290#issuecomment-7681544021)
uses compatible chain bases. The checked proof constructs corrections
one eigenvector at a time. It permits arbitrary target dimension.

Choose an intertwiner $g$ maximizing the dimension of $\ker(I-gf)$.
The zero map is a candidate. If the error has nonzero image, that invariant
image contains an eigenvector $b\ne0$. Choose the greatest $m$ for which
$b=F^m v$. Stabilization of the kernels of powers gives $m<\dim V$.
By reflection $f(b)$ survives modulo $G^{m+1}W$. Choose a linear functional
$\phi$ on that quotient taking value one there, and pull it back to $W$.
Then

$$
a(w)=\sum_{i=0}^m \phi(G^{m-i}w)F^i v
$$

satisfies $aG=Fa$ because the two boundary terms vanish. Also $af(b)=b$.
Replace $g$ by $g+a(I-fg)$. The error becomes $(I-af)(I-gf)$, whose kernel
contains the old kernel and also a preimage of $b$. This contradicts
maximality. In particular injectivity is a consequence of reflection.

Commuting with $X$ implies polynomial linearity by induction. For a
compatible square of injective presentations with torsion-free ambient
targets and finite-dimensional source cokernel, reflecting the actual
truncation lifts on tensor kernels is therefore equivalent to splitting
the induced map of cokernels. In a short exact sequence, reflection for
the injection is equivalent to an equivariant section of the quotient.
The same coordinate inclusion into two trivial chains splits, while into
the socle of a length-two chain it fails at depth one. These are existence
tests and give no effective algorithm for computing a section.
[Lean statements](../../../lean/statements/incidence.md#generated-algebras-and-lift-reflection)

[Related mathematics and references](../comparisons.md#purity-and-finite-tests)


[Issue #196](https://github.com/barriecooper/computational-representation-theory/issues/196) continues the [fixed path algebra computation](diamond-quiver-invariants.md) from the accepted merge `6dccaafc130ee900ab7ece9079cb513bf88dc551`.
