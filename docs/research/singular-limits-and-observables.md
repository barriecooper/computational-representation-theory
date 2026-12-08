# Singular limits of differential lifts and extension of observables

[Research overview](README.md)

Exploratory, unformalised proofs for [Issue #68](https://github.com/barriecooper/computational-representation-theory/issues/68). We use the fixed raw block construction of [regular deformation and specialization](regular-deformation-and-specialization.md). For the distinction between sections and special fibres, see [deformation and obstruction](../mathematics/incidence/deformation-and-obstruction.md). Later Lean work checks specific specialization examples, including the loss of a reciprocal witness while its square reading extends. The analytic limit arguments below remain prose. [Checked specialization](../mathematics/transformations/specialization-certification.md)

## States, fields and limits

Let $t$ range over a complex disk $D$ centred at zero and write $`D^*=D\setminus\{0\}`$. Take $x$ scalar and a square polynomial residual $F(t,x,y)$, with $y\in\mathbb C^m$. A regular branch satisfies $F=0$ and $\det J\ne0$, where $J=D_yF$. Choose a fixed admissible block partition and retain its auxiliary slots. The consistent state over $x$ consists of $y$ and $R_i=1/\Delta_i$ or $B_i=J_i^{-1}$, where $J_i$ is the diagonal block and $\Delta_i=\det J_i$. A selected observable is a specified reading of the branch, for example a polynomial in $t,x,y$, possibly with auxiliary coordinates.

Coefficient evaluation at zero gives the ambient raw field, including its clock and auxiliary derivatives, by the polynomial identities of the regular specialization note. This holds even if the specialized consistency locus is empty over some inputs. Questions about limits of $y$, limits of auxiliary slots, and limits of selected readings each require information about the chosen branches.

Suppose along some approach $t\to0$ we have $x\to x_0$ and $y\to y_0$ with finite limits. Continuity gives $F(0,x_0,y_0)=0$. If the full consistent state has a finite limit, the polynomial identities $R_i\Delta_i=1$ and $B_iJ_i=I$ pass to that limit. Each limiting diagonal block is invertible, and $\det J=\prod_i\Delta_i$ gives regularity of the limiting zero in this square presentation. Conversely, given a finite internal limit that is regular, continuity of reciprocation and inversion gives the unique consistent auxiliary limits.

If the finite internal limit is singular, some fixed diagonal block has $\Delta_i\to0$, by that same determinant product. A reciprocal slot for such a block has $|R_i|\to\infty$. For an inverse slot take a unit vector $v$ in the kernel of the limiting $J_i$. Then $`1=\|B_iJ_iv\|\le\|B_i\|\|J_iv\|`$, and $`\|B_i\|\to\infty`$, using the Euclidean operator norm or any equivalent matrix norm. This conclusion holds along the specified approach, including a convergent subsequence of internal states. A singular cluster point alone gives unboundedness near that cluster and allows other approaches to have bounded auxiliaries. For mixed lifts the divergence statement applies to the type of slot chosen for each singular block.

## Domains and extension

For each $t\ne0$ we can study an $x$-holomorphic branch $y_t$ on a fixed open $U$, or a pointed germ at $`x_*`$ with a representative on some $`U_t\ni x_*`$. For a pointed germ, a finite $k$-jet limit is convergence of its derivatives through order $k$ at $`x_*`$. Even convergence at every fixed jet order does not supply a common domain or bounds on it. Pointwise convergence on $U$ tests each input separately. Locally uniform convergence means uniform convergence on every compact subset of $U$. For holomorphic branches or readings on $U$, the latter yields a holomorphic limit and locally uniform convergence of every fixed $x$-derivative by Cauchy's formula on smaller disks. Shrinking $U_t$ can leave only the base point available for all sufficiently small parameters.

If a branch component or observable $h(t,x)$ is jointly holomorphic on $`D^*\times U`$ and locally bounded across $`\{0\}\times U`$, it extends uniquely to $D\times U$. Here local boundedness means a uniform bound on a punctured parameter disk times an $x$-neighbourhood of each $x_0\in U$. For fixed $x$ the bound gives the one-variable removable singularity theorem. The parameter Cauchy integral on a small fixed circle then gives the extension inside that circle, holomorphic in both variables. The local extensions agree by uniqueness. Continuity on compact product sets gives locally uniform convergence in $x$, and the derivative convergence just described follows. A finite locally uniform limit on $U$, under joint holomorphy on the punctured product, supplies the local boundedness used here. Sectorial families and varying input domains require a separate argument. Extension of a reading gives no conclusion about extension or regularity of the internal branch.

A formal $x$-jet limit is coefficientwise through all orders; it need not be an analytic germ. For instance, truncations of $\sum_{k\ge0} k!x^k$ converge in the formal $x$-adic topology. A formal Laurent series in $t$ has only finitely many negative exponents, and formal $t$-adic convergence concerns stabilization modulo successively higher powers of $t$. Such data impose no analytic convergence radius. An actual holomorphic function on a punctured product has Laurent coefficients given by parameter Cauchy integrals, holomorphic in $x$. It extends when its principal part vanishes, and is meromorphic with pole order bounded by $p$ if all powers below $-p$ vanish. The Laurent expansion converges locally uniformly on compact subannuli and compact input subsets by the Cauchy estimates. A reading can cancel poles present in its state coordinates.

## Dividing residuals and changing coordinates

In $A=\mathbb C[t,x,y]$, let $I$ be the residual ideal. The punctured constraint scheme uses $IA[t^{-1}]$. Its scheme-theoretic closure in the same affine space is cut out by the kernel of $A\to A[t^{-1}]/IA[t^{-1}]$. This kernel is $I:t^\infty$, since clearing a power of $t$ characterizes membership back in $A$. Specialization of the original ideal and specialization after contraction can therefore give different fibres. Dividing a common row factor $t^k$ preserves the localized ideal and may remove a vanishing Jacobian factor. The divided ideal equals the contraction if multiplication by $t$ is injective on its quotient. In general contraction saturates the whole ideal, and the closure of the entire punctured scheme need not describe limits of a selected regular branch on its specified input domain. For example $F=y(y-1)$ is already saturated, while the branch $y=0$ reaches only one component of the special fibre. Saturation by $t$ does not generally remove multiplicities supported over the punctured disk, as $F=(y-x)^2$ illustrates.

Let $z=\Phi(t,x,y)$ be a holomorphic change of internal coordinates on the punctured region, with inverse $y=\Psi(t,x,z)$. Along $x'=1,\ t'=0$, an internal velocity $V$ gives

```math
z'=\Phi_x(t,x,\Psi)+D_y\Phi(t,x,\Psi)\,V(t,x,\Psi,\text{auxiliaries}).
```

In particular $z_i=t^{k_i}y_i$ gives $`z_i'=t^{k_i}V_i(t,x,(t^{-k_j}z_j)_j,\text{auxiliaries})`$. With old auxiliary slots retained, a term $`t^a x^b y^\alpha`$ times an auxiliary monomial in $`V_i`$ acquires exponent $`a+k_i-\sum_j k_j\alpha_j`$. Auxiliary changes obey the same chain rule. The initial values must also change, including $`z(t,x_*)=\Phi(t,x_*,y_t(x_*))`$ and any newly reconstructed reciprocals or inverses. Pullback of the residual gives $D_z(F\circ\Psi)=J D_z\Psi$. In the power rescaling its determinant for the full square system is $t^{-\sum_j k_j}\det J$ at the substituted state, before any row operations. The corresponding full reciprocal acquires the factor $t^{\sum_j k_j}$; multiplying residual rows by additional powers changes this factor accordingly. Negative exponents can survive, and nonlinear changes can introduce nonpolynomial terms or change degree.

## Controls and resource counts

Count $n$ with the clock and all internal coordinates and raw reciprocal slots, with $t$ frozen and excluded. Let $D$ in a pair $(n,D)$ denote exact maximum total field degree in those coordinates; coefficients are in $\mathbb C[t]$ or, where indicated, $\mathbb C[t,t^{-1}]$. Counts concern the ambient field, before restriction to consistency. Reading costs and coefficient encoding are separate. Below a reduced count uses the constant-pivot substitution of the regular specialization note.

- **$ty=x$.** On any fixed input disk centred at zero the branch is $y=x/t$, with $R=1/t$, $y'=R,\ R'=0$. Its raw pair is $(3,1)$, reduced to $(2,0)$ with coefficient $1/t$. At the pointed input zero the internal value stays zero, but its first $x$-derivative diverges. Reading $y$ itself has a parameter pole at each $x\ne0$ in the disk. The raw specialized field still exists, though the fibre constraint is $x=0$.
- **$ty=tx$.** On the same domain $y=x$ and $R=1/t$. The old field $y'=tR,\ R'=0$ has generic raw pair $(3,1)$. At zero all $y$ satisfy the original constraint, with no consistent reciprocal. Division gives $y=x$, raw reciprocal $1$ and reduced pair $(2,0)$; reducing the old field for $t\ne0$ gives that same reduced pair. In each raw lift the clock velocity is $1$.
- **$ty=1$.** On a fixed input disk the internal value $1/t$ diverges and the old auxiliary is $1/t$. Readings $ty$ and $tyx$ equal $1$ and $x$. The change $z=ty$ gives $z=1$, with new reciprocal $S=tR=1$. Both fields have raw pair $(3,0)$ and reduced pair $(2,0)$; the rescaling makes the initial internal and auxiliary values finite and gives readings $z,zx$. The original fibre at zero is empty.
- **$y^2=x+t$.** For each $t\ne0$, choose a square root at $`x_*=0`$ and extend it on $|x|<|t|$. The derivative $y_x(0)=1/(2y(0))$ diverges in modulus, and the branch point $x=-t$ eventually lies in any fixed disk about zero. A holomorphic square root across a simple zero is impossible by the order of vanishing. The pointed branches need not be jointly single-valued around the puncture, since $y(t,0)^2=t$. The reading $y^2=x+t$ nevertheless extends jointly on every fixed product disk. Its zero-parameter reading $x$ has no holomorphic internal lift for $y^2=x$ on a disk about zero. The raw field has $y'=R,\ R'=-2R^3$, giving $(3,3)$.
- **A squared limiting residual.** For $F=(y-x)^2+t(y-x)$ the branch $y=x$ on a fixed disk stays finite and regular for $t\ne0$, with $R=1/t$. With $J=2(y-x)+t$, the raw field has $y'=RJ,\ R'=-2R^2(RJ-1)$ and pair $(3,4)$. The limiting residual $(y-x)^2$ has the same zero set as $y-x$ but vanishing internal derivative there. The reduced lift for $y-x$ has pair $(2,0)$. Dividing a common $t$ factor cannot produce it.
- **A fixed product with no special internal lift.** Take $F=(ty-1)(y^2-x)$ on $0<|t|<1/2,\ |x|<1$, and choose $y=1/t$. Its pivot on the graph is $t(t^{-2}-x)\ne0$. The reading $h=(1-ty)y^2+tyx$ equals $x$ throughout and specializes to $y^2$. The residual specializes to $x-y^2$. The simple zero at $x=0$ precludes a holomorphic internal graph on the common disk, although the fibre has solutions at every input. Here the reciprocal tends to zero on compact input sets while $y$ diverges. The finite-state hypothesis in the regularity test is essential. The raw field has $y'=R(ty-1)$ and $R'=-R^2[-t+(6ty-2)R(ty-1)]$, of exact pair $(3,5)$.

### A singular rescaling of a cyclic pair

Take $tu=x+v^2,\ v=(tu)^2$ and rescale by $z=tu,\ w=v$. The resulting system $z=x+w^2,\ w=z^2$ is regular at the origin and has a holomorphic branch there by the implicit function theorem. Choose a fixed small $x$-disk on which $1-4zw\ne0$. For $t\ne0$, $u=z/t,\ v=w$ gives a regular branch on that same disk, with initial $(u,v)=(0,0)$ at $x=0$. The two variables form one SCC for every $t\ne0$, with

```math
J=\begin{pmatrix}t&-2v\\-2t^2u&1\end{pmatrix},
\qquad
\Delta=t(1-4tuv).
```

The raw one-block velocities are

$$
u'=R,\qquad v'=2t^2uR,\qquad R'=4t^2 R^3(v+2t^2u^2).
$$

For $S=tR$ the transformed field is

$$
z'=S,\qquad w'=2zS,\qquad S'=4S^3(w+2z^2).
$$

The initial $R=1/t$ becomes $S=1$. The reading $v=w$ is independent of $t$, while $u$ diverges wherever $z\ne0$, and the old $R=S/t$ diverges even at the base point. Both raw fields have pair $(4,5)$. Counting $t$ as a further polynomial coordinate of zero velocity instead gives dimension five and joint degrees nine and five, respectively, because the highest old monomial is $8t^4u^2R^3$. The untransformed raw field at $t=0$ has degree one but its block determinant vanishes identically. The rescaled fibre is regular near the selected point and retains the cycle.

A pole of a specified reading on its domain obstructs holomorphic extension of that reading, as with $y=x/t$. A pole in the state or auxiliary alone can coexist with a regular reading, as in $ty=1$ and the cyclic pair. These counts supply presentation-specific comparisons. Bounded dimension and degree permit unbounded coefficient magnitudes, poles of unbounded order across coefficient families, and unbounded encodings even for rational coefficients (for instance $1/t$ at $t=2^{-k}$). They give no automatic effective approximation in an input norm or intrinsic lower bound for the observable.

The analytic extension argument is the classical one-variable removable singularity theorem with a parameter Cauchy integral. The saturation argument above uses the affine localization description of scheme-theoretic closure, and concerns all punctured solutions of the chosen residual ideal. Neither argument requires a general flat-limit theorem. Review of these proofs precedes the programme stage on concrete representation morphisms.
