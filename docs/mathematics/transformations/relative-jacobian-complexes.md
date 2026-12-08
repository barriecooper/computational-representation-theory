# Relative Jacobian complexes and costs of presentation changes

[Topic overview](README.md)

Exploratory mathematics for [Issue #84](https://github.com/barriecooper/computational-representation-theory/issues/84), based on accepted PR #83. The [programme](../../research/programme.md), [representation morphisms](../../research/representation-morphisms.md), [regular specialization](../../research/regular-deformation-and-specialization.md) and [singular limits](../../research/singular-limits-and-observables.md) supply the setting. [Derived and Morita discussion](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7330606288) · [Strategic checkpoint](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7340964047)

## M1. Relative to specified boundary data

Let $A$ be a commutative base ring carrying the fixed parameters, inputs and boundary values. Set $P=A[y_1,\ldots,y_m]$, $I=(F_1,\ldots,F_q)$, $R=P/I$, and choose a consistent evaluation $R\to B$ into an $A$-algebra $B$. This may select a point, a section over a parameter ring, or the universal zero locus. With ordered variables and rows supplying the bases, define the cochain complex

$$
 C_{F,B}=[B^m\xrightarrow{J}B^q],\qquad
 J=(\partial F_i/\partial y_j)|_B,\qquad C^0=B^m,\quad C^1=B^q.
$$

For a reading $h$ fixed to $o$, add the rows $h-o$ and put $o$ in the base. A reading given by a boundary coordinate may instead be fixed by treating that coordinate as part of the base from the start. The formulas apply to the chosen presentation in each convention. Differentiation of the residual alone, when the reading varies with the state, instead describes deformations over the input. The same linear formulas apply to holomorphic germs.

For any square-zero surjection $\widetilde B\to B$ of $A$-algebras with kernel $N$, lift the internal coordinates arbitrarily. Their residual errors give a vector in $N^q$. Changing lifts by $u\in N^m$ adds $Ju$ by the square-zero Taylor identity. The error class in $H^1(C\otimes_B N)$ vanishes exactly when the lifts can be corrected, and solutions when they exist form a torsor under $H^0(C\otimes_B N)$. The cokernel can contain directions that never occur as errors. For the repeated rows $y=0,\ y=0$, the errors coincide and the differential is the diagonal inclusion $B\to B^2$, leaving an extra copy of $B$ in degree one. For square invertible $J$, contraction by $J^{-1}$ makes the complex acyclic regardless of evaluation cost.

The intrinsic comparison starts with the conormal complex $[I/I^2\to\Omega_{P/A}\otimes_P R]$ in degrees $-1,0$. This represents the corresponding truncation of $L_{R/A}$. If the displayed equations locally form a regular sequence, the conormal complex is a full model with the displayed conormal basis. Its derived pullback to $B$ and derived dual give $C_{F,B}$ up to the choice of sign identification for the dual differential. In general the map from the free equation module to $I/I^2$ can have a kernel, as the repeated row illustrates even for a smooth quotient. Higher syzygies and lower cotangent degrees can require a resolution, and duality for the intrinsic object uses derived Hom. [Conormal truncation](https://stacks.math.columbia.edu/tag/00S0) · [Cotangent complex of an lci](https://stacks.math.columbia.edu/tag/08SH)

## M2. Maps of based complexes

Write $i$ for inclusion or the forward chain isomorphism, $p$ for projection or the inverse, and $H:C^1\to C^0$ for the homotopy on the larger complex. Use the convention $pi=1,\ 1-ip=dH+Hd$.

**Definitional extension.** Append $r$ fresh internal coordinates $z=a(x,y)$ and their definitional rows $z-a(x,y)=0$. With $D=D_ya|_B$ the differential is $d(u,v)=(Ju,v-Du)$. Use

$$
 i^0u=(u,Du),\quad i^1f=(f,0),\quad
 p^0(u,v)=u,\quad p^1(f,g)=f,\quad H(f,g)=(0,g).
$$

The chain identities follow from $di^0u=(Ju,0)$ and $p^1d(u,v)=Ju$. The components of $1-ip$ are $Hd(u,v)=(0,v-Du)$ and $dH(f,g)=(0,g)$. The source change $(u,v)\mapsto(u,v-Du)$ splits off $[B^r\xrightarrow{1}B^r]$. Graph inclusion and projection are inverse over every $A$-algebra for polynomial $a$, preserving the reading pulled back by projection.

**Invertible residual change.** Set $F'=UF$ with a square matrix $U$ of ambient functions. On the open set where $\det U$ is a unit the ideals coincide. At the evaluation, the term $(D_yU)F$ vanishes, giving $J'=U_B J$. The maps $i=(1,U_B),\ p=(1,U_B^{-1})$ are inverse chain maps with zero homotopies. Invertibility in $B$ suffices for the chain isomorphism, and the ambient open-set condition supplies the comparison of loci.

**Schur elimination.** With variables $(y,w)$ and rows $(G,E)$, use $m,r$ variable slots and $q,r$ equation slots respectively. At the evaluation put

```math
 d=\begin{pmatrix}A_0&M\\N&L\end{pmatrix},\quad L=E_w,\quad
 T=L^{-1}N,\quad Q=ML^{-1},\quad S=A_0-MT.
```

Assume $L$ is invertible over $B$. For holomorphic germs at a consistent point the implicit function theorem solves $E=0$ as $w=a(x,y)$; implicit differentiation gives $D_ya=-T$, hence $S$ is the derivative of $G(x,y,a(x,y))$. Substitute into the reading as well. Over a general ring the linear splitting needs only the unit pivot. A polynomial or rational elimination of the nonlinear system also requires a solving formula on the chosen locus.

$$
 i^0u=(u,-Tu),\quad i^1f=(f,0),\quad p^0(u,v)=u,\quad
 p^1(f,g)=f-Qg,\quad H(f,g)=(0,L^{-1}g).
$$

Then $di^0u=(Su,0)$, $p^1d(u,v)=Su$ and $pi=1$. In degrees zero and one respectively, $1-ip$ is $Hd(u,v)=(0,v+Tu)$ and $dH(f,g)=(Qg,g)$. The source change $(u,v)\mapsto(u,v+Tu)$ and target change $(f,g)\mapsto(f-Qg,g)$ exhibit $S\oplus L$, with the last block contractible via $L^{-1}$.

### Ranks, degree and arithmetic

Appending adds $r$ to both free ranks and to the differential rank in every residue field. Invertible residual change preserves these three ranks. Eliminating subtracts $r$ from each on the pivot-unit locus. The split homotopy identities commute with any base change out of $B$. A matrix invertible only after localization provides these identities over that localization.

Use total degree in the displayed ambient variables, treating parameters as coefficients and setting $\deg 0=-\infty$. Measure degrees before evaluation to a point and distinguish residuals from Jacobian representatives. Appending with $r>0$ gives exact degrees $\max(\deg F,1,\deg a)$ and $\max(\deg J,0,\deg D_ya)$. For row change, expand $UF$ and the representative $UJ$ to get the exact degrees, bounded by the sums of the input degrees. For the ambient derivative of $UF$ include $(D_yU)F$. For polynomial elimination use the substituted residual and the expanded Schur row matrix. When the blocks are evaluated after substitution and $T$ is polynomial, $\deg S\le \max(\deg A_0,\deg M+\deg T)$. Cancellations can lower these bounds. For $d\ge1$, take residuals $(y,y)$, input-only reading and $`U=\begin{psmallmatrix}1&y^d\\0&1\end{psmallmatrix}`$. The residual degree increases from $1$ to $d+1$, and the representative $UJ$ increases from degree $0$ to $d$, even though on the zero locus the two differentials coincide. Applying the inverse reverses both changes. Rational formulas require degrees of the specified numerator and denominator encodings. Holomorphic elimination may have no polynomial degree.

For operation counts use scalar straight-line programs with supplied entries, free constants, selection, copying and unary negation, and charge additions/subtractions, multiplications and divisions separately. The following exact counts apply to the stated schedules for positive block sizes, with empty sums costing zero. Dense row-by-row evaluation of an $a\times b$ matrix on a vector costs $ab$ multiplications and $a(b-1)$ additions. Entry preparation, inversion and solving are separate from application.

- The appended differential adds $rm$ multiplications and $rm$ additions/subtractions, including the final subtraction in $v-Du$. If $m=0$, the new output is a copy. Inclusion evaluates $Du$ with the dense dot-product count. Projection and homotopy copy. Nonlinear reconstruction evaluates the chosen circuit for $a$.
- Applying $U_B$ after $J$, or $U$ after the residual, adds $q^2$ multiplications and $q(q-1)$ additions. The inverse row map has the same count with supplied inverse entries. A preassembled product or sparse schedule has its own count.
- Assembling $S$ given $T$ uses $qmr$ multiplications and $qmr$ additions/subtractions. Applying the assembled dense $S$ saves $(m+r)(q+r)-mq$ multiplications and $(q+r)(m+r-1)-q(m-1)$ additions relative to dense $d$. Inclusion evaluates $-Tu$; projection in degree one evaluates $f-Qg$ with $qr$ multiplications and $qr$ additions/subtractions. Homotopy evaluates $L^{-1}g$ by the dense matvec schedule. Forming $T,Q$ with supplied $L^{-1}$ uses $r^2m+qr^2$ multiplications and $rm(r-1)+qr(r-1)$ additions; computing the inverse itself is a separate operation schedule.

For an exact polynomial control take $G=w^2-x,\ E=w-y_1^2-y_2^2$, with a reading from the input alone. The pivot is $1$. Eliminating $w$ changes the free ranks from $(3,2)$ to $(2,1)$, residual degree from two to four, and Jacobian degree from one to three. The reduced row is $4(y_1^2+y_2^2)(y_1,y_2)$. The original differential rank exceeds the reduced rank by one, including at the origin. With supplied nonconstant entries the sparse original schedule computes $`2w\,\delta w`$ and $`\delta w-(2y_1\,\delta y_1+2y_2\,\delta y_2)`$ in three multiplications and two additions/subtractions. The reduced row uses two multiplications and one addition. Preparing its entries from $y_1,y_2$ by squaring, adding, multiplying by four and multiplying by each $y_i$ uses five multiplications and one addition. These counts describe specific programs and distinguish sharing from expansion.

## M3. Specialization over $\mathbb C[t]$

Fix an input $x=x_0\in\mathbb C$, set $u=y-x_0$, and use a reading from the input alone for the relative calculation. Put $A=\mathbb C[t]$, $k=A/(t)$ and take the section $u=0$ over $A$. Keeping $x$ as a polynomial coefficient gives the same calculation with $x$ carried along. The presentations $tu=0$ and $u=0$ give

$$
 C_t=[A\xrightarrow{t}A],\qquad C_1=[A\xrightarrow{1}A]
$$

in degrees $0,1$. Over $A[t^{-1}]$ the zero schemes agree and the degree-one row change is multiplication by $t$, with inverse $t^{-1}$. The first complex has $H^0=0$ and $H^1=k$, so $C_t\simeq k[-1]$ with $k$ placed in degree one. For derived specialization the free terms already compute the derived tensor:

$$
 C_t\otimes_A^{\mathbf L}k=[k\xrightarrow{0}k],
 \qquad C_1\otimes_A^{\mathbf L}k=[k\xrightarrow{1}k].
$$

For $C_t$, the degree-one class is $k\otimes_A k$ and the new degree-zero class comes from $\mathop{\mathrm{Tor}}_1^A(k,k)\cong k$. Indeed the resolution of $k$ by multiplication by $t$ gives these two groups and zero higher Tor. Specializing the cohomology groups by ordinary tensor alone misses the new kernel. The grading here is the tangent grading of the based presentation.

There is also a separate derived specialization of the coordinate algebra $R_t=A[u]/(tu)$. As an $A$-module it is $`A\oplus u\,k[u]`$. Tensoring with the same two-term free resolution of $k$ gives $H^0=k[u]$ and $`H^{-1}=\ker(t:R_t\to R_t)=u\,k[u]`$, with no lower degrees. For $R_1=A[u]/(u)\cong A$, the result is $k$ in degree zero only. Thus the ordinary special fibres are respectively the entire $u$-line and the section point. The scheme-theoretic closure of the punctured scheme is the section, obtained by saturating $(tu)$ to $(u)$. The original special fibre is smooth over $k$; its intrinsic cotangent complex is concentrated in degree zero. In contrast the original relative lci $R_t/A$ has the conormal derivative $t$, since $tu$ is a nonzero divisor in $A[u]$. Pulling that model along the section and then specializing retains its two terms. This is compatible with cotangent base change for the derived fibre and illustrates the role of Tor-independence for ordinary fibre base change. [Cotangent base change](https://stacks.math.columbia.edu/tag/08QQ)

If the observable is $y$, the full ordinary special fibre of $tu=0$ cannot map to the section preserving that reading. The relative calculation then changes if the reading is also fixed in the deformation problem. For instance adding the row $y-x_0=0$ to both presentations, with reading fixed at $x_0$, gives columns $(t,1)^\top$ and $(1,1)^\top$, both split injective even at zero, with an extra redundant row. The distinction between the full observable maps remains, while the fixed-reading deformation calculation concerns only the specified value.

**Two-block lift.** Restore the clock $x$ and take $t(y-x)=0,\ z-y^2=0$, keeping $t$ frozen and reading $z$ for the comparison of trajectories. The internal Jacobian over the puncture has scalar blocks $t,1$ and lower off-diagonal $-2y$. The appended-coordinate contraction along the section uses $D=2x$ over $\mathbb C[t,x]$, so it extends across $t=0$. Recovering the old regular block uses $R_1=1/t$ and does not extend. Keeping both raw reciprocals, the ambient field is

```math
 x'=1,\quad y'=tR_1,\quad z'=2y\,tR_1R_2,\quad R_1'=R_2'=0.
```

On consistency $R_2=1,\ y=x,\ z=x^2$. The divided system, with $y-x=0$, replaces $tR_1$ by $R_1$ and uses $R_1=1$ on consistency. Both raw fields have dimension five and degree three over the parameter coefficient ring on the puncture. Their regular consistent readings there coincide and extend as $x^2$. At zero the original raw field specializes to degree zero, with empty reciprocal consistency locus, while its underlying ordinary residual scheme has $y$ free and $z=y^2$. The divided system remains regular and its raw field keeps degree three. Over the puncture both fields reduce by constant pivots to the same three-coordinate field of degree one. The divergent reciprocal is separate from the finite state and reading limits.

## M4. Source comparisons and readiness

- **Cotangent and deformation theory.** Illusie §1.2 gives the conormal truncation and lci amplitude. Proposition 1.3.3 requires Tor-independence for the classical base-change comparison, and Theorem 1.5.1 classifies square-zero extensions of the object by intrinsic Ext groups. Our square-zero calculation lifts a *point of a fixed presentation* into a given extension. Its row cokernel measures that particular residual-error problem and can contain redundant directions. The Stacks Project provides explicit algebraic statements for the conormal model and the distinct problem of deforming a ring map. [Illusie, primary text](https://bibliotheque.imo.universite-paris-saclay.fr/media/filer_public/ce/24/ce243c31-2953-498e-92cb-c8b2e70d207d/i_illusie-64.pdf#page=5) · [Stacks Project, deformations of ring maps](https://stacks.math.columbia.edu/tag/08SM)
- **Morita theory.** Ordinary ring Morita equivalence concerns equivalence of module categories. Toën's Theorem 7.2 and Corollary 7.6 describe continuous morphisms between dg module categories via derived bimodules. That setting requires module categories and functor-level data. Here a definitional extension gives inverse maps of solution functors over the boundary and a homotopy equivalence of individual linear complexes over a common evaluation ring. Such a complex can contract at two completely unrelated regular presentations. These calculations provide no criterion for comparing general nonlinear model categories, module categories over different rings, or the evaluation cost of derived functors. Rickard's 1989 paper was identifiable from the publisher record, but its full text was inaccessible in this pass. [Toën, primary text](https://www.math.univ-toulouse.fr/~btoen/mapdgcat.pdf) · [Rickard, publisher record](https://academic.oup.com/jlms/article-abstract/s2-39/3/436/828505)
- **Arithmetic and sparse presentations.** Baur and Strassen's Theorem 1 treats a scalar rational output and its partials in a shared straight-line computation over an infinite field. Its nonscalar measure charges nonscalar multiplication and division, with scalar multiplications and additions free. Our schedules charge scalar arithmetic and separate entry preparation from matvecs. The theorem is a literature control on shared derivative preparation rather than a lower bound for these schedules. Davis and Palamadai Natarajan's KLU/BTF guide describes SCC permutation for a given matrix, maximum transversal when choosing a structural pairing, and sparse LU with fill-reducing order. The project's block lifts start with a fixed equation-coordinate pairing and the polynomial nonzero pattern, and count raw state slots and polynomial degrees through specialization. Numeric factorization and fill costs require a separate comparison. The authors' guide was accessible. The Algorithm 907 article itself was not used for theorem-level claims. [Baur–Strassen, primary text](https://web.vu.lt/mif/s.jukna/tropical/Baur-Strassen.pdf) · [KLU/BTF authors' guide](https://raw.githubusercontent.com/DrTimothyAldenDavis/SuiteSparse/dev/KLU/Doc/KLU_UserGuide.tex)
- **Noetherian and multiplicity estimates.** Binyamini's inverse construction in §2.2, Lemmas 6 and 8 and Corollary 9, appends a reciprocal to polynomialize inversion and controls Noetherian parameters on a domain with a determinant lower bound. The block example above illustrates why such a bound matters when a parameter tends to zero. The separate trajectory multiplicity paper, Corollary 1, assumes a nonsingular complex polynomial vector field at the base point, finite order along its germ and a degree parameter at least the ambient dimension minus one. Neither theorem counts gates of the principal EML evaluator. Its application to the EML lower bound uses the project's trajectory encoding and the external estimate identified in the evidence index. [Noetherian inversion](https://arxiv.org/html/1704.00442) · [Multiplicity estimate, v2](https://arxiv.org/pdf/1406.1858v2) · [Evidence index](../../evidence/README.md#quantitative-sources)

Direct shell requests to external publisher and preprint sites encountered proxy HTTP 403. The source comparison used accessible primary passages through the web reader, supplemented by the Stacks Project and the repository's earlier audits. It used neither the full Rickard article nor the original Algorithm 907 article. A broader comparison with symbolic sparse elimination, algebraic discrete Morse cancellation, and the cost of producing syzygies remains open.

**Candidate next theorem.** Fix a polynomial coefficient ring, ordered bases, a finite specified sequence of definitional additions and eliminations $E=w-a$, and residual changes with supplied polynomial inverses on the full ambient comparison domain over the coefficient ring. Assume supplied straight-line programs for the substitutions, differential coefficients and inverse maps. Show that the composite respects fixed boundary data, has chain equivalence data commuting with every specialization of the coefficient ring, and has a transport evaluation budget bounded by concatenation of the supplied programs. Track rank change by the signed number of added slots. For two successive projections, compose $p=p_2p_1$ and $i=i_1i_2$, and use $H=H_1+i_1H_2p_1$ for the composite contraction. The identity follows by adding $1-i_1p_1$ and $i_1(1-i_2p_2)p_1$. Count the operations for that sum separately from those for applying $i,p$. For a row isomorphism take its homotopy to be zero. The $t$-multiplier example tests the necessity of retaining inverses on the comparison base.

The single-step identities and finite-composition argument are ready for mathematical review. A subsequent theorem statement needs a decision about the permitted coefficient encodings and whether to charge differentiation or take the derivative programs as inputs. General implicit solving, arbitrary Morita comparisons, intrinsic cost minima, and derived-category frameworks remain research questions. The literature comparison does not establish novelty or submission readiness.

[Issue #86](https://github.com/barriecooper/computational-representation-theory/issues/86) develops this candidate in [Composition of based presentation contractions](presentation-contraction-composition.md), with Lean certificates for the based identities and the three block constructions.
