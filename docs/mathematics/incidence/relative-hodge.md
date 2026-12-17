# What does a restriction cost?

[Statements](../../../lean/statements/incidence.md#relative-hodge-comparison) · [Evidence](../../evidence/2026-12-17-relative-hodge.md)

Can discarded corrections be replaced by allowed ones with the same response? This predicts both new harmonic classes and the part of an observation that pays for them.

## Fix the observations

Take a cochain complex $X\xrightarrow{d}Y\xrightarrow{e}Z$, set $C=\ker e$ and corestrict $d$ to $C$. Replace only the source by $S$. For $e=0$ degree one is simply a cokernel. In general the quotients live inside cocycles.

$$
0\longrightarrow X/(S+\ker d)\xrightarrow{[x]\mapsto[dx]}
 C/dS\xrightarrow{[y]\mapsto[y]} C/dX\longrightarrow 0.
$$

Indeed $dx=ds$ iff $x-s\in\ker d$. This proves injectivity and identifies precisely the classes killed by relaxation. Over a commutative ring the left term is also the [attainable defect](interface-defect.md) $D(X)/D(\ker d)$ for any matching test $D$ with kernel $S$.

Use finite-dimensional real or complex inner product spaces with fixed observation metric. In $C$ write $H=(dX)^\perp$ and $P$ for orthogonal projection. Then

$$
E_S=dX\cap(dS)^\perp,\qquad H_S=H\oplus^\perp E_S,\qquad
P_{H_S}y=P_Hy+P_{E_S}y .
$$

Projecting $dx$ onto $E_S$ realizes the quotient isomorphism. For $y\in C$, minimizing $\|y-ds\|^2$ over $S$ gives exactly the free minimum plus $\|P_{E_S}y\|^2$. A single observation can escape a nonzero defect. All escape iff $S+\ker d=X$. For $T\subseteq S$ apply the nested projection identity to $dT\subseteq dS\subseteq dX$. The second increment $dS\cap(dT)^\perp$ is orthogonal to the first, so prices add.

A square $bf=gd$ taking $S$ into $T$ induces both quotient squares. To intertwine both harmonic projections, $g$ must also preserve the corresponding old and restricted boundary complements. This is necessary and sufficient by orthogonal decomposition. Even a shear fixing a boundary line can violate it.

The actual overlap complex uses the inclusion of $S$ and identity in higher degrees. Its degree-one Laplacian is $dP_Sd^*+e^*e$. Its zero modes are the restricted harmonic representatives. The star denotes a metric adjoint. No degree-reversing Hodge star or identification with homology is assumed.

## Commuting retractions

Write $A=d|_S$ and let $A^\dagger$ reconstruct the least-norm preimage after projection onto its range. The checked retraction

$$
R x=P_Sx+A^\dagger d(I-P_S)x
$$

fixes $S$ and satisfies $dx-dRx=P_{E_S}dx$. For any competing $s\in S$ the squared error is this squared discrepancy plus $\|dRx-ds\|^2$. Thus $E_S=0$ iff a cochain retraction exists fixing the whole observation degree. With lower bound $c>0$ on $A$ off its kernel, $\|Rx\|\le(1+\|d\|/c)\|x\|$ even when commutation fails.

## Moving planes

For $\dim S=k$, $\dim E_S=\mathop{\mathrm{rank}}\nolimits d-k+\dim(S\cap\ker d)$. With the same positive active lower bound $c$ on two restrictions,

$$
\|P_{H_S}-P_{H_T}\|\le\|d\|\,\|P_S-P_T\|/c .
$$

Lift a unit vector in $dS$ orthogonally to the restricted kernel, project the lift onto $T$, then apply $d$. This bounds one directed gap. The reverse estimate and orthogonality give the displayed constant. Unequal image dimensions force distance exactly one, excluding a uniform positive bound across a rank jump of converging planes.

For differentiable frames put $A(t)=dB(t)$ and $A=A(0)$. The map

$$
V=P_{(\mathop{\mathrm{im}}\nolimits A)^\perp}A'(0)|_{\ker A}
$$

kills $u$ precisely when $Av+A'(0)u=0$ is solvable. Adding $AR$ to the derivative leaves $V$ unchanged. For every sufficiently small nonzero $t$,

$$
\mathop{\mathrm{rank}}\nolimits A(t)\ge\mathop{\mathrm{rank}}\nolimits A+\mathop{\mathrm{rank}}\nolimits V .
$$

Indeed $A(t)u/t$ tends to $A'(0)u$ for $u\in\ker A$. Subtract $A(t)v$ lifting the old range component at zero. These limits in the extra summand at zero, together with ordinary moving columns, approximate a basis of $\mathop{\mathrm{im}}\nolimits A\oplus\mathop{\mathrm{im}}\nolimits V$. Independence persists. Thus at least this many extra modes appear at specialization. The converse fails for the line $(u,t^2u)$ observed by second projection. Its derivative vanishes at zero while every nearby nonzero parameter gives full response.

## Two transfers

**Graphs.** Use positive vertex masses $m$ and edge weights $w$, whitening by square roots, and one oriented difference per edge. For an onto partition $q$ use block mass $M_b=\sum_{q(i)=b}m_i$. Copying gives the isometry $(Jz)_i=\sqrt{m_i/M_{q(i)}}z_{q(i)}$. The contracted incidence retaining all rows is $dJ$, with vertex Laplacian $J^*d^*dJ$. Parallel edges remain separate. Internal edges including old loops become zero rows.

For $n$ vertices and $k$ blocks the increase is $n-k$ when each fibre lies inside one weak component. Paths may leave the fibre. **Paper consequence for mixed components.** With $a$ components before identification and $b$ afterwards the count is $n-k-a+b$. The old kernel consists of component constants. Its intersection with the copy plane consists of constants on the equivalence relation generated by edges and fibre pairs. Identifying two isolated vertices produces no edge mode.

Deleting internal coordinates $I$ splits the retained harmonic space by coordinate restriction into $\mathbb R^I$ and the surviving harmonic space. For whitened observations,

$$
\|P_Hy\|^2+\|P_{E_S}y\|^2=\|y_I\|^2+\|P_{H_{\mathrm{surviving}}}y_{I^c}\|^2 .
$$

Deletion removes even old loop energy. The [penalty limit](folding-and-sections.md) uses this same plane for blocks generated by positive penalty edges, since the nonnegative penalty Laplacian has exactly that kernel. A limiting relation can also carry normal reactions. Operator graphs in a Lagrangian Grassmannian have different ambient coordinates from source planes. No spectral convergence follows here.

**Computation.** In the output-rooted square forest fix input $x$ and base gain $k$. Vary one gain per multiplication occurrence. The existing response is $x^2 I$ even after whitening. Composition with `PortJet.copy` gives exactly the restricted range for the equality plane of labels. Take all within-label differences in raw coordinates as the policy, whose kernel is precisely this plane. At zero input all responses vanish and there is no increase. Otherwise $n$ occurrences using $r$ distinct labels create $n-r$ obstructions. The increase is

$$
\sum_i m_i(y_i-\bar y_{q(i)})^2,\qquad
\bar y_b=\frac{\sum_{q(i)=b}m_i y_i}{M_b}.
$$

The checked weighted projection gives the fitted output. Dividing the means by $x^2$ gives attaining gains directly. A decorated fold additionally needs compatible types, operations, ports and incidence. No execution saving or Boolean lower bound follows.

For [common sections](common-sections.md), changing an extension may change both endpoints and boundary. Transfer requires a fixed comparison identifying the admissible lifts with a restriction. The orbit table allows sums. Equality-only simultaneous nonsplitting remains open.

[Repair at a rank change](repair-budget.md) now tests the usable scale of the normal response and the effect of ties on actual gain banks. The spectral question below remains distinct.

## Source comparison and next test

These scope comparisons use the [original lead](https://github.com/barriecooper/computational-representation-theory/issues/258#issuecomment-7635311001) and [project notes](../comparisons.md). Direct PDF requests returned HTTP 403. No new page-level source verification is claimed.

* [Hansen and Ghrist](https://arxiv.org/abs/1808.01513) motivate metric cochains and cellular sheaf Laplacians. Replacing stalks or restrictions can change the outgoing map or observation metric, breaking the fixed-space hypothesis.
* [Arnold, Falk and Winther](https://arxiv.org/abs/0906.4325) motivate bounded commuting projections onto subcomplexes. Fixing the entire observation space yields the explicit obstruction and approximate retraction above. Uniform estimates over discretizations would need uniform conditioning.
* Compare Colin de Verdière’s [quadratic forms and spectra](https://smf.emath.fr/node/43207), [Lagrangian relations and minors](https://www-fourier.univ-grenoble-alpes.fr/~ycolver/All-Articles/98b.pdf) and the [invariant survey](https://homepages.cwi.nl/~lex/files/cdvsurvey_new2.pdf). Positive semidefinite incidence energies lack the single negative eigenvalue in the graph invariant. Arbitrary plane motion supplies neither the required off-diagonal sign pattern nor Strong Arnold transversality. The first derivative of $A(t)A(t)^*$ paired on old cokernel vectors vanishes by the product rule. The unsquared variation retains information.

**Prediction for review.** In real time with orthonormal frames, test whether the positive singular values of $V$ give exactly the nonzero limiting ratios of emerging singular values to $|t|$. This would measure low eigenvalues after squaring. Arbitrary column rescaling can change singular values without changing a plane. The rank theorem alone gives no such asymptotic.
