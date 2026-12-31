# When is a quiet reading safe?

[Previous · Coupling](monitor-coupling.md) · [Question map](probe-reconstruction.md) · [Continue to finite steps](witness-coefficient-tangents.md#how-far-should-the-network-move)

If a test gives a tiny response, could it be hiding an expensive error? The [two monitors](monitor-coupling.md#which-monitor-planes-can-a-bank-realize) compare the second input with both signs of a quarter turn of the first. The turn J sends (u, v) to (v, −u). Keep those monitors fixed even when a program can change its wiring.

[Proof status for the tolerance test](../../../lean/statements/incidence.md#near-silent-directions) · [Redesign and calibration](../../../lean/statements/incidence.md#pricing-the-entire-cone). Distinguish a bound for every permitted bank from the measured behaviour of a single example. The [source note](#sources-and-scope) concerns the [opening reconstruction argument](probe-recovery.md).

## Which near-silent directions are safe?

**Keep four directions, buy two products and a signed turn** if reassignment is permitted. With the [same two physical monitors](monitor-coupling.md#which-monitor-planes-can-a-bank-realize), a third product on fixed pins cannot do this job. Even the old rotation with sine $4/5$ can miss the cap. The decision depends on what gets tested between singular directions.

[Commission and checkpoints](https://github.com/barriecooper/computational-representation-theory/issues/454) · [Proof map and reader](../../../lean/statements/incidence.md#near-silent-directions) · [Independent replay](quiet-check.py)

### The contract before optimization

Fix $N=2m\gt0$ complex wires per port, one scalar output, free affine operations and at most $k$ shared products. Use the [polar convention](monitor-coupling.md#what-a-product-buys). For the full mixed table $B$ the matrix $M$ has rows of blocks $(A,B)$ and $(B^T,D)$, with $A,D$ symmetric, and rank at most $2k$. This is an equivalence with an actual program, including arbitrary intermediate degrees. The response tests interaction with **every** second probe at the operating point. A small scalar quadratic value in one direction alone says little about this.

Fix the signed turn $J$ above and weights $a\gt b\ge0$. On a unit pair $u=(x,y)$ put

```math
p=y+Jx,\qquad d=y-Jx,\qquad
E(u)=2b+(a-b)\lVert d\rVert^2=2b+2(a-b)\lVert P_-u\rVert^2 .
```

Here $P_-$ projects onto the expensive graph $y=-Jx$. Its orthogonal complement is the cheap graph $y=Jx$. For arbitrary length multiply the constant term by $\lVert u\rVert^2$. All gains use Euclidean norms and adjoints. Complex transpose still governs the program. Between $2b$ and $2a$ write $\rho=(R-2b)/(2(a-b))$ for the permitted expensive mass.

1. Fix wiring permission, budget, retained complex dimension $1\le l\le N$, threshold $\tau\ge0$, loss cap $R$ and an error model. Choose the bank. Fixed pins require $B=I$. Where permitted, an adapter changes $B$ while leaving the monitor and units fixed. The broader pricing comparison allows any unitary $B$.
2. A field response $W$ may differ from the design $M$ by at most $\epsilon$ in operator norm. This ball allows arbitrary linear response errors after synthesis. It need not preserve rank, symmetry or the mixed table. A known exact implementation takes $W=M$. Separately a survey estimates the true program matrix by $\widehat M$ within $\delta$. Measurement uncertainty does not change the actual bank.
3. For each allowed field response require at least $l$ directions together, then test **every** unit $u$ with $\lVert Wu\rVert\le\tau$. The retained plane may depend on the response. Our robust constructions even exhibit a common plane.

| Test | Requirement |
| --- | --- |
| Selected plane | Some $l$-plane passes both bounds on its whole unit sphere. |
| Low band | The right singular subspace for gains at most $\tau$ has dimension at least $l$ and passes the loss cap throughout. Include all ties. |
| Whole cone | Require the same dimension and test the loss on all residual-small unit vectors. This is the purchase contract. |

The band has the largest possible dimension at the response cutoff. Project a response plane onto it. A nonzero vector killed by this projection would have strictly larger gain, by expansion in a right singular basis. This is the complex analogue of the [ordered energy test](relative-hodge.md#moving-planes). The last requirement implies the second and the second implies the first. Both reversals fail below. At zero cutoff the last two coincide with whole-kernel safety and retention. Without a dimension floor, an empty test could pass.

### Transfer from a known or measured response

For a response $T$ let $K=\ker T$. Assume $\lVert Tz\rVert\ge g\lVert z\rVert$ on $K^\perp$ with $g\gt0$. Take the smallest positive singular gain if there is one. For $\lVert T-U\rVert\le\delta$, $\lVert Uu\rVert\le\tau$ and $\lVert u\rVert=1$,

```math
\lVert P_{K^\perp}u\rVert\le h=\min(1,(\tau+\delta)/g).
```

Indeed $T$ kills the kernel part and the triangle inequality bounds the rest. A linear monitor with norms at most $c,L$ on the two summands therefore has reading norm at most $c+Lh$. If $K$ shrinks from $K_0$, the squared distance splits into the old active energy and the energy in $K_0\cap K^\perp$. The [relative Hodge identity](relative-hodge.md) charges both to the same residual budget. This extends the [repair picture](repair-budget.md) to a guard.

For a sharper angular test let the largest expensive projection on the unit kernel be $\sin\alpha$, $0\le\alpha\le\pi/2$. The expensive projection on the cone is at most $\sin(\min(\pi/2,\alpha+\arcsin h))$. Normalize the nearby kernel projection and use the triangle inequality for spherical angles to the cheap space. If the projection vanishes use the trivial bound one. Equality occurs in a real two-dimensional section with gain $g$ on the orthogonal direction. A zero response has no active part. A zero kernel with $\tau+\delta\lt g$ fails retention.

For testing from an estimate, certify the dimension at $\tau-\delta\ge0$ and the whole-cone cap at $\tau+\delta$, both on the estimate. A failure of dimension even at the larger cutoff or a bad vector at the smaller cutoff certifies rejection. Otherwise refine or report uncertainty. This follows from the two pointwise inclusions, so neither a subspace gap nor continuity of a chosen basis is required.

A gap **does** matter to a claim about the band itself. Singular gains move by at most $\delta$ by the same plane test in both directions. If the old low and high groups end at $s$ and start at $t$, with $s+\delta\le\tau\lt t-\delta$, the count is fixed. For an angle bound put $G=T^\ast T$ and $\widehat G=U^\ast U$. Compress the identity $G-\widehat G$ from the new low to the old high space. For their overlap map $X$ it gives $G_H X-X\widehat G_L=C$, with $\lVert C\rVert\le(2\lVert T\rVert+\delta)\delta$. Integrate $e^{-vG_H} C e^{v\widehat G_L}$ from zero to infinity. Differentiating the corresponding expression with $X$ in place of $C$ proves the integral is $X$, hence

```math
\lVert X\rVert\le\frac{(2\lVert T\rVert+\delta)\delta}{t^2-(s+\delta)^2}.
```

This bounds the sine of the largest angle. An expensive mode of gain $\tau$ can leave the band under an arbitrarily small increase. The scalar diagonal pair $(0,\tau)$ with the second coordinate expensive gives a jump of one in projector norm. Scaling a positive gain down to the threshold also shows why the kernel estimate cannot be uniform without a lower gain or another obstruction.

### What fixed pins forbid

**A margin even for a selected plane.** Suppose $l\gt N/2$ and the tested table is within $\epsilon$ of a symmetric completion with mixed block $I$. Every such plane satisfies

```math
a+b-R\le (a-b)(\tau+\epsilon).
```

There is no uniform gain hypothesis. A mixed-block error of norm $\epsilon$ alone costs the same radius on the stacked table, since the transpose has the same norm. Even with unrestricted pure blocks one may keep their actual symmetric values and pay just this mixed error.

Take two vectors $u,v$ of the plane, not both zero, with $p_v=\overline{Jp_u}$. This imposes $2N$ real linear conditions on $4l$ real parameters. Write $v=(z,w)$. Skewness gives

```math
p_v^T Jp_u-d_v^T Jd_u=2(z^T y-w^T x).
```

The real part of the left side is at least half the sum over both vectors of $\lVert p\rVert^2-\lVert d\rVert^2$, by Cauchy and $\lVert p_v\rVert=\lVert p_u\rVert$. That sum is at least $2(a+b-R)(\lVert u\rVert^2+\lVert v\rVert^2)/(a-b)$ by the cap. The right side equals $(z,-w)^T Mu-(x,-y)^T Mv$. Both pure blocks cancel by transpose symmetry. Its modulus is at most $(\tau+\epsilon)(\lVert u\rVert^2+\lVert v\rVert^2)$. This uses both rows, where eliminating a single row would charge an uncontrolled pure gain.

For $\epsilon=0$, $0\le s\le1$, $c^2+s^2=1$ and $c\ge0$, take $A=D=cI$ and select $y=-cx+sJx$. The two residuals are $sJx,-sJy$ and the loss per unit is $a+b-(a-b)s$. Thus the plane margin is sharp at $\tau=s$ with $N$ slots. For $c=3/5,s=4/5$ the low band is instead $y=-x$, of gain $2/5$ and loss $a+b$. At weights five and one a selected loss $14/5$ hides loss six.

**No full cheap band at any threshold.** Set $Q=P_+-P_-$ where $P_+=I-P_-$. Then $\langle u,Qu\rangle=\lVert p\rVert^2-\lVert u\rVert^2$. For identity pins,

```math
\mathop{\mathrm{tr}}\nolimits\bigl(Q(M^\ast M-\tau^2 I)\bigr)=0 .
```

Indeed $Q$ has off-diagonal blocks $-J,J$ and zero diagonal. The off-diagonal blocks of the Gram matrix are $A^\ast+D$ and $A+D^\ast$. Both are transpose symmetric, hence pair to zero with $J$ by transposing the trace.

If a band of dimension at least $N$ lies strictly below the midpoint, $p$ strictly expands it and maps it onto the whole port. For a nonzero high vector $v$, choose a low $u$ with $p_u=p_v$. Then

```math
4\lVert p_v\rVert^2\le 2\lVert u+v\rVert^2=2(\lVert u\rVert^2+\lVert v\rVert^2)
\lt 2(\lVert p_v\rVert^2+\lVert v\rVert^2).
```

Thus every high vector is strictly expensive. Sum the centered trace in a right singular basis. Low terms are nonpositive, high terms strictly negative, and at least one high mode exists. This contradicts zero. The proof tolerates ties and any product budget. It also works for another observation pair satisfying the same expansion bound and centered trace condition.

**Where the infimum goes.** With full retention the fixed-wire infimum is exactly $a+b$ for any finite $\tau$ and $k\ge N/2$. The same holds against a whole operator ball when $\epsilon\le\tau$. Use $A=tI,D=I/t$ for $t\gt0$. Rank is $N$, the kernel $y=-tx$ is neutral, and the positive gain is $t+1/t$. The angle estimate tends to the midpoint uniformly over the ball. At zero cutoff and zero error the midpoint is attained. At positive cutoff and $k\lt N$ it is **not attained**. A nonzero kernel vector has strict response slack, so must lie strictly on the cheap side at a passing midpoint cap. A neutral vector could be moved a little toward the expensive side. On the band we have weak expansion, hence weak contraction on its complement by the same argument. Now at least one kernel term in the centered trace is strictly negative. With $k\ge N$ and no error, $A=D=(1+\tau)I$ attains the midpoint since only $y=-x$ meets the cutoff.

### Which cone price is attainable?

For any unitary mixed table, every saving $k\lt N$ forces a nonzero kernel. For $0\le\tau\le\sqrt2$ every passing cap satisfies

```math
R\ge 2b+\tfrac12(a-b)\tau^2 .
```

Take a unit kernel vector $(x,y)$. Replace $x$ by $\zeta x$ and by $\bar\zeta x$ with $|\zeta|=1$, $|\zeta-1|=\tau$. The two response rows for the first test are $(1-\zeta)By$ and $(\zeta-1)B^T x$, so both tests have gain $\tau$. Their mean expensive mismatch squared is $\tau^2/2+\Re(\zeta)\lVert d\rVert^2$. The real part is nonnegative exactly in the stated range. This price persists even if the retained dimension is reduced.

**Signed synthesis.** Choose $B=J$, $A=D=I$. The first response is $Jd$, the second $d$. The kernel is the cheap graph and the gain on the expensive graph is two. Thus for any unit input

```math
E(u)=2b+\tfrac12(a-b)\lVert Mu\rVert^2.
```

The signed bank reaches the universal bound with $N/2$ products and full retention. Its band price is $2b$ for $\tau\lt2$. At any such positive threshold the whole cone costs more. Opposite cheap components can cancel on addition, leaving a purely expensive direction. For $\tau\ge\sqrt2$ the saving-budget infimum over unitary choices is the midpoint by the test at $\sqrt2$ and the escaping fixed family.

**Robust price on paper.** Take $0\le\epsilon\le\tau$ and $T=\tau+\epsilon$. The signed worst cap over the full error ball is $2b+(a-b)\min(T,2)^2/2$. It is minimax over all saving designs with unitary wiring for $T\le\sqrt2$. Indeed the original kernel still meets the response cutoff. Conversely any nominal unit test of gain $g\le T$ can be brought inside by subtracting the rank-one map taking that input to $(g-\tau)_+$ times its unit response and killing its orthogonal complement. No correction is needed at zero gain. Apply the phase lower test at $T$. For the signed design every gain from zero to two occurs by orthogonal mixing. A real symmetric extremizer in the replay uses a reflection instead of a rank-one map. These adversaries concern field errors, without an extra register restriction on the perturbation. If $\epsilon\gt\tau$, add $\epsilon$ to every singular value in a full SVD. No design retains even one direction against this ball.

**Intermediate adapters.** For the particular two-slot construction generalized to $N/2$ slots, $A=D=I$, $B=cI+sJ$, the kernel and its orthogonal complement again have gains zero and two. All kernel vectors make angle $\alpha$ with the cheap space, where $\sin^2\alpha=(1-s)/2$. This follows by substituting $y=-B^T x$. The angular upper bound is exact with $h=\min(1,T/2)$. Indeed the projection onto the cheap graph restricted to the kernel is a scaled isometry between equal dimensions. For a unit kernel vector $u$, its normalized cheap projection $v$ therefore projects back to $\cos\alpha$ times $u$. The perpendicular direction in their real plane is active. Rotate away from $v$ until the threshold or a purely expensive direction is reached. At $\alpha=0$ use any expensive unit vector. The same adversary realizes the inflated threshold. This calculation prices that particular assembly. The all-program lower test allows redesign of both pure blocks.

### What does reducing the retained dimension buy?

Assume fixed identity wiring, a cap below the midpoint and $\epsilon\le\tau$. For robust success the nominal kernel must pass, hence $4k\ge3N$ by the [exact upgrade test](monitor-coupling.md#which-monitor-planes-can-a-bank-realize). When $T\lt(a+b-R)/(a-b)$, any $l\gt N/2$ fails even on the weaker selected-plane test for **every** response in the ball. At $l=N$ the nominal trace test already rules out robust success at every cutoff.

Here is a matching slot purchase for $1\le l\le m=N/2$ on an explicit positive interval. Use

```math
A=\begin{pmatrix}0&I\\I&L I\end{pmatrix},\qquad
D=\begin{pmatrix}L I&I\\I&0\end{pmatrix},\qquad L\gt0 .
```

Write $u_\pm=(x_1\pm y_2)/\sqrt2$, $v_\pm=(x_2\pm y_1)/\sqrt2$ using two groups per port. Directly adding and subtracting rows gives

```math
\lVert P_-u\rVert^2=\lVert u_+\rVert^2+\lVert v_-\rVert^2,\qquad
\lVert Mu\rVert^2=4\lVert v_+\rVert^2+\lVert 2u_++Lv_+\rVert^2+L^2\lVert v_-\rVert^2 .
```

Only $u_-$ is free in the kernel. Rank is $3m$, so buy $\lceil3m/2\rceil$ products. Minimizing over $v_+$ by completing the square gives

```math
\lVert Mu\rVert^2\ge G^2\lVert P_-u\rVert^2,\qquad
G^2=\min\{L^2,16/(4+L^2)\}.
```

Thus $T\le G\sqrt{\rho}$ suffices. Both constants are realized as ratios, by the pure $v_-$ mode or by $v_+=-2L u_+/(4+L^2)$ with $v_-=0$. For $L=3/2$ the first wins. Mix it with the free kernel to obtain every expensive mass through one. This gives the exact robust cap for this bank, $2b+2(a-b)\min(1,T^2/L^2)$. Within the two-correction family the best ratio certificate occurs at $L^2=2(\sqrt5-1)$. The phase lower bound still applies whenever this purchase saves a product. These are bounds on the general frontier. Optimal intermediate retention outside the matched slot interval remains open.

The old lift used only the correction on $A$ with coefficient one. For a real unit group vector $z$, take $(x_1,x_2,y_1,y_2)=(z,z,-z,-z)$. The squared response is one on input energy four and the loss per unit is $a+b$. Its exact kernel still costs $2b$. This is a failure of exact-kernel pricing on the original bank.

### The four-wire survey

Fix $N=4$, $a=5$, $b=1$, $R=3$, $\tau=1/2$. The unrestricted cheap plane costs two. For a known design allow $\epsilon=1/8$.

| Retained | Permission and slots | Decision before search |
| --- | --- | --- |
| 4 | Identity, two or three or more | Reject. Even the selected plane would require $3/4\le5/8$. |
| 4 | Signed turn, two | Pass. Worst loss $2+2(5/8)^2=89/32$. |
| 4 | Old $s=4/5$ adapter with unit pure blocks, two | Reject even without error. The angle $\arcsin(1/\sqrt{10})+\arcsin(1/4)$ exceeds $\arcsin(1/\sqrt8)$. |
| 2 | Original identity upgrade, three | Reject at nominal response by the mixture above. |
| 2 | Both corrections $3/2$, three | Reject at radius $1/8$. Pass if the radius is reduced to $1/64$, since $33/64\lt(3/2)/\sqrt8$. |

The last two rows are a different contract. Better measurement cannot fix a physical violation. If the radius is an uncertainty bound around an estimate of an unknown table, improved calibration can certify the redesigned bank. If the radius is a field drift allowance, the drift must actually be reduced.

**Testing an unknown program.** Promise at most three products before sampling. The true polar table is now the target. Use all singles and unordered pairs with repeats on eight pins. At every nonzero probe use nine common phases, enough for total degree at most eight. Reuse a single origin reading across phases. Take the [weight-two mean](monitor-coupling.md#which-binary-monitor-should-we-buy) at each direction. Discrete orthogonality extracts the quadratic component even with affine and higher terms. Six phases would alias degree eight with two. A scalar error at most $\eta$ in complex modulus contributes at most $\eta$ to a mean. Polarization uses the pair minus both singles plus origin, so the entry error is at most $4\eta$, including repeats. Row Cauchy gives operator error at most $8\cdot4\eta$. This needs no independence. The conclusion concerns the quadratic interaction only.

With $\eta=1/512$ the survey costs radius $1/16$. Certify a pass when the estimate is within $1/16$ of the signed design. Certify a failure when it is within $1/16$ of **any** identity completion with symmetric pure blocks. For an entrywise symmetric estimate simply keep the observed pure blocks. Triangle inequalities give total radius $1/8$ in either case. Both exact centers always certify under the stated raw error. Outside these sufficient tests return inconclusive or refine. Allow any additional drift separately. Do not charge the same $1/8$ twice while using the same certificate.

**Accounts.** The common schedule uses $1+9(8+36)=397$ raw complex evaluations per candidate, at most 794 or 1191 product executions for two or three slots. The origin mean is zero when its reading is repeated. With precomputed normalized weights, 44 means cost 396 scalar multiplications and 352 additions, followed by at most 108 signed additions for 36 entries. An exact test of a distance $d$ to a reference checks positive semidefiniteness of $d^2 I-\Delta^\ast\Delta$ for their difference $\Delta$. Charge dense cubic arithmetic and quadratic storage in port width for this test and separately for congruence synthesis. Use rigorous enclosures or debit numerical error from the margin. No eigensolver timing claim is needed. The fixed monitor matrices are known. Measuring them afresh would cost eight complex readings per test direction plus a new error budget. For known polynomials no raw survey is necessary. Online charges follow the [same assembly account](monitor-coupling.md#which-monitor-planes-can-a-bank-realize), including four routes and two signs for the turn. A physical dense pair rotation takes eight coefficient multiplications and four additions unless folded into the factors.

### A return spectrum that gives the wrong decision

The [conserved return](monitor-coupling.md#a-return-map-and-a-common-plane) changes by similarity. The physical residual does not. With residual rows $f,g$ and invertible mixed block,

```math
y=B^{-1}(f-Ax),\qquad (I-R_B)x=B^{-T}(g-DB^{-1}f),
\qquad R_B=B^{-T}DB^{-1}A.
```

On the upper graph $f=0$ the physical residual is $\lVert B^T(I-R_B)x\rVert$ on input length $\sqrt{\lVert x\rVert^2+\lVert B^{-1}Ax\rVert^2}$. This is a direct rejection test if the direction is expensive. For a sufficient exclusion test take identity pins, $\lVert A\rVert\le c$, $\lVert D\rVert\le d$ and minimum singular gain $q$ of $I-DA$. Then $q\lVert x\rVert\le(1+d)\lVert Mu\rVert$ and $\lVert u\rVert\le\lVert Mu\rVert+(1+c)\lVert x\rVert$. Hence

```math
q\lVert u\rVert\le(q+(1+c)(1+d))\lVert Mu\rVert.
```

Eigenvalue distance can supply $q$ for a normal return. Even then elimination matters. At $A=tI,D=0$ the return is zero while the unit graph gain is $1/\sqrt{1+t^2}$.

**A second purchase.** Use two independent wire pairs, each with its own signed monitor. Keep the first pair signed as above. On the second require identity interaction and choose $A$ the negative exchange matrix and $D=\mathrm{diag}(-L,0)$, $L\gt0$. The return is a nonzero nilpotent shear with entry $L$ above the diagonal. All these returns are similar with eigenvalue distance one from unity. Both banks together cost three products by rank six, and retain two directions on the first pair. Fix weights five and one, cap three, threshold $1/16$ and field error $1/64$ on the **whole** system.

* At $L=1/10$ take $q=9/10$ by the reverse triangle inequality. The second block has gain at least $9/31$. The first controls its expensive projection with gain two. Summing squares bounds the total expensive mass by $((5/64)/(9/31))^2\lt1/8$. Buy this calibration.
* At $L=16$ the second pair alone has $x=(L,1)$ and $y=(1,L)$. The response length is one, the input length $\sqrt{2L^2+2}$ and the loss per unit $2+8L^2/(L^2+1)$. Even after adding $1/64$ the gain remains below $1/16$. Reject. The singular residual of $I-DA$ on $x$ has relative size $1/\sqrt{L^2+1}$.

No extra products are hidden in similarity. The two designs have the same mixed table and different pure blocks. Changing coefficients is a synthesis choice. The two cheap directions on the signed pair remain available under either perturbation. Unknown versions would use the same 397 readings and need tighter raw accuracy, for instance $\eta=1/4096$ for half of the new radius.

### Limits and remaining decisions

On a fixed bank the cone decreases to the kernel as the cutoff tends to zero. With exact retention this recovers the [earlier upgrade criterion](monitor-coupling.md#which-monitor-planes-can-a-bank-realize) at zero. For a family retaining $l$ exact directions with common active gain $g$, the angular estimate bounds the increase in worst loss uniformly by $2(a-b)\arcsin h$ since squared sine is one-Lipschitz. Thus both infima and suprema commute with the limit. For robust retention take $\epsilon\le\tau$ as both vanish.

With fixed exact retention even the **infimum** needs no common gain. The exact price bounds below, and any fixed near-minimizer recovers its price as the cutoff shrinks. If only approximate retention is required, compactness alone need not protect the limiting kernel. For example take a direct sum of a zero cheap mode, a second cheap gain $t$, and an expensive gain $2t$, with $0\le t\le1$. Require two retained directions. At zero cutoff only $t=0$ qualifies and costs $2a$. At cutoff $\tau\le1$ take $t=\tau$. The band is cheap and the whole cone allows at most $1/4$ expensive mass, reached using the zero mode. This is a linear response counterexample to general limit exchange.

The shear family above shows failure of uniformity on actual programs even with constant nullity. Every exact kernel costs $2b$. For every positive cutoff the supremum over unbounded $L$ is $2a$, since the displayed adverse directions converge to purely expensive ones. This explains why no continuity estimate for a single optimizer can replace the all-bank obstructions.

## Can redesign replace tighter calibration?

**No at the four-wire purchase.** With identity pins, three products and two directions to retain, the cap must exceed $3.004$ for each passing design at $\tau=1/2$, $\epsilon=1/8$. The requested $3$ is below even the infimum. With the same hardware budget, reducing the radius to $1/64$ suffices for the two-correction design above. The obstruction uses the guard alone. Relinquishing one more direction does not repair it.

[Issue #456](https://github.com/barriecooper/computational-representation-theory/issues/456) · [Proof map and reader](../../../lean/statements/incidence.md#pricing-the-entire-cone) · [Independent replay](guard-check.py) · [Application to finite edits](#which-two-readings-protect-the-mixed-witness)

### What the adversary can reach

First choose the scalar program, including both pure blocks. On $N=2m$ complex wires per port its degree-two polar has the form

```math
M=\begin{pmatrix}A&I\\I&D\end{pmatrix},\qquad A^t=A,\quad D^t=D,\quad \mathrm{rank}\,M\le 2k.
```

The mixed table is prescribed. Each shared product contributes at most a symmetrized pair of first-order columns beyond inherited quadratic terms, even with arbitrary constants and higher terms. The [rank bridge](../../../lean/CRT/Algebraic/Observation/PureCaps.lean) also goes back by pairing squares over the complex numbers. All gains use the unweighted Hilbert norm on the installed coordinates.

For $0\le\epsilon\le\tau$, a common subspace of dimension $2N-\mathrm{rank} M$ survives every field perturbation of operator norm at most $\epsilon$, namely the kernel. Thus if this covers $\ell$, it remains exactly to guard the nominal cone at $T=\tau+\epsilon$. One inclusion is the triangle inequality. Conversely, given any nonzero $z$ in this cone and $T\gt 0$, take

```math
W=M-\frac{\epsilon}{T}(Mz)\frac{z^*}{\lVert z\rVert^2}.
```

The change costs at most $\epsilon$, and the field gain on this vector is at most $\tau$, including equality. At zero take $W=M$. A different field may serve each direction. The field need not be symmetric or realizable by the program. This direction of the argument needs no rank room. Without room one must also test retention. In fact for square tables the worst field raises every singular value by $\epsilon$ in a common SVD, extending the polar isometry across the zeros. The min-max principle and triangle inequality therefore require and suffice for at least $\ell$ nominal singular values at most $\tau-\epsilon$.

### One scalar for a fixed bank

For a Hermitian loss $H$ and gain square $G=M^{\ast}M$, put $f(z)=z^{\ast}(G-T^2I)z$, $h(z)=z^{\ast}(H-RI)z$. If some $f\lt 0$, the whole-cone test is equivalent to

```math
R I-H+\lambda(G-T^2 I)\succeq0\qquad\text{for some }\lambda\ge0.
```

This is the standard homogeneous S-lemma. Here is the two-vector proof used in Lean. Rescale a positive and a negative test to opposite equal magnitudes. Rotate their pair of columns until the first has zero constraint by continuity. Their sum of constraint values is invariant, so both are on the boundary. The sum of loss excesses is invariant too and hence nonpositive. Undoing the scaling gives $h(x)/f(x)\le h(y)/f(y)$ for every positive $x$ and negative $y$ in this sign convention. The supremum of the left ratios together with zero is bounded by each right ratio. Take it for the multiplier, using the original test at zero. The reverse implication is immediate. Real orthogonal mixing works on complex columns.

Consequently the worst unit loss equals the minimum over nonnegative $\lambda$ of the top eigenvalue of $H-\lambda(G-T^2I)$. A strict direction forces growth at infinity. This scalar convex minimization has an attained optimum, even at a tied cap. For a nonzero finite input space with $G-T^2 I$ positive definite the unit test is empty and every finite cap admits a multiplier. At the minimum squared gain, including zero for a singular bank, compress the loss to the bottom eigenspace. Its maximum is the infimum of the same dual expression. Indeed maximizing unit vectors as $\lambda$ tends to infinity have constraint tending to zero by bounded loss and the compressed lower bound. Every cluster point is in that eigenspace. At a sharp cap a finite multiplier exists exactly when every top vector of the compression is a full loss eigenvector there. Necessity follows from zero quadratic value for a positive semidefinite matrix. For sufficiency split off those eigenvectors. The remaining bottom block has strictly positive slack, and the complementary gain block is positive definite, so a large multiplier absorbs the cross term by the Schur complement. For $G=\mathrm{diag}(0,1)$, $T=0$ and all-ones loss, the price is one but the slack determinant is always $-1$. Bank synthesis still involves a quadratic gain and rank constraint. Neither averaging designs nor exchanging extrema is used.

### How a kernel can hide a response

For $a\gt b$ let $P$ project on the expensive graph, so that

```math
P(x,y)=\tfrac12(x+Jy,y-Jx),\qquad E=2b+2(a-b)\lVert Pz\rVert^2,\qquad \rho=\frac{R-2b}{2(a-b)}
```

on the unit sphere. Let $K$ be a nonzero kernel. For a unit active direction $v\perp K$ of gain $d\gt 0$, a unit $u\in K$, and active amplitude $0\le t\le\min(1,T/d)$, maximizing over relative phase gives precisely

```math
t^2\lVert Pv\rVert^2+(1-t^2)\lVert Pu\rVert^2+2t\sqrt{1-t^2}\,|\langle Pv,Pu\rangle|.
```

These tests exhaust the cone, including the pure kernel. The cross term can change the verdict. In the replay, take the two-correction bank with both corrections $3/2$, replacing the two off-diagonal ones in $A$ by $4/5$ and in $D$ by $5/4$. For $k_0=(5,0,0,-4)$ in the kernel and $v=(4,0,0,5)$, the two normalized vectors from $10k_0\pm3v$ have the same admissible gain but straddle $1/8$.

For $PK=0$ and $T\gt 0$ the exact requirement is $\lVert Pv\rVert^2\le\rho\max(1,d^2/T^2)$ for each such $v$ and $\rho\ge0$. The global ratio inequality with factor $\rho/T^2$ is necessary on $d\ge T$. It is equivalent throughout if the active minimum gain is at least $T$, or more generally if the stricter ratio also holds below $T$. At the sharp price this says exactly that the supremum of $\lVert Pv\rVert^2/d^2$ can be reached at $d\ge T$ (for a nonempty active sphere and positive supremum). A low-gain maximizer alone cannot be scaled **up** with kernel mass. For example at $T=1$, $G=\mathrm{diag}(0,1/1000,100)$ and $P=ww^{\ast}$ for $w=(0,1,\sqrt{99})/10$, the cap $1/8$ holds by $\lambda=1/20$, yet the second coordinate violates the ratio.

### A second test forced by the pins

Here the computational constraint enters. Regard the same space as real with inner product the real part of the complex one. Set $Fz=\overline{Mz}$, $S(x,y)=(x,-y)$ and $L(x,y)=(-\bar y,\bar x)$. Ordinary transpose symmetry makes $F$ self-adjoint. The two isometries satisfy

```math
S^2=I,\quad PS=S(I-P),\quad L^*=-L,\quad PL=LP,\quad FS=SF+2L.
```

The first four follow by substitution using the real orthogonal quarter turn. In the last, both pure terms cancel and the two identity blocks remain. The phase bound $2b+(a-b)T^2/2$ also applies to other isometric mixed blocks. It forgets this particular alignment with the monitor. The full-retention trace argument tests a whole spectral band. Here **one** kernel vector suffices and we test a second direction obtained from the dual inequality.

Suppose the guard passes at $T=5/8$, $\rho=251/2000$. A saved product gives a nonzero kernel and hence strict feasibility. The multiplier yields

```math
\lVert Py\rVert^2\le g\lVert Fy\rVert^2+s\lVert y\rVert^2,\quad g\ge0,\qquad s=\rho-25g/64.
```

Testing the kernel and its sign partner gives $s\ge0$ and $1\le4g+2s$ by addition. Round $g,s$ **up** to positive $G_0,H_0$ with $H_0\lt 1$. In the rest of this calculation abbreviate these two scalars by $G,H$. Choose $U,B\ge0$ with $U^2\ge G$ and $(1-H)B^2\ge H$. Normalize a kernel vector by its cheap part to write it as $p+q$ with $Pp=0$, $\lVert p\rVert=1$, $Pq=q$. This is possible since the kernel fraction is at most $H$, and then $\lVert q\rVert\le B$.

The expensive unit vector $Sp$ gives $\langle Sp,y\rangle^2\le G\lVert Fy\rVert^2+H\lVert y\rVert^2$. Solve $(GF^2+HI)y=Sp$, possible by strict positivity. Substitution gives $0\le\langle Sp,y\rangle\le1$. Set $x=GFy$, $e=Hy$, $X=\lVert x\rVert$, $Z=\lVert e\rVert$. Then

```math
Fx+e=Sp,\qquad HX^2+GZ^2\le GH,\qquad X\le U.
```

Write $A_0=\langle Lp,x\rangle$, $C=\langle Sp,e\rangle$. Pair $FS(p+q)=2L(p+q)$ with $x$, then expand $FSx=p-Se+2Lx$. This gives

```math
2A_0=1-C-\langle Sq,e\rangle-2\langle Lq,x\rangle,
```

```math
\lVert FSx\rVert^2=1+4X^2+Z^2-4A_0-2C-4\langle Se,Lx\rangle.
```

Since $Lp$ is cheap and unit, $A_0-1/4\le\lVert (I-P)x\rVert^2=\lVert PSx\rVert^2$ by completing a square. Apply the rounded guard to $Sx$ and eliminate $A_0$ **before** estimating $C$, leaving coefficient $1/2$ on $C$. Cauchy–Schwarz gives

```math
1/4+G\le(4G+H)X^2+GZ^2+(1+4G)BU+cZ,\qquad c=4GU+1/2+(1/2+2G)B.
```

Use the joint budget for $X^2$ and maximize $cZ-4G^2Z^2/H$. The necessary inequality becomes

```math
1/4+G\le(4G+H)G+(1+4G)BU+Hc^2/(16G^2).
```

Start at $g\ge(1-2\rho)/(4-50/64)$. Each row covers through its $G$ inclusive, starting at the preceding endpoint. The last exceeds $64\rho/25$.

| $1000G$ | $10000H$ | $1000U$ | $1000B$ |
| --- | --- | --- | --- |
| 247 | 357 | 498 | 193 |
| 265 | 291 | 516 | 174 |
| 286 | 220 | 536 | 150 |
| 312 | 138 | 560 | 119 |
| 322 | 37 | 568 | 61 |

In each row the left side exceeds the right by more than $0.00181$, checked by exact fractions. This contradicts the guard without assumptions on pure norms, multiplicities, phases, kernel tilt or a repeating design. Monotonicity excludes **all** $T\ge5/8$, $\rho\le251/2000$ for $k\lt N$. At weights five and one the earlier phase floor is $89/32$. The new floor on the infimum is $751/250$. Strict rejection at the latter cap alone does not prove a strict inequality for the infimum.

### What can be bought at half retention?

For $\ell=m$ and $k=\lceil3m/2\rceil$ the forced nullity is $m$ for even $m$ and $m-1$ for odd $m$. For odd $m$ a sufficient additional condition is rank at most $3m$, or use the singular-value test above. Rejection needs neither condition for $m\ge2$. When $m=1$ the budget saves nothing. Taking $A=D=cI$ with real $c\gt 1+T$ leaves the nominal cone empty on units, yet fails retention already at the nominal field. The saving proof does not decide the optimum in this exceptional case.

For every $m$ the [two corrections](#which-near-silent-directions-are-safe) have rank $3m$ and retain $m$. Let $d_{\ast}=2(\sqrt5-1)$ and choose $L=\sqrt{d_{\ast}}$. At $0\le\rho\le1$ this gives a pass whenever $T^2\le d_{\ast}\rho$, including equality. For the four-wire cap the achievable tolerance reaches $\sqrt{d_{\ast}/8}$ (about $0.556$), while $0.625$ is excluded. At $T=5/8$ the infimum of passing caps for the saving family is bounded by

```math
3.004\ \le\ \inf R\ \le\ 2+8(5/8)^2/d_{\ast} \quad\text{(about }3.264\text{ at the upper end)}.
```

The upper end is attained **within** the equal-correction family. Indeed for any $L\gt 0$ the ratio minimizer above has expensive fraction either one or $1/(1+4L^2/(4+L^2)^2)\ge4/5$. Its mixtures with the free kernel reach fraction $\min(4/5,T^2/G^2)$ where $G^2=\min(L^2,16/(4+L^2))\le d_{\ast}$. Thus whenever $T^2/d_{\ast}\le4/5$ the best price in this family is exactly $T^2/d_{\ast}$ in fraction units, by the matching upper certificate. This covers the benchmark. For $L=3/2$ the price in loss units is $61/18$. Sending $L$ either to zero or infinity fails at the target. The general lower proof also rules out escape by other unbounded completions. We do not identify the overall optimum or claim it is attained.

As a competing search, allow positive off-diagonal scales $c,1/c$ in $A,D$ and independent real corrections. The vector $(1,0,0,-c)$ remains in the kernel, so repeating gives legal rank at most $3m$. The [replay](guard-check.py) minimizes the top eigenvalue jointly over the three parameters and a multiplier from five seeds, with $0.1\le c\le10$ and $0\le g\le2$. The best observed fraction was about $0.15803$. One run went to corrections near $385$ and $0.008$ with fraction near $0.19531$. These local searches suggest no improvement and give no global bound. The exact rejection rests on the sign partner.

### Which two readings protect the mixed witness?

The [marked minimum network](witness-coefficient-tangents.md) already distinguishes the hidden $y^2$ coefficient and uses the diagnostic line $x=0$. Freeze the [prediction before search](https://github.com/barriecooper/computational-representation-theory/issues/456#issuecomment-8176508914). The mixed implementation computes $x(x+y)$ and $xy$, subtracts to return $x^2$ and also returns $xy$. Permit the first left factor to pick up $uy$ and the first affine readout to pick up $vy+w$. The second output is unchanged. These are three separately writable complex entries, measured with unit budget $|u|^2+|v|^2+|w|^2=1$. This is a specified calibration model on that representation. Changing the factor basis would change that budget.

The first-output error is exactly $u(xy+y^2)+vy+w$. On the diagnostic line the other two entries can mask curvature. Damage is the squared coefficient $|u|^2$, which also measures the mixed-coefficient error separately. It gives no uniform finite-input bound on an unbounded domain. For these edits the finite formula is exact because neither the other operand nor the register weight changes. Other slots can introduce higher interactions.

Use two first-output residuals at different nodes from $0,1,2$ with equal readout units. For nodes $i,j$ let $C$ have rows $(y^2,y,1)$ at those nodes. The response is their Euclidean length. The reference readings are known zeros. Allow a linear calibration error from the three coefficients to the two readings of operator norm at most $1/40$, and guard every observed gain at most $1/10$. Every field retains a complex line by dimension. The same rank-one argument works for rectangular maps, giving $T=1/8$. No raw survey is needed. If an additional additive error vector is bounded by $\eta$ on the unit tests, the sufficient nominal radius grows to $1/8+\eta$ by the triangle inequality. A fixed offset does not define a linear field or justify homogeneous rescaling.

**Buy 1 and 2.** At cap $1/8$ and multiplier two, the slack multiplied by 32 is

```math
3I+64C^*C-32\mathrm{diag}(1,0,0)=\begin{pmatrix}1059&576&320\\576&323&192\\320&192&131\end{pmatrix}.
```

Its leading minors are $1059,10281,11515$. Positive definiteness proves the guard for every phase and both nuisance terms. The endpoint rival misses $(1,-2,0)$ even without drift, giving fraction $1/5$ after normalization. Nodes 0 and 1 miss $(1,-1,0)$ with fraction $1/2$. The winning null line $(1,-3,2)$ gives only $1/14$. Testing that line alone would predict a pass even at cap $0.11$, incorrectly.

For an independent near-boundary check use $(1000000,-2486359,1193698)$ divided by its length. Its nominal gain is below $1/8$ and damage exceeds $0.1161859$. The field perturbation can bring it to the observed cone. At cap $0.116186$ and multiplier $1.53536$ the three leading slack minors are strictly positive by rational arithmetic. Thus the worst damage lies strictly between those two decimals. The scalar search and a top eigenvector suggested these numbers. The exact tests in [guard-check.py](guard-check.py) use the original evaluator, direction and determinants.

The access assumption matters. Both choices run the same two-product program twice per diagnostic, observe one complex scalar per run and compare two squared moduli added together to the squared cutoff for a unit test. That is four product executions if the marked network runs intact. The zero node could be cheaper under specialization, which is outside this comparison. Programming the three affine entries adds no shared products. Offline synthesis selects two nodes from three pairs. Analysis forms a three-column Gram matrix and checks a scalar certificate by three minors, with optional eigenvalue search for a tighter bound. Routine evaluation still uses two products. No calibration procedure, measurement of unknown slot norm, training or runtime advantage follows. The transfer changes a sensor decision under the stated access and drift assumptions. A field application would need independent evidence for those assumptions.

## Sources and scope

The [commission](https://github.com/barriecooper/computational-representation-theory/issues/331) credits the researcher's quantum $\mathfrak{sl}_2$ and $\mathfrak{sl}_3$ diagram work for the Yoneda approach. A Koszul comparison would additionally need a grading, a suitable degree-zero base, degree-one generators, quadratic relations and a proof of linear resolution exactness through the claimed degrees, including any terminal defect for almost-Koszulity. Splitting identities alone say nothing about that exactness.

Compare pinned Mathlib's [linear Yoneda](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Linear/Yoneda.lean), [ordinary density criterion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/KanExtension/DenseIff.lean) and [Karoubi construction](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Idempotents/Karoubi.lean). Our formulas give a finite sufficient test with an explicit inverse. For classical context see [Krause, Krull-Schmidt categories and projective covers, §§2–5](https://arxiv.org/pdf/1410.2822), as suggested in [#328](https://github.com/barriecooper/computational-representation-theory/issues/328#issuecomment-7801834259). Direct PDF access failed here. The deductions above are independent of that citation.
