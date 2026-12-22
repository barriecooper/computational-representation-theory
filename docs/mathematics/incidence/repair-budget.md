# Which outputs can a correction budget buy?

[Statements](../../../lean/statements/incidence.md#repair-at-a-rank-change) · [Evidence](../../evidence/2026-12-17-repair-budget.md) · [Relative Hodge comparison](relative-hodge.md)

Two gain slots can be tied at no loss to the base image and still change the cost of repair nearby. In the same marked program, one choice of repeated labels makes an output inaccessible at the proposed scale. Another preserves every direction but raises the required radius by a factor $\sqrt{3/2}$. We derive both effects from a single map on the old kernel.

## The limiting ball

Fix finite-dimensional real inner product spaces and fixed observation coordinates. For a linear map $D$ write

```math
d_D(y,r)=\min_{\|u\|\le r}\|Du-y\|,\qquad r\ge 0 .
```

The minimum exists by compactness. Let $A_t=A+tL_t$ with $L_t\to B$ in operator norm as real $t\to0$ through nonzero values. This allows an $o(|t|)$ remainder. Define

```math
K=\ker A,\quad P=P_{(\mathop{\mathrm{im}}\nolimits A)^\perp},\quad V=PB|_K .
```

For **every fixed positive** $R$ the checked law is

```math
\lim_{t\to0,\ t\ne0} d_{A_t}(y,R/|t|)=d_V(Py,R).
```

The attainable normal outputs form the image under $V$ of a closed ball. Rank alone misses its size and its alignment with $Py$. The same limit holds for observations converging to $y$, since moving a target by $\delta$ changes either minimum by at most $`\|\delta\|`$.

### Why projecting the scaled correction works

Take any feasible $x$, set $z=tx$, $u=P_Kz$ and $`r=\|A_tx-y\|`$. Choose $c>0$ with $`c\|v\|\le\|Av\|`$ on $K^\perp$. The bound is vacuous if that space vanishes. Then

```math
\|z-u\|\le |t|(r+\|y\|+\|L_t\|R)/c .
```

Indeed $A(z-u)=tAx$. The candidate $u$ stays in the ball. Project the observed discrepancy to kill $Ax$, then replace $L_tz$ by $Bu$. This gives the checked lower estimate

```math
d_V(Py,R)\le r+\|L_t-B\|R+
\|B\|\,|t|(r+\|y\|+\|L_t\|R)/c .
```

At a minimum $`r\le\|y\|`$ by the zero input. No continuous choice of minimizers or exchange of limits with minima is needed.

### Recovery at saturation

For $z\in K$ with $`\|z\|\le R`$, let $w=A^\dagger(y-Bz)$, using orthogonal least-norm reconstruction. Set

```math
x_t=\frac{R}{R+|t|\|w\|}(z/t+w).
```

Then $`|t|\|x_t\|\le R`$, $tx_t\to z$ and $A_tx_t-y\to Vz-Py$. The prefactor works even on the boundary and for either sign of time. Choosing a minimizer proves the matching upper limit.

There is also a finite-time estimate. Put $`M=(\|y\|+\|B\|R)/c`$. When $|t|M\le R$, reserve $`|t|\|w\|`$ of the scaled radius and take $`x_t=(1-|t|\|w\|/R)z/t+w`$. The scaled point moves at most $`2|t|\|w\|`$ from $z$. For minimizing $z$ this proves

```math
d_{A_t}(y,R/|t|)\le d_V(Py,R)+\|L_t-B\|R+2\|L_t\||t|M .
```

Together the bounds give an $O(|t|)$ error for fixed $R>0$ and a quadratic operator remainder. This rate is a deduction from the inequalities.

### What the threshold means

If $Py\in\mathop{\mathrm{im}}\nolimits V$, the least limiting scaled norm for vanishing residual is $`\|V^\dagger Py\|`$. Lean proves a minimum among families with a convergent scaled norm. It also proves that a failed positive budget eventually excludes **every** vanishing-error family, allowing oscillation. When $Py$ is outside the range, any such family's scaled norm tends to infinity. Existence of a family in that case is a separate question.

The literal budget $R=0$ forces $x=0$ for $t\ne0$ and costs $`\|y\|`$ in residual. The right limit of the positive-budget answer is $`\|Py\|`$. A limiting threshold of zero may therefore be attained by a bounded correction even when the literal zero budget fails.

For the scalar response $t^2x$, every nonzero time has full rank, yet $V=0$ and the limiting residual is $|y|$ at every finite $R$. Conversely, approximate recovery need not give exact solvability. On paper $x\mapsto(x,tx)$ approaches the target $(1,0)$ using $x=1$, but cannot hit it at nonzero time.

## The price of sharing

Restrict the actual corrections to an equality space $S$ with inherited norm. Assume $A(S)=\mathop{\mathrm{im}}\nolimits A$, so the old [harmonic increment](relative-hodge.md) vanishes. Now $T=K\cap S$ inside $K$ and the new normal response is $V|_T$. The checked restriction theorem applies to the whole family. If the old images differ, the new projection must use $A(S)$, so keeping $P$ can discard real error.

* All directions survive iff $K=T+\ker V$. The added harmonic space is $\mathop{\mathrm{im}}\nolimits V\cap V(T)^\perp$. Applying the [matching quotient](interface-defect.md) inside $K$ identifies it with $K/(T+\ker V)$, or $D(K)/D(\ker V)$ for an equality test $D$ with kernel $T$ on $K$.
* Every positive-budget price for every target survives iff $(\ker V)^\perp\subseteq T$, with the complement inside $K$. Orthogonal projection onto the active complement preserves response and contracts norm. Conversely test the target $Vx$ at radius $`\|x\|`$ for nonzero active $x$. Any tied representative $u$ has $`\|u\|^2=\|x\|^2+\|u-x\|^2`$. An equally cheap one must be $x$.

**Sharp uniform multiplier.** For $k\ge0$, the comparison

```math
d_{V|_T}(Py,kR)\le d_V(Py,R)\quad\text{for every }y,\ R>0
```

holds exactly when all directions survive and $`k\ge\|(V|_T)^\dagger V\|`$. The upper bound reproduces each free fit by its least-norm tied lift. Necessity again follows by asking for zero residual at each free input's own radius. At $k=0$ this formula evaluates the effective ball at zero, not the original zero-budget problem.

Copying a label twice contributes twice its squared norm to slot cost. In label coordinates the pullback metric is $J^*J$ for the copy map $J$. Dropping this factor changes the ball. Likewise a frame representing a moving plane must be orthonormal or carry its induced metric for comparisons in the original input norm.

## Three actual banks

Take three independent copies of the [square forest](forest-repair.md) with $n$ output occurrences, unit input and fixed base gain. The existing eliminated gain derivative sends perturbation number $j$ to itself. The three banks are run before two fixed arithmetic readouts. For $a,b,c\in U=\mathbb R^n$ and a fixed linear observation $C:U\to Z$ the resulting response is

```math
(a,b,c)\longmapsto (a+b,\ tC(b+c)).
```

The scalar $t$ is a prescribed channel coefficient. Only gains vary during repair. Labels are assigned to whole parameter vectors via `PortJet.copy`, so identical labels copy corresponding slots. This is a marked program with repeated parameter labels. No quotient of execution vertices or legal decorated fold is asserted.

For $n>0$ the base kernel is nonzero and proper. Both label choices retain the base image. In the kernel $a=-b$ and

```math
3\|(a,b,c)\|^2=2\|b+c\|^2+\|2b-c\|^2 .
```

Thus delivering $u=b+c$ costs exactly $`\sqrt{2/3}\|u\|`$, attained by $(-u/3,u/3,2u/3)$. The checked limits for target $(0,y)$ are

| Parameter assignment | Under front cancellation | Limiting residual |
| --- | --- | --- |
| Three free banks | $u$ arbitrary | $d_C(y,\sqrt{3/2}R)$ |
| Outer labels equal, $a=c$ | $u=0$ | $`\lVert y\rVert`$ |
| First two labels equal, $a=b$ | $a=b=0$, $u=c$ | $d_C(y,R)$ |

The outer tie loses precisely the downstream range. The adjacent tie retains it. For $C=I$ and a unit target, the free threshold is $\sqrt{2/3}$ and the adjacent threshold is $1$. Hence the latter tie strictly separates the direction and price tests. These are correction norms for the specified gain slots, with no inference about all implementations or execution cost.

## Weak edges on a strong graph

Use positive vertex masses $m_i$ and positive reference weights on each set of edges. With square-root whitening let $D$ be the strong incidence and $E$ the weak incidence. The stack $x\mapsto(Dx,tEx)$ gives weak conductance $t^2$ times the reference weight. Edge orientation and occurrence indices stay fixed, including when $t$ changes sign.

The old kernel is $\ker D$ and the normal variation on it is $`(0,E|_{\ker D})`$. For an onto labelling $q$ of the weakly connected components of the **strong** graph, put $`M_b=\sum_{q(i)=b}m_i`$. Component constants identify with the quotient vertex space by

```math
(Jz)_i=\sqrt{m_i/M_{q(i)}}z_{q(i)} .
```

Constancy along edges and paths establishes the kernel before using a metric. The mass formula makes $J$ an isometry. The existing incidence compression identifies $EJ$ with the weak quotient incidence $Q$. Hence the limiting **squared** price for fixed observations $(s,y)$ is

```math
\|P_{(\mathop{\mathrm{im}}\nolimits D)^\perp}s\|^2+d_Q(y,R)^2 .
```

This predicts the curve before solving the fine problem. Isolated vertices are components too. Parallel edges keep separate readings. Internal weak edges including loops become zero rows. If those indices are $I$, the checked deletion formula at every nonnegative radius is

```math
d_Q(y,R)^2=\|y_I\|^2+d_{Q_{I^c}}(y_{I^c},R)^2 .
```

For observations $(s,ty)$ the moving-target theorem instead gives the answer at $(s,0)$, leaving only the strong residual in the limit. No rescaled next-order price follows. The [large-penalty comparison](folding-and-sections.md) imposes equalities by diverging weights and keeps track of normal reactions. Here equality arises from requiring a bounded strong response to an input of potentially diverging norm.

## What if the first normal motion vanishes?

Take the two rows $(1,t)$ and $(t,ct^2)$. Can a unit scaled budget repair the second coordinate? Today only the first coordinate responds. Starting with the hidden vector $(0,1)$ produces a first-coordinate error $t$. Subtract $t$ times the first input to cancel it. The second row now reads $(c-1)t^2$. Dropping the first reading before compensating would predict $c$ and reverse the answers at zero and one. [SecondCalibration](../../../lean/CRT/Examples/Representations/Unfolding/SecondCalibration.lean) proves the scalar and both limiting errors for target $(0,1)$ at radius $1/t^2$. They are zero for $c=0$ and one for $c=1$.

Here is the rule tested in [#373](https://github.com/barriecooper/computational-representation-theory/issues/373). Keep both real inner product spaces finite dimensional and fixed. Take nonzero real times approaching zero from either side and write

```math
F_t=A+tB+t^2L_t,\qquad L_t\to C,\qquad B(K)\subseteq\mathop{\mathrm{im}} A.
```

Convergence is in operator norm. This absorbs any little-oh remainder of order two. The coefficient $C$ is half the ordinary second derivative when Taylor expansion applies. Let $G$ project onto the old image and invert there into the kernel complement. The same $K,P$ as above give

```math
D=C-BGB,\qquad W=PD|_K,\qquad
\lim_{t\to0} d_{F_t}(y,R/t^2)=d_W(Py,R).
```

[SecondRepair](../../../lean/CRT/Algebraic/Deformation/Lifting/SecondRepair.lean) proves this for every fixed target and every $R\gt 0$ in `second_law`. Both minima are attained. Search the [reference](https://barriecooper.github.io/computational-representation-theory/) for **second-order budget law** to inspect the kernel inclusion and source.

* **Recovery.** For a kernel vector $u$ of norm at most $R$, take $v=-GBu$ and $w=G(y-Du)$. Use $(u+tv+t^2w)/t^2$, multiplied by $R/\max(R,\lVert u+tv+t^2w\rVert)$. This factor tends to one even at saturation. The limiting residual is $Wu-Py$. Any other solution of $Av=-Bu$ differs by a kernel vector, so `compensation` gives the same projected coefficient.
* **Lower bound.** For a minimiser $x$ put $z=t^2x$ and $f=F_tx$. Both stay bounded by feasibility and comparison with input zero. The exact identity `normal_identity` is

```math
Pf=P\bigl(Dz+(L_t-C)z+BG(tf-tL_tz)\bigr).
```

Indeed $PB=PBGA$ on all inputs by tangency. Also $Az$ tends to zero by the expansion. The old active gap bounds the distance from $z$ to its kernel projection, which is still feasible. Projection cannot increase the residual. These estimates compare directly in the original metrics. Treating near-identity elimination as isometric could change both budget and target.

By `second_threshold` the limiting error vanishes precisely for $Py$ in the image of $W$ with shortest lift norm at most $R$. That norm is the least scaled cost, interpreted as an infimum over positive radii if zero. A missing direction has a positive residual floor since the image is closed. For zero kernel or $W=0$ the answer is $\lVert Py\rVert$, and for zero cokernel it is zero. The right limit as $R$ decreases to zero is $\lVert Py\rVert$ by `small_budget`. A literal zero input budget always costs $\lVert y\rVert$ in residual. Even zero limiting error need not give exact solutions. For instance the line spanned by $(1,t)$ approaches the first axis without containing its unit vector at nonzero times.

The whole-kernel assumption matters. For scalar $F_t=t$ the base and direct quadratic term vanish. The naive quadratic rule predicts error one for target one, but input $1/t$ eventually fits and repairs exactly (`outside`). When only part of the normal map vanishes one must account for the already active first-order directions.

### A forest driving a gain cycle

[GainCycle](../../../lean/CRT/Examples/Representations/Unfolding/GainCycle.lean) has two independent unit-input square-forest roots. At common input one, `gains_apply` sends each external gain perturbation to itself, independently of the marked base parameter. Charge the Euclidean norm of these **two upstream slots**. The four edge ports receive repeated readings by `PortJet.copy` with endpoint labels from `AffineGraph.Graph`. Each vertex supplies one source and one destination. Copies cannot be perturbed independently. Fix the transports before choosing the perturbation. The two measured residuals are

```math
x_2-(1+t)x_1,\qquad x_1-(1-t)x_2 .
```

The bridge `ports` uses the eliminated program and `implemented` identifies its whole linear map with the jet. This is scalar gain incidence with unit edge metrics. Ordinary weighted incidence scales both endpoints together and kills constants at every time. The deletion test in [ContractedHodge](../../../lean/CRT/Algebraic/Affine/ContractedHodge.lean) relies on that distinction.

Predict from the common unit mode $u=(1,1)/\sqrt{2}$. The old image is the difference line. A compensator for $(a,a)$ is $(-a,0)$, yielding $(a,0)$ at second order. Its projection is $(a,a)/2$. So both the graph and the marked computation should need scaled radius two for $u$. In fact `radius` gives limiting error $\max(0,1-R/2)$. The cycle product is $1-t^2$. Replacing the second transport by $1/(1+t)$ preserves both derivatives and makes the product one. Its additional second-order reading $(0,-a)$ cancels the projected motion. Now `inverse_radius` gives limiting error one at every positive scaled radius. The [independent energy check](relative-hodge.md#which-eigenvalues-emerge) tests the same coefficient without fitting a target.

This is a statement about the prescribed program, ties and readout. Charging copied ports, choosing gains after seeing the requested correction or optimising over all presentations would change the problem.

## Relation to earlier work

The [independent review of #329](https://github.com/barriecooper/computational-representation-theory/pull/329#issuecomment-7803163751) checked both sources after the [original retrieval failure](../../evidence/2026-12-17-repair-budget.md). Classical Schur elimination explains the indirect term. The proofs here test its effect on actual bounded inputs and observations. No priority claim or external perturbation theorem enters the Lean argument.

For [Chen and Fang, Proposition 3.1(ii), equation (18)](https://arxiv.org/pdf/1812.02337), consider an $m$ by $n$ real matrix of rank $r$ with $p=\min(m,n)$. In orthonormal null coordinates the block representing $V$ is $(m-r)$ by $(n-r)$. With decreasing singular values, count $p-r$ entries including multiplicities and zeros. If the coefficients of $t^2$ for tails beyond $r+j$ are $\sum_{i>j}\sigma_i(V)^2$, subtracting the next tail gives $\sigma_{j+1}(V)^2$ for $0\le j<p-r$ with final empty tail zero. Their Definition 3.1(ii), equation (16), uses positive time and already divides by the squared step. Only conversion to an ordinary second derivative introduces a factor of two. Full rank leaves no such differences. Even all these coefficients omit the position of a fixed target relative to the left singular vectors.

[Quiver Laplacians](https://arxiv.org/abs/2404.06993) supply a related compatibility question. Sumray, Harrington and Nanda use transported source minus destination in Definitions 4.1–4.2. Reversing this sign leaves both the kernel and squared operator unchanged. For arrows with residuals $x_j-F_ax_i$, the sum of squared residuals has kernel exactly the compatible sections. An arbitrary velocity need not be incidence of this form. The graph transfer above uses an actual isometric intertwiner. Earlier CRT reconstruction minimizes residual or lift norm for fixed data. The [coefficient-height laws](../../../lean/statements/incidence.md#sharp-height-and-paired-border-directions) vary presentations and bound slots against coefficient error. Here the family is prescribed, and the moving budget constrains actual inputs.
