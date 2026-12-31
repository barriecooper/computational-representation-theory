# How do product savings change the two ports?

[Previous · Observer changes](observer-sharing.md) · [Question map](probe-reconstruction.md) · [Next · Safe directions](near-silent-directions.md)

A product can serve two ports and leave an unwanted response at each. How much can we suppress at one port without moving the problem to the other? Use complex inputs, free affine operations and a scalar quadratic target. Transpose describes the polynomial. Adjoint enters when measuring size.

[Independent caps](../../../lean/statements/incidence.md#independent-response-caps) · [Coupling proofs and checks](../../../lean/statements/incidence.md#variational-prices). The links distinguish checked examples from general arguments on paper. An optimal pairing still needs a program that realizes it.

## Where does instability go when we save products?

Two physical input ports can have different tolerances. A design that makes the first port quiet can overload the second. On the [binary network below](#which-binary-monitor-should-we-buy), allowing polar entries of size $1/2$ and $1$ buys a one-product monitor. Tightening the first limit to $1/4$ requires two products. Keeping one product by doubling the second limit requires raw range at least four on a single calibration pulse.

[Proof status and Lean example](../../../lean/statements/incidence.md#independent-response-caps) · [Commission](https://github.com/barriecooper/computational-representation-theory/issues/450) · [Replay](redistribution.py)

### What a product buys

Work over the complex numbers. The quadratic component of one output in fixed coordinates has the form

```math
Q(x,z)=\tfrac12 x^T A x+x^T B z+\tfrac12 z^T D z,
\qquad M=\begin{pmatrix} A&B\\ B^T&D\end{pmatrix},\qquad M^T=M .
```

Use ordinary transpose throughout polarization. The $m$ by $n$ mixed table $B$ is prescribed. A budget $k$ counts shared multiplication slots with free affine operations. Taking the degree-two part through each slot adds at most one product of linear forms to the span of previous quadratic parts, hence at most two to the output polar rank. Conversely a symmetric form of rank at most $2k$ is a sum of at most $2k$ squares by congruence, and $u^2+v^2=(u+iv)(u-iv)$. Pad with zeros as needed. Thus completion at rank at most $2k$ tests all such programs and synthesizes an actual homogeneous output. This gives existence for a specified quadratic response. A fixed high-degree witness can still disagree away from the jet.

Write $a,d$ for norms of the pure blocks, initially maximum absolute entries. Replacing the program inputs by $(tx,t^{-1}z)$ preserves the mixed data, sends $(A,D)$ to $(t^2 A,t^{-2}D)$ and preserves rank. Between caps $(\delta,P)$ and $(\delta',P')$ with positive first limits and $\delta P\le\delta'P'$, choose $t=\sqrt{\delta'/\delta}$. Hence the only positive-cap parameter is the product. Rescaling two factors of one gate reciprocally leaves its output unchanged and cannot do this.

For fixed coordinates and norms define the **price** to be the infimum of $ad$ over completions, infinity if empty. Let $r$ be the mixed rank.

* For $r\le k$ the zero pure blocks work. Conversely if either block vanishes, restricting to an invertible mixed minor of size $r$ gives an invertible $2r$ square by swapping block columns. Thus a zero cap needs $r\le k$, even with the other port unrestricted.
* For $r\gt 2k$ even the submatrix fails. Otherwise factor $B=L^T R$ through $2k$ coordinates and use the square sum above. One unrestricted port and any positive cap on the other suffice.
* For $k\lt r\le 2k$ both norms are positive. Balance them to $\sqrt{ad}$ along a minimizing sequence. Bounded closed balls are compact here and rank limits are closed by minors. The minimum exists and is positive by the zero-block test. Rescale to fit any positive caps whose product covers it. This argument also applies to compact sets of allowed mixed tables.

A useful alternative to searching programs is a **common kernel test**. In the intermediate case range over subspaces $K$ of dimension $m+n-2k$. Take columns of $\binom XY$ to be a basis. For this fixed choice solve two independent linear problems in symmetric matrices,

```math
AX=-BY,\qquad DY=-B^T X .
```

Discard inconsistent choices. Multiply the least attainable norms and minimize over $K$. This is exactly the price because the equations place the same space in the kernel, and every eligible completion supplies such a space. For entries, each inner minimum is convex. For example a complex linear functional $f$ on the first equation gives the bound $|f(BY)|$ whenever the sum of the absolute coefficients of $f(AX)$ in the independent triangular entries of $A$ is at most one. This is sharp for the chosen space by taking a norming functional for the quotient norm on the image of $A\mapsto AX$ and extending linearly. A certificate for just one space cannot exclude a cheaper kernel.

### Pairing the singular directions

[Dot's argument, relayed by the researcher](https://github.com/barriecooper/computational-representation-theory/issues/450#issuecomment-8156145274), gives the exact Euclidean operator price. The same pairing also gives an exact Frobenius price. List the positive singular values in decreasing order, allowing ties. Put $d_0=2(r-k)$ in the intermediate regime and define

```math
c_i=\sigma_{r-d_0+i}\sigma_{r+1-i}\quad(1\le i\le d_0),\qquad
L=\max_i c_i,\qquad S=\sum_i c_i .
```

| Metric on both pure blocks | Minimum product |
| --- | --- |
| Euclidean operator | $L$ |
| Frobenius | $S$ |
| Maximum entry in the given bases | Between $S/(mn)$ and $L$ |

For example $(9,4,2,1)$ and $k=2$ cost nine in operator product. Treating each direction separately would pay 81. At $k=3$ only the final two directions need pairing, costing two. The corresponding Frobenius prices are 34 and four.

**Reduction.** For $B=U\Sigma V^{\ast}$ with full unitaries, use $C=\mathrm{diag}(\overline U,V)$ and $C^T M C$. The mixed block becomes $U^{\ast} B V$. Both norms and rank are preserved. Compress to the first $r$ coordinates on both sides. Restriction and projection contract both norms and cannot raise rank. Conversely pad an active solution with zeros and undo the congruence. In the full kernel, a vector could live entirely on an unused channel. After compression each projection of the kernel is injective since the active diagonal $T$ is invertible.

**Operator obstruction.** Nullity is at least $d_0$. In that kernel require $y$ supported on the first $r-d_0+i$ coordinates and $x$ on the first $r+1-i$. These delete at most $d_0-i$ and $i-1$ dimensions from the same space. A nonzero pair survives, with both components nonzero. From $Ax=-Ty$ and $Dy=-Tx$,

```math
\sigma_{r-d_0+i}\|y\|_2\le\delta\lVert x\rVert_2,\qquad
\sigma_{r+1-i}\lVert x\rVert_2\le P\|y\|_2 .
```

Multiply and cancel. Selecting the two projected vectors independently would leave no reason for these equations to hold.

**Frobenius obstruction.** Take a $d_0$-dimensional subspace of this kernel. It is the graph of an isomorphism between its two projections. Its singular bases supply orthonormal lists $x_j,y_j$ with $(x_j,t_j y_j)$ in the kernel and $t_j\gt0$. Summing squared lengths on these lists and using Cauchy gives

```math
\|A\|_F\|D\|_F\ge
\Big(\sum_j t_j^2\|Ty_j\|_2^2\Big)^{1/2}
\Big(\sum_j t_j^{-2}\|Tx_j\|_2^2\Big)^{1/2}
\ge\sum_j\|Ty_j\|_2\|Tx_j\|_2\ge S .
```

For the last step each length dominates the average of the singular values with weights the squared coordinate moduli, by RMS versus mean. Extend each list to a unitary basis. Its squared moduli give a doubly stochastic matrix, a convex combination of permutations. Indeed the positive support has a matching covering all rows by Hall's criterion, since each set of rows sends its total mass into at least as many columns. Subtract the smallest selected entry along this permutation and renormalize the remainder until exhausted. Expanding both averages now gives a mixture of pairings of two lists of distinct indices. Each minimum uses the smallest $d_0$ values on both sides. Opposite order minimizes their dot product since swapping two concordant pairs saves the product of the two differences.

**Synthesis.** Leave the first $r-d_0$ directions purely mixed. On the tail use reversal $J$ and diagonal $T_0$ of the tail. For operator caps take $A=\delta J$ and $D=T_0 J T_0/\delta$. The latter is weighted reversal of norm $L/\delta$. For the Frobenius optimum take both blocks equal to $\mathrm{diag}(\sqrt{c_i})J$, symmetric since the weights agree under reversal. Each squared Frobenius norm is $S$. In either construction $D=T_0 A^{-1}T_0$ there, so elimination gives total rank $2(r-d_0)+d_0=2k$. Balance as necessary.

### What survives in the given coordinates?

An entry is bounded by the operator norm. Conversely the Frobenius norm of an $m$ square is at most $m$ times its maximum entry. This proves the table and strengthens the immediate necessary bound $L/(mn)$ from the review. Apply the lower test also to every mixed submatrix with its own dimensions and singular values, since the corresponding principal restriction preserves the caps.

**The dimension loss is real.** For $B=I_n$ and $n=2k$, the top equations already have rank $n$, so the bottom equations follow from them. Substituting $z=-Ax$ forces $DA=I$. A diagonal entry gives $1\le n\delta P$. The symmetric Fourier matrix $F_{ab}=\exp(2\pi i ab/n)$ with zero-based indices has inverse $\bar F/n$ by geometric summation. These attain $1/n$, whereas the operator price is one. This proves the reviewer's control.

In fact for $B=I_n$ and $d_0=2(n-k)$ dividing $n$, the entry price is exactly $d_0/n^2$, including intermediate budgets. Write $n=d_0 s$. Take $A=F_{d_0}\otimes {\bf 1}_{s\times s}$ with an all-ones second factor and $D=\bar A/(d_0 s^2)$. Then $DA$ projects onto vectors constant on each group, of dimension $d_0$. The kernel consists of $(x,-Ax)$ for exactly those vectors. This attains the Frobenius lower bound. For example at $n=4,k=3$ the price is $1/8$.

Even identical singular lists can give different entry prices. With $k=1$, embed $I_2$ in four coordinates per side by zeros. Its active minor forces $1/2$, attained by padding. Instead embed each active coordinate as the normalized constant vector on a separate pair. Congruence by this real isometry halves every active entry in each pure block, yielding $1/8$, optimal by $S/16$. Both mixed tables have singular list $(1,1)$. This shows precisely why a free unitary change of the experiment would change the tariff.

### How much reverse leakage can one product tolerate?

For the preceding normalized prefix task use positive error $\varepsilon\le1$, reverse cap $H\ge1$, $k\le n$. If $\delta P\le\varepsilon H$ move the caps to $(\varepsilon,H)$ and apply the guarded determinant bound. Zero caps use the exact-hub rank test. Thus the earlier powered lower bound and the zero-pure construction still give the same fixed-size exponent under this guard.

For two prefixes write $B$ in rows $(1,u),(v,1)$ with $|u|\le\varepsilon$, $|v|\le H$. For any invertible square mixed block saturating rank, substituting $z=-B^{-1}Ax$ as above forces $DB^{-1}A=B^T$. Thus $\det A\det D=(\det B)^2$. In dimension two each pure determinant costs at most twice its squared entry cap. The resulting bound also holds trivially when the mixed determinant vanishes,

```math
1-\varepsilon H\le |1-uv|\le 2\delta P .
```

For $H=\varepsilon+2$ and $\varepsilon H\le 1$ this is exact. Take $u=\varepsilon,v=H$ and

```math
A=\begin{pmatrix}1&1\\1&-1\end{pmatrix},\qquad
D=B^T A^{-1}B=\frac{1-\varepsilon H}{2}
\begin{pmatrix}1&-1\\-1&-1\end{pmatrix}.
```

Elimination gives rank two. Rescale to the desired caps. At $\varepsilon=1/10,H=21/10,P=1$ the precise first cap is $79/200$. At $39/100$ buy a second product, which realizes the identity with both pure blocks zero. Both first limits exceed the prior guard $21/100$. Equivalently, at the threshold even a slight tightening of reverse leakage rules out one product by the lower bound.

For arbitrary $\varepsilon H\lt1$ the entry price lies between $(1-\varepsilon H)/2$ and $1/2$ using the identity. The operator price is $1-\varepsilon H$ by the product of the two singular values, attained at the two positive limits. For $\varepsilon H\ge1$ take $uv=1$ within the box and pay zero. The full entry frontier away from the sharp slice remains open.

### Which binary monitor should we buy?

**Experiment fixed before synthesis.** Use the [marked binary network](../../../lean/CRT/Algebraic/Deformation/Results/Minimal.lean) with registers $a(a+b),ab$ and readouts $a^2,ab$ by subtraction and direct wiring. Monitor the second output at the zero operating point. Two independent two-channel complex perturbation harnesses feed the same pins in opposite order, $a=x_1+z_2,b=x_2+z_1$. Think of distinguishing interactions between two sources of disturbance from responses already present with just one source. Unit pulses and sums of at most two pulses per port, including repeats, are legal within $\lVert x\rVert_1,\lVert z\rVert_1\le2$. Common complex phase rotations preserve these ranges. The target observable is the centered interaction of actual values,

```math
T(x,z)-T(x,0)-T(0,z)+T(0,0)=x_1z_1+x_2z_2,\qquad T(x,z)=(x_1+z_2)(x_2+z_1).
```

Use the four unit mixed pairs for exact reference calibration. A surrogate receives the four channels separately, returns one scalar and has the same affine and product permissions for every budget. It must reproduce those interactions in the measured quadratic component and keep the two solo polar tables below independent entry caps. The caps are design limits on unwanted solo output of the monitor. They need not equal the network's own solo responses. Reproducing the entire marked map or restricting the rival to the two summed pins would be different tasks.

**Acquisition.** At each direction $v$ measure five raw values $p(\omega^j v)$ for $0\le j\lt5$ with $\omega=\exp(2\pi i/5)$. Average against $\omega^{-2j}$ to get $q(v)$. Every rival through two products has degree at most four. Character orthogonality therefore gives exactly its quadratic component. For each pair of the four channel axes use

```math
q(e_i+e_j)-q(e_i)-q(e_j)+q(0).
```

Compare mixed entries with the measured reference and apply the solo limits to the other entries, including diagonals. At degree two these specify the full polar table, hence also the simultaneous mixed response on arbitrary vectors. The synthesized homogeneous witnesses reproduce it by ordinary finite centering at every input. For a general rival, higher terms can change unfiltered finite contrasts. Two phases would alias a fourth power into the quadratic reading.

Charge nine reference readings once (four pairs, four axes and origin). For each candidate, four singles, four doubles and six distinct pairs take 70 readings, plus one origin reused across phases, hence 71. The origin may be elided when its zero harmonic contribution is imposed analytically. These are counts for this protocol, without an optimal sampling claim. A product slot is charged per evaluation, so one full candidate sweep uses 71 or 142 slots at budgets one or two, before external metering arithmetic. Reference acquisition and phase combinations are common. A fresh ordinary centered query uses four evaluations with a reusable origin and reusable singles when inputs repeat. Exact complex constants, unbounded affine coefficients, readout storage and analog range have no exchange rate here. Report a frontier.

**Decision and raw check.** The reference table is $I_2$. The original second gate itself has unit off-diagonal solo entries on both ports. Its unit product of caps is suboptimal. Two slots give $x_1z_1+x_2z_2$ with zero solo response. With one slot, put $G=A$ from the signed prefix construction. The threshold design takes $A=sG,D=G/(2s)$ for $s\gt0$. In fact with $(u,v)^T=x+Gz/(2s)$ the monitor is

```math
\frac{s}{2}\big(u+(1+\sqrt2)v\big)\big(u+(1-\sqrt2)v\big).
```

| First limit | Second limit | Minimum slots | Peak required on the doubled first private pulse at minimum slots |
| --- | --- | --- | --- |
| $1/2$ | $1$ | 1 | 2 |
| $1/4$ | $1$ | 2 | 0 |
| $1/4$ | $2$ | 1 | 4 |

At equality every one-slot rival satisfies

```math
1=\lvert (DA)_{11}\rvert\le\delta(\lvert D_{11}\rvert+\lvert D_{12}\rvert)\le 2\delta P=1.
```

Thus $\lvert D_{11}\rvert=P$. The extracted solo value at $2e_1$ has magnitude $2P$, and no weighted average here exceeds the largest raw magnitude. Homogeneous synthesis attains this at every phase. In fact on either solo port of radius two the homogeneous output is bounded by twice its cap by expanding the quadratic. The peak claim in the table concerns one pulse. A safe bound for the entire homogeneous survey is $\max(2\delta,2P,1+(\delta+P)/2)$ by the unit mixed pulses.

As $s$ decreases the centered answer stays fixed, yet the doubled private pulse costs $1/s$. At $s=1/2$ the raw unit mixed pair on channel one reads $7/4$, the solo readings $1/4,1/2$. Radial clipping at magnitude one before subtraction yields $1/4$ instead of one, also after phase extraction. If the private calibration channel cannot exceed two at first cap $1/4$ and second cap two, buy the second slot. No tighter contrast processing repairs that one-slot range violation.

**Errors and simultaneous use.** In the absence of clipping, modulus error $\rho$ per raw reading gives at most $\rho$ per phase average and $4\rho$ per polar entry, or $3\rho$ with the zero term imposed. With independent reference errors bounded by $\rho$ too, allow $8\rho$ in a mixed comparison. Reuse correlates errors. These worst-case bounds require no independence. Equality decisions assume exact calibration. A conservative rejection also survives noise. If the true mixed entries are within $\eta\lt1/2$ of identity then $|\det B|\ge (1-\eta)^2-\eta^2=1-2\eta$. Thus one product still requires $2\delta P\ge1-2\eta$. For a zero measured mixed residual and observed solo maxima $1/4,1$ at $\rho=1/1000$, even inflating both maxima by $4\rho$ fails this necessary test at $\eta=8\rho$. Near equality a noisy pass alone cannot certify exactness.

Solo pulses one axis at a time miss off-diagonal effects, as the original gate demonstrates. Entry limits imply $\lvert x^TAx\rvert\le\delta\lVert x\rVert_1^2$ and $\lvert x^TBz\rvert\le\lVert B\rVert_{\max}\lVert x\rVert_1\lVert z\rVert_1$. For unit **Euclidean** balls, imposing a bound on $\lvert x^TAx\rvert$ in every simultaneous direction is equivalent to the operator bound for symmetric $A$. Polarize with $x+y,x-y$ and use the parallelogram identity for two unit vectors to bound $|x^TAy|$. Its supremum is the operator norm by complex duality. The converse is Cauchy's inequality. Thus the one-slot cutoff becomes one, and the first row of the table now requires two slots. The same thresholds apply to twice the solo quadratic output at unit radius. Specify the radius and the factor of two.

### What moves with the observer?

For separate linear changes $x=Su,z=Tv$ the tables become $S^TAS,S^TBT,T^TDT$. Invertible changes carrying the norms and admissible sets along preserve feasibility. Fixed Euclidean tariffs allow unitary changes. Fixed entry tariffs allow permutations and unit phases. General changes inflate entry caps by at most the squares of the largest absolute column sums, with reverse estimates from the inverses. Output gain multiplies both norms and mixed data by its modulus in size. Recalibrate accordingly. Mixing the two ports changes which effects are called pure. Projecting away the private port can hide arbitrarily large response. A nonlinear input change with quadratic term also feeds the output's linear jet into the quadratic part. It needs separate subtraction or a vanishing linear jet.

Here reciprocal scaling is available internally through affine wiring of the surrogate. A physical attempt to obtain it by increasing a stimulus can violate radius, gain or clipping limits. Even for a variable surrogate, bounds on intermediate values or register coefficients can exclude the balancing step. Factor height depends on the chosen decomposition, whereas the polar table depends only on the output. Neither finite-precision rounding costs nor native runtime follow from slot count.

For a family at fixed dimensions and budget, a common pair of positive caps works with separately chosen banks exactly when its product covers the supremum of prices. This does not supply one bank or a continuous choice. For example $B=tI_2$ costs $|t|^2/2$ at one slot, finite pointwise and unbounded over positive $t$. Nonattainment can also enter through missing data. Tables with diagonal one, upper entry $1/t$ and reverse entry $t$ have rank one and zero pure price. As $t$ grows the observed upper error tends to zero. No finite reverse entry gives rank one at zero error. This is escape in an omitted mixed channel, compatible with attainment for each fixed complete table.

Run `python3 -B docs/mathematics/incidence/redistribution.py` from the root. Exact ranks and matching comparisons use integers and fractions. The phase, clipping and noise controls use floating point with explicit slack. Next seek the full two-prefix entry frontier. The determinant test forgets the singular directions relative to the input pins, and the fixed-coordinate examples show that their orientation can set the bill.

## When does an optimal coupling buy a program?

A relaxed minimization can answer two different questions here. For singular values it gives the **exact product of two Schatten costs**, for every exponent. For fixed wires it can recommend a plane that no affordable program can use. On four coordinates per port the difference changes a two-product purchase to three.

[Commission](https://github.com/barriecooper/computational-representation-theory/issues/452) · [Checked statements and reader](../../../lean/statements/incidence.md#variational-prices) · [Replay](variational-check.py)

### A return map and a common plane

Keep the [scalar block convention](#what-a-product-buys), including complex transpose symmetry, free affine wiring and arbitrary intermediate degrees. The mixed table $B$ has shape $m$ by $n$ and rank $r$. For invertible square $B$, the [researcher's conservation question](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-8156719658) has a precise answer. Eliminating the second coordinate in the polar kernel gives

```math
y=-B^{-1}Ax,\qquad Rx=x,\qquad R=B^{-T}DB^{-1}A .
```

Projection to $x$ and this reconstruction are inverse. Hence $\mathrm{rank}(M)+\dim\ker(I-R)=2r$. Every bank with $k$ products forces at least $2(r-k)$ **independent fixed vectors**. Algebraic eigenvalue multiplicity alone would be insufficient. At saturation $r=2k$ this forces $R=I$.

Under $S^TBT=B$ the pure blocks become $S^TAS,T^TDT$. Substituting $B^{-1}S^T=T^{-1}B^{-1}$ and its counterpart for $B^T$ conjugates the return to $S^{-1}RS$. This preserves all closed powers up to similarity. Reciprocal scalar scaling fixes the operator itself. General changes can alter metric prices, as the complex shear in the replay shows. Different banks need only satisfy the fixed-space bound. For instance at $B=I_3,k=2$ take $A=I_3,D=\mathrm{diag}(1,1,t)$. Every $t$ fits and the third eigenvalue varies. For rectangular or singular data compress by any two frames yielding an invertible mixed minor of size $r$. Congruence cannot increase rank, so the bound survives. The full kernel can have extra silent coordinates. No canonical return on the original spaces follows.

**Exact variational domain.** Choose a plane of dimension $\max(0,m+n-2k)$ with independent stacked columns $(X,Y)$. For each choice price the symmetric extensions $AX=-BY$ and $DY=-B^TX$ separately. Their joint feasibility is equivalent to a program whose kernel contains that plane, since the equations force the rank bound and the polar construction realizes it. Every eligible program supplies such a plane by nullity. Right multiplication of both frames by one invertible matrix preserves independence and both equations.

For $HU=V$, symmetric $H$ exists exactly when $\ker U\subseteq\ker V$ and $U^TV$ is symmetric. Necessity follows by substitution. Split the kernel and image of $U$ to choose $G$ with $UGU=U$, so $VGU=V$. Then

```math
H=VG+(VG)^T-G^TU^TVG
```

is symmetric and multiplies $U$ to $V$ because the last two terms cancel there. In particular for two injected projections the only condition left is symmetry of $X^TBY$. This gives the feasibility test **before** optimizing any pure tariff. Without injectivity check both kernel inclusions too.

Discard empty fibres. In each nonempty fibre a norm achieves its minimum by restricting to a bounded sublevel set. Multiply the two independent minima, then minimize across planes. The preceding [balancing and compactness argument](#what-a-product-buys) gives global attainment for a fixed feasible table even if optimal extensions vary discontinuously with the frame. In the positive regime the mean $(a^2 t^4+b^2/t^4)/2$ for norms $a,b$ is minimized at $t^4=b/a$, with value $ab$. With just one norm zero and the other positive this scalar orbit has infimum zero without a minimizing positive scale. The global zero price occurs at $r\le k$, and $r\gt2k$ gives an empty problem. The [escaping prefix example](#what-moves-with-the-observer) illustrates another failure of attainment when some data are omitted.

### One coupling for every Schatten price

Let $k\lt r\le2k$, $d=2(r-k)$ and $h=r-d$. Write $\sigma_1\ge\cdots\ge\sigma_r\gt0$ for the active singular values and $c_i=\sigma_{h+i}\sigma_{r+1-i}$ for $1\le i\le d$. With the usual unnormalized Schatten norms the answer is

```math
\min_{\mathrm{rank}(M)\le 2k}\|A\|_{S_p}\|D\|_{S_p}
=\left(\sum_{i=1}^d c_i^{p/2}\right)^{2/p}
\quad (1\le p\lt\infty),\qquad
\min\|A\|_{\mathrm{op}}\|D\|_{\mathrm{op}}=\max_i c_i .
```

The powered statement even holds for $0\lt p\lt1$, without a norm triangle inequality. The [operator argument from Dot](https://github.com/barriecooper/computational-representation-theory/issues/450#issuecomment-8156145274) and the earlier Frobenius calculation are the maximum and sum cases. For $(9,4,1,1)$ and $k=2$ the pairs give $(9,4,4,9)$, hence prices 100, 26 and 9 at $p=1,2,\infty$.

**Transport calculation.** Following the [researcher's coupling question](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-8156958882), allow a nonnegative matrix of mass $d$, each indexed row and column of capacity one. The two supports can vary. With supports fixed to the final $d$ positions all these marginals equal one there. Divide by $d$ for probability marginals and multiply expectations by $d$ for sums. Ties retain their indices.

For any leading rectangle of size $u$ by $v$, at most $2r-u-v$ mass lies outside, hence inside there is at least $\max(0,d-2r+u+v)$. Tail reversal meets every such bound. For decreasing nonnegative row and column scores expand each as a nonnegative combination of prefix indicators by successive differences down to zero. Multiply and sum against the plan. The rectangle bounds prove simultaneous optimality for every additive product score, including the two lists of $\sigma_i^{p/2}$. At each paired rectangle $u=h+i,v=r+1-i$ at least one unit occurs. Its largest occupied product is at least $c_i$, proving bottleneck optimality. These lower arguments also allow excess mass. They are combinatorial and do not yet price arbitrary banks.

**Which plans lift?** A selected active kernel plane has two injective projections. Singular bases for the isomorphism between them give columns $(X,Y\Lambda)$, with $X,Y$ orthonormal lists and $\Lambda$ positive diagonal. The associated plan is

```math
W_{ij}=\sum_{\ell=1}^{d}|X_{i\ell}|^2|Y_{j\ell}|^2 .
```

Bessel gives the capacities. Conversely a plan arises this way from a selected plane in an affordable kernel exactly when it has such a factorization with $X^T\Sigma Y\Lambda$ symmetric, by the extension test. This asserts containment, with no guarantee that this particular lift minimizes cost. For an exact kernel of that dimension one can also choose the first extension invertible. Indeed, in a basis beginning with $X$, its prescribed columns are independent. Diagonalize their leading symmetric block by congruence, eliminate the nonsingular part and pair each remaining zero direction with an independent complementary coordinate using the full column rank. Set the free complementary block to zero on these partners and identity on the remainder in the resulting coordinates. This is nonsingular. Then take $D=\Sigma A^{-1}\Sigma+N$ with symmetric $N$ having kernel exactly the image of $Y$ (congruence of a zero and identity block). Elimination gives precisely the chosen plane.

* A matching of size $d$ forces every column pair to be on single axes, since its nonnegative outer product is supported on a matching. For edges $i_\ell\mapsto j_\ell$ the cross matrix has entry in position $(u,\ell)$ exactly when $i_u=j_\ell$. This support must be symmetric. Thus edges meeting another at a shared index must form loops or two-cycles. Edges with both ends outside the overlap are unrestricted. Symmetric support suffices by taking positive axes and scales $1/\sigma_{j_\ell}$ so every nonzero cross entry is one. On equal supports precisely the involutions lift.
* At four equal values all 24 permutations optimize and only 10 lift. Even the symmetric fractional plan with a fixed fourth index and weight one half off diagonal on the first three fails. The fourth unit mass forces one common fourth axis by equality in the row capacity. On the triple each pair of column supports must be disjoint to keep the diagonal zero. Each of the three column pairs therefore contains a singleton. One frame has at least two singleton columns and hence is a permutation up to phases. The other would need squared moduli one half off diagonal up to column order, impossible since two columns intersect at exactly one nonzero entry.
* Convex averaging of implementations is unsafe even for the same optimal plan. Negate both pure blocks of the balanced witness. This preserves rank and costs by congruence with scalars $i,-i$. Averaging the two polar tables leaves rank $2r$.

### Why every bank pays the coupling price

**Compression and synthesis.** Take the thin decomposition $B=U\Sigma V^{\ast}$. The port maps $\overline U,V$ compress by ordinary transpose congruence. The reverse maps $U^T,V^{\ast}$ reconstruct the mixed table. Both directions contract on each side of a pure block, so no singular value increases, using zeros beyond the smaller dimension. Indeed a subspace on which a composed map expands lengths by at least a positive factor maps injectively through the first contraction to a space of the same dimension on which the middle map expands at least as much. Apply singular min-max. Thus one may work with the positive diagonal. The Gram eigenbasis gives these frames even with ties, dividing by singular values only on the active part.

On the first $h$ coordinates use zero pure responses. On the tail both pure blocks are the reversal with weights $\sqrt{c_i}$. Symmetry follows from paired equal weights. The private rows there are multiples of corresponding hub rows. Total rank is $2h+d=2k$ and the two squared singular profiles are the $c_i$ padded with zeros. Pair the congruence squares of the resulting symmetric form to implement it. This one output attains all the claimed prices together.

**A stronger obstruction.** For any subset $I$ of the tail positions with cardinality $l$, and decreasing pure singular lists $\alpha,\beta$, every active completion satisfies

```math
\prod_{i\in I} c_i\ \le\ \prod_{j=1}^{l}\alpha_j\beta_j .
```

Here is a direct proof of the weak log-majorization required in the [commission](https://github.com/barriecooper/computational-representation-theory/issues/452). It avoids differentiating a matrix power.

1. Inside the kernel choose a $d$-plane. Both projections are injective. Let $F_i$ require the first projection supported through $h+i$ and $G_i$ the second through $r+1-i$. They have dimensions at least $i$ and $d+1-i$ by counting the discarded coordinates.
2. Shrink to an $l$-plane meeting every selected $F_i$ in dimension at least the number of retained indices through $i$ and every selected $G_i$ in dimension at least the number from $i$ onward. To delete one index, keep a nested subflag realizing the earlier requirements on the left. Grow it by one vector at each earlier level inside the available intersection. Do the same in reverse for later levels on the right. Together these span at most the current dimension minus one. Take a hyperplane containing both. Each other requirement drops by at most one, exactly the permitted loss. Iterate. Coincident flags cause no problem.
3. Call the two projected planes $E,H$, and their graph isomorphism $C:E\to H$. The flag dimensions imply that the singular values of $\Sigma$ restricted to $E$ dominate the selected first factors in decreasing order. Indeed at selected index number $j$ there are at least $j$ independent directions spanning a space with that minimum length gain. A direction orthogonal to the first $j-1$ Gram eigenvectors survives. Apply the same argument in reverse on $H$ for the second factors.
4. For an injection on an $l$-plane let its volume be the product of its singular values, equivalently the square root of its Gram determinant. The equations $A|_E=-(\Sigma|_H)C$ and $D|_H C=-\Sigma|_E$ cancel the volume factor of $C$ on multiplication. Thus the two restricted pure volumes multiply to the two mixed volumes' product. Restricting the domain bounds each pure volume by the product of its first $l$ singular values. Combine with step 3.

Sort $c$ in decreasing order for the largest-subset tests. Logarithms give prefix inequalities through the positive tail. For $q=p/2\gt0$, apply the tangent inequality for the exponential at each $q\log c_i$ with argument $q\log(\alpha_i\beta_i)$. Sum. The linear correction is nonnegative by summation by parts because the weights $q c_i^q$ decrease. Thus

```math
\sum_i c_i^q\le\sum_j(\alpha_j\beta_j)^q
\le\left(\sum_j\alpha_j^{2q}\sum_j\beta_j^{2q}\right)^{1/2}.
```

Zero padding only contributes zero. This is the lower bound in exactly the powered units used in Lean. Taking the positive root gives the stated prices.

**Two independent checks on the argument.** In the graph singular frames, $AX=-\Sigma Y\Lambda$ and $DY=-\Sigma X\Lambda^{-1}$. For $1\le q\le2$ the plan score with entries $\sigma_i^q\sigma_j^q$ is bounded above by the sum of products of the corresponding powered column lengths of $\Sigma X,\Sigma Y$, by the power mean inequality. The graph scales cancel. Cauchy and convexity of the power with exponent $q$ on squared lengths bound this by the right side above, using Bessel in the Gram eigenbasis. This also works with excess nullity. It proves the earlier Frobenius conjecture independently. The frame upper bound reverses its Jensen direction below one, while the column estimate loses its direction above two.

The proposed partial-isometry route also works. Write $P=(AX)(DY)^{\ast}=(\Sigma Y)(\Sigma X)^{\ast}$. Leading singular products are operator norms of exterior powers, by SVD on orthonormal wedge bases. Submultiplicativity bounds those of $P$ above by the corresponding products for $A,D$. For the lower comparison restrict $P$ to the range of $\Sigma X$. There $(\Sigma X)^{\ast}$ is invertible onto the parameter space and has the same positive singular values as $\Sigma X$. Both rectangular factors have singular values at least the corresponding smallest $d$ active values by the codimension bound. Use as first flag the leading right singular spaces of this restricted adjoint. For the opposite flag pull back the leading right singular spaces of $\Sigma Y$ by that adjoint. Step 2 gives a common $l$-plane. On its image the second factor has the required opposite gains. Volumes multiply under composition on these planes, proving the lower comparison. This verifies the proposed intermediate inequality separately on paper. The direct Lean proof bypasses it.

### Which monitor planes can a bank realize?

**Permissions.** Fix two physical ports $x,y$ with $N=2m\gt0$ complex wires each. Signals are simultaneous, with total squared Euclidean energy one. The signed harness $J(u,v)=(v,-u)$ is fixed. A differential monitor returns $y-Jx$ and a second monitor returns $y+Jx$. Penalize their squared lengths with weights $a\ge b\ge0$. A direction is silent for a candidate bank when its **whole polar action** vanishes. Merely making its quadratic value zero leaves possible interactions with other pulses. Require every silent direction to have weighted loss at most the specified cap per unit energy. This models a scalar interaction sensor whose blind directions must be safe according to two independent physical readouts.

Initially demand the mixed table $I_N$, with no pure caps, and pay $m$ products. In the recodable variant a known orthogonal adapter $B=cI+sJ$ acts on the second physical port before the logical identity interaction, with real $c^2+s^2=1$ and $s\ge0$. Keep both monitors on the original pins. This changes the required physical mixed table to $B$. It is a permitted design intervention only where the logical labels can be reassigned. For immutable labels compare extra slots on the original table below.

**Relaxation.** As in [relative Hodge comparison](relative-hodge.md#moving-planes), stack response maps with square-root weights. Their Gram sum is a positive operator. Its kernel is the common kernel of the positive-weight responses, by summing squared lengths. The worst Rayleigh quotient on an unrestricted plane of prescribed dimension is minimized by the bottom spectral subspace. Intersect any candidate with the complement of the lower eigenvectors. The sum on an orthonormal frame is minimized by the same plane, since the squared overlaps with the eigenbasis lie between zero and one and total the dimension. Here

```math
\mathcal E(x,y)=2b(\|x\|^2+\|y\|^2)+(a-b)\|y-Jx\|^2 .
```

The two orthogonal graphs $y=\pm Jx$ carry eigenvalues $2b,2a$. The relaxed $N$-plane price is $2b$, or $2Nb$ in aggregate. If $a\gt b$ only the first graph reaches that floor in dimension $N$. With $b=0$ and $a\gt0$ it is exactly invisible. Positive $b$ removes exact silence for the monitors, and leaves a quantitative low plane. These claims concern the monitors. The bank can still have an exact kernel.

**What the wiring costs.** Every saturated bank has kernel $By=-Ax$ because the upper equations already use all $N$ rank slots. With $z=By$ and $L=a+b-(a-b)s$, expand the loss using $BJ=cJ-sI$,

```math
\mathcal E(x,y)=L(\|x\|^2+\|z\|^2)
+\tfrac12(a-b)c(\|z-Jx\|^2-\|z+Jx\|^2)
+(a-b)s\|z+x\|^2 .
```

Take the $N$ probes $x=e_i,z=-Ae_i$ from the **same** graph. The signed middle terms sum to zero because $A$ is symmetric and $J$ skew. Summing the cap inequalities therefore forces a cap at least $L$. Choosing $A=D=I$ gives $z=-x$, the middle contrast vanishes in each direction since $J^{\ast}=-J$, and the final term vanishes too. Rank is $N$ because $B^TB=I$. Thus $L$ is exact. In particular the relaxed optimum is purchasable at saturation exactly when $a=b$ or $s=1$.

For identity wiring even the **orthonormal** aggregate is fixed at $N(a+b)$. For a stacked orthonormal kernel basis $(X,Y)$, put $F=-A$, so $Y=FX$. Then $XX^{\ast}=(I+F^{\ast}F)^{-1}$ and $YX^{\ast}=F(I+F^{\ast}F)^{-1}=(I+FF^{\ast})^{-1}F$ is symmetric by transposition. Its trace pairing with the skew monitor vanishes. This justifies the aggregate claim without treating the coordinate graph probes as orthonormal.

**Buying more products with the pins fixed.** At $2b\le R\lt a+b$ the exact identity-wiring criterion is

```math
4k\ge 3N .
```

Projection of the kernel onto its first-coordinate image $U$ is injective since $y=-Ax$. Its dimension is at least $2N-2k$. If this exceeds $N/2$, it contains a nonzero $x$ and $x'=J\bar x$. Indeed the conjugate turn preserves real dimension, and $U$ and its image must intersect. Turning twice gives $-x$. The two cross terms in the loss cancel because $(x')^TAx=x^TAx'$. Adding both cap tests forces $R\ge a+b$. This works even if the pure matrices and directions are complex.

For the matching lift use two groups of $m$ wires on each port and

```math
A=\begin{pmatrix}0&I\\I&I\end{pmatrix},\qquad
D=\begin{pmatrix}0&I\\I&0\end{pmatrix},\qquad B=I_N .
```

The equations force exactly $x=(u,0),y=(0,-u)=Jx$. Thus rank is $3m$ and pairing squares uses $\lceil3m/2\rceil$ products. Removing one diagonal correction leaves an extra conjugate pair in the kernel. This intervention changes nullity. If the contract also requires $N$ silent directions, buying slots this way fails that contract. For $R\lt2b$ every nonzero kernel fails, so full rank is required and $N$ products with zero pure blocks suffice. At or above the midpoint $m$ slots are necessary by mixed rank and sufficient by the identity design.

**Choose before search.** Take four wires per port, weights five and one, cap three. The two-slot relaxation says two units of loss. Compare complete implementations using identical monitoring and calibration.

| Allowed wiring | Products | Least worst loss at that purchase | Verdict |
| --- | --- | --- | --- |
| Fixed identity | 2 | 6 | Reject |
| Fixed identity | 3 | 2 | Buy if labels are fixed |
| Rotation with $s=3/5,c=4/5$ | 2 | $18/5$ | Reject |
| Rotation with $s=4/5,c=3/5$ | 2 | $14/5$ | Feasible |
| Signed turn | 2 | 2 | Buy if signed reassignment is free |

A two-slot adapter needs $s\ge3/4$. With no recoding the extra product suffices. An orthogonal remapping that also rotates the monitor would change the comparison. The same loss formulas apply at all even sizes. The intervening prices come from orientation to the admissible graphs, even though all these mixed tables have identical singular values.

**Separate charges.** These are source counts per scalar bank evaluation with free affine operations. The chosen saturated output is $\frac12\sum_i(x_i+(By)_i)^2$, paired into $m$ products. The enlarged lift uses $\frac12(x,y)^TM(x,y)$ factored by congruence once during synthesis. Elimination takes cubic scalar arithmetic and quadratic storage in $N$, with exact complex constants and at most $2k$ dense linear factors. Per evaluation a generic realization uses at most $4Nk$ coefficient multiplications and as many additions before $k$ gate products and their sum. If implemented separately, a dense pair rotation costs $2N$ real-coefficient multiplications on complex values and $N$ additions, while the signed turn is $N$ routes and $m$ sign changes. Count that stage once if not folded into the factors.

For independently measured matrices, at most $1+2N+N(2N+1)$ directions suffice for origin, all singles and all unordered pairs including doubles. For the four-wire comparison use nine phases per nonzero direction for every rival through three slots, as in [finite extraction](#which-binary-monitor-should-we-buy). That is 397 raw scalar evaluations per bank, reusing singles and origin. Exactly known polynomials need no acquisition. The physical monitor takes $2N$ complex readings per test direction with the same signed harness reused. A full kernel frame of size $l$ needs $2Nl$ such readings to form the compressed Gram matrix. Use an orthonormal basis or include its Gram denominator. This costs order $Nl^2$ arithmetic and a Hermitian eigenproblem of size $l$. A finite set of small coordinate losses by itself does not certify the worst simultaneous direction. These counts assume exact calibration. Small perturbations can remove polar null directions, and a Rayleigh cap on the exact kernel gives no uniform cap on almost-null directions without a positive gap. No runtime or precision equivalence is assumed.

Run `python3 -B docs/mathematics/incidence/variational-check.py` with SymPy and NumPy. The replay compares indexed partial matchings, tests the failed tied lifts, changes transpose to adjoint, averages optimizers, reconstructs entire monitor kernels and tests the partial-isometry bounds on separately generated complex banks. The [approximate test](near-silent-directions.md#which-near-silent-directions-are-safe) below distinguishes gain-dependent transfer from structural obstructions. The [general two-prefix problem](#how-much-reverse-leakage-can-one-product-tolerate) remains open.
