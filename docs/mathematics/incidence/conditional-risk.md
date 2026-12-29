# When should we buy less information?

**With five units to spend, buy the full data if decoding is free. If each read and the answer cost one unit, buy the noisy bit instead.** With six fair signs and metered reads, the best squared loss is one for the full data and only three quarters for the noisy bit. Both decisions are unique. With nine units, buy both packages and make no error.

[Checked results and reader](../../../lean/statements/incidence.md#conditional-risk-and-sensor-choice) · [Exact replay](sensor-check.py) · [Three thresholds](probe-reconstruction.md#three-thresholds-for-a-target) · [Issue #467](https://github.com/barriecooper/computational-representation-theory/issues/467)

## What the supplier sells

Take $n\ge 1$ independent fair signs $X_i$. The target $Y$ is their product. Independently choose a sign $N$ with probabilities $3/4$ for positive and $1/4$ for negative. The fine package gives the individual signs **and** the noise sign. The coarse package gives one bit encoding $C=YN$. The supplier computes that bit upstream. Only its purchase and use enter this comparison. The fine transcript determines the coarse one. Flipping one target sign and the noise together keeps $C$ fixed and changes $Y$, so refinement is strict.

Commit before observing the state. Either package costs three units, both cost six, and abstention returns zero for free. The same prices apply in two experiments.

* **Free decoding.** The price includes any function on the attainable transcript and returning its value. There is no access to unbought bits.
* **Metered decoding.** Reserve one unit to emit a fixed code from $0,\pm 1/2,\pm 1$. Each read of one named coordinate costs one. A deterministic binary decision tree can stop after any history and can ask any available address next. The tariff uses its longest path, including repeated queries. Control, retaining previous answers in the path, and choosing a code at design time are free. A leaf contains only its code. It cannot consult the input or a table indexed by the whole transcript. No state-dependent preprocessing or further purchase is available. Composing two readers by replacing leaves adds the corresponding path lengths. Previous answers can be reused by the continuation without rereading them. There is a single final emission.

This is a query tariff. It does not price program length, memory or the physical production of a supplied reading. Even a large tree must pay for every bit on the executed path. The proofs use worst-case read budgets and **expected** loss under the given law.

## Three spaces to keep apart

On finite states $S$, a joint transcript $o:S\to T$ partitions states by equality of their readings. Its observable subspace $H_o$ consists of the real functions constant on each cell. This is also the algebra of all functions on the attained image pulled back along $o$. The earlier [factorization theorem](../../../lean/CRT/Algebraic/Observation/Transcript.lean) gives exactly this equivalence.

1. The whole collection of individually affordable tests yields the common refinement of their partitions. For finitely many binary tests, products of the tests and their complements give all cell indicators, so their real algebra spans this space. For arbitrary finite-valued tests use their level indicators.
2. One jointly affordable acquisition gives its own partition. The whole family need not be purchasable together. At five units both sensors are individually available, but their joint package costs six. Here the fine package already gives the full partition. For a strict difference, take two independent bits sold separately at one each. At budget one they jointly determine their sum as a family, but neither purchase determines it.
3. At total budget $b$ a fixed acquisition gives a set $D_o(b)\subseteq H_o$ of outputs legal with what remains. This set need not be a subspace. At five the fine package can fund only one read and the answer. Its partition still separates every state.

The map from transcript to partition is independent of the law. The weights below choose a metric on state functions. The presentation and tariff decide which points of the subspace a program reaches. These are three different data.

## Which part of the error becomes visible?

Let $p_x>0$ sum to one. Write $R(f,g)$ for squared loss averaged over states. For a target $f$ put

```math
\langle u,v\rangle_p=\sum_x p_x u(x)v(x),\qquad
R(f,g)=\langle f-g,f-g\rangle_p.
```

The conditional mean on a cell is

```math
m_o(x)=\frac{\sum_{y:o(y)=o(x)}p_y f(y)}{\sum_{y:o(y)=o(x)}p_y}.
```

Every cell used here contains its argument. Within a cell the weighted sum of $f-m_o$ is zero. Multiplying by any cell-constant test and adding proves orthogonality to $H_o$. Thus $m_o$ is the conditional expectation and for every decoder output $g$ in that space,

```math
R(f,g)=R(f,m_o)+R(m_o,g).
```

The first term is the average conditional variance. The second is what that decoder loses relative to free readout. Full support makes zero risk equivalent to equality at every state. In particular the first term vanishes exactly at the CRT determination threshold.

For a finer transcript $q$ determining $o$, the spaces are nested. The **innovation** $m_q-m_o$ belongs to $H_q$ and pairs to zero with every member of $H_o$, by subtracting the two normal equations. It is exactly the projection of the old residual onto the newly visible directions in $H_q\cap H_o^\perp$, since the remainder $f-m_q$ is orthogonal to all of $H_q$. Its squared length $G=R(m_q,m_o)$ is the reduction in free risk. Applying this at each step of a finite filtration gives orthogonal increments with telescoping risk reductions.

For each affordable package let $a_o$ denote the **attained** minimum of $R(m_o,g)$ over $D_o(b)$, and let $L_o$ be the resulting optimal total risk. Then

```math
L_q-L_o=(a_q-a_o)-G.
```

Buy the finer of these two when the gain exceeds the added approximation cost, and the coarser when it falls short. Equality gives a tie. The checked theorem requires witnesses and lower bounds. No minimizer is inferred for an empty or nonclosed class. In the sensor menu the exhibited readers attain all prices.

A simulation preserving every old prediction within the same budget forces $L_q\le L_o$. For instance, under CRT's [product tariff](probe-reconstruction.md#three-thresholds-for-a-target), suppose the new presentation can produce every old wire jointly for a cost covered by the purchase discount. The shared conversion theorem appends an old product program, paying for the conversion once. The [checked transfer](../../../lean/CRT/Algebraic/Observation/PurchaseRisk.lean) embeds the resulting scalar real predictions into the new menu. It uses the promised image and the original complex product model. The coordinate tariff has its own simulation by address substitution.

## All adaptive readers and all purchases

The best prediction from $C$ is $C/2$. For each fixed coarse reading, pairing a state with the state flipping one target sign and the noise pairs opposite targets at weights three to one. Thus the weighted residual vanishes in both cells. The target has second moment one and this mean has second moment one quarter. Their difference gives risk $3/4$. Reading that bit and returning the corresponding half-sign code attains it.

A fine reader making fewer than $n$ queries has zero correlation with $Y$. On each path to a leaf, some target sign has not been queried. Flipping it preserves the probability and every answer on that path, negates $Y$ and preserves the estimate. Even the choice of the missing coordinate can depend on the path. Lean's induction carries the path weight, which is unchanged under flips of untested signs. A query exposes at most one new target coordinate. This proves cancellation even with early stopping, noise reads and repetitions. Therefore the expected square loss is one plus the second moment of the estimate. Returning zero attains one. Reading all target signs allows a tree to return their product, attaining zero.

With both packages a first read must choose a single address. At depth one the preceding bounds apply by the root choice. At depth two read $C$ and $N$ and return $CN=Y$. For one target sign a single fine read suffices. The table gives **total** budgets, including emission in the metered columns.

| Purchase | Free risk once bought | First metered budget | Metered risk |
| --- | --- | --- | --- |
| Abstain | 1 | 0 | Always 1 |
| Coarse | 3/4 | 4 | 1 at four, then 3/4 |
| Fine | 0 | 4 | 1 until $n+4$, then 0 |
| Both | 0 | 7 | 1 at seven, 3/4 at eight, 0 from nine. At $n=1$ already 0 at eight. |

With free decoding, abstain below three, choose fine from three, and include both as another optimum from six. With metered decoding the minimum is

```math
L(b)=
\begin{cases}
1 & b<5,\\
3/4 & 5\le b<\min(n+4,9),\\
0 & b\ge\min(n+4,9).
\end{cases}
```

All affordable rows matching this value are optimal. At four the two single purchases tie abstention. At five and $n\ge2$ coarse alone wins. The fine data remove $3/4$ of conditional variance but their best affordable approximation costs one, leaving a disadvantage of $1/4$. Fine strictly beats coarse again at $n+4$. For $n\ge5$ both packages together tie coarse at eight. At nine joint recovery ties the fine scan for $n\le5$ and wins alone for $n\ge6$ until the scan becomes affordable. For $n=1$ there is no reversal.

## Who computes the bit?

If the supplier adds the noisy coordinate to the fine package for no price increase, every old coarse tree can redirect its queries to that coordinate. This upgrade costs three to buy under the modified contract. At five units it ties the noisy package for $n\ge2$ and can never do worse. The partition of the fine observation has not changed.

If only the fine package is supplied and the buyer must compute $C$ exactly, it costs **$n+1$ reads** before emission. On a realized path skipping even one coordinate, changing that coordinate alone would change $C$ without changing the return code. Conversely query the noise and then all target signs. Even reusing the result internally without a separate emission, this exact preprocessing already costs one more read than computing $Y$ directly. The reversal depends on the supplier and the access rules.

## Independent check and scope

Run `python3 -B docs/mathematics/incidence/sensor-check.py`. The [exact optimizer](sensor-check.py) groups states for free readout. For metered readout, on each compatible state set with a remaining depth, compare all five stop codes and every possible next address. Add the optimal unnormalized losses of the two children. This recurrence covers every tree by its root, and any two minimizing subtrees can be joined. Empty branches cost zero. The check retains repeat queries and uses integer weights and doubled estimates before exact rational normalization.

The widths 1, 2, 5 and 6 test no reversal, the first reversal, coincident exact thresholds and an earlier joint win. The optimizer also checks the upgrade and exact manufacture. It enumerates $2^{n+1}$ states. With $m$ available addresses and depth limit $k$, at most $(k+1)(3^m+1)$ memoized subproblems occur because each address is untested or fixed to either bit, plus the empty set. State masks have exponential bit width. The replay is for small cases only. A full scan tree can have exponentially many nodes even though each execution reads only $n$ bits.

Conditional projection and least squares are classical. The decision concerns this explicit computational contract. The finite proofs use Mathlib fibre sums and CRT's pointwise transcript relation, avoiding a change to almost-everywhere representatives in the general measure-theoretic conditional expectation API. The ambient metric, partition, and attainable readouts play different roles. These results do not identify a projection kernel with a tensor ideal or settle questions about mesh geometry, curvature, covers or deformation.
