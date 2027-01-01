# Can energy change which sensor to buy?

The lottery here has a free independent seed. [Pricing the random bits](fair-bits.md) changes the attainable risks.

**Yes.** Suppose you can fund one read on average. You could always read a supplied noisy sign. Or you could occasionally read all six target signs and otherwise return zero. The second plan uses exactly one read on average if you scan one time in six. Which plan has lower expected squared loss?

[Checked results and reader](../../../lean/statements/incidence.md#stopped-innovations-and-expected-reads) · [Exact replay](stopping-check.py) · [Worst-path comparison](conditional-risk.md) · [Issue #469](https://github.com/barriecooper/computational-representation-theory/issues/469)

[Try the live experiment](https://barriecooper.github.io/computational-representation-theory/Sensors.html) or read the [experiment source](../../../Explorations/Sensors.html) at this revision. Check the revision on the live page before comparing results.

Here $q$ gives the odds of a sign error, with agreement weighted one. The only permitted estimates are 0, ±½ and ±1. Give both packages the same price and allow an independent lottery within the chosen package. These are the **best** losses across all legal readers.

| Relative weight | Fine data | Noisy sign | Optimal purchase |
| --- | --- | --- | --- |
| 1/3 | 5/6 | 3/4 | Noisy |
| 7/17 | 5/6 | 5/6 | Either |
| 5/11 | 5/6 | 7/8 | Fine |
| 1 (counting) | 5/6 | 1 | Fine |

**Why the tie depends on rounding.** At odds 7/17 the error probability is 7/24. The conditional mean has the observed sign and magnitude 1 − 2(7/24) = 5/12. The nearest allowed answer is half the sign, with loss 5/4 − 5/12 = 5/6. As an explanatory comparison, allowing any real answer would give loss 1 − (5/12)² = 119/144 by returning that mean. The scan lottery still costs 120/144 in loss, so the tie would disappear.

At $q=5/11$ even the best deterministic fine reader loses to the noisy sign. We can therefore test two separate changes. Vary the law down the table. Then keep one row and withdraw the independent seed.

## What five units buy

Fix $n\ge 2$. The fine package gives addresses for $n$ signs $X_i$ and an error sign $N$. Our target is $Y=\prod_i X_i$. The coarse package supplies a single address for $C=YN$, computed upstream. The buyer cannot request a free computation of this product from the fine addresses.

* Choose the purchase before seeing the state or drawing a seed. Each package costs three. Both together cost six, so at five even acquisition alone excludes them. Abstention returns zero for free with loss one.
* Reserve one unit to emit a code from $0,\pm 1/2,\pm 1$ with any nonempty purchase, including when no reads occur. Pay one for each executed coordinate query, including repeats. A finite binary tree can stop and return its leaf code or choose its next address based on the path. Design, retaining past answers and branch control are free. There is no other state input to a leaf.
* Under the fixed policy choose one tree. Under the lottery policy draw from a finite distribution of trees independent of the state, with any specified real probabilities and no seed cost. Lean builds this distribution by finite binary mixtures. Conversely, separate one atom of a finite lottery and condition on the remaining atoms recursively, discarding zero weights. This convention does not price generating biased draws from fair coins.
* Charge **expected executed reads** over state and seed. One path can spend more than the allowance. The expected bill for the purchased decoder must fit, with the fixed costs paid in every arm. We never average between purchases.

The generated algebra of all affordable tests, the observation bought and the history reached in one run are [different objects](conditional-risk.md#three-spaces-to-keep-apart). Only the last provides the filtration used below. With a seed, condition on its value first and then average the cost and risk pairs.

## Which law does the energy select?

Begin with uniform counting $U$ on the $2^{n+1}$ states $(X,N)$. Put the values $Y,C$ at the two endpoints of a single edge of conductance $1/4$. The [quadratic graph energy](folding-and-sections.md#quadratic-energy-on-overlaps-and-graph-deformations) of this two-value assignment is

```math
E=\frac{(Y-C)^2}{4}=\mathbf{1}_{\{N=-1\}}.
```

This edge compares two values **within** each state. Choosing a reference distribution on states and a penalty scale is additional data. For $\beta\ge 0$ write $q=\exp(-\beta)$. Half the states have each energy, so the mean weight under counting is $Z=(1+q)/2$. The normalized distribution is

```math
P_q(x,\nu)=U(x,\nu)\frac{q^{E(x,\nu)}}{Z}
=\frac{1}{2^n}\frac{q^{\mathbf{1}_{\{\nu=-1\}}}}{1+q}.
```

Thus the target signs remain independent and fair, independent of noise. The mean noise is $\rho=(1-q)/(1+q)$. Keeping $n-1$ signs and replacing the last by their total product is a bijection for each fixed noise. Replacing that product by $C$ is another such bijection. Hence $C$ is fair and independent of $N$, and $Y=CN$ has conditional mean $\rho C$ and conditional variance $1-\rho^2$. Lean pairs the two noise levels inside each coarse cell to prove the normal equations. Counting gives $q=1$. The [original sensor law](conditional-risk.md#what-the-supplier-sells) has $q=1/3$. At zero temperature the limit $q=0$ loses full support and lies outside the theorems.

### Variational characterization on paper

Allow **any** probability vector $R$, including zeros. Write $D(R\Vert P)$ for the sum of $R_s\log(R_s/P_s)$ over positive entries of $R$, with natural logs. Substituting the normalized weights on this support gives

```math
D(R\Vert U)+\beta\,\mathbb E_R E
=D(R\Vert P_q)-\log Z.
```

For each positive $R_s$, apply $-\log t\ge 1-t$ to $t=P_q(s)/R_s$. The divergence is at least the total $P_q$ mass of states with $R_s=0$. This lower bound is positive if any state is omitted. Otherwise equality at zero requires every ratio to be one. Thus $P_q$ uniquely minimizes the displayed objective, with value $-\log Z$. Changing the conductance rescales the penalty. Changing the reference can change the optimizer even for the same graph. A Laplacian alone specifies neither choice.

## From a query log to a stochastic integral

Fix a reader. Write $\tau$ for the number of queries on its actual path. The history $O_k$ retains the first $k$ address and answer pairs, staying fixed at the leaf. The code of the tree is known, so the prefix determines whether there is a next query. Shortening a prefix recovers the preceding history. At the finite horizon $d$ given by tree depth the recorded log determines the emitted code $g$.

For a general finite nested experiment and target $f$, put $M_k=\mathbb E[f\mid O_k]$ and $\Delta_k=M_{k+1}-M_k$. These are cell means for a full-support law, using CRT's [finite projection](conditional-risk.md#which-part-of-the-error-becomes-visible). Subtracting the two normal equations gives $\mathbb E[V\Delta_k]=0$ for every function $V$ of the old history. This is the martingale property in test form.

Take any predictable stakes $H_k$, meaning functions of $O_k$. Write $I_j$ for the sum of $H_k\Delta_k$ over steps before $j$. Both $I_j$ and $H_j$ are known before the next answer. Expanding the square at the next step kills the cross term by the preceding test with $V=I_j H_j$. Induction gives the finite isometry

```math
\mathbb E[I_d^2]
=\mathbb E\sum_{k=0}^{d-1} H_k^2\Delta_k^2
=\mathbb E\sum_{k=0}^{d-1} H_k^2\,\mathbb E[\Delta_k^2\mid O_k].
```

The middle sum uses **realized** squared increments. The last uses their conditional means, the increments of the predictable bracket. Its equality in expectation follows by testing the conditional projection of each square against the known squared stake. The two sums need not agree on individual paths.

**Why prediction matters.** On paper take two independent fair signs $A,B$, reveal them in order and predict $A+B$. The increments are $A,B$. Setting $H_0=1$ and $H_1=AB$ looks ahead to the second answer. The integral is $2A$, with expected square four, while the sum of weighted squares is two. The cross term survives.

### What stopping buys

For a padded reader use $H_k=\mathbf{1}_{k+1\le\tau}$. Its integral telescopes to $M_d-M_0$ since the posterior stays fixed after stopping. Write $R(f,g)$ for expected squared error. Apply the terminal projection identity twice, first to the old estimate and then to the actual leaf. The isometry now gives

```math
R(f,g)+\mathbb E\sum_{k=0}^{d-1} H_k\Delta_k^2
=R(f,M_0)+R(M_d,g).
```

The very same indicators price the reader. Their sum on a path is its length, so $\mathbb E\tau=\sum_{k=0}^{d-1}\mathbb E H_k$. The two charges differ whenever information arrives unevenly.

For the fine package take $f=Y$. In any prefix cell missing a target address, flip one such sign. It preserves the state weight and all answers so far. Replaying the same choices preserves the whole prefix but negates $Y$. Consequently the posterior is zero until all target signs have been read. At that step it jumps to $Y$ and stays there. This argument permits noise queries, repetitions and different missing signs on different paths.

Let $F$ be the event of completing the target addresses. Realized stopped variation is exactly its indicator. Initially the risk is one. Hence the stopped formula and the number of distinct addresses give

```math
1-R(Y,g)=P_q(F)-R(M_d,g)\le P_q(F)
\le \frac{\mathbb E\tau}{n}.
```

This bound is affine in risk and cost, so it survives independent mixing. With read allowance $r\ge 0$, scan all signs with probability $\min(1,r/n)$ and otherwise emit zero. The scan returns a legal full sign and the other arm returns the initial mean. This attains the upper bound capped at one.

A fixed tree must stop immediately or ask a first question on every path. At allowance one a second question on **any realized path** would exceed the mean budget, since each state has positive probability. For $n\ge 2$ the deterministic fine gain is therefore zero. The [worst-path rule](conditional-risk.md#all-adaptive-readers-and-all-purchases) also excludes a six-read scan at this budget, however rarely it runs.

## When rounding changes the decision

An unrestricted noisy estimate gains $\rho^2$ over zero. Conditioning on $C$ shows that using a leaf code instead subtracts its squared distance from $\rho C$. Repeated reads give the same bit. By symmetry and nonnegative bias, it suffices to try the three magnitudes $0,1/2,1$ with the observed sign. The optimal gain is

```math
G(q)=\rho^2-\min_{z\in\{0,1/2,1\}}(\rho-z)^2
=\max\{0,\rho-1/4,2\rho-1\}.
```

One query attains this, with ties at $\rho=1/4$ and $3/4$. At a fractional allowance below one, a lottery can read with probability $r$ and otherwise emit zero. No deterministic tree that asks a question costs less than one, so mixing cannot exceed $rG(q)$. Thus for any nonnegative read allowance the two **single-package lottery gains** are

```math
\min(1,r/n)\qquad\text{and}\qquad \min(1,r)G(q).
```

At total five and six signs the first gain is $1/6$. In the half-sign region equality requires $\rho=5/12$, hence $q=7/17$. The zero and full-sign regions lie strictly on opposite sides. Smaller $q$ favors the supplied reading, larger $q$ favors the fine lottery. At $q=1/3$ the noisy gain is $1/4$. At $q=5/11$ the posterior magnitude is $3/8$ and the same half-sign code gains $1/8$. At counting, the noisy gain vanishes. Under deterministic stopping at counting both single purchases tie free abstention.

## Independent replay and limits

Run `python3 -B docs/mathematics/incidence/stopping-check.py`. The [optimizer](stopping-check.py) constructs every state and computes its weight from disagreement. On each compatible state set it tries all five stop codes and every query that splits the set. Add the mass of the current set to the combined weighted read costs of the two children. Add the two weighted losses. A known answer, including a repeated query, can be replaced by its known continuation at lower cost. Conversely any two child trees can be joined at that question. Keeping only nondominated pairs is exact because both quantities add and a cheaper, equally accurate subtree is always usable.

Only after constructing the deterministic frontier does the optimizer take its lower convex hull. Interpolation on a segment implements an independent two-tree lottery. Every finite lottery gives a convex combination. At the four weights in the table the fine frontier has 95, 87, 78 and 33 nondominated pairs respectively, yet its lower hull always joins the zero-read and full-scan points. This small exponential computation tests the prediction independently of the universal Lean proof.

The finite calculus uses CRT's pointwise cells and Mathlib finite sums. It avoids passing from almost-everywhere representatives to actual legal answers. Conditional projection, martingale orthogonality, isometry and the entropy argument are classical. The decision depends on the chosen energy, state law, presentation, tariff and seed convention. It concerns finite horizons and fixed purchases. No continuous limit or efficient tree storage is assumed.
