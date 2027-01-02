# When should we pay to learn where to look?

**A better estimate and a better decision about the next query are different benefits.** On any finite positive law, a reader can emulate a coarser reader if it can implement each legal operation by a suitable causal block. This preserves the old answer on every run. The refined history can improve that answer. If the reader also changes where it spends a last exact query, a second term prices the reallocation. It can be valuable even when all current estimates stay the same.

Three reusable results survive removal of the example.

* **Emulation.** Recover the old stopped record from the new one. Compare conditional means and account for every operation on each realised path.
* **Allocation.** Rank histories by remaining squared error per unit query price. A threshold bounds all competitors, including readers with private randomness. Finite fair draws impose an additional grid and a price.
* **Changing the law.** Bound posterior changes even on rare histories by controlling *relative* likelihood inside them. To transfer a purchase, protect its quota and include all competitors that could become feasible.

[Statements and imports](../../../lean/statements/incidence.md#causal-refinement) · [Exact replay](../../evidence/README.md#causal-refinement) · [Lean client](#can-i-use-the-result)

For a sign with a reliability flag, the estimate contributes 9/256 and allocation contributes 12/256 in the first comparison. Buying the flag wins. Change only the law and the blind package wins, even paying for every coin. A reader can save a full expected draw by treating the two supplied signs differently.

## What does it mean to simulate a question?

Fix a finite state space with positive probability at each state, a real target $Y$ and a Boolean observation interface. A [mixed reader](fair-bits.md) stops with an allowed code, asks an address and branches on its answer, or draws one fresh independent fair bit and branches on that. Its finite tree permits early stops and repeated questions. Take the product of the physical law and the uniform tape of length $d$, a cap on draws. Only the visited bits appear in the log. A larger cap can pad a shorter branch. The same physical state answers every ask.

An adapter supplies a finite deterministic decision tree per old address. At each node it either returns a bit or requests a new address chosen by the path so far. Check two things locally.

1. For each state the returned bit equals the answer to the old question. A block can ask several times, stop early or answer from its code.
2. If the old history permits the next instruction, its replacement is permitted from the expanded history. Check this through the block, on prefixes **before** each internal reply. In `Adapter.permitted` the local test ranges over all histories and both reply labels, a sufficient condition that can be stronger than checking just reachable prefixes.

Inline the block and plug the two lifted continuations into its returns. At a draw, copy the instruction and couple by the same next bit. There are no private draws inside these blocks. Adding such draws would require a fresh source and another simulation argument. Local programs can depend on the old instruction, which can itself encode the decoded history. They receive no other private memory across blocks.

**Why can the observer parse the result?** If two words of a given block followed by arbitrary tails agree, their first answers select the same child. Induction gives identical decoded bits, block words and tails. A return consumes nothing. Apply this at each ask and strip one event at each draw. Thus the fine record at its actual stop determines the old stopped record even across different tapes and states. Conversely, expanding a reached old prefix on the same state produces a prefix of the new run. The old prefix alone need not predict the extra replies. The two stops need not have the same clock time.

Charge an event by its address, with a separate tariff for a draw. On each path the fine event sum plus per-ask selection and local decoding overhead equals the sum along the old record of the realised block fees and copied draw fees. Add one terminal charge on the preserved answer. `Adapter.budget` proves this equality and an upper bound from per-instruction caps. Tariffs are supplied, path counts are derived. Use unit indicators to count calls and draws separately, or compose upper bounds by using the downstream caps as tariffs upstream. A hard budget needs the inequality on every path. An expected budget follows by averaging on the same product law. For a fixed purchased program add its installation fee once, then sum service bills across requests. A shared cache or correlated requests require a separate history model.

## Does a better transcript already buy a better answer?

For each prefix of the actual mixed log let $M_k$ be the conditional mean. Let $\tau$ be its terminal length and $g$ a decoder available at horizon $n$. Take $n$ at least the maximum length for a terminal decoder. Write $R(Y,g)$ for expected squared error. The checked `Plan.ended` says a prefix that ends at a leaf forces the same leaf on every matching execution. Hence continuation is predictable, and the posterior stays fixed after stopping. `Plan.account` applies the [stopped identity](stopped-risk.md) on the product space.

```math
R(Y,g)+\mathbb E\sum_{k<n}1_{\{k<\tau\}}(M_{k+1}-M_k)^2
=R(Y,M_0)+R(M_n,g).
```

For an old stopped record $H$ and its emulation $F$, write $m_H,m_F$ for their conditional means. By the [projection equations](conditional-risk.md) every test of the old record is available on the new one. `Adapter.gain` gives

```math
\begin{aligned}
R(Y,m_H)&=R(Y,m_F)+R(m_F,m_H),\\
R(Y,g)&=R(Y,m_F)+R(m_F,g).
\end{aligned}
```

Thus any affordable fine decoder beats the old free optimum precisely when its excess is smaller than the innovation energy. When comparing actual decoders, also credit the old decoder's excess. Blind replay gives exactly the old risk, possibly at higher price. The attainable conditional mean need not fit the code alphabet. An affordable family of separate experiments gives no right to pool their replies.

## Which histories deserve the last query?

Now $H$ and $F$ denote histories **before** that query, with $F$ determining $H$. At history $F$ let $v_F$ be the conditional variance. A fresh lottery with continuation rate $a$ in $[0,1]$ buys the exact answer. Otherwise estimate by $g$. For a fixed tape both the decision and stop decoder are functions of the history. In particular the conditional chance of buying for a given physical state is the same throughout its history cell. Testing the projection residual against the visible weighted decoder difference and then averaging over tapes gives the lower bound

```math
\mathbb E[(1-a)v_F].
```

With a fixed stop table the excess on unqueried branches is $\mathbb E[(1-a)(g-m_F)^2]$. Add any error on purchased branches. With random stop outputs use the excess on each frozen tape. `Choice.floor` allows arbitrary such trees. It does not condition on the hidden answer when selecting. For example, a free peek could choose to buy only when the stop estimate would be wrong. Such a rule would change the conditional distribution on unqueried branches.

### The fractional optimum

A cell of mass $p$ and query price $c\gt0$ has weight $w=pc$ and benefit per price $z=v/c$ when buying eliminates the residual variance. With a mean cap $B$, maximise the sum of $waz$ subject to the sum of $wa$ being at most $B$. For unit price this is an expected query count. The weights can equivalently be atom probabilities times price, since the optimal tie rule depends only on the visible ratio.

Choose the smallest attained threshold $t$ for which the weight strictly above it is at most $B$. For budgets between zero and total weight, the weight at or above it is at least $B$, by testing the preceding attained value or using the whole space. Buy above, skip below, and fund the tie at the remaining fraction of its total weight. This includes zero, full funding and a zero threshold. A larger budget can buy everything.

For any other rates $b$, every term $w(a-b)(z-t)$ is nonnegative. The budget gives a nonnegative total for $wt(a-b)$. This proves optimality, also for other feasible splits of the boundary that spend the budget, or with slack at price zero. `allocate` constructs the threshold and `certificate` proves the comparison. `optimum` connects it to squared loss. Apply it separately for each purchase. Other prices and observation laws can change the ranking.

### What did the signal add?

Match the fine rule on coarse histories by $b=\mathbb E[a\mid H]$. Then $b$ has the same mean query count. Let $L(m,a)$ denote the expected squared loss using $m$ on unqueried branches and an exact answer on the rest. The two uses of the signal separate exactly.

```math
\begin{aligned}
L(m_H,b)-L(m_F,a)
&=\mathbb E[(1-b)(m_F-m_H)^2]\\
&\quad+\mathbb E[(a-b)v_F].
\end{aligned}
```

First keep the old continuation probability and improve the estimate. The cross term vanishes by conditioning on $F$. Then redirect queries. This second term can have either sign. For pure allocation value, take an equally likely quiet and active cell. On the quiet cell the target is zero. On the active cell it is a fair sign. With no initial data both conditional means are still zero. At half a query the coarse loss is 1/4 and buying just on the active cell eliminates it. This deduction uses unrestricted estimates.

Matching can fail **operationally**. With at most $d$ fair bits the probability on each reached history must be $k/2^d$. Conversely `Choice.realise` implements any such rate with $d$ paid bits by marking $k$ tapes and reading the whole tape. A conditional average of dyadic rates need not be dyadic. A flag of probability one third with deterministic continuation on it is a counterexample with a trivial coarse history. Rounding the ideal probabilities down to this grid keeps the cap. In the unit-price case the extra unpriced loss is at most $2^{-d}\mathbb E[v_F]$ with the posterior table available. This last estimate follows by summing the cell errors. It says nothing about whether paying for all $d$ draws is worthwhile.

## Can a small change of law upset a decision?

Keep the interface, code and independent tape law fixed. Write $P,Q$ for positive laws on the same states and $L=Q/P$ for their density ratio. It is unchanged on adjoining the tape. Let $C$ be any attained history cell, including a draw history or stopped log. Write $\bar L_C=\mathbb E_P[L\mid C]$. Summing the weights gives

```math
Q(C)=P(C)\bar L_C,\qquad
\mathbb E_Q[Y\mid C]=\frac{\mathbb E_P[LY\mid C]}{\bar L_C}.
```

Subtract the old conditional mean. The numerator of the difference is the old conditional average of $(L-\bar L_C)Y$. If the absolute target is at most $M$ and the absolute deviation of $L$ from its cell mean is at most $\delta\bar L_C$ throughout the cell, the posterior moves by at most $M\delta$.

For an energy change with $L=c\exp(-E)$, suppose the oscillation of $E$ is at most $D$ in each relevant cell. Pairwise likelihood ratios there are at most $\exp D$ in either order. Average the pairwise bound over the second state to obtain $\delta=\exp D-1$. `Density.energy` proves this uniformly in the number of queries and without a minimum cell mass. For a family of inverse temperatures multiply the energy range by the absolute temperature-parameter difference. Include any state-dependent normalisation in the energy difference.

**Why global variation is insufficient.** Give a rare flag mass $r$ under both laws. Within it exchange the probabilities 1/4 and 3/4 of two opposite signs. Leave the remaining mass unchanged. Total variation is $r/2$, yet the posterior on the flag moves from $-1/2$ to $1/2$. A fresh fair draw after the flag halves that cell without reducing the shift. Global changes in expected bounded losses can still be small. For a statistic in $[0,K]$ the change is bounded by $K$ times total variation, by summing the positive and negative mass differences separately.

### Which comparison can we carry across?

Suppose $\ell P(s)\le Q(s)\le uP(s)$ with positive $\ell$. For any fixed nonnegative statistic $G$, including loss, draws or work, the new expectation lies between $\ell$ and $u$ times the old one. This applies to each fixed decoder. If a table is recomputed, compare all allowed tables or pay for its change separately. A useful upper bound on a newly optimised risk comes from keeping the old table if it remains legal.

Take a witness with fixed fee $A$ and variable score $G$, and competitors with fee $B$. At a new quota $K$ check the witness directly or show its old consumption is at most $K/u$. A new feasible competitor had old consumption at most $K/\ell$. Find an old lower bound $J$ **over that expanded menu**. Then `Band.margin` transfers the strict decision when

```math
A+u\mathbb E_P[G]\lt B+\ell J.
```

This certifies the package, even if the best reader within it changes. If the resource distribution is law invariant there is no need to enlarge the competing set. Comparing two old winners alone misses both feasibility and reoptimisation.

## When does the flag pay?

A fair sign $S$ is supplied. Independently, the exception flag has probability 1/4. The target $Y$ is $S$ with a possible flip. Take fair flips as reference. On ordinary histories multiply the mass of a flip by odds $q\gt0$ and normalise **within** each history by the factor $(1+q)/2$. Leave exceptional histories fair. Equivalently use an energy difference $-\log q$ for ordinary flips before conditional normalisation. The ordinary flip probability is $p=q/(1+q)$. A single uncorrected global normalisation after this tilt would make the exception frequency $2/(5+3q)$, changing the resource problem.

### What exactly can be bought?

Choose the package before seeing the sign. Either buy just the sign or also buy the flag. Run any finite adaptive draw tree selected by this visible history. All such trees can share a finite maximum depth by padding. At a leaf either emit a code or spend one exact query, then apply a table to its Boolean reply. Both packages have the same seven answers, zero and both signs of $3/8$, $1/2$ and $1$. There is no further query or side channel. Post-query coins are outside this contract. With an exact table available, adding coins after learning the target could not improve the squared error.

| Resource | Contract per service |
| --- | --- |
| Initial sign | 1 |
| Flag | 1/32 extra on every enhanced run |
| Exact query | At most one per path and at most 1/4 in expectation, separately metered |
| Independent draws | 1/128 each, including failed tests |
| Terminal table lookup and emission | 1 each |
| Objective | Expected squared error plus the three common units, flag fee and mean draw fees |

The finite tree and table are supplied programs. Branch selection is included in each instruction, with no charge for unused leaves. No unpriced random seed is supplied. This contract prices execution without bounding the size of program descriptions. The package is chosen up front and billed once per service, even if its extra signal is ignored. Over repeated fresh services the common read, flag fee, quota consumption, draws, lookup and emission all add. A reusable sensor with a one-time installation cost would require an amortised comparison.

`FlagProtocol` substitutes a sign read followed by the flag on both branches, returning just the sign. Exact queries are copied. `emulation` identifies the resulting program for every blind strategy. Even immediate stopping now records a distinction invisible before. `replayGain` compares the stopped posteriors for this substitution. If instead the reader changes which branch buys the query, the fine log need no longer recover the old one. For example, on a positive ordinary sign a blind reader can toss and buy. A direct flag strategy stops there, revealing neither the old bit nor the purchased answer. The allocation theorem compares **pre-query** histories in this situation.

### Reliable ordinary signs

At $q=1/3$, the ordinary posterior is $S/2$, the exceptional posterior zero and the blind one $3S/8$. The residual variances are 3/4, 1 and 55/64 respectively. Buy just on the exceptional cell. A threshold of 7/8 proves optimality within the enhanced package and the common table realises its estimates. Loss is 9/16 with no draws. The best free blind lottery cannot beat $(3/4)(55/64)=165/256$.

Matching the direct rule gives a quarter lottery on **each** blind sign. `splitValue` computes 9/256 from estimation and 12/256 from allocation, adding to the unpriced gap 21/256. For this matched comparison a two-bit lottery can buy only on two successes. Stop at the first failure. It costs $(1+1/2)/128$ on average. Emulation without changing the outputs just adds the surcharge.

The best paid blind rule uses a different tie split. Toss once on positive signs only and buy on success. Emit the signed blind posterior whenever stopping without a query. A sign root that buys immediately already exceeds the quarter cap. Thus a blind reader either never buys or pays for at least half a draw on average. `chargedFloor` combines this with the fractional bound when a quarter of the blind variance is worth at least 1/256. Here this is sharp. Fees included, the best blind score is $467/128$, against $115/32$ with the flag.

### Fair flips and a stable interval

At $q=1$ all means are zero, so no allocation can drive loss below 3/4. Use the same asymmetric toss and emit zero on unqueried branches. The blind score is $961/256$, below the lazy lottery's $963/256$ and even the enhanced lower bound $121/32$. The direct allocation with zero stop output attains that last bound.

For $99/200\le p\le101/200$, equivalently $99/101\le q\le101/99$, the density relative to fair flips is 1 on exceptions, $2p$ on ordinary flips and $2(1-p)$ otherwise. It lies between 0.99 and 1.01. On **every** reached cell the unit target posterior moves by at most $2/99$. All initial-history marginals, hence the quotas, are unchanged. Even relaxing the old competing quota to $(1/4)/0.99$ gives a loss floor of at least 0.74. The following inequality, after subtracting the common three units, certifies the blind package by `buyBlind`.

```math
1.01(3/4+1/256)\lt 1/32+0.99(0.74).
```

The interval is sufficient. The fixed blind witness there uses the zero stop code, which need not be the new conditional mean. Neither the exact switch point nor a classification of all optimal controllers is needed.

## Can I use the result?

This external-style client tests the purchase comparisons against arbitrary depth and obtains a paid grid implementation.

```lean
import CRT.Algebraic.Observation.BlindPrice
import CRT.Algebraic.Observation.PrefixRights
import CRT.Algebraic.Observation.QueryLottery

open Incidence.Transcript.Fair Reliability

example {n : ℕ} (P : Bool → Choice Code n) (ok : fits reliable blind P) :
    score reliable (1/32) flag direct < score reliable 0 blind P :=
  buyFlag.2 n P ok

example {n : ℕ} (P : Bool × Bool → Choice Code n) (ok : fits fair flag P) :
    score fair 0 blind asymmetric < score fair (1/32) flag P :=
  atFair.2 n P ok

example : ∃ C : Choice Code 2, C.frequency = 1/4 ∧ C.coins = 2 := by
  obtain ⟨C,h,k,_⟩ := Choice.realise (d := 2) none exactCode 1 (by decide)
  exact ⟨C,by norm_num at h k ⊢; exact ⟨h,k⟩⟩
#print axioms buyBlind
#print axioms bestReliableBlind
#print axioms replayGain
#print axioms Choice.realise
#print axioms Adapter.permitted
```

## What is checked and what transfers?

Lean checks the finite execution and projection results, threshold construction, fair-bit interface, density and margin estimates, the sign law in the probability parameter, posterior split, stated blind optima, reliable flag optimum and strict decisions. The odds and energy interpretation of that law, amortisation, downward rounding estimate, pure-allocation example, fair flag zero-table attainment and rare-history family are paper arguments. The [rational control](flag-check.py) checks concrete paths and rare cells independently.

Blackwell's comparison of experiments motivates simulation before optimising a decision. Conditional projection, likelihood reweighting, the bathtub principle for allocating mass (Lieb and Loss, *Analysis*, §1.14) and sequential value of information (DeGroot, *Optimal Statistical Decisions*) are classical. For comparison see Mathlib's [conditional expectation](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/ConditionalExpectation) and [measures with density](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/WithDensity.lean). The CRT result connects these finite calculations to a legal stopped transcript, executable decisions and separately charged resources. No continuous-time limit is used.

A change of interface can carry witnesses through a causal adapter or through a separate [access comparison](mesh-access.md). Projection gains require a common law and the indicated refinement on a common execution space. Reweighting needs a common experiment and comparable laws. The residual invisible to the old tests is orthogonal to their visible functions. Such a kernel need not even be an ideal under multiplication. A mean-zero fair sign lies in the kernel of expectation onto constants while its square does not. Stability under diagram composition and tensoring would need further structure.
