# What does randomness cost?

A reader can pay for a question, draw a fresh fair bit or stop with an answer. What can it achieve with a fixed allowance? **For any finite state law and Boolean observation interface**, a cap of $d$ draws turns the attainable read and risk pairs into equal-weight averages of $2^d$ deterministic readers, with repetitions allowed. This gives an exact finite optimisation when the questions and answers form finite menus and repeated answers are unchanged. It does not tell us how many bits the reader actually uses.

A second result needs a special feature of the task. Suppose one must begin paying before learning anything, and every successful execution needs at least $n$ reads. If gain is bounded by success probability, matching a gain of $1/n$ on one mean read **forces** the reader to start with probability $1/n$. Here a performance target forces a distribution. Without those hypotheses it need not.

For the [parity sensors](stopped-risk.md), stopped posterior variation supplies the missing gain bound. With six signs the fine reader can tie the noisy reader at two bits and beat it at three, even though three bits cannot implement the ideal lottery. Removing the hard cap costs exactly two expected draws to recover the ideal fine risk.

[Statements and imports](../../../lean/statements/incidence.md#paid-randomness) · [Checks and exact replay](../../evidence/README.md#paid-randomness)

## What is the reader allowed to see?

A physical state is sampled once from a finite law with positive mass on each state. Each legal address returns a specified Boolean function of that state. A controller is a finite tree with three kinds of instruction.

* Ask an address, pay its price and follow the actual answer. Repeats cost again.
* Draw a fresh unbiased bit independent of the state and earlier bits. Pay even if the next instruction ignores it.
* Stop and emit a permitted code. All choices, including stopping, depend only on the executed history.

Record each instruction with its answer in order, distinguishing a coin from every physical address. The emission is recorded separately. The controller has no private advice. At a fixed purchase the cost of setup and output is outside the variable bill. Our finite code in Lean takes arbitrary answer types for the operational laws. The sensor application uses five codes.

Place $d$ independent bits on a hidden tape. Freeze its contents and remove the coin nodes, retaining the selected branches. For **each** state and tape, the ordered address log and emission agree with the original execution after erasing just the draws. Early stopping leaves a suffix unread. Each realised prefix fixes exactly the bits it consumed, so this convention implements fresh draws even when the request time depends on earlier answers.

Conversely read the entire tape and use its contents to select any assigned deterministic reader. Thus for a finite menu of deterministic read and risk vectors $v_i$ the attainable pairs are precisely

```math
2^{-d}\sum_i m_i v_i,\qquad
m_i\in\mathbb N,\quad \sum_i m_i=2^d.
```

Count tapes to obtain the integers. Allocate that many slots to each reader to go back. This is the slot formulation of `Plan.menu`. An unrestricted independent lottery permits the whole convex hull. Failure to represent one particular coefficient does not exclude a point. For example, the middle of three collinear equally spaced pairs is already available as a pure choice, including when its rival description uses one third on each.

A hard read cap must hold for every realised path on every tape. An expected read cap averages over both sources of randomness. A hard draw cap bounds the number of executed draws, while their expected charge depends on early stopping. Consider returning the AND of two bits. Reading the second only after a first one costs $3/2$ draws on average. Reading both costs two. Both induce the very same padded answers.

To price a finite horizon keep unnormalised physical weights at a node. For each allowed emission take its weighted loss and zero further reads and draws. For a query split the weights by the actual answer, add independently chosen child triples (read bill, draws, loss) and add the current mass times the query price to the first entry. For a coin take half the sum of the two triples evaluated on the same weights, add the current mass to the draw entry and decrease the bit allowance. Each instruction decreases the remaining horizon. Every root decomposes this way, and attaching the selected children constructs the converse. This paper recurrence counts unused outcomes and repeated reads. `Plan.bill` and `Plan.drawPrice` check the operational charge and coin step. A padded mixture alone could overprice draws.

## Where does information enter?

Within one execution, prefixes refine earlier prefixes. At a realised coin request, let $w_s$ be the mass of state $s$ and the observed prefix together. For either bit the extended history has masses $w_s/2$. The Lean proof follows each earlier physical and random answer in order. For any state target $Y$, the posterior is unchanged since

```math
\frac{\sum_s (w_s/2)Y_s}{\sum_s w_s/2}
=\frac{\sum_s w_sY_s}{\sum_s w_s}.
```

Thus a draw has **zero immediate posterior innovation**. It can enable a different paid experiment later. For the stopped risk identity it is convenient to condition on the whole independent tape for analysis. The physical law is unchanged. On that tape use the original deterministic reader's nested prefixes, predictable continuation and stopped isometry. Average the resulting equalities over tapes. The tape is unavailable as advance information to the controller. This is distinct from declaring all individually affordable observations jointly available.

This uses standard finite random tapes and constrained decision trees. Compare Knuth and Yao, *The Complexity of Nonuniform Random Number Generation* (1976), for the expected number of fair bits needed to simulate a specified distribution. Classical stopping results, including [Mathlib's optional stopping theorem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Martingale/OptionalStopping.lean), concern adapted processes under a law. Here the question is which stopped policy actually attains a given risk while paying for both kinds of instruction. The extra step is a converse from equality in the performance bound to the price of generating a particular event.

## Why starting matters

Let $a$ be the probability of ever starting a read, $p$ the probability of successful completion and $c$ the mean read count. Before the first read, the only branches are independent coin tosses. With $M=2^d$ possible tapes we have $a=k/M$ for some integer $k$. Completion may also depend on the physical answers.

Assume success requires at least $n\ge 2$ reads, each costing one, and gain $g$ is bounded above by $p$. Every execution pays at least the start indicator plus $n-1$ times the success indicator. Therefore

```math
g\le p\le a,\qquad a+(n-1)p\le c.
```

At $c\le1$ this gives $p\le\min(a,(1-a)/(n-1))$. Reaching $1/n$ forces $g=p=a=1/n$ and $c=1$. There can be no wasted paid starts or extra reads on successes. These facts use the stated completion mechanism. In a different observation model a single partial answer may already be useful.

If $n$ does not divide $M$, the distance between $a$ and $1/n$ is at least $1/(nM)$. Apply the first line of the bound below the crossing and the decreasing line above it. Even the supremum of gains falls short by at least $1/(n(n-1)M)$. If a full scan achieves gain one in $n$ reads and stopping immediately has gain zero, allocating $\lfloor M/n\rfloor$ scans attains

```math
\frac{\lfloor M/n\rfloor}{M}.
```

This is optimal within **scan or stop** since every scan consumes $n$ units. It gives a gap less than $1/M$ in the unrestricted problem. For fixed $n$ with an odd prime factor, the optimal gap is thus of order $2^{-d}$. For a power of two, equality starts exactly when $2^d\ge n$. Below that point even a single full scan slot is unaffordable, although shorter conditional scans may help.

## Six signs and an error bit

Use [the same tilted law and tariff](stopped-risk.md). The target is the product of $n$ independent fair signs. An independent error bit has disagreement odds $q$, with $0<q\le1$. Buy the individual signs **and** access to that error bit, or the one noisy sign formed by flipping the product on disagreement. Decide the purchase before drawing or reading anything. One package costs three, emission one and every query one. Total five leaves one mean read. Both packages cost six even before emission. Abstention gains zero. The allowed outputs are zero, either half sign and either full sign. Gain means one minus expected squared loss.

On a frozen fine tree a missing target sign can be flipped without changing the observed history or mass. Its posterior is zero until all signs have been read, then exact. The [stopped calculation](../../../lean/CRT/Algebraic/Observation/Completion.lean) identifies realised variation with the completion indicator. Summing over tapes gives `Paid.stopped`, namely

```math
g+\mathbb E[(\widehat Y-M_{\mathrm{stop}})^2]=p.
```

Here $M_{\mathrm{stop}}$ is the final conditional mean. Equality requires the emitted estimate to agree with it almost surely. These codes permit that choice. Completion needs all $n$ distinct target queries, regardless of repetitions or error queries. This verifies the general obstruction's hypotheses. With independent free randomness the lottery that scans with probability $1/n$ attains the benchmark.

On the noisy package, after the first read the posterior is the observed sign times $\rho=(1-q)/(1+q)$. The nearest allowed code gives gain $\max(0,\rho-1/4,2\rho-1)$. No frozen tape can improve it, even if allowed more reads, and one deterministic reader attains it. This uses the earlier coded price theorem. At $q=7/17$ the noisy gain is $1/6$, so the six-sign free tie is lost at **every** finite bit cap.

### The intermediate cap

At $q=5/11$ the noisy gain is $1/8$. With zero or one bit a positive start has probability at least a half. The start bound gives gain at most $1/10$, and at zero bits no positive gain is possible.

At two bits the four conditional mean read counts sum to at most four. With two or more active tapes, total conditional completion is at most $(4-2)/5$. If only one tape starts, could it complete with probability $p>1/2$?

* If the first query is the error bit, the bill is at least $1+6p>4$.
* If it is a target sign, both branches must continue because each has probability one half. Every run pays twice and completion needs at least four further reads. Again $2+4p>4$.

One active tape can read the first sign, finish on positive and emit zero otherwise. It costs $1+5/2$ on that tape. Thus the fine optimum ties noisy at $1/8$.

### An adaptive improvement

Test $k$ distinct target signs, stopping with zero on the first negative. If all are positive, scan the remaining $n-k$ signs and emit their product. Each fresh sign halves the probability of continuing. The success probability is $2^{-k}$ and the mean bill for this implementation is

```math
\sum_{j=0}^{k-1}2^{-j}+(n-k)2^{-k}=2+(n-k-2)2^{-k}.
```

The Lean existence theorem needs only the upper bound on expense. For six signs, use one of eight tapes for a full scan, another for the four-sign gate and the other six for immediate zero. The two active expenses are six and two. Mean reads are one and gain is $(1+1/16)/8=17/128$. This beats both noisy and the optimal scan-only lottery. **Three bits are the first strict win.** Completion now has a finer denominator than the start event. This witness need not optimise the three-bit gain.

### How to decide any finite cap

For each frozen tree bypass any query whose answer is already known. Retain the child selected by that answer. At a new address build both children on the corresponding smaller cells. Induction preserves the answer on every compatible input and weakly decreases the read count. With $m$ addresses one need therefore consider only depth at most $m$. This proof uses deterministic answers to repeated queries.

Start with the five leaves. At the next depth include those leaves and every address with two independently chosen trees from the preceding list. Evaluate each tree under the **same original law**. Allocate $M$ slots to the list, discarding allocations whose total read bill exceeds $M$. Maximise the sum of gains and divide by $M$. The finite list contains the zero reader. `Paid.frontier` proves both directions of this threshold test, and `Paid.realize` implements the winning allocation. This routine optimises with a separate bit cap. For expected draw pricing use the trace recursion instead. The [rational control](fair-bits-check.py) compresses cells by sign symmetry and removes dominated pairs before combining slots. Its numerical three-bit optima are executable evidence.

## What changes with unbounded stopping?

Retain one mean read as an **independent constraint**. Allow a controller with almost surely finite execution and finite expected read and draw counts. A controller can have a finite description without a uniform runtime bound.

For a direct lower bound, equality forces a start event of probability $1/6$ before any state access. At depth $j$ at least one bit prefix must still be undecided, or the probability would be an integer multiple of $2^{-j}$. This prefix requires another draw. Summing the survival probabilities from $j=0$ gives at least two draws in expectation. Only the necessary first-read decision enters this argument.

Lean proves a stronger finite inequality that justifies passing to limits. Let $b$ be the mean draw count, including all draws after access. If $b<2$, then for some $k$ both $2^ka$ is an integer and $2^k(2-b)\le2$. To see this, before any draw a stop or query decides the start outright. At a draw, the two child costs sum to less than two. One child costs less than one and so cannot start with a draw. Its start is constant. Apply induction to the other child and double its denominator. The first child’s nonnegative cost only reduces the possible saving. Since six never divides a power of two, this gives

```math
2\le b+2|6a-1|.
```

For finite controllers whose gains tend to $1/6$, reads to $c\le1$ and draws to $b$, squeeze the start between gain and mean reads minus five times gain. Necessarily $c=1$, the start tends to $1/6$ and $b\ge2$. The Lean theorem `Paid.necessity` even allows unrelated finite trees at successive cutoffs.

**Bridge to infinite execution (paper).** Use product fair bits independent of the finite physical law. Cut off immediately before draw $d+1$ and emit zero if the request is reached. At fixed $d$ there are only finitely many state and tape pairs. An infinite stretch of reads before another draw on any reached pair would have positive mass, contradicting almost sure termination. Thus each cut is a finite controller after replacing unreachable branches by zero leaves. The cuts agree with the original through the cutoff. Read and draw counts increase to the actual counts almost surely, so monotone convergence gives both mean limits. Squared loss is at most four and stabilises on every terminating path, giving convergence by bounded convergence. No divergent mass is reassigned to success.

### A finite description attaining the bound

Compare the random binary stream lazily with $1/6$. Start with remainder one. Double the remainder and divide by six, taking the quotient as the next threshold bit and keeping the new remainder. The live remainders are one, two, four, two, four and so on. If the drawn bit is smaller, scan all six signs. If larger, emit zero. If equal, repeat. After $d$ draws one prefix is live, of mass $2^{-d}$. An infinite tie has probability zero. The cutoff accepts exactly $\lfloor 2^d/6\rfloor$ prefixes, so its gain falls short by less than $2^{-d}$ and its mean draws are $2-2^{1-d}$.

`Paid.scaled`, `error`, `truncation` and `limits` check the finite controller, a weak error bound, the draw identity and the three limits. The shared-prefix description above proves compatibility on paper. Thus two expected draws are necessary and sufficient, including against competitors aiming only for the same performance.

With positive price $\lambda$ per executed draw, `Paid.allowance` gives the minimum total allowance **$5+2\lambda$** to restore the fine gain. Acquisition and emission are fixed at four. The lower bound applies even to converging policy sequences. The construction attains it with one mean read. Without the separate read cap a competing policy could trade extra reads for fewer draws, and this verdict would no longer follow. Independence matters too. A supplied bit equal to parity is fair marginally but determines the answer without any paid fine read.

## What remains open?

A law, its conditional means and the price of obtaining them are different data. A useful next test is to transport stopped histories between two observation interfaces while controlling actual cost and posterior error under an energy-selected law. Repeating the argument uniformly as the law changes would require control on small cells. A budget-indexed union of available questions alone provides neither such a transport nor a single execution filtration.
