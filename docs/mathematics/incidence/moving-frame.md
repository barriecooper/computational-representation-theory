# What does it cost to follow a moving dependency?

When we change coordinates, which affordable computations can we keep? For [arbitrary incidence covers](#what-must-the-new-charts-carry), a map preserving labelled ports carries complete matching choices by pullback. Transfers compose across different covers and invert when the diagram maps are inverse. To carry a budget we must still price the implementation. For [finite systems with one predecessor per site](#what-does-renaming-preserve), we can derive two of the costs. A bijective change of address transports ownership with exactly the same local occupancy and incoming requests.

A rectangle can cease to be a rectangle. How much access to another frame must we buy to meet a communication budget? The [quantitative answer](#which-regions-can-we-afford) here is specific to the **open diagonal shift**. On a grid of side $n=k^2$ with $k$ a positive integer, each owner has room for $n$ sites in one rectangular fibre. For $0\le M\le n^2$ moving accesses, the least setup and entry price lies between $2(n^2-M)/k$ and that amount plus $5n$. The proof needs both a lower bound on the exposed sides of a stationary region and a cheap way to cover the rest.

On a nine by nine grid, each site copies the value one step back in space and time. Both starting sides supply fresh inputs. Each chart has room for nine sites. Should we group sites into square tiles, or follow the motion?

Suppose at most 54 of the 81 sites can use moving coordinates. Tile the first three rows and follow the motion on the last six. Compare three bills for exactly the same tagged history.

| Plan | Setup and entry | With point lookup | With row scan |
| --- | ---: | ---: | ---: |
| Nine tiles | 54 | 297 | 225 |
| Three tiles then nine columns | 41 | 338 | 158 |

Every stationary rectangular partition pays at least 54 for setup and entry. A purely moving plan would exceed the access cap. **Mixing wins on communication, loses with independent address conversions and wins again on a row scan.** The two execution columns include setup and entry. They omit equal costs on both rows, specified [below](#where-do-the-extra-operations-go).

[Lean results](../../../lean/statements/incidence.md#moving-dependencies) · [Exact search and replay](../../evidence/README.md#moving-dependencies) · [Earlier cover comparison](feedback.md#when-does-rectangular-refinement-preserve-cost)

## What must the new charts carry?

Take a finite diagram with typed vertices, labelled gate occurrences and ordered ports. A chart may cross times, skip a tick, overlap its neighbours or have several components. Include the vertices of all its gates, even remote reads. Designate one owner of each vertex and occurrence. A spatial atlas times a partition of time is one choice of cover.

For a fixed boundary input, keep the allowable choices of the task and its requested readout. A **matching family** gives a value at each vertex copy and a witness at each gate copy, agreeing with the designated copies. Agreement includes hidden tags. Two implementations of a copy can both output the word 7 and still disagree on their common gate's bit.

Let $f$ map target sites back to source sites. It must take each gate to one of the same label and commute with each indexed port. For covers $C,D$ the transfer is

```math
T_f(x)=\mathrm{split}_D\bigl((\mathrm{join}_C x)\circ f\bigr).
```

[Descent](../../../lean/CRT/Representations/Feedback/SiteCover.lean) says that joining and splitting are inverse on both fields. Thus a second transfer along $g$ gives $T_{f\circ g}$, even if the intermediate cover changed owners. Inverse diagram maps recover the whole family. If each target chart maps inside a parent, including its exposed ports, direct restriction from those parents gives exactly this family. Otherwise redistribution may be global.

For each input require that pullback sends admissible complete assignments to admissible assignments with the same readout. This includes the boundary value at each transported input. For equivalence check the inverse too. A choice of witness used across inputs must satisfy any shared implementation condition across those inputs. This construction alone is offline. For online use check that the map and its selector use only available data and that continuation respects prefixes. In the shift below, time is unchanged and every proper read is from the preceding row. No lookahead is needed.

[SiteCover.stages](../../../lean/CRT/Representations/Feedback/ChartTransport.lean#L37) uses the join after split law at the middle diagram. [SiteCover.back](../../../lean/CRT/Representations/Feedback/ChartTransport.lean#L45) also uses split after join on the original matching family. A one-sided inverse on syntax gives the corresponding round trip. A port map need not have either inverse.

### Which filtration?

At a resource vector keep **all** legal implementations with their compatible witnesses that fit componentwise. Relaxing a bound retains each old witness. It does not force a new optimum to refine an old one. At side four even the four square tiles and the four moving columns cut across one another.

For local slots, interface charge and coordinate work, serial stages with released scratch have budget composition

```math
(s,b,w)\star(s',b',w')=(\max(s,s'),b+b',w+w').
```

Count retained state in each simultaneous live set. Persistent tables have their own storage bound. Charge a shared build once, and count both tables if both stay live. Sequential maps compose monotonically by associativity of maximum and addition. [ChartTransport](../../../lean/CRT/Representations/Feedback/ChartTransport.lean) keeps admissibility, readout and the implementation inequality explicit. For parallel work or unreleased scratch one needs a different peak calculation.

In particular, [SiteCover.affordable](../../../lean/CRT/Representations/Feedback/ChartTransport.lean#L73) takes the comparison of the new run with the old run plus the adapter **as a premise**. It propagates a bound for a specified witness. Finding the chart, moving copies, retaining working data and computing the new addresses still have to be costed. An optimum over rival covers needs another argument.

At fixed capacity we will vary the pair $(M,B)$ of moving volume and interface allowance. This filtration of plans differs from the information revealed by the successive answers of **one** reader. A menu of affordable plans supplies neither a joint transcript nor a probability law. Existence at each cutoff also leaves open whether a chosen plan extends. Compare [compatible histories](../../../lean/CRT/Representations/Feedback/History.lean).

## What does renaming preserve?

Give each site one predecessor, with a self read marking an input. Let $e$ be any bijection from new to old sites. Put the same label on the owner of each transported destination. Use $e^{-1}de$ for the new predecessor and $o\circ e$ for ownership. [OwnerCost.exchange](../../../lean/CRT/Representations/Feedback/MovingFrame.lean#L49) directly uses the general transfer and round trip with the two port maps. For destination charts, [parent](../../../lean/CRT/Representations/Feedback/MovingFrame.lean#L60) places each exposed read in the right old chart. The local pull agrees with global redistribution by [local_carry](../../../lean/CRT/Representations/Feedback/ChartTransport.lean#L31).

The price proof is separate. Equality with the predecessor and inequality of the two owners are both invariant. Hence $e$ restricts to a bijection of paid destinations. It also restricts to a bijection on each owned fibre. Retain all provisioned labels, so even idle setups agree. [unchanged](../../../lean/CRT/Representations/Feedback/MovingFrame.lean#L86) and [planBudget](../../../lean/CRT/Representations/Feedback/MovingFrame.lean#L102) prove these price and capacity claims by counting. They use the same resource convention as the general comparison. They do not obtain the counts from that comparison. The separate work increment in the budget is supplied by the adapter designer. Supplied coordinates allow zero increment. A bijection need not preserve a specified product structure on addresses.

## Does the seam join two paths?

Write $n=k^2$ with $k$ a positive integer. Space $i$ and time $t$ run from zero to $n-1$. The read port points to $(i-1,t-1)$ when both indices are positive. Everywhere else a self port marks an external word. The gate writes at $(i,t)$ and keeps an independent bit. All gates are requested. The address $n+i-t$ labels the independent input, so the value with arbitrary input array $v$ is $v(n+i-t)$. Address zero is unused.

Encode by $u=(i-t)\bmod n$, retaining $t$. The inverse $e$ adds time modulo $n$. Conjugate the predecessor $d$ to $e^{-1}de$. There is an external word exactly when $t=0$ or $(u+t)\bmod n=0$. Else the new read is at $(u,t-1)$. At side four column 3 starts at $(3,0)$ in old coordinates and **starts again** at $(0,1)$. Their input addresses are 7 and 3. Wrapping the read would identify two free words.

Apply this renaming to the shift. [restore](../../../lean/CRT/Representations/Feedback/MovingFrame.lean#L154) uses the actual parent map, naturality of assembly and recovery of a tagged history. The value and tag pulled back to the encoded address are precisely the originals. The general count still applies at the seam. Independently converting a full request and its output by modular subtraction and addition costs two extra word operations per site. One-way conversion costs one. These are implementations of the budget map, with no optimality assertion.

### Which regions can we afford?

Provision one setup per label, including idle labels. Charge one incoming word per external or crossing destination. Local reads are free in this bill. Each label owns at most $n$ sites. Copying a predecessor into a transient read port does not consume an owned slot. At each label choose a stationary or moving frame. Its **complete** owned set must be a product of two subsets in that frame, possibly with gaps. Count all sites of moving labels against $M$. Let $P(n,M)$ be the least setup plus entry cost at that cap. Tiles ensure nonemptiness.

For $0\le M\le n^2$ put $L=2(n^2-M)/k$. Then

```math
\max(3n-1,L)\le P(n,M)\le L+5n.
```

At zero access the price is exactly $2kn$. At full access it is $3n-1$. Even replacing the transported plan by the **best** stationary rectangular rival cannot give uniform constant interface inflation. For any factor $c$ take $2k>3c$. This is a restriction on charts, while supplied relabelling of an arbitrary region was free.

**Lower bound.** Capacity forces at least $n$ setups and the two input sides cost $2n-1$ words. In a nonempty stationary fibre of dimensions $a,b$, every site in its earliest row or least column needs an entry. The predecessor is external or strictly earlier in both coordinates. A neighbour in a different frame cannot help. The corner is shared, so adding one setup pays at least $a+b$. By $ab\le k^2$,

```math
2ab\le 2k\sqrt{ab}\le k(a+b).
```

Sum over the stationary fibres. They hold at least $n^2-M$ sites. The count survives empty labels and arbitrary competition for the remaining sites. Square tiles attain the stationary bound. With full access the old cyclic owners are single moving columns and every proper edge is internal.

**Construction.** Buy $b=\lfloor M/(kn)\rfloor$ whole blocks of moving rows. Write $q=k-b$ and $s=qk$. With no suffix use tiles alone. Otherwise tile times below $s$ by $k$ by $k$ squares. Give each moving column the times from $s$ through $n-1$. Each tile has $n$ sites, each column $n-s$. Every label is used. A column can restart internally at the seam with no extra setup.

| Source of charge | Count for a nonempty suffix |
| --- | ---: |
| Tile setups | $kq$ |
| Entries to tiles | $kq(2k-1)$ |
| Column setups | $n$ |
| First row of suffix | $n$ |
| Spatial resets strictly later | $n-s-1$ |

The first suffix row includes a possible reset. Count it once. The total is $2nq+3n-s-1$. The proof in Lean bounds it above by $2nq+3n$ using a union of four sets of entries. The exact count here uses disjoint rows and corners. Rounding leaves fewer than $kn$ unused moving accesses, so $2nq<L+2n$. In particular $1\le q\le k-2$ gives a strict saving against **every** stationary plan while a moving-only plan is infeasible at the volume used.

**Inverse decision.** If $B$ suffices then $kB+2M\ge 2n^2$. Conversely, meeting that inequality suffices at $B+5n$. Thus along growing squares, linear communication is possible exactly when $n^2-M=O(n^{3/2})$. In fact any particular plan costing at most $Cn$ must serve all but at most $Ckn/2$ sites in moving coordinates. The finite statement leaves a band of width $5n$ in the budget, significant near full access.

### Which part could transfer to a different diagram?

[necessary](../../../lean/CRT/Representations/Feedback/MixedShift.lean#L35) sums [fibre_bound](../../../lean/CRT/Representations/Feedback/SharpShift.lean#L173) over the stationary contribution and uses the earlier unrestricted bound. Each proper predecessor decreases **both** indices, the whole product belongs to its owner and one setup covers the shared corner. A vertical dependency alone need not expose the least spatial column. The lower bound would then need a new estimate on how many separately charged entries every admissible stationary fibre has per owned site.

For the other direction [sandwich](../../../lean/CRT/Representations/Feedback/ShiftFrontier.lean#L57) invokes [slabPrice](../../../lean/CRT/Representations/Feedback/ShiftSlab.lean#L163). The proof counts entries directly using the constancy of the cyclic label on proper steps. Only the interface and open spatial boundary can start new segments in the suffix. Exporting the leading term also needs efficient stationary tiles and a capacity-respecting cover in the new frame whose cuts and starts, including the switch, cost only order $n$. A straightening of one edge direction supplies neither that bound for a branching stencil nor the stationary lower bound. The coordinate formula in the mixed fibre test uses the decoder. No general transport lemma supplies this optimisation.

**Why the remainder matters.** At side four the first strict improvement comes at eight moving sites. Keep two tiles for the first two times, then combine columns of equal parity into two owners of four sites each. Pay 8 for tiles, 2 column setups, 4 interface words and 1 seam word. Separate columns cost 17 in total. [Exact cover search](frame-check.py) gives 15 and rules out any saving with seven accesses. The general construction targets the leading term.

## Where do the extra operations go?

Use words wide enough for the level indices and construction products, with unit comparison, quotient, remainder, modular add or subtract, ordinary add, subtract and multiply. Treat one successful or failed table test, including a constant fallback, as one operation. Addresses of a fixed number of words travel as part of a request. The interface tariff counts data words at destinations. It does not measure wire length or bit traffic.

Here is one implementation contract for the table at the start.

* **Description and build.** Fix the two branch routines in code, shared across all sizes. Given $k,q$, compute $n$ and $s$ by two products and write three parameter words for divisor, cutoff and modulus. This charges five units once on either plan. There is one owner setup per used key as above. If starting from $M$ instead, once $n$ is known, also multiply for $kn$, divide and subtract to get $q$. No optimisation search is needed. This extra planning charge applies when deriving a plan, outside the table's comparison of supplied plans.
* **Execution.** Process in increasing time. Supply the current indices, previous row values with their owner keys, incoming boundary words as needed and one tag per gate. Check the two zero flags and their disjunction. Read the addressed record, compare source and destination keys on proper edges, attach the supplied tag, retain the current record and emit the tagged result at its old address. For example, charge one per flag, disjunction, record read, key comparison, tag read, record write and output. That adds $7n^2+(n-1)^2$ in either plan, plus common loop control. Incoming data delivery costs the separately counted entry. With direct keyed routing this needs no search for a sender or directory build. A distributed lookup network would require its own price.
* **Storage.** The owner capacity counts all owned sites even if earlier ones can be released. The plan reserves at most $n$ per owner. Two rolling rows of $n$ records suffice for the shared interface with constant scratch, including a transient incoming word. One can retain the previous owner key with its value. Output is streamed to the supplied sink. If the sink materialises the full history, also reserve $n^2$ output records for both. Table size is three parameter words with fixed code, no per-site coordinate array. Provisioned owner counts can differ. If total reserved slots are capped too, intersect with that further bound.

**Independent points.** The first test asks whether $t<s$. A hit returns the two block quotients and keeps the output address. On a miss test the fallback, send $(u,t)$ by subtraction, then reconstruct the old address by addition at the receiver. The two tests and two conversions are real dispatcher events and evaluator charges. [ShiftSelector](../../../lean/CRT/Representations/Feedback/ShiftSelector.lean) sums them to $3n^2+m$ for actual moving volume $m$. Tiles use the same code with $s=n$. In a contract imposing a unit surcharge per moving access on a common baseline, every mixed plan of positive volume loses for $k>2$. Indeed its price including toll is at least

```math
2kn+(1-2/k)m.
```

This latter claim is about the contract. Another dispatcher could omit the fallback test, or the caller could supply both addresses. Merely writing a moving label in a partition executes no arithmetic.

**Row stream.** Test once per time. Keep the original output cursor. In the suffix initialise the column at minus time modulo $n$, then increment modulo $n$ once per next site. The new column is correct since $((i+1)-t)=(i-t)+1$ modulo $n$. There is no inverse conversion. With two quotients per stationary point, this tally is $n+2n^2-m$. For example at side nine the mixed plan pays $9+54+54=117$ for indexing, then 41 for setup and entry. A column sweep instead advances space as time advances, still testing for a new input. The row comparison fixes its stationary routine too. Blocking or incrementing tile indices can change it. Neither comparison establishes a general runtime advantage.

### Could a different protocol bypass the bound?

The rim argument fails if only a sparse subset of a rectangular footprint is active or owned. For the existing replica model with full coverage, each active copy inside its footprint, stationary product footprints of size at most $n$, and each external or missing active predecessor paid locally, [incoming](../../../lean/CRT/Representations/Feedback/OverlapShift.lean) still forces at least $kn$ entries. Indeed each chart can own at most $k$ sites on a single path by injectivity of both projections. Charge owners to an entry along that path within the chart. Free duplicate computation alone does not remove this bound. [Diagonal bands](../../../lean/CRT/Representations/Feedback/ShiftBands.lean) exploit slack in those footprints. Their leading constant need not be the mixed partition constant. No exact overlap optimum follows.

A reader interested only in a site's word could also jump directly to the boundary. Even if it appends the supplied tags, this bypasses the required predecessor interface. A lower bound for that interface cannot price all possible ways of returning identical values.

## Can the corner be near and still take arbitrarily long to reach?

Place the levels in the Euclidean plane at

```math
(X,T)=(2^{-i},1-2^{-t}).
```

At an interior site the preceding spatial and temporal widths are $X$ and $1-T$. The next widths are half as large. Their ratio $X/(1-T)=2^{t-i}$ stays fixed along each unbroken characteristic. The two starts in column 3 at side four have ratios $1/8$ and $2$. Only the signed difference distinguishes the two paths. The residue is a storage convention.

Measure a proper step in units of its arrival widths. Its two component lengths are one, so the maximum norm gives one step. In log levels the continuous coordinates are $-\log_2 X$ and $-\log_2(1-T)$. With the Euclidean metric in these levels a step has length $\sqrt 2$. Along the diagonal to level $N$ the physical path length is $\sqrt 2(1-2^{-N})$ and the remaining distance to the corner is $\sqrt 2\cdot 2^{-N}$. The number of directed steps is $N$. Hence there is no cutoff-independent comparison bounding step count by a constant times physical length.

**What must a query pay?** Given $(i,t)$, allow only successive predecessor moves to fetch the responsible external input, with no summaries already resident. Each move reduces $\min(i,t)$ by one until zero. [ShiftCorner](../../../lean/CRT/Representations/Feedback/ShiftCorner.lean) proves that exactly $N$ rounds suffice in the worst case on side $N+1$. With an indexed boundary array, two truncated subtractions return $(\max(i-t,0),\max(t-i,0))$ and one addressed read supplies the word. The address has the very same path label. Accessing a bit for a requested gate is separate. These rules price two different legal move sets.

If instead the data are promised physical dyadics and only threshold comparisons reveal the level, a binary tree identifying one of $N+1$ possibilities needs depth at least $\lceil\log_2(N+1)\rceil$. Bisection of the ordered level list attains it with supplied thresholds. Even identifying the boundary address forces this test with time fixed at zero. Charge storage and construction of such a list separately. A level word grows logarithmically in cutoff, while writing a dyadic with an explicit fractional bit at position $N$ can take $N$ bits. A finite indexing recipe gives uniform word work under its contract, with no uniform bit bound. At the limiting corner there is no final integer level. Even constant-along-path words need not have a common limit across paths.

### What geometry is missing?

In the isotropic conformal model measuring length by $ds/h$, $h=y$ on the upper half-plane gives the hyperbolic metric. Taking $h=r$ on the punctured plane gives $d(\log r)^2+d\theta^2$ as the squared line element, a flat cylinder. Both put a physically nearby end at infinite distance. The two independent widths here instead give an anisotropic flat level chart. The incidence and cost proofs used no curvature, mass, physical diffusion operator or interpolation. Compare the [heat update](heat-atlas.md) where lengths and masses enter the operator.

Even at time one, a second dependency from $(i,0)$ to $(i,1)$ changes column for $n>1$. The diagonal and stationary directions cannot both become vertical under this shear. For path dependence one must specify a transport of state. For example, on a square give each oriented edge an invertible map on pairs of bits, with inverse on the reverse edge. Make just one forward edge flip the second bit. The routes to the opposite corner disagree on state yet agree on the first bit. This loop has nonidentity holonomy. The modular seam above is simply an input boundary.

A next test is to give this square a paid second-bit probe and a paid edge correction. For a fixed common input, determine the least budget at which the two routes can be distinguished and the least at which **every** state can be made path independent. With just first-bit probes no number of repetitions detects the discrepancy. Changing the allowed observations and changing the transport pose different questions.

## Comparisons and further reading

* Wolf and Lam, *A loop transformation theory and an algorithm to maximize parallelism*, and Irigoin and Triolet, *Supernode partitioning*, give context for changes of dependence coordinates and tiling. Here the modular change also carries open input ports and gate witnesses.
* Hong and Kung, *I/O complexity: The red-blue pebble game*, use a memory and transfer model. Here one setup and one incoming word per destination have a different accounting rule.
* Loseille and Alauzet, *Continuous mesh framework*, and Gehring and Palka on quasihyperbolic distance give background for local length units. A graph move count needs its own comparison with such a metric.
* For increasing families indexed by a partial order compare multidimensional persistence, for example Carlsson and Zomorodian, *The theory of multidimensional persistence*. Here the objects are feasible plans and the comparison maps depend on realisation prices. No homological classification is assumed.
