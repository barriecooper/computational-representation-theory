# Relational feedback and finite dynamics

Connecting a Boolean negation gate to itself gives a puzzle. A simultaneous solution would have to equal its own negation. Insert a one-step delay and either starting value gives an alternating sequence. The difference is whether we require agreement now or carry the state into the next step.

[Choosing a solver for several roots](#which-section-solver-fits) starts with a fixed runner and changing storage prices.

## What is checked

| Question | Lean result and hypotheses |
| --- | --- |
| What does simultaneous feedback identify? | [Feedback](../../../lean/CRT/Foundations/Presentations/Feedback.lean) coequalises two typed maps from a common finite interface to one presentation. Its vertex and occurrence quotients respect ordered ports. Restriction identifies closed assignments with agreeing open assignments, including the occurrence choices, and commutes with postcomposition in the model. Closing twice corresponds to imposing both original agreements, even for overlapping or redundant interfaces. Surjectivity bounds stored cost by the cost of the original presentation. |
| What can an external observer see? | [Boundary](../../../lean/CRT/Representations/Feedback/Boundary.lean) transports the boundary span and its complete witnesses. For a deterministic block with state read and write, an input and state give a witness exactly when the state read agrees with the state written, with the block's external readout. Selecting one solution requires additional data. |
| When does gluing preserve acyclicity? | [Interface paths](../../../lean/CRT/Foundations/DAG/InterfacePaths.lean) treats the glued edge relation as the union of two embedded relations and the interface as the intersection of the vertex images. If both pieces are acyclic, so is the union exactly when the interface graph is acyclic. Its arrows are nonempty paths within one piece. They can pass through other interface vertices. Splitting a closed walk at switches and concatenating interface paths prove the two directions. A positive closed walk contains a directed cycle by taking a shortest repeated-vertex segment. Parallel edges do not change the existence of a walk, and self-loops count as positive closed walks. The empty interface leaves each piece acyclic. |
| What does a delay provide? | [Delayed execution](../../../lean/CRT/Execution/Feedback/Delayed.lean) uses an explicit initial state, input list and update convention. Each tick produces a successor state and one output. Relational trajectories retain their step witnesses and split or concatenate at a shared state. Outputs concatenate in order. The zero-tick trajectory requires equal endpoints, and a deterministic state is an equilibrium exactly when one tick at the specified input preserves it. Repeating that input at an equilibrium preserves the state and repeats the same readout. The shared event runner observes each real tick, with a reverse trace and exactly one count increment per input. |
| What is copied in a finite expansion? | [Time expansion](../../../lean/CRT/Representations/Feedback/TimeExpansion.lean) gives each tick its own local wires and occurrences. Each adjacent pair shares one typed state bank. Assignments correspond bijectively to boundary state assignments and complete per-tick assignments. Restricting along the slice inclusion therefore preserves any designated readout. With horizon $N$, each sort has $N$ copies of its local wires and $N+1$ copies of its bank wires, and each label has $N$ copies of its occurrences. At $N=0$ only the initial bank remains. The separate time/rank criterion proves acyclicity for a supplied signal dependency relation when edges advance time or stay within a tick and increase rank. |
| How does linear propagation extend to cycles? | [Affine feedback](../../../lean/CRT/Algebraic/Feedback/Affine.lean) gives the finite response to variable forcing over a semiring, with the initial term $A^N z_0$ and each forcing term at tick $k$ multiplied by $A^{N-1-k}$. The coefficient of a weighted sum over paths of length $k$ is the corresponding entry of $A^k$, including the length-zero identity. [Ranked comparison](../../../lean/CRT/Algebraic/Feedback/RankedComparison.lean) recovers the existing ranked path coefficients under strict lower triangularity. Over a ring the equilibrium equation is $(I-A)z=b$, and a unit witness for $I-A$ gives the unique solution. Given an equilibrium $`z_*`$, the error after $N$ ticks is $`A^N(z_0-z_*)`$. |

The incidence arrows record which wire a gate port uses. The direction of a signal dependency comes from the input and output designations. Repeated ports and overlapping identifications are allowed by the incidence syntax. Each parallel transition in a weighted signal graph contributes to its one-step matrix entry. Cancellation in these entries or in powers can change the numerical coefficient while the dependency graph still has a cycle.

[Controls](../../../lean/CRT/Examples/Feedback/Controls.lean) use the actual presentation quotient for Boolean negation and identity. Negation has no simultaneous closed witness, while identity has two distinct witnesses. The two-slice expansion of the negation gate has a witness with banks `false, true, false`, and the delayed runner gives those same two successor values. Opposite arrows form a cycle after gluing two acyclic pieces, while parallel arrows pointing the same way preserve acyclicity with two shared vertices. The runner also checks zero ticks, identity and accumulation. One stored rule can yield arbitrarily many copied occurrences or tick events. The counts above assume a supplied horizon and separate local wires, with neither input encoding nor shared constants charged. They give no bound for selecting an equilibrium or solving simultaneous constraints inside a slice.

## From an expanded presentation to the runner

A [slice witness fibre](../../../lean/CRT/Representations/Feedback/SliceTrajectory.lean) fixes the input, both state banks and the output of one actual open assignment. The indexed trajectory retains the full assignment at each tick, including local wires and occurrence witnesses. The checked equivalences take expanded assignments with specified endpoint banks and external readouts to indexed trajectories and then to list trajectories with exactly the prescribed output order. Their zero-tick case equates the two endpoint banks. The tick decomposition records the intermediate bank and preserves the first witness and the remaining witnesses.

The [prefix map](../../../lean/CRT/Representations/Feedback/TimeExpansion.lean) restricts an expanded assignment to its first ticks and their banks. Its frame and bank comparisons identify the restriction at the original times. The weighted expansion identity uses the existing incidence charge, including the initial bank at horizon zero. Horizon and scalar encodings are external to that charge. The [expanded signal relation](../../../lean/CRT/Representations/Feedback/SliceSignal.lean) places the previous bank before the local wires and the next bank after them, with adjacent slices sharing a bank. An edge advances this phase, or joins local wires with increasing local rank. Under this explicit orientation the expanded relation is acyclic.

Given a map from each slice fibre to the corresponding deterministic transition witness, the declared runner and every online observer agree with the final bank and ordered outputs. In the reverse direction, a supplied realization of every transition gives an expanded assignment for every finite run. The realization can select one of several internal witnesses. The [tagged control](../../../lean/CRT/Examples/Feedback/CompositionControls.lean) realizes the input stream `true, false, true` and retains two distinct occurrence tags for the same transition.

### Whole witnesses across the temporal seam

The temporal split restricts an expanded assignment along the actual prefix and suffix inclusions. Its inverse glues whole assignments agreeing on the middle bank. With inputs, outputs and outer banks fixed, the split fibre is a pair of framed assignment fibres indexed by that common bank. Each restriction keeps its local wires and occurrence assignments. Adding the cost of the zero-horizon bank to the cost of the whole expansion gives the sum of the piece costs. [Temporal split and framed fibres](../../../lean/CRT/Representations/Feedback/TemporalSplit.lean)

The commuting comparison first identifies the bank and every tick frame under the indexed trajectory split. To compare with the existing delayed list split, the proof uses the chronological list of complete tick assignments. That list is faithful in a fixed input and endpoint fibre because the slice assignment supplies the successor bank and output. Concatenation therefore proves equality of whole trajectories, including the occurrence data. The input order is the order of the concatenated lists, and each output list follows its specified tick family. Inverse gluing follows from the framed assignment equivalence and the existing trajectory append and split inverses. [Indexed and delayed commuting squares](../../../lean/CRT/Representations/Feedback/TemporalSplit.lean)

The tagged two-tick control uses inputs `true, false` and banks `false, true, true`. Two choices for the first occurrence tag survive the split and both give the same deterministic run. The controls also cover a zero-tick piece on each side and rule out gluing when the middle banks differ. Forward maps to deterministic witnesses preserve splitting. In the reverse direction, supplied tick realizations also preserve splitting because the map acts on each tick separately. The deterministic trace alone leaves the tags undetermined. [Tagged controls](../../../lean/CRT/Examples/Feedback/CompositionControls.lean) · [Tickwise map and split](../../../lean/CRT/Execution/Feedback/Delayed.lean)

The checked seam is a pullback condition on actual assignments and trajectories. A canonical isomorphism to a chosen quotient syntax pushout remains a separate construction. The ranked coefficient application below the joint replay interface uses a linear residual with a shared register variation. The temporal theorem supplies no map that identifies these different witness spaces. [Instruction-based replay](joint-replay-obstructions.md#instruction-based-ranked-replay)

### When can local optima use a shared runner?

Try two inputs, first toggle and then hold. Start at zero. Both instructions see the expected state at the cut, and the last two banks both contain one. Can we implement the two cheapest ticks with the same program?

[SharedToggle](../../../lean/CRT/Examples/Feedback/SharedToggle.lean) permits exactly two defaults. Issue a copy or a negation according to the installed default. On a mismatch issue a correcting negation. The occurrence tag records the installed instruction. Both programs compute the requested transition on every bit (`executes`). Charge one per issued instruction and one per recorded bank position. Dispatch is free. A tick in isolation costs at least three, attained by installing its requested instruction. Two such minima predict five after identifying the middle bank. Either fixed default incurs one correction, so the optimum is six. Equal inputs attain five. The proof `price` ranges over **every licensed assignment** in the prescribed fibre. A program free to select its first instruction anew could avoid the gap.

Here is the general test in [SharedRunner](../../../lean/CRT/Representations/Feedback/SharedRunner.lean).

1. Fix the input and output sequences, outer banks and middle bank. Apply `atMiddle` to `splitFramedEquiv`. A full witness now corresponds to two complete pieces. For each runner specify which pieces it permits. This assumes no further coupling once runner and bank are fixed.
2. Test feasibility by intersecting runner supports (`feasible_iff`). A minimum requires an attaining witness. For natural charges any nonempty feasible set has a least realised price by well ordering. Empty fibres contribute no candidate.
3. Use the same tariff on each side. Require that whole price plus duplicate bank charge equals the sum of restricted prices for every runner and witness. Restriction gives the lower bound. At equality both nonnegative local excesses vanish. Conversely, glue two minimisers with one runner. Search for **shared runner** in the reference, follow `SharedRunner.Shared` to its two permission predicates and inspect the `account` hypothesis of `optimal_iff`. The source link gives both directions.
4. If right witnesses can move to any runner without increasing price, `portable` gives equality without knowing the joint optimum. In ordinary dynamic programming take the runner to be a pair of independent choices, each side reading only its coordinate. Equivalently put independent decisions in the witnesses and use a singleton runner. For a free middle bank minimise the resulting whole prices across feasible banks, correcting each candidate for its own bank charge before comparing.

`sameFuture` shows that projecting (default, bit) to the bit preserves every finite future output list. Yet two different tags cannot be recovered from that list. In particular the two individually optimal tags on opposite inputs cannot be licensed together (`compatible`). Keep the default in the interface and minimise conditionally, then minimise over defaults. The theorem `augmented` charges one additional unit for sending that bit once. Of the two units added to the whole price in its equation, one pays for transmission and one restores the duplicate bank for comparison. Retaining the label makes the recurrence exact without eliminating the correction.

These are repeated execution and recording charges. The [expanded storage identity](../../../lean/CRT/Representations/Feedback/TemporalSplit.lean) counts syntactic vertices and occurrences under fixed weights. With unit weights the two-tick toggle has three banks and two occurrences even on a miss. Storing one reusable default takes one bit in a fixed decoder, independent of horizon. Neither count prices the decoder or measures native runtime. As with [joint replay](joint-replay-obstructions.md), separate realisations need a common choice. Here even joint feasibility leaves a price gap. No representation-theoretic transport or unrestricted complexity lower bound follows.

### When is it safe to discard a prefix?

Suppose a toggle is followed by two holds. A copy or a negation costs one instruction. The installed default runs first, with a correcting negation on a miss. The first installation is free. Changing the default before any subsequent tick costs two. The choice is offline, with the entire input known. Dispatch is free and there is no separate communication fee.

After the toggle, both prefixes reach the same bit. Installing negation costs three including the two banks. Installing copy costs four because it needs a correction. Keeping only the cheaper prefix is a mistake. On the holds it must pay either two corrections or the switch fee. The copy prefix needs neither. Including the four units for two more instructions and two new banks, the totals are nine and eight. The output lists agree throughout. The tagged histories differ.

[Continuation](../../../lean/CRT/Examples/Feedback/Continuation.lean) proves the general decision for these two installed defaults. Search **uniform threshold** in the reference and open `Switching.threshold`. The prefix with negation at price $a$ can replace the one with copy at price $b$ for every future input exactly when

```math
a+d \le b.
```

Here $d$ is the natural switch fee. The sufficient direction copies the very same suffix assignment. Only the first incoming fee can rise. For necessity request $d$ holds. Even a different suffix assignment cannot avoid either the change or all $d$ misses. The bank is fixed, and each request fixes all output bits and the final bank through the deterministic transition. A request prescribing the *past* occurrence tags would be different.

#### How the comparison works

- [Replacement](../../../lean/CRT/Representations/Feedback/Replacement.lean) compares actual completions for each request. `values` proves equivalence to ordering attained minima, requiring a new feasible witness whenever the old request is feasible. Natural costs give attainment by well ordering. `bounded` uses a uniform transfer bound and prefix savings. `prune` requires coverage by survivors, so mutually replaceable ties cannot all disappear. Its proof recovers an optimiser. A comparison of values alone gives neither an effective translator nor an inverse restoring every discarded history.
- [PricedPath](../../../lean/CRT/Representations/Feedback/PricedPath.lean) uses the usual weighted automaton recurrence. For each available first edge add its charge to the optimal feasible tail at the new runner, then take the least candidate. No candidate means infeasibility. The empty suffix has variable cost zero. At one tick only the edge remains. The full word in `Opt` supplies a legal reconstruction. A missing edge forbids a transition at any budget. `none` denotes no incoming runner and `some` prescribes one. The toggle permits either choice initially. This relational proof does not require or provide an enumeration algorithm.
- The [tagged bridge](../../../lean/CRT/Examples/Feedback/Continuation.lean) reads every occurrence through `expandedListEquiv`. Conversely `reconstruct` assembles the chosen ticks and inverts that equivalence. Thus `expandedOpt` covers all licensed assignments. The split passes the installed default to the suffix. `glue` appends complete matching histories, preserving their tag order. The first suffix tick pays the seam switch and the middle bank is recorded once.

#### When does switching pay?

For two nonempty opposite constant blocks of lengths $m$ and $n$, [Switching.blocks](../../../lean/CRT/Examples/Feedback/Switching.lean) gives the following total with `accounting`. The Lean parameters count ticks after the first in each block.

```math
1+2(m+n)+\min(d,m,n).
```

Each tick contributes a bank and at least one instruction. Any schedule with a change pays at least $d$ extra, even with several changes. A constant default misses an entire block. Switching once at the cut or keeping either default realises the three candidates. Ties require no special rule. Two opposite single ticks therefore cost six at a positive fee and five at zero. Equal inputs hit throughout with a matching default. Two blocks of length two at fee one cost ten instead of eleven with a fixed default. The fee is stipulated, while instruction counts follow from the existing executable code. `persistent` conditions on a prescribed default with changes prohibited. `free` gives zero excess on every input at zero fee.

The underlying arguments are cost simulation and dynamic programming. In [SharedRunner](../../../lean/CRT/Representations/Feedback/SharedRunner.lean), `portable` moves a piece without increasing cost and `conditioned` keeps the runner fixed. Here a paid first transition allows transport. Comparisons compose for the same requests. To extend beyond a suffix one must preserve the interface needed by the next piece, including the outgoing default where relevant, or quantify over the longer request from the start. Pointwise choices need not agree online. [Joint replay](joint-replay-obstructions.md#instruction-based-ranked-replay) similarly retains register data. Applying this price test there would require a licensed transport preserving the demanded registers and a common additive tariff. Neither follows from output equality. The cost of discovering representatives and results for richer instruction sets remain open.

### Closing a forced path

[Periodic feedback](../../../lean/CRT/Algebraic/Feedback/Periodic.lean) tests a prescribed starting vector over a ring. For transition $A$ and forcing $b_k$, endpoint equality after $n$ ticks is equivalent to

```math
(I-A^n)z = \sum_{k=0}^{n-1} A^{n-1-k} b_k.
```

For a free start the right side must lie in the residual image. For identity propagation every start works exactly when the forcing sums to zero. This is the additive cycle obstruction. Choosing a least-energy repair additionally requires a metric and a space of permitted corrections. For example, in a real inner product space with unrestricted corrections and equal squared weights on a nonempty cycle, subtract the mean forcing at each tick. Any other feasible correction differs by a zero-sum family orthogonal to this constant one. This last observation is a paper argument.

## Singular equilibrium and framed response

The residual linear map is $L=I-A$. The [singular fibre theorems](../../../lean/CRT/Algebraic/Feedback/Singular.lean) identify consistency with membership of the forcing vector in the image of $L$, equivalently the vanishing of its class in the cokernel. Relative to a supplied solution every equilibrium has a unique displacement in $\ker L$. Attainable outputs form the readout of that affine translate plus any direct term. On a nonempty fibre they coincide exactly when the linear readout vanishes on $\ker L$. This separates solvability from visibility of equilibrium ambiguities.

The [framed comparison](../../../lean/CRT/Algebraic/Feedback/Framed.lean) conjugates propagation by an invertible state matrix, maps forcing vectors and starting states by the same matrix, and changes the state component of the readout by the inverse. It compares every time-indexed state, equilibrium fibres, kernel membership and the quotient of forcing by solvable directions. The quotient comparison maps each forcing class to its transported class. The readout equation preserves the value under matching state coordinates, so direct input terms can be added unchanged. These are framed equalities for specified maps. No encoding or simulation cost is charged.

## Formal resolvent and complex cancellation

The [formal resolvent](../../../lean/CRT/Algebraic/Feedback/Resolvent.lean) lives in Mathlib power series over the matrix coefficient ring. The formal variable is central, and the coefficient of degree $k$ is the sum of the weights of paths of length $k$. Both inverse identities for $I-tA$ are checked coefficient by coefficient, with multiplication in the indicated order. Summing the first $N$ coefficients gives a two-sided telescoping remainder $I-A^N$. Nilpotence makes the formal series a finite sum. For the existing ranked program the finite coefficient sum is precisely its transfer, including the actual coefficient injection and readout derivative. No evaluation of an infinite series at $t=1$ is used. Rational inversion, analytic convergence and semiring star require their own premises.

The aggregate path amplitude under a diagonal state change acquires the phase at its target and the inverse phase at its source. It is unchanged when both endpoints are fixed by the frame. The proof transports powers by conjugation. The individual-walk theorem also proves cancellation of intermediate phases for the product of a specified walk's edge weights. The formal truncation retains the variable and has remainder $I-(tA)^N$ on both sides. The unweighted finite coefficient sum instead has remainder $I-A^N$. The [matrix controls](../../../lean/CRT/Examples/Feedback/FramedControls.lean) check an inconsistent singular equation, distinct equilibria with a shared first coordinate and different second coordinates, a unique equilibrium with a nonstationary periodic run, and nonzero cyclic entries with zero square. In the complex control the two length-two return contributions are $i^2=-1$ and $1$, and the checked summed amplitude is zero.

## Actual ramified lifts and the state obstruction

The [quadratic residual](../../../lean/CRT/Algebraic/Feedback/Quadratic.lean) is $F(a,x,z)=z-x-az^2$. In characteristic zero with $a\neq 0$, its marked critical state and input are $`z_*=1/(2a)`$ and $`x_*=1/(4a)`$. The [ramified lift theorems](../../../lean/CRT/Algebraic/Feedback/RamifiedLift.lean) prove the exact equivalence between $F=0$ and $`x-x_*=-a(z-z_*)^2`$. A nonzero linear input coefficient at the critical point excludes any marked formal or polynomial lift. The input $`x_*-at^2`$ has the actual lift $`z_*+t`$. A finite-order state displacement of order $k$ forces input order $2k$. The converse construction uses a supplied square root of the residual factor. An input displacement $t^3$ has zero first-order obstruction but still has no formal lift.

The first coefficient for simultaneous parameter, input and state increments is $`(1-2az)\,dz-dx-z^2\,da`$. The marked state differential multiplies by $1-2az$. Its cokernel tests the forcing direction $`dx+z^2\,da`$, and a nonzero slope over a field gives a unique first jet. The state differential, the coefficient perturbation map and the powered-chart obstruction quotient are distinct. A comparison with the latter still needs maps connecting parameter or coefficient forcing to chart lifts.

## Complex branches and actual descent

The [complex branch theorems](../../../lean/CRT/Analytic/Feedback/QuadraticBranches.lean) identify the state $z$ with the root coordinate $1-2az$ over discriminant $1-4ax$. The inverse state map is affine and the double-cover coordinate $t$ gives two distinct states over the same input for $t\neq 0$. The principal logarithm gives a holomorphic square root on the slit plane. The opposite slit chart gives a second root, and the two charts cover the punctured discriminant plane. Their specified roots agree at $i$ and differ by sign at $-i$. For continuous roots on any connected overlap avoiding zero, agreement at one point forces agreement everywhere on that overlap.

A global continuous square root on the punctured plane is impossible. Along the loop $e^{2it}$, dividing a putative square root by $e^{it}$ yields a continuous function into $`\{1,-1\}`$. It must be constant, but the base point returns to itself after $t$ moves from $0$ to $\pi$ while the denominator changes sign. The affine change of base transfers this obstruction to quadratic equilibrium sections. Actual holomorphic lifts with a fixed observation glue exactly when their state values agree on overlaps. The squared displacement $`(z-z_*)^2=(x_*-x)/a`$ is a global observable even on a domain without a continuous global choice of state. This is an example of a global observable coexisting with failure of descent of specified local witnesses.

## Finite-horizon execution error

The atlas runner gives an execution-level finite-horizon comparison. A certified affine envelope transports each stage defect through the later gains, while the event trace pays for each attempted test and evaluator. An invariant cap gives a uniform state-error bound for any finite horizon when each envelope sends the cap into itself. The rational affine examples start at zero with unit per-step defect. Gain $1/2$ gives error at most two for every horizon and gain two gives the actual output $2^n-1$ at step $n$, with reference output zero. Both runs pay three source units per step. These are iterative runs with explicit updates. Equilibrium solvability and nonlinear convergence have separate hypotheses. [Generic propagation and cap](../../../lean/CRT/Execution/Atlases/ErrorPropagation.lean) · [Affine execution controls](../../../lean/CRT/Examples/Complexity/ErrorIteration.lean)

## Convergence and regularity

[Scalar dynamics](../../../lean/CRT/Analytic/Feedback/ScalarDynamics.lean) checks the affine finite-step norm identity $`\lVert z_N-z_*\rVert=\lVert a\rVert^N\lVert z_0-z_*\rVert`$ and convergence under $\lVert a\rVert<1$. For the quadratic recurrence the exact error update is $`2az_*e+ae^2`$. A supplied radius $r$ and factor $q<1$ satisfying $`\lVert 2az_*\rVert+\lVert a\rVert r\le q`$ give a geometric error estimate and convergence throughout the closed error ball. Regularity of the equilibrium equation is separate. Squaring has a regular equilibrium at $1$ with multiplier $2$, and its checked iteration from $2$ yields $2^{2^N}$. The parameter-dependent classification of domains of attraction and general analytic lift descent remain open.

Joyal, Street and Verity's traced monoidal categories provide a comparison for closure laws. The quotient here proves a universal property and ordering of agreement without asserting a categorical trace. Bloom and Ésik's iteration theories and Conway identities concern additional iteration operations and axioms. Baez and Erbele's signal-flow diagrams provide a comparison for linear systems with explicit delays. These are standard calibrations. [Joyal–Street–Verity](https://doi.org/10.1017/S0305004100074338) · [Bloom–Ésik](https://doi.org/10.1007/978-3-642-78034-9) · [Baez–Erbele](https://arxiv.org/abs/1405.6881)


[Commission #225](https://github.com/barriecooper/computational-representation-theory/issues/225) extends the existing [presentation and gluing semantics](presentations-and-gluing.md#boundaries-and-feedback) and [ranked transfer](register-quiver-transfer.md). The accepted base is `a9cc47bb76338547298cae49e07cd57af455f1d9`. The cyclic and complex-phase directions are recorded in the [standing issue](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7569790896) and its [phase discussion](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7559497456).

## When does rectangular refinement preserve cost?

A gate may want different chunks of time from its neighbour, even a subsequence. Can following a dependency across gates save communication when a global solution already exists? The [researcher’s design decision](https://github.com/barriecooper/computational-representation-theory/issues/361) is to allow arbitrary regions of the product space from the start.

If charts can instead choose their own coordinates, [what does it cost to follow the motion?](moving-frame.md)

### Which data have to agree?

Start with any [finite incidence presentation](../../../lean/CRT/Foundations/Presentations/Syntax.lean). A chart selects vertices and occurrences. Include every port of every selected occurrence, copying boundary vertices as needed. Select one owner among the copies of each vertex and each occurrence. There is no connectedness condition. Regions can be empty, overlap, or repeat an entire constraint. Even a gate without ports needs an owner.

[SiteCover.descent](../../../lean/CRT/Representations/Feedback/SiteCover.lean) identifies complete assignments with local assignments matching their owners. Read a gate witness from its owner. Its local equation refers to local vertex copies, each equal to the value read from the corresponding vertex owner. This proves the global equation at every **position**, including repeated positions addressing the same vertex. Restricting back recovers every choice. Thus existence is equivalent too. Agreement only on outputs can lose a hidden tag. If a shared implementation is required, include its identity and check its permitted uses or separately supply a compatible implementation. Selecting different feasible witnesses need not do that.

This is ordinary gluing of compatible functions (compare the sheaf condition in Mac Lane and Moerdijk, *Sheaves in Geometry and Logic*) applied to both fields, like the two-piece [pushout comparison](../../../lean/CRT/Foundations/Presentations/Pushout.lean). The [input cover](folding-and-sections.md#budgeted-gluing-of-actual-sections) instead varies the request to one template. Relating them requires a choice of matching site assignments for each input, respecting whatever uniformity the input section requires.

A refinement gives each child a parent and maps **both** fields into it, including exposed vertices. The map must commute with ports. Restrict from the parent to each child and then assemble. By `naturality` this is the same as assembling first and restricting the complete assignment. On fixed syntax the latter restriction is the identity. This says nothing yet about how many copies must move.

### A common transmission protocol

In the [owner model](../../../lean/CRT/Representations/Feedback/OwnerCost.lean), each site owns one equation reading its predecessor. A self read denotes one externally supplied word. Other reads copy a word from the predecessor. Each occurrence retains a freely chosen Boolean tag. The equivalence `recurrence` identifies all assignments with precisely the word recurrence and these tags. The observer may read the whole array. Reconstruction also retains tags.

Partition the sites by owner. Charge one setup per provisioned label, including idle labels, and one word per external or inter-owner read. Capacity counts owned sites. Each read-only boundary copy is available in the receiving chart, without occupying another owned slot. A receiver can use a transient word per read. The model does not budget peak storage, scheduling, addresses, template descriptions, tag generation, verification or local computation. Topology and routing are known. No multicast discount, compression, re-evaluation or extra free replicas are allowed. Multiple readers of the same remote value each pay. The lemma `received` identifies the actual local payload with the assembled sender value.

Write $P$ for price, $L$ for provisioned labels and $R$ for the set of incoming destinations. If child ownership $q$ factors to old ownership $o$ through the parent map, then every old crossing persists. The lemma `refine` transports even the ghost vertices. The exact balance in `accounting` is

```math
P(q)+|L_o|=P(o)+|L_q|+|R_q\setminus R_o|.
```

If new provisioning plus newly separated reads costs at most $k$ times old provisioning, `bounded` gives a factor of at most $k+1$. This permission to copy named reads is a protocol assumption. A [shared runner](#when-can-local-optima-use-a-shared-runner) or [priced switch](#when-is-it-safe-to-discard-a-prefix) requires its own licence and compatible state transfer. The price here counts no runner changes.

### Follow one diagonal

In an $n$ by $n$ square, space runs down and time runs right. At space zero or time zero supply a fresh word. Else copy from one row up and one column left. Here letters denote independent input addresses, with repeated letters indicating forced copies.

```text
         time
         0 1 2 3
space 0  A B C D
      1  E A B C
      2  F E A B
      3  G F E A
```

For example the chart of A contains four sites and all their equations. Under singleton ownership the chart at (1,1) must also read (0,0). Giving the two sites different values passes the test on disjoint vertex sets but violates this equation. In [DiagonalShift](../../../lean/CRT/Representations/Feedback/DiagonalShift.lean), `missed` checks that failure on the two by two square. The overlapping construction `point_recovery` recovers every chosen tag. The control `hidden` shows how identical vertex values can conceal incompatible copies of a gate.

The shapes below concern **owned sites** before adding read copies.

- Arbitrary charts include these diagonal paths and disconnected regions.
- A rectangular chart is $A \times B$ for any spatial and temporal subsets, gaps allowed. Different charts can choose different factors. Using one spatial singleton per gate with its own time chunks gives such a family.
- A grid takes **all** pairs of members of two fixed covers. Using the entire time or space axis as the only factor gives a purely spatial or temporal scheme. Gate-specific chunks may require splitting further to obtain a grid. For the price comparison these families must partition ownership. The descent theorem also accepts overlaps.

Refining the displayed paths into rectangles forces singleton nonempty pieces. Two distinct sites on one path would force an off-path corner. The theorem `singleton` proves this even with gaps. With no idle labels these points cost 16 setups and 16 words. The path plan provisions eight labels, one idle, and reads seven words. Choosing four contiguous two by two squares instead costs four setups and twelve words. This new partition is cheaper than singleton refinement, so refinement alone cannot settle optimal replacement.

### Can a different rectangular partition escape?

Set $n=k^2$ with $k \gt 0$ and allow at most $n$ owned sites per chart. The path label is space plus $n$ minus time. The boundary addresses have distinct labels. Each label holds at most one site per time and remains constant along every edge. The path plan therefore costs at most $4n$ including the external boundary.

Consider **any** nonempty rectangular fibre with side counts $a,b$. Every site on its least occupied row and every site on its least occupied column needs an incoming word. Even with holes in the factors its predecessor cannot be internal there. Thus the request count $r$ is at least the larger side. If $a \le k$, then $ab \le kb \le kr$. Otherwise $ab \le k^2 \le ka \le kr$. Summing over disjoint owners counts each incoming site once. The result `rectangle_bound` gives

```math
n^2 \le k |R|.
```

For every proposed natural factor $c$, take $k \gt 4c$. Then every feasible rectangular plan costs more than $c$ times the displayed feasible path price, hence also more than $c$ times the unrestricted partition optimum. This is `gap`, with `points` ensuring rectangular feasibility. Search the [generated reference](https://barriecooper.github.io/computational-representation-theory/) for **rectangular partition overhead**, open `rectangle_bound`, inspect `Rectangles`, `Fits` and the side equation, then follow its source link.

The counting step is a graph cut argument for prescribed messages. Compare the edge-cut objective in Karypis and Kumar, *A Fast and High Quality Multilevel Scheme for Partitioning Irregular Graphs*. Here the number of parts can vary and each has a setup fee. The role of the count here is to price the same assignments and legal reconstructions under two ownership rules. It gives no lower bound on information content. With relaxed capacity, `whole` uses one rectangle with exactly the same incoming sites as the path plan. With one additional unit per site the singleton plan costs three times the area including all work, while every plan pays at least the area. Even without charging external inputs, subtracting the same $2n-1$ from each nonempty-square plan leaves an unbounded interface ratio by the displayed bound.

If capacity counts only selected work inside an arbitrary footprint, one could declare a whole-square footprint per diagonal and keep diagonal ownership. If full replication is free, give every worker the input array and reproduce its reads locally. Neither strategy obeys this protocol. Transferring the bound requires actual rectangular ownership, a capacity constraint on it and a lower comparison between forced entries and paid traffic. No unrestricted speedup follows.

### Does replication erase the advantage?

A chart can recompute a neighbour’s value to save a transmission. Does this remove the advantage of following a dependency path? [Issue #363](https://github.com/barriecooper/computational-representation-theory/issues/363) keeps the full array, all its equations and the same hidden gate choices. It changes where they can be computed.

#### Trace one word

The [replica plan](../../../lean/CRT/Representations/Feedback/Replica.lean) distinguishes four roles.

- A **footprint** reserves sites, including any unused space. Footprints can overlap.
- An **active copy** executes its gate inside the footprint. Each chart keeps at most one result per site. Any local consumers can reuse it.
- An **owner** is one designated active copy of each required output. Ownership inside a footprint can have any shape.
- A **transient read** supplies a port value. An inactive predecessor has no local gate, even if its vertex occurs in several local equations.

A self read costs one external word per active copy. Otherwise the predecessor has strictly smaller rank. If active here it supplies the result locally. If absent, the destination pays one delivery from its earlier owner, even if another gate just read the same word. There is no initial cache. Add one setup per provisioned label and optionally a fixed fee per active non-owner copy. The comparison allows fee zero. Addresses, routing, peak storage, verification and local arithmetic are outside this tariff. Tags are supplied consistently as part of the request, with no separate fee.

The chart assignment keeps every active equation and its ports. Duplicated equations must agree on their full witnesses. `payload` identifies the sender value and the tag-bearing occurrence. `project` drops replica equations by restriction to the old owner charts and preserves the assembled assignment. Conversely any complete witness restricts to these overlapping charts and `recover` returns it. For a ranked partition choose the owner fibres as both footprints and active sets. Then `partition_cost` recovers the old tariff including idle labels.

Trace an active result backwards inside its chart. At every unpaid step the rank drops. Eventually there is a paid destination in this chart. Any label preserved by predecessor steps is unchanged along the trace. In `trace_word` even the word on that paid read equals the required output. This is why a paid source per used class follows from the execution rule. A free preinstalled word or a cycle of unpaid reads would invalidate the reasoning.

If a chart owns at most $h$ sites of any one class, each owned class has at least one paid representative. Sum the class sizes over the image of the paid destinations, then sum over owners. With $E$ paid entries and required sites $X$, `charging` proves

```math
|X| \le hE.
```

Only the owned multiplicity needs a bound. Several sites can share one origin and several origins can have the same label. An empty chart contributes no words. The counting is elementary. The transfer to tagged computations uses the licensing rule and complete witness comparison. Compare Hong and Kung’s red-blue pebble game for data movement. Here copies persist within fixed charts, with no eviction schedule. As in [joint replay](joint-replay-obstructions.md#the-joint-replay), which values are supplied matters. Coded messages, free broadcast, arbitrary substitution or shared initial caches would need a new comparison between path origins and the actual tariff.

#### Three regimes on the same square

Let $n=k^2$ with $k$ positive. Reserve at most $n$ sites per chart. A rectangle may have gaps in both factors and need not come from a grid.

| Regime | Checked comparison including external inputs |
| --- | --- |
| Arbitrary owner partitions | Minimum $3n-1$ |
| Rectangular owner partitions | Minimum $2k^3$ |
| Overlapping rectangular footprints, arbitrary ownership | At least $k^3$ incoming words before setups, at most $2k^3$ total for the tile plan |

For the third row, a single path has distinct spatial and distinct time coordinates. If one owner has $m$ sites of this path inside an $a$ by $b$ footprint, then $m^2 \le ab \le k^2$. Consequently $m \le k$ and $n^2 \le kE$. No disjointness of footprints enters this proof. [The incoming theorem](../../../lean/CRT/Representations/Feedback/OverlapShift.lean) gives the word bound. The tile upper bound follows by embedding a partition. The theorem `separation` compares any such replica plan with the path plan costing at most $4n$, under the same fee and area rule. For $k \gt 4c$ every rectangular plan costs more than $c$ times that path plan even after re-optimising and even if charts are chosen for this particular history. Search the [reference](https://barriecooper.github.io/computational-representation-theory/) for **overlapping rectangles with replication** and inspect `incoming`, especially `Boxes` and `Capacity`.

For the first two rows [SharpShift](../../../lean/CRT/Representations/Feedback/SharpShift.lean) verifies the [review conjectures](https://github.com/barriecooper/computational-representation-theory/pull/362#pullrequestreview-6448450226) on the original tariff.

1. Area forces at least $n$ setups. The incoming boundary has $2n-1$ sites. Assign the difference of space and time modulo $n$ as owner. This pairs complementary diagonals without wrapping any edge. Each owner occurs at time zero and has at most one site per time. No internal path is cut. See `unrestricted_lower` and `cyclic_optimal`.
2. A nonempty rectangular fibre pays at least $a+b-1$ reads on its least row and column. Setup restores the subtracted corner. If $a+b \le 2k$, use $4ab \le (a+b)^2$. Otherwise use $ab \le k^2$. In both cases $2ab \le k(a+b)$. Summing gives the lower bound, with idle labels only adding cost. Contiguous tiles of side $k$ attain it. Quotient coordinates change only at block starts. The first rows and columns intersect in exactly one corner per tile. See `rectangular_lower` and `tile_optimal`.

For side four, the letters here are **owner labels**, each used four times. Time runs right.

```text
cyclic       tiles       extra footprint
A D C B      A A B B     . . . .
B A D C      A A B B     . r - .
C B A D      C C D D     . - r .
D C B A      C C D D     . . . .
```

Cyclic ownership costs four setups plus seven words. Tiles cost four setups plus twelve words. For a manual overlap test keep those tiles and add the indicated central square. Only the two r sites execute there. They copy the original tags, read (0,0) once for (1,1), then locally reuse (1,1) for (2,2). The dashes are reserved but inactive. With zero surcharge this plan costs 18, including the fifth setup. The separate checked control `duplicate` puts two active singleton charts at every site and bills both reads. Exhaustive small-set calculations for sides one through four gave prices 2, 6, 12 and 16 for the overlapping regime with zero fee. These are numerical checks. The general exact optimum in that regime remains open here.

The theorem `slack` gives each diagonal owner the whole square as footprint. This meets an owner-only limit at the old price but violates whole-footprint capacity for side greater than one. Charging one additional unit per required site also changes the comparison. Singleton ownership gives a rectangular plan costing three times the area, while every plan must pay at least the area. The growing ratio concerns setups and entries under the stated protocol.

### When does replication buy anything?

**A path.** Suppose one chart executes a source and a second executes both that source and its only child. The first chart owns the source. Simply deleting the second copy leaves the child needing a delivery. Instead move ownership to the second chart. Its source was already billed, the child still reads locally, and the first chart keeps its footprint and setup even if it falls idle.

**A fork.** Give each of two fixed charts two exclusive leaves reading one shared external root. With the root active in both charts there are two paid source reads. With the root active in just one there is one source read and two remote leaf reads. Add the same two setups. At fee zero the totals are four and five. At fee one they tie. A free remote cache would collapse the two leaf reads into one. Moving the leaves would change the footprints. Neither is licensed here.

#### What survives reassignment?

[Elimination](../../../lean/CRT/Representations/Feedback/Elimination.lean) works on arbitrary finite incidence footprints. All sites are demanded. Process ranks from high to low, ignoring source self-reads when identifying children. The proper children already have new owners. Among charts previously active at the parent, choose one serving the largest number of those children. With no demand any active label works. Equal ranks need no coordination. Retain only the selected executions. The finite proof uses classical choices. Enumerated data and a tie order would implement the backwards scan, which needs future demand.

On paths the sole child keeps a local read whenever its chosen chart had the parent active. Otherwise the read was already paid. Thus every new paid set is a subset of the old one **in that chart**. This also handles isolated sources and idle labels. The theorem `budgets` needs the licence to survive this operation. Fixing old owners can invalidate the argument.

The [original projection](../../../lean/CRT/Representations/Feedback/Replica.lean) keeps the old owner. Instead `inclusion` maps each retained chart into its original parent by identity on sites. A newly external input is still a port of the retained gate. Pull back matching assignments along this refinement. By [SiteCover.naturality](../../../lean/CRT/Representations/Feedback/SiteCover.lean), `assemble` gives the same global assignment, both words and occurrence tags. Physical execution identities are forgotten. Agreement of copies permits substitution. Descent alone supplies neither permission to change ownership nor a price bound.

This last map is a Lean bridge. The following comparisons are methodological. [Compatible gluing](https://github.com/barriecooper/computational-representation-theory/issues/248) needs matching sections. [Domain-relative dispatch](https://github.com/barriecooper/computational-representation-theory/issues/250) and [shared scans](https://github.com/barriecooper/computational-representation-theory/issues/252) require their own charging rules. Like [prefix replacement](#when-is-it-safe-to-discard-a-prefix), the comparison needs an admissible substitute at the required observations. In [folds](semantic-descent.md) and [replay](joint-replay-obstructions.md), transport must preserve the required responses or registers. No cost comparison transfers there without a map and accounting law.

#### How much can branches save?

For each parent count only proper children whose selected chart previously ran that parent. Group them by selected chart. In [Fanout](../../../lean/CRT/Representations/Feedback/Fanout.lean), `balance` subtracts the largest group by partitioning demand into retained and lost local reads. The sum of lost reads bounds the extra entries. Previously paid entries can disappear too. Only duplicated parents can lose a local read, and at least one demand survives whenever there is any. Thus charge at most the proper outdegree minus one, floored at zero, per duplicated parent.

Write $B$ for setups plus entries, $R$ for extra copies, $U$ for minimum single-execution cost and $F(p)$ for minimum cost including fee $p$ per extra copy. With proper outdegree at most $D+1$, each plan can be replaced at cost at most $B+DR$. For an optimiser using $R_p$ extra copies the [fee theorems](../../../lean/CRT/Representations/Feedback/ReplicaFee.lean) give

```math
F(p)+\Delta(p)=U,\qquad 0\le\Delta(p)\le\max(D-p,0)R_p.
```

Search **excess fan-out** in the reference and open `Replica.cutoff_bound` to see the degree hypothesis. The [two-chart family](../../../lean/CRT/Representations/Feedback/Branch.lean) shows why that bound is only sufficient. With $m$ exclusive leaves per side, every leaf is forced. The only decision affecting price is whether the root runs twice. For positive $m$,

```math
U=m+3,\qquad F(p)=\min(m+3,4+p).
```

The first fee allowing single execution to win or tie is $m-1$, including zero for one leaf. Replication saves an unbounded amount at zero fee as the family grows. The local loss count is $m$ and deleting the duplicate also saves a source bill.

#### Which fees change the optimum?

The Lean envelope uses natural well ordering and a real single-execution comparator. It needs no finite enumeration of ranks. The minimum is nondecreasing and discretely concave. At distinct fees every higher-fee optimiser uses at most as many copies as every lower-fee optimiser. At the first sufficient fee all positive-copy bills are at least $U$. Above it none can tie. These statements concern the same feasible family throughout.

For nonnegative real fees the following is a paper argument. Fixed finite footprints give finitely many distinct resource pairs. Each contributes an affine line of slope $R$. The lower envelope is concave because every line at a convex combination dominates the corresponding combination of the two minimum values. A slope change requires two distinct slopes to meet on that envelope. Comparing each positive slope with the horizontal single-execution line gives the first sufficient fee as the maximum of zero and all ratios $(U-B)/R$ with $R>0$. Round up for natural fees. Supported efficient pairs minimise some such linear price. Other Pareto-efficient pairs can be missed. In the abstract table of (copies, base) pairs (0,10), (1,8), (2,4), the middle pair needs a fee at most two to beat the first and at least four to beat the last. This table is illustrative, with no asserted CRT realisation.

### Diagonal bands inside rectangles

For the open shift, [DiagonalShift.sameBudgets](../../../lean/CRT/Representations/Feedback/ShiftBands.lean) removes replicas at every finite size and fee. It keeps each box and its capacity. The improvement over full rectangular ownership comes from **irregular activity inside the boxes**.

On a square of side $n=k^2$, choose width $w$ and duration $L=k-w+1$. Group sites by the pair

```math
\left(\left\lfloor\frac{x+n-1-t}{w}\right\rfloor,
      \left\lfloor\frac{t}{L}\right\rfloor\right).
```

The first index is constant along a dependency path. A group spans at most $L$ times and $L+w-1=k$ spatial positions since space is the sum of the diagonal offset and time up to a constant. Clip the bounding rectangle to the square. Activate only the group. Every site has one owner, and `complete` recovers the prescribed words and tags. Provision $A$ diagonal groups and $B$ time blocks with $Aw\ge 2n-1$ and $BL\ge n$. Here the letters count labels. Even paying for empty labels costs only $AB$ setups. Only time-block starts and the space-zero boundary can need entries, at most $nB+n$.

At $k=16$ take width four, duration thirteen, 128 groups and 20 blocks. The checked upper bound is 7936, below the [full rectangular minimum](../../../lean/CRT/Representations/Feedback/SharpShift.lean) of 8192. For $k\ge9$ take $s=\lceil\sqrt{k}\rceil$, width $s$, $A=2ks$ and $B=k+2s$. Combining [incoming](../../../lean/CRT/Representations/Feedback/OverlapShift.lean) with `Band.leading_bound` sandwiches the best box price at any fee between

```math
k^3 \quad\text{and}\quad k^3+7k^2\lceil\sqrt{k}\rceil.
```

Dividing by the lower bound leaves excess at most $7(\sqrt{k}+1)/k$, which tends to zero. This limit argument is informal. Exact finite optima remain open. The proof prices one predecessor per destination with no free cache. Multiple operands, repeated requests, owner-only capacity and per-site work change the accounting. Could a representation-dependent sufficient quotient, perhaps linear, compress the communicated data while still reconstructing all required observations? That needs a different protocol and lower bound.

### Beyond one window

For the existing [time expansion](../../../lean/CRT/Representations/Feedback/TimeExpansion.lean), use the prefix inclusion as the diagram map. When each earlier chart maps inside a later parent, `SiteCover.prefix_frame` recovers the same complete earlier frame. Naturality covers every retained bank as well, including the initial bank at zero ticks. This complements the [two-window seam](../../../lean/CRT/Representations/Feedback/TemporalSplit.lean).

Fix a slice, readouts, an initial bank and two streams of requested inputs and outputs. An $n$-tick [window](../../../lean/CRT/Representations/Feedback/History.lean) retains the entire expanded assignment. It has $n+1$ banks, all indexed ports and every occurrence tag. The terminal bank is free. Demanding a particular terminal bank at each horizon would require proving that earlier cuts satisfy those demands too.

Restriction is the earlier component of splitting. Identity and composition include zero ticks. To recover a history, take bank $i$ at depth $i$ and frame $i$ at depth $i+1$. Agreement under cuts supplies both boundary equations. The two round trips recover assignments and histories, even when a visible trace admits many tags.

For matching charts, join each level first. By naturality, pulling back from any admissible parents gives the same earlier data exactly when joined assignments agree under restriction. Injectivity of joining makes successive parent choices immaterial. Two charts which disagree on a shared occurrence cannot both restrict from a single assignment, even if every state and readout agrees.

#### Budgets on every prefix

Let $L_n$ license complete assignments and suppose licences survive restriction. Write $p|_m$ for the earlier assignment, $c_m$ for its bill and $b_m$ for the envelope. [HistoryBudget](../../../lean/CRT/Representations/Feedback/HistoryBudget.lean) uses the following safe levels.

```math
S_n=\{p\in L_n : \forall m\le n,\ c_m(p|_m)\le b_m\}.
```

There is a single licensed history within the envelope exactly when every safe level is inhabited, provided each safe assignment has only finitely many safe one-step extensions. The initial bank fixes the root. A sufficient branching test counts successor banks paired with **complete** next ticks at the current bank. The cut and that pair determine the extension. Dead ends are allowed. Mathlib’s König lemma supplies a coherent branch, and `chart_compact` transfers the test to matching charts.

A fixed root alone does not suffice. In `Countdown` the first tick chooses an arbitrary natural number, then the counter decreases by one until exhausted. Starting at $n$ suffices for depth $n$, but the choice at depth one bounds the length of any coherent branch. Only the first extension fibre is infinite.

An endpoint check suffices precisely when the endpoint-qualified levels are restriction-stable. For example a nondecreasing accumulated charge and constant cap suffice. For a constant cap $c$, let $r_n$ be the minimum over licensed assignments of the largest bill on any prefix through $n$. Under the branching hypothesis, $c$ works exactly when each minimum exists and $r_n\le c$ for all $n$. Thus empty levels and unbounded minima both preclude a finite threshold. When the minima exist and are bounded and branching holds at their supremum, that supremum is the least working cap. This last deduction uses the order on natural numbers. Zero ticks still incur the initial bank charge in the runner below.

#### Paying for a preview

In the [tagged toggle](../../../lean/CRT/Examples/Feedback/Preview.lean) install one default for free. The instruction stream applies that default and appends a negation on a miss. Both defaults compute the same update. Replaying $n$ inputs costs $2n+1$ plus misses, counting each issued instruction and each bank once. The empty word costs one. `price_iff` reconstructs a full assignment and uses the locked path to force the same price for every legal witness. Switching belongs to a different policy.

Choose after seeing the first $k$ bits of an $n$-bit word, with $0\le k\le n$. The deterministic selector may know both lengths. Replay the preview too, with no charge for looking ahead or buffering. Subtract the best fixed bill for that word. Then `paid_minimax` gives

```math
\min_{\text{selectors}}\max_{|w|=n}\mathrm{regret}(w)
=\max(0,n-2\lceil k/2\rceil).
```

The common charges cancel. A majority default hits at least $\lceil k/2\rceil$ times on the prefix. In the worst case every remaining bit opposes it. Conversely balance the prefix as closely as possible. Whichever default the selector installs has at most that many prefix hits, and the entire suffix can oppose it. Ties can go either way. At zero preview the price of ignorance is $n$, at one bit it is $\max(0,n-2)$ and at full preview it is zero. For example, at six ticks the values in order are 6, 4, 4, 2, 2, 0, 0. [Replay the reduced game](preview-check.py) with Python 3. It groups all words through length ten by observed prefix and checks 66 pairs. Lean establishes the connection to actual witnesses.

#### One history or one policy?

Take two [streams](../../../lean/CRT/Examples/Feedback/PreviewStream.lean) beginning with $k$ holds and continuing with opposite constant tails. Each separately admits one coherent tagged execution with at most $k$ misses at **every** horizon. A horizon-independent selector sees the same prefix. Fix the tail opposite its choice once. After $t$ more ticks the selector has at least $t$ misses while the comparator has at most $k$. Thus one fixed stream defeats every excess bound. The finite lower bound allows the adversarial word to change with the horizon.

With one initial hold followed by toggles, the cheapest one-tick assignment records hold. Every cheapest three-tick assignment records toggle there. The cut fails the earlier optimum even though the visible state agrees. In the two-stream comparison a budget of one miss already forces contradictory first tags at depth three. The test licence imposes this budget only on those two streams, while requiring locked executions on all streams.

For a finite inhabited input alphabet, [HistoryPolicy](../../../lean/CRT/Representations/Feedback/HistoryPolicy.lean) requires one legal assignment per branch with the **same complete restriction** on every shared input prefix. Stability and finite licensed branching make each stream’s licensed level finite. One representative continuation per finite word then identifies the whole policy tree. König applied to these trees gives a causal history rule exactly when such trees exist at every depth. Pointwise existence fails this stronger test in `no_policy`. A causal rule may see the current request. More than one bit of initial preview allows future information. Classical branch existence supplies neither a computable selector nor bounded memory. No buffer, randomised policy or arbitrary runner optimum is claimed.

### Computing a safe response

Suppose a request arrives before we choose the next complete response. Which commitments must we remember to keep serving **every** possible next request? The [finite solver](../../../lean/CRT/Representations/Feedback/Safety.lean) uses the classical safety-game predecessor, dual to the reachability attractor. For background see Grädel, Thomas and Wilke (eds.), *Automata, Logics, and Infinite Games*, LNCS 2500. The transfer here concerns the labels, assignments and licences preserved by the computation.

List all states and inputs. Each response row lists exactly the legal action and successor pairs. Unsafe moves are absent. Start with every state and retain a state when every input has a response returning to the preceding set.

```math
V_0=S,\qquad
V_{n+1}=\{s : \forall i\;\exists (a,t)\in R(s,i),\ t\in V_n\}.
```

An empty row fails at the first tick. An empty input alphabet makes every test vacuous. A rule takes the past inputs and the current input. It commits before learning any later input. `survival` identifies membership at depth $n$ with service by such a rule through $n$ ticks. Monotonicity gives descent, so with $N=|S|$ there are at most $N$ strict decreases. The solver takes $V_N$ as the winning region. Comparing $V_{N+1}$ with $V_N$ verifies stability even in the last possible case.

* A winning **state** admits indefinite service even against arbitrary requests. The first legal row entry returning to the region defines one positional **policy**. `selected` proves the property of that actual return. Store the region once and call `pick` with the current state and input to implement it. A successful lookup on just one input does not certify that the state wins.
* A rejected state returns its first failure depth $d+1$ and a forcing input. It survives exactly the horizons through $d$. Every reply to this input has failure depth at most $d$. At depth one the forcing row is empty. After observing the reply the adversary may need to choose a different input on each branch.

**Source-level cost.** For $M$ listed inputs and $E$ response entries across all state and listed-input pairs, one round scans at most $NM$ rows and $E$ entries. Short-circuiting may save work. Finite sets here support list-like membership scans of up to $N$ state comparisons per entry. Account separately for constructing rows, comparing states and building filtered sets. The winning computation makes $N$ rounds. One cached selector call searches one row. The diagnostic `counter` recomputes earlier regions as it tests increasing depths, up to $N(N-1)/2$ predecessor rounds plus at most $N$ single-state challenges. The example `respond` passes the winning expression directly and promises no cross-call caching. The summary constructor scans representatives to form each queried row. These are bounds on source operations, without a native timing or constant-time table assumption.

### When a summary invents a win

For a state projection $q$ and label comparison $l$, take the union over concrete representatives at the **same input**.

```math
\bar R(u,i)=\{(l(a),q(t)) : q(s)=u,\ (a,t)\in R(s,i)\}.
```

[SafetyMap](../../../lean/CRT/Representations/Feedback/SafetyMap.lean) proves that every surviving representative projects to a survivor. A chosen policy may still disagree across representatives. For reflection of viability it suffices to realise the selected winning responses at all representatives of winning blocks. To preserve every depth, one sufficient condition is that each representative realise every listed abstract response, including its projected successor. For the union construction this is equivalent to equality of projected response sets within each block. `resolve` searches the current concrete row. `refineRule` lifts a specified history-dependent rule while retaining the actual representative. It does not choose a global section as in the [deterministic charged lifting problem](#can-one-representative-follow-every-path).

In the [toggle monitor](../../../lean/CRT/Examples/Feedback/ToggleSafety.lean) the first request installs one bit permanently. Test streams start with a hold and then repeat one bit. The phase P follows the first hold. Z and T denote continuing holds and toggles respectively. X means neither test stream remains possible. The last two digits record installation and active misses. In X only the counter resets. The visible bank can be updated independently from the initial bit and requests.

| Representation | Survivor counts through first equality | Initial result |
| --- | --- | --- |
| All reachable monitor states | 8, 6, 5, 4, 4 | First failure at depth three |
| Forget the installation and hide action tags | 6, 5, 5 | Wins |
| Keep T01 and T11 separate, merge X00 and X10 | Same survival depths as their concrete representatives | First failure at depth three |

After a hold the adversary can send another hold if the chosen default was toggle, or two toggles if it was hold. Every **fixed** word can instead be served with the second bit known ahead of time. The projected selector goes from the root through P0 to T on hold then toggle. It borrows the next toggle loop from T11. The actual representative T01 has already missed once and cannot switch. Both implementations would give the same visible output. With the tags hidden the two released states can simulate each other, although a concrete lifter still needs the installed bit to emit the correct tag. Keeping tags visible would separate these too. `coarsest` proves minimal splitting among refinements satisfying the full lifting condition. It gives no minimum-memory theorem for winning alone.

### Compiling the two stream promises

The original licence caps misses only on **entire** designated streams. The [monitor invariant](../../../lean/CRT/Examples/Feedback/ToggleMonitor.lean) enforces one miss on each prefix still compatible with either stream. This strengthens pointwise legality. For hold, toggle, toggle, hold, then holds forever, the original promise is inactive. A hold default would already fail the monitor on tick three.

For [shared policies](../../../lean/CRT/Examples/Feedback/TogglePolicy.lean) the monitor is exact. Extend each compatible prefix to its designated stream. Equal complete restrictions give the same first installed occurrence whenever the prefix is nonempty. Locking keeps that tag, and the common input word fixes its instruction count. Transfer the bill back from the designated stream. The empty prefix has no tag and costs one bank. Conversely every monitored run meets the original promise. The input history determines all visible banks, and the installation supplies the remaining occurrence data.

Search for **complete licensed policy feasibility** in the reference. [Monitor.exact_depth](../../../lean/CRT/Examples/Feedback/ToggleService.lean) identifies root survival with a single policy tree at every depth. One direction varies the next input while keeping the entire past, using deterministic successors at a fixed tag. The other takes the selected first response and extends it using the remaining-depth sets. After two holds with hold installed, Z00 wins. `positive` restores the actual selected frames for arbitrary continuations and checks the licensed bill. Executing a toggle from a false bank in Z00 and X10 returns output true in both cases, with opposite occurrence tags.

Run `python3 docs/mathematics/incidence/safety-check.py` for the [independent reachable-state calculation](safety-check.py). The Lean examples evaluate both certificates and actual frames. The finite game requires explicit rows and a sufficient monitor. Arbitrary stream-dependent licences in `causal_iff` need not supply one.

## How much must a receiver remember?

The [route independence test](transport.md) adds a second constraint to the message problem below. Can the message forget every difference between paths while still supporting the promised updates?

A receiver sees the first coordinate of a state $(u,v)$. Tomorrow the state shifts to $(v,v)$, plus a publicly known forcing vector. Can we send just one field element today?

- If only today matters, send $u$.
- If only tomorrow matters and the sender knows this, send $v$. The receiver adds the known first forcing coordinate.
- If the receiver can choose either time **after** transmission, the message must determine both coordinates. States $(0,0)$ and $(0,1)$ have the same present packet and different next answers under any common forcing.

[Issue #367](https://github.com/barriecooper/computational-representation-theory/issues/367) prices a linear encoder by the number of field coordinates delivered. It must work on every allowed variation. Each receiver knows its requested observation, the system and public data, with no other side information. A one-time fee presumes a receiver allowed to retain and update the message. Local arithmetic, codebooks, public forcing, storage, addresses and setup are excluded. A field element is neither a bit count nor a native time measurement.

### A uniform message for several readers

Let $V$ be finite dimensional over a field. Stack linear requests $A_i$ into one map $A$ with values in the product of the output spaces. Write

```math
K=\ker A=\bigcap_i\ker A_i.
```

Every reader can decode the same linear packet $Ex$ precisely when $\ker E \subseteq K$. Indeed two states with the same packet differ by a vector killed by each reader. Conversely the rule sending $Ex$ to $Ax$ is then a well-defined linear decoder on the image of $E$. Nothing constrains an unused message. The unique comparison sends $Ex$ to the class of $x$ in $V/K$. This map is onto. Equality of dimensions makes it an isomorphism.

By the first isomorphism theorem the minimum width is the rank of $A$. The [static protocol](../../../lean/CRT/Representations/Feedback/LinearMessage.lean) uses a basis of the image to send exactly that many scalars. The comparison is canonical, the coordinates depend on the basis. Selecting a representative of a class cannot recover the supplied state unless the encoder is injective. There is no preferred direct summand or automatic implementation in the original diagram.

Combining two demands intersects their kernels. In `free` the second demand costs nothing extra precisely when the first already supplies it. This includes a duplicate or zero reader. A silent family has price zero. Demanding the entire state requires its dimension.

### What changes after an update?

Fix total linear updates $T_a$ over a finite alphabet. Execute the first letter first. For a word $w$ write $T_w$ for the resulting map, with identity at the empty word. A step on reachable packets can send $Ex$ to $E(T_a x)$ exactly when $T_a$ preserves the encoder kernel. Today's invisible directions need not pass that test.

The [persistent protocol](../../../lean/CRT/Representations/Feedback/PersistentMessage.lean) takes all the observations $A T_w$ together. Its kernel $N$ is the largest subspace of $K$ preserved by every letter. Prepending a letter proves invariance. Conversely, starting inside any such subspace keeps every later observation zero. Begin with today’s test and compute

```math
K_0=K,\qquad K_{t+1}=K\cap\bigcap_a T_a^{-1}(K_t).
```

The recursion tests words of length at most $t$ at stage $t$. Equality of adjacent terms certifies invariance and stops the process. Strict drops consume dimensions, so $K_d=N$ for $d=\dim K$. This gives a finite linear algebra test for a finite alphabet. The Lean proof supplies the bound and equations, without an executable basis algorithm.

A persistent packet needs $\dim V-\dim N$ coordinates. The increase is $\dim K-\dim N$, zero exactly when $K$ itself is invariant. Every stable sufficient image maps onto this quotient by a map commuting with the updates. An intertwiner preserving readouts induces a forward quotient map by `transport` and `natural`. No inverse simulation is implied.

For $n+1$ coordinates, shift left and repeat the last coordinate. The first reader sees coordinate $j$ after $j$ steps up to $n$. The last basis vector is invisible at every smaller depth. The [shift proofs](../../../lean/CRT/Representations/Feedback/MessagePrice.lean) certify sharp depth $n$ and width $n+1$, although each separately selected word costs one scalar. Identity updates leave the price at one. The two-coordinate collision above uses the actual matrix trajectory.

This is classical linear observability and finite-dimensional realisation, as in Kalman’s *Mathematical Description of Linear Dynamical Systems* and the word representations in Berstel and Reutenauer’s *Noncommutative Rational Series with Applications*. Here the initial variation ranges over the whole specified domain. There is no separate reduction to a controllable subspace.

### From a paid port to a trajectory

For [forced states](../../../lean/CRT/Algebraic/Feedback/Affine.lean) use a single matrix $B$ and the same public forcing sequence for both histories. Starting from $x$ and a public reference $y$, the difference at tick $t$ is $B^t(x-y)$. Thus equality of all actual readouts is equivalent to the initial difference lying in the persistent kernel. Send the tuple for the difference once. Apply the homogeneous quotient update and add the publicly computable reference readout at the requested time.

If initial states must satisfy $Lx=z$, first [test feasibility](../../../lean/CRT/Algebraic/Feedback/Singular.lean). An empty fibre gives no request. Otherwise name a public solution $y$ and apply the entire stack of future tests to displacements in $\ker L$. The resulting rank is necessary and sufficient by `fibre_width` and `fibre_send`. The tests concern initial conditions. Recursively updating on that smaller space requires a separate invariance check.

At a [replica destination](../../../lean/CRT/Representations/Feedback/Replica.lean), take the delivered word as the initial state. The [delivery theorem](../../../lean/CRT/Representations/Feedback/ForcedMessage.lean) uses matching assignments to identify that sender word with the receiving gate’s word. Constant assignments exercise every possible vector at the port. If an encoder kills a variation, comparing it to zero forces identical answers at all times, even with an arbitrary decoder. Thus `delivery_width` is sharp. With separate retained receivers demanding the same future readout, multiply its rank by the number of paid entries. The lower bound `total_width` permits different encoders at those destinations.

For two independent scalar demands on the same two-coordinate state, compare the licences in `Shift.tariffs`.

| Licence | Optimal coordinates | Full state under the same delivery rule |
| --- | ---: | ---: |
| One shared receiver, both demands | 2 | 2 |
| Two destinations, identical joint packet at each | 4 | 4 |
| Two destinations, one specified reader each | 2 | 4 |

With duplicate readers the shared price is one and either two-delivery price is two. Copying a joint packet cannot beat tailoring under per-destination charging.

### Which comparisons survive?

The old entry counts still describe a fixed schedule of whole-word reads. The scalar comparison applies when those same destinations receive independently decodable observations, without changing which entries are required. For example, a lower bound on entries multiplies by a common minimum width only under that licence. Keep setup and replica fees separately. If packets can be shared, substituted for later raw reads, or combined with private state, one needs a new comparison of legal schedules. No permission to reconstruct a missing raw word follows from sufficiency for a reader.

Even the full visible word array can hide implementation choices. In `tag_loss` two genuine assignments have identical vertex values and opposite gate tags. Requiring the true tag admits only one of them. Charging that tag differently likewise defeats price recovery from the visible array. The [continuation prediction](../../research/programme.md#which-changes-of-representation-preserve-a-solution) still requires equality of legal words, observers and cumulative charges. Which linear encoders preserve those extra data and admit charged lifts back to actual diagrams?

Search the [generated reference](https://barriecooper.github.io/computational-representation-theory/) for **finite stopping test** and open `LinearMessage.finite_test` to inspect the dimension hypothesis, kernel bound and source. Search `DiagonalShift.sameBudgets` for the earlier whole-word result.

## Which data must survive a charged step?

Suppose two implementations both return the current counter and a running sum. May a caller switch between them before choosing the next request? [Issue #369](https://github.com/barriecooper/computational-representation-theory/issues/369) tests [the continuation prediction](../../research/programme.md#which-changes-of-representation-preserve-a-solution). Start with the actual [countdown](../../../lean/CRT/Examples/Execution/EventErasureExamples.lean). Each successful decrement emits a tag, the old counter and a snapshot of width $w$. The scalar mask keeps the first two. The incoming sum is part of the state.

| Experiment from counter 1 and memory 0 | Full answer and charge | Scalar mask answer and charge |
| --- | --- | --- |
| Sum source counters, width 5 | (0, 1), 11 | (0, 1), 11 |
| Sum source counters, width 8 | (0, 1), 14 | (0, 1), 11 |
| Sum snapshot lengths, width 5 | (0, 5), 11 | (0, 0), 11 |

The [checked wrappers](../../../lean/CRT/Representations/Feedback/ChargedControls.lean) run one actual step per request. The tariff counts a test, transition, update and packet, plus selection and producers. Full selection costs one, scalar selection six. Producer weights are one and $w$, with the dropped producer free. Thus full costs $6+w$ and scalar costs 11. At width five the scalar sum agrees **for every word**, starting counter and incoming memory. At zero both reject further decrements. This interface prices only successful steps. It exposes no cost for a failed probe. Changing observer in the last row changes the experiment. A cheaper replacement in the second row may be desirable under [one-sided pruning](#when-is-it-safe-to-discard-a-prefix), but fails exact equality.

### How much can a caller detect?

[ChargedRunner](../../../lean/CRT/Representations/Feedback/ChargedRunner.lean) reads a list head first. The empty list succeeds for zero with today's observation, which can pair result and observer. Store any history used by the observer in the state. Each word yields either rejection or a total and final observation. Every prefix is a separate possible request. No hidden witness enters this test.

Write $B_x$ for the resulting function. If $B_x=B_y$, a single letter tests availability and, on success, its increment $c$. For a longer word starting with that letter, rejection agrees on the suffix. On success the suffix observations agree and

```math
c+b=c+d \quad\Longrightarrow\quad b=d.
```

It suffices for each issued left increment to act injectively. Neither commutativity nor right cancellation is used. Now the successors have equal functions too. Conversely any relation matching today's observation and each disabled or equally priced related step gives equal functions by induction. This direction needs no cancellation. In `masking`, two machines always succeed with constant readout. They pay infinity first, then respectively zero and one forever. All initial totals match in extended naturals, yet their successors disagree immediately. Cancellation is sufficient and can matter even with all words legal. A particular noncancellative machine can still have compatible fibres.

[ChargedImage](../../../lean/CRT/Representations/Feedback/ChargedImage.lean) takes the range of $x\mapsto B_x$. Choose any representative to compute a step. The preceding theorem makes both its fee and successor class independent of the choice. `core_hom` and `Hom.view_eq` give both directions of legality and exact totals and observations. Starting from a specified representative one can follow each legal letter and repeat. This supplies no preferred section or reconstruction of erased tags.

For any surjective encoding $f$ whose fibres answer all queries, the unique comparison sends $f(x)$ to $B_x$. It is onto. If the receiving machine gives those answers itself, `external` shows the comparison preserves steps, even when $f$ chooses different redundant copies. Restrict to realised packets first, and for machine operations require that part to be closed. For two runners use their disjoint union. The inclusions are exact and `common` identifies precisely equal pointed behaviours. This says nothing about isomorphism of unrelated unreachable components.

For finite carriers $S,T$, depth zero keeps pairs agreeing today. Each next round matches one step into the preceding relation. A stable round gives all words by the relation argument. Each strict round deletes at least one pair, so depth $|S||T|$ suffices, including dead ends and immediate stability for an empty alphabet. This loose bound does not enumerate letters. A direct algorithm needs finite enumerable letters and states and decidable comparisons, or a separate decision procedure for the letter test.

This is classical deterministic residual minimisation. Compare [Mathlib's Myhill–Nerode theorem](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Computability/MyhillNerode.html) for language membership. Weighted automata can compare final weights after redistributing costs (see Mohri, “Weighted Automata Algorithms”, *Handbook of Weighted Automata*, 2009, on weight pushing). Here each successful prefix exposes its own total. The CRT question is which existing encodings and tariffs meet that stronger contract.

### What does linearity cost?

Use the [persistent invisible subspace](#how-much-must-a-receiver-remember) $N$ of total linear generators and ordinary readout. [ChargedLinear](../../../lean/CRT/Representations/Feedback/ChargedLinear.lean) packages each licence as an optional natural fee. The old quotient works exactly when each letter's option is constant on each coset. Disabled prices are irrelevant. Necessity follows from a single letter and sufficiency uses the old commuting square. With all letters enabled at fixed per-letter prices we recover precisely $N$ as the invisible differences. Disabling every step can hide even a difference previously visible after one update.

For a linear packet without side information, let

```math
K=\{v\mid B_{x+cv}=B_x\text{ for all }x,c\},\qquad
H=\bigcap_u (T_u)^{-1}K .
```

Translations compose at arbitrary bases and scalar multiples reindex $c$, so $K$ is a subspace. Any kernel direction must pass all these tests. Conversely two points in a packet fibre differ by such a direction, so any representative gives a decoder. For persistent **total linear** updates the kernel must also be stable, even on disabled inputs. Apply the previous observability theorem with quotient readout modulo $K$ to get the largest stable choice $H$. To preserve the old packet too, first intersect $K$ with $N$. The checked `retain` gives necessity and the same invariant construction gives sufficiency by the two inclusions. Legal-only updates need agreement on enabled fibres and no intertwining on disabled inputs.

In finite dimension the optimal initial and persistent widths are respectively the codimensions of $K$ and $H$. The rank bounds and basis packets are checked in `bounds` and `attain`. Decoders for charged answers may be nonlinear. For identity updates with zero ordinary output, charge zero at zero and one elsewhere. On a nonzero space the Boolean zero test gives exactly two behavioural states and persists unchanged. Every nonzero direction fails at base zero. Both linear widths are the full dimension, attained by sending the state. Conversely the first projection on a plane survives identity steps with fixed fees. These are field coordinates, distinct from behavioural state counts, bit encodings and execution charges.

### Can a square hide the branch?

In the [quadratic coordinates](../../../lean/CRT/Analytic/Feedback/QuadraticBranches.lean) at coefficient one the input is $z-z^2$ and the signed root is $q=1-2z$. The readout $q^2$ depends only on input. Repeated reads therefore hide the sign. License free exchange to the equilibrium with root $-q$. Even this preserves equality for every word over the full complex carrier by `invisible_sign`. Now permit exchange only at $q=1$. At input zero the two roots $1,-1$ still read one, but one request succeeds for free on the first and is prohibited on the second. These are specified probes of static branches. No analytic evolution or finite carrier is assumed.

Search the generated reference for **finite separating word bound** to inspect `ChargedRunner.finite_test`, then `LinearMessage.repair` for the extra stability hypothesis. An open transfer question is how to lift charged packets back to actual diagrams when eligibility depends on hidden witnesses.

## Can one representative follow every path?

A one-site copy gate stores a word and a Boolean occurrence tag. The word has just one possible value. Each tick costs one and flips the tag. You can run any requested word from either tag. Can you pick **one** assignment for the sole residual and keep using that choice after every tick?

No. The empty word leaves the tag alone. One tick reaches the same residual with the opposite tag. Either initial choice fails. The [checked control](../../../lean/CRT/Representations/Feedback/LiftControls.lean) applies the update through [OwnerCost.recurrence](../../../lean/CRT/Representations/Feedback/OwnerCost.lean), retaining the vertex value and satisfying both port equations. Changing the update to keep the tag permits a section with the same observations and charges. Even then, choosing a constant representative cannot recover an arbitrary supplied tag.

### A test at the root

Let $f$ be an exact surjection from a concrete machine to its base. Every legal base word lifts from **each** state in the starting fibre. The concrete endpoint projects to the requested endpoint, with the same total and final observation, including observer memory exposed by the runner. Rejection agrees too. This is the deterministic word argument, with partial steps and charges accumulated in order. The issued-charge cancellation premise in [core_hom](../../../lean/CRT/Representations/Feedback/ChargedImage.lean) establishes exactness for the residual projection. Once given exactness, lifting needs no cancellation.

A set section picks one representative in every fibre. A coherent section also lands in eligible states and carries each legal edge to the prescribed representative at its target. Missing edges and observations follow from exactness. Eligibility tests states. Include any relevant history in those states. Leaving eligibility invalidates the choice and cannot disable a base action.

Fix a base root reaching every required state. Search **joint path consistency** in the reference for [ChargedRunner.criterion](../../../lean/CRT/Representations/Feedback/ChargedLift.lean). Choose one root lift $x$ **before** considering the words. Write $R(x)$ for all its successful endpoints. A section through that lift exists exactly when

```math
R(x)\subseteq E,\qquad f|_{R(x)}\text{ is injective},
```

where $E$ is the eligible set. Every reached base state then has precisely one representative in the orbit. Taking it defines the unique pinned section. Conversely every step of a section forces the chosen endpoint, even along words with different prices. This is ordinary equivariance under legal transports. Invertibility is unnecessary.

For a finite base and alphabet choose one reaching word per state. Transport the candidate, check the root pin and eligibility, then check **every** legal edge against its chosen target, including the price. The theorem `certificate` gives the same answer for any such routes. A failed lift eliminates only that candidate. This is a mathematical test. Executing it needs enumerations and decidable checks. Without a global root, apply it to reachable regions and require agreement on their overlaps before combining choices.

Checking cycles alone misses the [merging fork](../../../lean/CRT/Representations/Feedback/LiftControls.lean). Two letters cost one and two. Both lead from the visible start to a terminal state, writing their respective bits. The terminal rejects both letters. The empty observation distinguishes start and terminal, and no choice of initial bit makes the two written bits agree. The graph has no directed cycle.

### How much state must stay?

Keep an eligible subset that covers the base and is closed under every legal step. [Retained](../../../lean/CRT/Representations/Feedback/Retained.lean) counts its concrete states. On finite carriers a minimum exists exactly when such a subset exists. Its lower bound is the base size. Equality forces one state per fibre, hence a section. Conversely the image of a section attains the bound. In the rooted case every feasible subset contains the orbit of a root representative. Every wholly eligible such orbit covers the base and is closed. Thus `rootMinimum` minimises orbit size over eligible orbits, with no numerical answer in the infeasible case.

For a positive number of phases, rotate by one at unit price and always show the same observation. There is one residual. Closure under rotation forces every phase, so `phasePrice` requires exactly as many states as phases, with one phase the positive control. This is a fixed-implementation requirement. A bijective renaming preserves it. Choosing afresh after each step or adding a paid reset changes the permitted updates. A new observation or fee requires checking the residuals again. An unrestricted implementation could simply run the one-state quotient.

### Can several roots share one implementation?

Three callers start at different visible roots. Each can take one unit-price step to the same visible stop. Behind the interface the first caller can finish at concrete stop $a$ or $b$, the second at $b$ or $c$, the third at $a$ or $c$. A concrete start fixes its destination. Which states must stay?

| Root | Allowed stops | One retained start | Its successor |
| --- | --- | --- | --- |
| 1 | a, b | (1, b) | b |
| 2 | b, c | (2, b) | b |
| 3 | a, c | (3, a) | a |

Each separate orbit costs two states. The displayed choice costs **five** together. Four would require one stop acceptable to all three callers. No such stop exists. Yet any pair can agree, using a different colour for each pair. Replace the last row by $a,b$ and everyone can choose $b$. The minimum drops to four with the same row sizes and step charges.

#### What exactly is minimised?

Fix an exact projection $f$ from a concrete runner to a base runner. Let the forward regions of roots $r_i$ cover the required base. Write $R(x)$ for the concrete endpoints of all successful words, including the empty word. Before running, choose one concrete start $x_i$ above each root whose **whole** orbit is eligible. The [prediction](https://github.com/barriecooper/computational-representation-theory/issues/375#issuecomment-7945258980) is now the [MultiRoot](../../../lean/CRT/Representations/Feedback/MultiRoot.lean) theorem `multiMinimum`. The retained state count is

```math
\min_{(x_i)}\left|\bigcup_i R(x_i)\right|.
```

Every closed covering subset contains such a union. Pick the starts inside it and use closure for every successful path. Conversely the union is closed and eligible by state-local licensing. It covers the base because each path lifts from the chosen start with the **same charge**. Rejection is reflected too. This is a minimum union of representatives with an entire orbit as each candidate. Cycles, repeated roots and overlapping images cause no problem. With one root this is `rootMinimum`. An empty covering family forces an empty base and has optimum zero. A root with no wholly eligible lift makes the instance infeasible. The finite concrete carrier suffices for the proof even if the indexing family is infinite.

A **section** asks more. Two paths reaching the same base state must end at the same concrete representative, even if they started at different roots or paid different totals. This is exactly injectivity of projection on the chosen union (`pinnedFamily`). Inverting there recovers every legal step, observation and fee. For a finite base, some section exists exactly when the minimum equals the base cardinality (`exactSize`). Ordinary deterministic residual minimisation identifies indistinguishable states but need not supply that inverse.

The resulting finite constraint problem has one variable per root. Keep locally coherent lifts by checking all endpoints within a region. Equivalently use the earlier word test on that reachable subrunner, or one route per state with every edge checked. Then compare the forced representatives on intersections. These are diagonal and off-diagonal cases of `CompatibleStarts`. For a finite alphabet with decidable steps, equality and eligibility, finite exploration suffices. The Lean minimum and choice of paths are classical.

#### Which overlap tests suffice?

[RootTree](../../../lean/CRT/Representations/Feedback/RootTree.lean) builds actual tables on the base regions using [JoinTree](../../../lean/CRT/Representations/Morphisms/JoinTree.lean). A table row is identified by its root pin. Its key on an intersection lists the concrete representatives forced there. When adding a region to a join tree, its intersection with all preceding regions must lie inside its parent. Thus matching the parent protects every previous choice. For fixed locally coherent pins, `treePins` proves that checking the tree links suffices.

For variable choices, a different witness for each edge can fail. Make root 1 the centre of a two-leaf star. Every bag contains the stop and each visible root occurs only once, so running intersection holds. Root 1 must choose $b$ to match root 2 and $a$ to match root 3. Neither parent choice has support towards both children.

In the classical join-tree test for constraint satisfaction, discard unsupported rows. Here `pruning` proves that a section respecting proposed local domains exists exactly when they contain **nonempty subdomains** in which every surviving parent choice has a compatible surviving choice in each child. Mutual support suffices. Forward support in attachment order is enough to build one assignment. Conversely a solution gives singleton domains. For finite tables, processing children before parents and removing each parent row missing a child partner preserves every solution, since its selected rows support one another. The [executable solver](#how-do-we-buy-one-coherent-section) now checks this preservation. The signed table theorem has additional distribution hypotheses. The section proof uses its attachment operation and needs no weights. None of this makes the union objective additive.

#### What does the colour construction measure?

[ColourRunner](../../../lean/CRT/Representations/Feedback/ColourRunner.lean) implements any nonempty finite family of nonempty rows $S_i$ over a finite palette $A$. The observation names the visible root or the stop. Distinct observations differ on the empty word. The exact projection `exactMap` makes every future agree within a fibre, including rejection at the stop. Thus the fibres really are charged residual classes. Natural prices cancel, though this direction uses only the given exact map. An unused terminal colour is an unreachable concrete state with the same stop behaviour. It may be omitted. The visible stop is reached from any root.

For $m$ rows there are $m+1$ base states, $m$ legal base edges and one letter. The concrete table has $\sum_i |S_i|$ legal edges, one per allowed root-colour incidence, and that many states plus $|A|$ terminal copies. With all states eligible, keeping at most $m+k$ states is equivalent to a hitting set of size at most $k$ (`within`). The forced terminal colours meet every row. Conversely choose an incident colour from the hitting set in each row and retain the union. So `optimum` adds the minimum hypergraph transversal size to $m$, and `common` tests whether a single colour lies in every row. [ColourControls](../../../lean/CRT/Representations/Feedback/ColourControls.lean) checks both examples above. An [independent subset enumeration](../../evidence/2026-12-22-multi-root.md) tests all 343 ordered triples on three colours.

This prices states in one fixed implementation. Allowing transitions to be rewired could merge terminals. Observing the colour or charging distinct first steps can change the residual classes. A global constraint on combinations of retained states could invalidate closure under unions. No complexity classification, bit count or execution-time bound follows. Which restrictions on an implemented diagram make the union optimum easier to compute even when no section exists?

Search the [generated reference](https://barriecooper.github.io/computational-representation-theory/) for **minimum union of eligible orbits**, then inspect `ChargedRunner.multiMinimum`, `ChargedRunner.pruning` and `ColourRunner.within`.

#### Which section solver fits?

**Worked decision.** Price the same shared stop under 30 tariffs. In the [executable example](#when-does-tree-selection-pay-for-itself) with both size parameters zero, the cached first tree scans six pairs per query and the selected tree scans four. Counting one matrix read or one pair scan as one unit and ignoring other work, pay 54 extra reads once to save 60 scans. At 27 queries the bills tie. Select from 28 onwards by [crossover](../../../lean/CRT/Representations/Feedback/StopPayoff.lean). At one query keep the cached tree. This comparison assumes preparation common to both and says nothing about elapsed time.

First decide what must be identical at a shared state. The three callers above can keep two different stops in a [union of orbits](#can-several-roots-share-one-implementation). A section must assign one representative to the stop. The three colour sets have empty intersection, so **no section exists** even though each pair agrees somewhere. A cheaper union cannot repair that contradiction.

| What you have | What to use | What can go wrong |
| --- | --- | --- |
| Fixed coherent pins and a join tree of root regions | [treePins](#which-overlap-tests-suffice) checks link agreement. For domains use pruning for existence, or [purchase](#how-do-we-buy-one-coherent-section) for minimum storage. | Independent edge witnesses can choose conflicting parent rows. Charge each state to one reaching owner. |
| Explicit candidate lists but too many pair obligations | Keep a [sparse support](#which-overlap-tests-can-we-drop) connecting the reaching roots **inside each state fibre**. | Global connectivity alone can route through a root that cannot see the state. Failure of the uniform test need not refute a particular market. |
| Only runners, enumerations and a market, with overlaps implicit in reachability | Use [automatic](#can-the-base-runner-find-its-own-tree) for the first sufficient tree. Use [planned](#which-sufficient-tree-has-the-cheapest-pair-budget) when the guaranteed scan budget matters. | Outer failure means no uniform tree under the stated completeness hypotheses. An inner refusal means no permitted section. Distinct complete labels and exact projection matter. |
| No such tree, but a verified bounded-width layout for sufficient obligations | Use the [bag solver](#what-if-the-roots-overlap-in-a-cycle) with cached forced endpoints. | Supply the layout and its coverage proofs. A cycle of transitions may already invalidate a candidate locally. |

These Lean routes require finite executable inputs for purchase. An implicit transition rule still needs the enumerations for saturation. A compact description alone gives no polynomial bound in description length. For explicit tables a join scans the product of its two surviving lengths. For width $w$ and at most $d\ge1$ choices per variable, allow up to $d^{w+1}$ rows per bag before filtering. The [paper work ledger](#can-the-base-runner-find-its-own-tree) also charges saturation, candidate construction and lookup. Selection first enforces running intersection, then minimises the sum of initial domain products over links. Pruning can reverse that ranking for actual calls.

**Repeated use.** Freeze the runner, projection, order, owners, domains and eligibility. Cache the endpoint rows and traversal, then reprice and decode for each new tariff. Keep the first minimum in traversal order. A different tree can return another tied optimum. With visible parent boundaries the same ordered traversal preserves the scan count under repricing even when the winner changes. Compare cumulative savings against *all* additional setup work, including any profiling. The [native observations](#when-does-tree-selection-pay-for-itself) show a refusal with one cached scan versus eleven selected. They measure specific inputs and implementations. They do not certify a speedup for a new market.

#### How do we buy one coherent section?

[Run the comparison](join-check.py) after building the [solver modules](../../../lean/statements/incidence.md#minimum-storage-sections). Suppose two roots each step to a shared stop. The implementation remembers a Boolean colour, including at the stop. A section must choose the same colour at both roots. Which colour should we store?

| Colour | Each root | Stop | Once per state | Sum of bag bills |
|---|---:|---:|---:|---:|
| false | 0 | 3 | 3 | 6 |
| true | 2 | 0 | 4 | 4 |

Counting the stop twice reverses the answer. The executable product runner charges one on each accepted transition and rejects at the stop. Neither fact sets the storage price. Every section has exactly three representatives here. Minimising their weight is different from minimising their count. The hitting-set construction above permits several representatives of the stop in a retained union. A section forbids that relaxation, so this algorithm does not solve unrestricted union minimisation.

**Inputs and guarantees.** Supply a finite carrier and alphabet with executable enumeration, decidable state equality, deterministic partial step tables, candidate lists, Boolean eligibility and natural storage prices. Supply an exact projection, a full concrete lookup list, an owner root reaching each base state and a certified tree. The solver computes pins, support, prices and representatives. It does not discover the projection or certify arbitrary raw input structures. Validity proofs are erased.

A tip names a bag. Joining two disjoint trees draws a directed link from the left root to the right root and keeps the left root. Attaching each child subtree in turn expresses any rooted tree. Labels occur once, although regions and row values can repeat. The earlier propositional tree only asks that each attachment uses an allowed link. It tolerates unused links. A certificate for a larger relation alone therefore says too little about a chosen scan. Require the earlier running-intersection proof for the actual link relation and all labels. Ordinary separator keys compare every value on the overlap, with one empty key on disjoint bags. The generic solver also accepts arbitrary directed tests without claiming that arbitrary tests imply global agreement.

**Construction.** For each candidate start repeatedly add all successful one-letter successors. Each changing round increases the finite set size, so a carrier-size number of rounds suffices even on cycles. The proof identifies the result with all successful word endpoints. Keep exactly starts over the right root with eligible orbits and no two distinct endpoints projecting to one state. For each link compare both complete orbits on common projections. This detects disagreements even when observations match. Exact projection lifts every legal continuation and reflects rejection. The returned function looks up the first orbit member over the requested state at its owner. Existence follows from coverage and lifting. Uniqueness follows from consistency. In particular this lookup agrees on the region with the earlier choice-based read. Tree propagation supplies a section with those pins and the forced-endpoint law proves equality with the computed function. This preserves all charges and steps, including edges outside any exploration tree.

Charge each row only for states it owns. For a compatible trace $x$ with decoded section $g$, interchange the two finite sums. Each base state contributes exactly once, giving

```math
\sum_i c_i(x_i)=\sum_t w(g(t))=\sum_{u\in g(T)} w(u).
```

The second equality uses the injection supplied by the section law. Changing a valid owner changes local prices but preserves every feasible bill.

**Messages and reconstruction.** Each tip starts with one trace per listed row. A join scans the completed right table once per surviving left trace. Reject that trace if the scan is empty. Otherwise retain its first cheapest compatible right trace and add its bill. Equivalently the conditional value at row $a$ of bag $i$ is

```math
c_i(a)+\sum_{j\text{ child of }i}\min_{b\text{ compatible with }a} V_j(b).
```

An empty minimum means infeasibility. The two induction directions are useful separately. Every returned trace satisfies all internal tests and has its stated bill. Every feasible subtree assignment has a retained trace with the same root row and no larger bill, because substituting the cheaper child cannot affect the parent test. This preserves extendible root choices, not every tied completion. Trace functions route a query down the selected branches by membership in right subtrees. Applying the winner to each label recovers a single assignment without rerunning optimisation.

With zero prices this is upward support pruning. A child row can survive below yet have no compatible parent. Root failure means every initial choice failed. To inspect a deletion, replay that join's filtered child list. In the two-leaf star the centre can match either leaf separately but the two leaves force opposite colours. The first join eliminates one centre choice and the second eliminates the other. A singleton takes the first cheapest row. Empty candidate lists propagate failure. The datatype represents nonempty trees. By convention an empty family has one empty assignment costing zero and covers a runner only when its base is empty.

**What is counted?** For surviving input lengths $p,q$ the join adds $pq$ Boolean calls to the two subtree counters. Each recursive result is bound once and filtering never increases the left length. Thus the checked counter is bounded by $\sum_{i\to j} n_i n_j$ for initial lengths $n_i$. Final selection adds a linear bill scan. No list of complete assignments is generated. For a fan with $m$ leaves and two unconstrained choices at every bag the checked injection gives $2^{m+1}$ different assignments versus at most $4m$ tests.

With a verified factorization through the parent key the indexed variant scans the child once per distinct surviving key. It returns the identical ordered traces. Four binary bags give twelve tests versus six with a constant key. The index uses list deduplication and linear lookup. At most quadratic parent-key comparisons per join can erase the saving. Materialised keys of width $k$ can require $k$ entry comparisons. This is a reduction in child tests alone.

Keep the other costs visible. For $s$ concrete states and $a$ letters a saturation uses $s$ rounds, each considering $s$ targets and up to $sa$ predecessor-letter pairs per target, apart from finite-set operations. Local checks include eligibility and up to $s^2$ endpoint comparisons. The simple runner adapter recomputes reachability inside comparisons and lookups. A compatibility call can evaluate the second orbit once per first endpoint. Pricing scans the base per row, with a saturation and list scan per owned state. Decoding repeats the lookup per requested state. Trace queries also pay for membership and any reconstruction of subtree node sets along the branch. These source-level considerations are separate from the verified pair counter. No runtime, bit or constant-time lookup claim follows.

The algorithm combines classical [acyclic joins](https://www.vldb.org/conf/1981/P082.PDF), tree constraint propagation and min-sum messages. The application proves that complete charged pins and exact storage prices survive construction. [The replay](join-check.py) compares the actual Lean runs with exhaustive enumeration on 256 small domain, test and tariff combinations. Enumeration occurs only in the independent oracle.

#### What if the roots overlap in a cycle?

A cycle of **interactions** asks whether different pins agree. A loop of **transitions** can already invalidate one pin by returning a different representative of the same state. We handle these at different stages. The algorithm is classical bounded-width constraint solving (Freuder, *Complexity of K-Tree Structured Constraint Satisfaction Problems*, 1990) followed by the min-sum traversal above. The transfer here concerns the actual charged function recovered from its tables.

**Supply a layout.** Give each finite variable a list of choices from one decidable carrier, a natural tariff and ordered Boolean obligations (including any self-tests). Supply a nonempty traversal with distinct labels covering the bag index type, duplicate-free bags of at most w+1 variables, one containing owner per variable, a common bag per obligation and connected occurrences of each variable on the actual traversal links. These are proof inputs. No search for a layout or runtime certification is included.

[Bags.input](../../../lean/CRT/Representations/Feedback/BagProduct.lean) generates each local product and checks every active pair there, even when checked elsewhere. A default inhabits unused positions of a row function. It cannot supply a missing choice. An isolated variable still occurs and pays. One empty bag represents zero variables with one zero-cost assignment. A vacant domain kills every containing table. Distinct labels may carry identical bags. An empty separator imposes no test of values.

Restriction preserves every test. Conversely a surviving plan agrees across **every** shared position of linked bags. Connectedness propagates agreement to the paying occurrence, so [glue](../../../lean/CRT/Representations/Feedback/BagSolve.lean) reads a value valid everywhere it occurs. Each covered obligation follows in its witness bag. Summing just the owned positions gives exactly the original bill. These two maps transfer optimality and refusal, including ties, without enumerating global assignments.

**Compile the runner.** Supply a charged projection preserving readouts, rejection, steps and fees, a complete concrete enumeration, all root indices, and an owner reaching each base state. For the dense certificate include both orientations of every distinct pair whose base regions intersect. The [support criterion](#which-overlap-tests-can-we-drop) weakens this requirement. Extra edges are safe. This last condition concerns regions, independently of connected bag occurrences. A direct tree of root interactions admits parent-child bags and singleton component roots. When only edge agreement along a running-intersection tree of regions is known, the preceding section's solver can avoid even forming all overlap edges. Conversely a shared terminal induces a clique here. Pairwise intersecting occurrence subtrees have a common bag (take the deepest subtree top, which lies on the path from each other top to their common occurrence with that subtree). Width can therefore reach the entire instance minus one.

[PinCache](../../../lean/CRT/Representations/Feedback/PinCache.lean) saturates once per listed candidate occurrence and filters the concrete enumeration in order. The resulting list gives the old lookup even on misses. Check starting projection, eligibility throughout and equality over equal projections within the list. This last check catches inconsistent revisits. Across rows use the same comparison on the two stored lists. Coincident projections belong to an overlap by preservation of runs, hence the covered tests imply full pinned compatibility. The pinned-family theorem forces all owned endpoints and gives an actual section with the required rejection and charges. Conversely every allowed section forces its own cached rows. [Cache.bought and declined](../../../lean/CRT/Representations/Feedback/CyclicSection.lean) thus quantify over the original permitted sections. For a fixed section every valid root owner reads the same representative. Its charge is counted once through that root and once through the root's paying bag. Lean’s `samePrice` proves that changing either valid ownership leaves the bill and optimum invariant, though a tied witness can change.

**Work ledger.** Write M for bags, k=w+1, H for listed indices including repetitions, d for maximum candidate list length (zero if absent), D=max(1,d), R=D^k. Let S,L,T count concrete states, letters and base states, N the length of the concrete enumeration. [BagWork](../../../lean/CRT/Representations/Feedback/BagWork.lean) bounds preparation occurrences by Hd, complete products by R per bag and MR overall, and actual join tests by the sum of adjacent filtered length products, hence at most (M−1)R². These counters exclude the following paper estimates.

Count list cells, primitive comparisons, arithmetic, callbacks on supplied data and closure construction at unit cost, with finite enumerations available for traversal. A conservative combined source bound, including querying all T outputs, is

```math
\begin{aligned}
O\big(&H+Hd(S^4(L+1)+NS+N^2+1)\\
 &+Mk(H+D+R)\\
 &+MR(k^2(k+1+N^2)+k(T+1)(k+N+1))\\
 &+(M-1)R^2(M^4+k(k+N)+1)\\
 &+T(M^4+k+N+1)\big).
\end{aligned}
```

- Saturation takes S rounds of S targets and up to SL predecessor-letter trials, allowing a further linear factor for finite-set operations. Filter N entries by membership, check eligibility and compare up to N² pairs. Duplicate indices repeat preparation. The bank is bound once per solve.
- Each position folds over H entries. The suffix product is bound once, with at most D choices and R mapped or copied outputs at each depth, even if a later outer domain is empty.
- A complete tuple checks up to k² ordered pairs. Reading an updated row costs up to k steps. Agreement scans two lists. Pricing builds a bag set in quadratic work and scans T states per paying variable with up to N entries per lookup.
- Each pair test scans up to k positions, with linear bag membership, row access and up to N entries for equality of cached rows. Filtering and selecting the cheapest child cost linear work in the scanned list per parent. Allow also a linear pass per left table and final minimum (absorbed by MR). A trace query can descend M levels and recompute subtree node sets at each, conservatively M unions of quadratic cost per level. The returned function pays this routing, row access and lookup again per requested state.

This gives polynomial work for fixed width under the stated model. Large lists can dominate. For the same ring traversal below, replacing cached agreement by preparing both pins afresh at each active test would already take at least 16(r−2) saturations on r roots, since every raw triple encounters an edge. The bank uses 2r, including the pins used for prices and readback. This comparison holds the decomposition fixed. It predicts neither wall time nor bit complexity.

**Close the ring.** In [RingMarket](../../../lean/CRT/Representations/Feedback/RingMarket.lean), r=n+3. Root i has a left step to terminal i and a right step to terminal i+1 modulo r. Both cost one. Terminals reject. Projection forgets colour, the left step copies it and the right XORs it with twist i. Each pin has support on either side. These runners have no transition cycles. The left step fixes each terminal from its root. Successive right steps force the first bit XOR the prefix parity. Closure therefore gives two sections for even parity and none for odd. [RingParity](../../../lean/CRT/Representations/Feedback/RingParity.lean) proves the classification and executable refusal. With no twists, charging one per true root selects the unique all-false zero bill.

[Fan bags](../../../lean/CRT/Representations/Feedback/RingFan.lean) contain 0,i,i+1 for i from 1 through r−2. The hub occurs throughout, other occurrences are consecutive and every edge appears. Lean bounds generated rows by 8(r−2) against 2^r global choices and tests by 64(r−3). The stronger prediction of four tests per link failed at r=5. For r≥4 both end bags have two rows each. Each interior bag has four because the hub is isolated there. Inducting from the right, each surviving suffix fixes the shared nonhub bit from the hub, leaving two possibilities after joining each interior bag. Thus the final join scans four regardless of closure, giving 4+8(r−4) in total. A triangle needs no join. This sharper count is a paper deduction checked on small inputs.

From the repository root run `scripts/lean-dev exec lake build CRT.Representations.Feedback.RingParity`, then run the following shell block.

```sh
cat >/tmp/ring.lean <<'LEAN'
import CRT.Representations.Feedback.RingParity
open Incidence Incidence.RingFan Incidence.ChargedRunner.Cache
#eval (purchase 1 (fun _ => false)).map Prod.snd
#eval (purchase 1 (fun i => i == 0)).map Prod.snd
#eval [0,1,2,3].map fun n =>
  let p := problem (lift n (fun _ => false)) (market n) (ids n) adjacent
  (Join.run (Bags.input p (fan n)) (path n n)).2
LEAN
scripts/lean-dev exec lake env lean /tmp/ring.lean
python3 docs/mathematics/incidence/ring-check.py
```

Expect `some 0`, `none` and `[0, 4, 12, 20]`. The [independent replay](ring-check.py) checks Lean's actual representatives and bills against enumeration for every twist on three through seven roots with unit, tied and varying prices and a missing domain. It also checks the local filter on a one-state projection with a colour toggle, an ineligible loop and a consistent loop.

#### Which overlap tests can we drop?

Take three roots that reach one stop. Testing the pairs 0–1 and 1–2 is enough to force a single representative there. Now add a second stop reachable only from 0 and 2. The same connected path can miss a disagreement at the second stop. Root 1 has no representative there to pass along.

**Test each state separately.** For a fixed base runner and indexed roots let $R(t)$ be the indices whose forward region contains $t$. Keep a directed list of tests, treating agreement as symmetric. The criterion for a uniform guarantee over finite lifts of a finite base is

```math
\text{for every } t,\quad R(t) \text{ has no nontrivial cut without a retained crossing.}
```

Equivalently, within each nonempty fibre any two indices can be joined by retained links staying inside it. A path forces equal Boolean colours on its ends. Conversely colour the indices reachable from one side by such paths. If a target is missed this colouring exhibits a cut. Empty and singleton fibres pass automatically. Repeated roots are separate indices. Self-tests do not connect components. Extra links preserve sufficiency.

This is the hypergraph support condition applied to the family of root sets, with the roles of states and variables made explicit. The test graph has **roots** as vertices. The decomposition tree instead has **bags of roots** as vertices and must connect the occurrences of each variable. These are separate obligations. This is the same connected-occurrence principle used in the earlier join-tree construction.

**Why it works.** Fix a concrete endpoint over $t$ and colour each root by whether its orbit contains that endpoint. Every root in the fibre reaches some lift of $t$ by exact projection. Tested agreement and within-pin uniqueness force colours to agree along each retained link in the fibre. Constancy gives the same endpoint at every other root reaching $t$. This argument needs neither coverage nor finite enumeration. To reconstruct a whole section we additionally need coverage and eligible starts.

**Why it is sharp.** Fix the base, roots and graph before choosing a lift. Given a split at $t$, duplicate precisely the states from which $t$ is reachable. Retain one bit between predecessors and erase it on exit. A successful transition back into the region would already make its source a predecessor. Copy observations, rejected letters and charges. Each fixed bit gives a genuine section. Start each root on the section selected by its cut colour. Any shared endpoint still carrying a bit implies that both roots reach $t$, so every tested pair agrees. Opposite colours force different representatives of $t$. With owners, singleton candidate lists therefore yield locally accepted starts but no permitted section. This argument never invokes a solver guarantee on the unsafe graph. The proof uses classical predecessor membership to exhibit the lift. The finite solver has its own executable reachability test. A particular market with only one possible colour may still work on an unsafe graph.

**One tree.** On a tree built solely by attaching fresh leaves the cut criterion is equivalent to running intersection of the base regions. Remove the last leaf. Any colouring on the prior tree extends by copying its parent. If the leaf shares a state with the old tree but its parent lacks that state, isolating the leaf gives a forbidden cut. This proves the converse by induction. The older propositional tree allows unused links, so this argument requires the exact schedule. With that certificate the earlier tree solver applies directly.

**From certificates to prices.** The [sparse cache transfer](../../../lean/CRT/Representations/Feedback/SparseCache.lean) proves equality of the entire feasible predicate with complete testing before choosing a layout. It reuses the cached solver, including its owner readback. Every returned function is a permitted charged section at minimum storage price and refusal excludes all permitted sections. Changing the support, the state payer and the bag layout together preserves the optional price under their respective certificates. Ties can change the returned function. Dense coverage is a special case.

**Constructing and checking.** Enumerate roots and states once each. Cache the base orbit of each root, filter the labels reaching each state and emit links from its reaching owner to all other members. The raw length is

```math
E=\sum_t (|R(t)|-1).
```

Ownership implies nonempty fibres. Without full coverage one can skip empty fibres when checking support alone. Duplicate enumerations count occurrences instead of distinct labels. Different fibres can emit the same ordered pair. Deduplication cannot increase length. A Boolean adjacency lookup activates a pair once per queried position, independent of how many times it was emitted. For alternative graphs the executable cut checker is exact but enumerates all Boolean colourings. The star union is a sufficient construction with no width minimality claim.

**Work beyond the bag counter.** The counted map in [OwnerStars](../../../lean/CRT/Representations/Feedback/OwnerStars.lean) invokes base saturation once per listed root. Each call has the earlier finite saturation cost with base carrier size. Filtering for every state makes one membership query per state and listed root, plus linear list work per fibre. The separate counted cache pass returns the original bank with one concrete preparation per candidate occurrence. This strengthens the earlier mapped-length identity. Counts refer to the instrumented recursions, not compiler evaluation traces.

If adjacency scans the raw list, each lookup costs at most $E$ pair comparisons. [LinkWork](../../../lean/CRT/Representations/Feedback/LinkWork.lean) refines the short-circuit bag test and bounds these comparisons by $Gk^2 E$ for $G$ generated tuples and bag size at most $k$. This can dominate the message scans. Endpoint agreement, saturation internals, indexing, allocations, arithmetic and trace reconstruction retain the separate paper accounting above. There is no complete machine execution theorem.

**An unbounded width gap.** For $r=n+2$ roots, both colours give permitted sections of the shared-stop runner. The cache keeps exactly two rows per root. Dense testing covers a clique. In any valid decomposition every pair therefore occurs together. One bag must contain all roots. To see this, remove a final bag missing some root. Every variable in the removed bag co-occurred with that missing root in an earlier bag, so running intersection puts it in the parent. Pair coverage survives removal. The checked induction works for any selected clique.

The constructor with the hub as stop owner emits a star. Arrange its edge bags along a path. The hub occurs throughout and each leaf only once. The two layouts have the same permitted optimum even though the checked work bounds differ.

| Quantity | Dense requirement | Sparse construction |
|---|---|---|
| Width | at least $r-1$ | one |
| Raw tuples | $2^r$ in one bag | at most $4(r-1)$ overall |
| Adjacent row scans | no exponential lower bound claimed | at most $16(r-2)$ |
| Concrete preparations | $2r$ | $2r$ |

Raw tuples precede filtering. Only two constant colour assignments survive in this family. The result separates required product width for this implementation, without asserting a lower bound for every algorithm.

[Run the independent replay](support-check.py) after building StopWidth. Of eight three-root graphs, four support the common stop and three still work with the second fibre. The path above fails. The script also checks both owner choices, ties and empty domains in 256 comparisons of actual purchases with exhaustive enumeration. See [declarations and executable examples](../../../lean/statements/incidence.md#sparse-overlap-supports).

#### Can the base runner find its own tree?

Yes, for a complete enumeration of distinct root **labels**. The roots themselves may repeat. Give [discover](../../../lean/CRT/Representations/Feedback/Discover.lean) the base, roots, ordered labels and all base states. It needs no concrete lift. It caches one forward orbit per label, then applies classical ear reduction to those regions. This is the join-tree problem for acyclic hypergraphs (Graham and Yu–Özsoyoglu reduction, see [Beeri, Fagin, Maier and Yannakakis](https://doi.org/10.1145/2402.322389)). The transfer here makes the returned tree directly usable for charged purchases.

**Try a leaf and parent.** On the remaining labels J, j can attach to a different i if i contains every state of j that occurs anywhere else in J. [Probe](../../../lean/CRT/Representations/Feedback/EarProbe.lean) tries j first in list order, then i in list order. Skip the diagonal. A failed proposal has a blocker, another remaining label and a state it shares with j that i misses. Log the first success, delete j, preserve order and restart. Equal or contained regions and isolated labels pose no problem. An empty fibre imposes no condition. Empty intersections can connect different components.

**Why is the first success safe?** [Exchange](../../../lean/CRT/Representations/Feedback/EarExchange.lean) inducts on an arbitrary witnessing attachment order. Write x for its last leaf and p for its parent.

- If x is j, delete it. If x is neither j nor i, remove j recursively from the earlier tree. Restore x at p unless p was j, in which case i carries every required intersection.
- If x is i and p differs from j, p can stand in for i as the proposed parent of j in the earlier tree. Remove j there and restore i at p.
- If x is i and p is j, then i and j have identical intersections with every other remaining label. Rename j to i in the earlier tree. Private states can differ.

This argument needs no preferred root. Conversely the last attachment in any nonsingleton witness is removable. Hence a stuck residual of size at least two rules out every original witness. The [trace](../../../lean/CRT/Representations/Feedback/EarTrace.lean) records choices even on failure. Check each deletion against current regions and at the end check a blocker for every ordered distinct pair. [Decision](../../../lean/CRT/Representations/Feedback/EarDecision.lean) proves this certificate sufficient without assuming a unique residual. A singleton succeeds. The empty enumeration has no rooted tree and returns outer failure by convention.

**What is actually scanned?** Reverse the trace, replacing the parent tip by a join of itself and the new tip. [Grafting](../../../lean/CRT/Representations/Feedback/EarGraft.lean) preserves subtree roots even on a deep branch. Each insertion adds exactly one directed link. The schedule tracks precisely those links while Tables.Tree alone permits unused extra links. By exact_iff and recognises, success is equivalent to some exact schedule supporting all fibres. Edge tests express symmetric agreement, so changing a tree's root and orienting away from it preserves support. On failure, for **each** proposed tree the [split construction](../../../lean/CRT/Representations/Feedback/SplitLift.lean) gives a defeating finite lift, possibly a different one for each tree.

For nonempty labels [widthOne](../../../lean/CRT/Representations/Feedback/TreeLayout.lean) also characterises existence of a sufficient graph admitting the actual width-at-most-one bag interface. The root gets a singleton and each child a bag with its parent. In reverse, [extendLayout](../../../lean/CRT/Representations/Feedback/ForestExtension.lean) visits bags of size at most two in running-intersection order. Two old positions together were already together at the parent. Attach fresh positions as leaves, connecting otherwise separate components arbitrarily. This extends the undirected forest to a tree and preserves every test. Empty and redundant bags are harmless. Unit choices in the existence statement merely encode graph data. Both constructions apply to arbitrary domains.

**An independent score certificate.** Classical maximum-weight join trees use intersection size as edge weight (Bernstein and Goodman, *Power of natural semijoins*, 1981). Let F(t) contain the labels reaching state t, and c(t) count components induced by the tree in that fibre. With regions R and a directed schedule E, [deficit](../../../lean/CRT/Representations/Feedback/TreeWeight.lean) gives

```math
\sum_t \max(|F(t)|-1,0)
-\sum_{(i,j)\in E}|R_i\cap R_j|
=\sum_t \max(c(t)-1,0).
```

Each new fibre vertex adds a component exactly when its parent is absent from the fibre, including the initial root. Thus vertices minus internal links counts components, including zero for an empty fibre. [The forest theorem](../../../lean/CRT/Representations/Feedback/FibreWeight.lean) proves the cut criterion equivalent to at most one. Summing and exchanging finite sums proves the identity. Any supplied maximum-weight tree therefore decides existence by equality. The semantic sums stay outside the executable route.

**Purchase.** [automatic](../../../lean/CRT/Representations/Feedback/AutoSection.lean) additionally takes a lift and market. Supply an exact charged projection, complete concrete enumeration and reaching payer for each state. The constant relation in Ready is a vacuous proof field. No graph is computed from it. Outer `none` ends recognition. On success the original root solver checks eligibility and forced endpoints, charges each state through its assigned root and decodes the actual function. `some none` means no permitted section. `some (some (g,m))` gives an allowed charged section and its minimum storage bill. compareAutomatic proves equality of optional prices with any valid sparse bag solve for the same allowed class, including different valid payers and tied optima.

**Work ledger.** Let r count labels, t listed targets, B base states, S concrete states, L letters, N entries in the concrete list, d the largest candidate list. Count cells, basic comparisons, supplied callbacks and arithmetic at unit cost with finite enumerations available. The following expands the [verified counts](../../../lean/CRT/Representations/Feedback/DiscoveryWork.lean) into conservative paper bounds.

- Preparation makes r measured saturations. For a carrier of size X, allow A(X) = O((X+1)^4 (L+1)) for X rounds, X targets, up to XL predecessor-letter checks and linear finite-set operations. The bank costs O(r(1+A(B))).
- At m remaining labels allocate m² proposals and try at most m². Each actual nondiagonal probe constructs a list of mt possible blockers even if its first entry suffices. Checking one uses at most three incidence reads. Each read filters the cached bank of **r** entries, with finite-set membership up to B, maps labels and scans for membership. Deletion filters m labels. The measured count P is at most r³ including the last failed round. The verified rectangle allowance is at most 3r⁴t reads. Thus after preparation allow O(r³ + P(1+rt(1+r(B+1)))) work. Small P alone does not eliminate list construction.
- The trace has at most r deletions. Reconstruction walks the current binary shape once per graft, O(r²) total, using structural recursion without membership searches. Optional linksOf can recompute subtree roots along a spine. Allow quadratic work per query without caching. The solver uses the shape directly.
- At most rd initial root rows are filtered. At most (r−1)d² actual pair tests are proved for nonempty input. This direct route avoids products but uses SectionSolve's uncached **concrete** orbits. Allow O((S+1)A(S)+(S+1)²) per compatibility call (the second orbit can recur per first endpoint), including a local self-check per candidate. Price up to rd surviving rows by scanning B states, allowing O(A(S)+N(S+1)+1) per owned lookup including a membership scan per concrete entry. Selecting child minima costs linear work per scanned list and final selection at most d entries. As in the cyclic solver, allow O((r+1)^4) per trace access for repeated subtree-set construction. A conservative aggregate for purchase is O((1+rd+rd²)((S+1)A(S)+(S+1)²+(r+1)^4) + (rd+1)B(A(S)+N(S+1)+1+(r+1)^4)), including reading the function at all B states. These are source estimates, with no bit or runtime claim. Input proofs and optional independent certificate checks are separate.

**A forced path.** [SharedPath](../../../lean/CRT/Representations/Feedback/SharedPath.lean) has r=n+3 roots, r common terminals and one terminal per consecutive pair. A letter names a terminal. Incident roots transmit their bit there for fee one, all other steps reject. Both colours survive. Each true representative costs one. Assigning a different payer to each common terminal makes the union of owner stars complete. [Every valid layout for these tests](../../../lean/CRT/Representations/Feedback/ForcedPath.lean) generates a full 2^r product. This is a bad valid payer choice. Assigning all common terminals to one root would already avoid that clique.

With common terminals alone every tree works. The pair terminals force all path links. Any further tree edge would have a separating cut respected by the whole path, an impossibility. The [ordered run](../../../lean/CRT/Representations/Feedback/PathPurchase.lean) tries the diagonal then deletes the least remaining label into its successor. Exactly 2(r−1)+1 probes include the final singleton. There are at most 4(r−1) solver tests. The free all-false function wins uniquely. On the [untwisted ring](../../../lean/CRT/Representations/Feedback/RingRefusal.lean) the closing pair forces an extra edge, so recognition fails even though a section exists.

**Replay from the repository root.** The four masks below encode the three sides of a triangle and a private state of the isolated fourth label.

```sh
scripts/lean-dev exec lake build CRT.Representations.Feedback.PathPurchase CRT.Representations.Feedback.RingRefusal
cat >/tmp/reader411.lean <<'LEAN'
import CRT.Representations.Feedback.PathPurchase
open Incidence Incidence.Ears Incidence.ChargedRunner Incidence.SharedPath
#eval ((base 0).discover (market 0).roots (ids 0) (states 0)).2
#eval (automatic (lift 0) (base 0) (market 0) (ids 0) (states 0)).map (Option.map Prod.snd)
#eval residual (recognise (fun (i t : Nat) => t.testBit i) [3,6,5,8] [0,1,2,3]).1
LEAN
scripts/lean-dev exec lake env lean /tmp/reader411.lean
python3 docs/mathematics/incidence/ear-check.py
```

Expect `(3, 5)`, `some (some 0)` and `[0, 1, 2]`. The [independent oracle](ear-check.py) compares actual links with all sixteen four-label trees, checks residual blockers, and enumerates binary root assignments to verify purchases including ties and empty domains.

#### Which sufficient tree has the cheapest pair budget?

Suppose three roots reach one stop. The first two roots each offer ten distinct choices and the last offers one. Testing the first two against each other already costs 100 comparisons if all survive. Connecting both to the last root costs just 20 in total. The following optimisation works even when a cheap edge cannot safely replace an expensive one.

**Choose a tree.** At label $i$ let $R_i$ be the base orbit and $n_i$ the number of surviving occurrences after checking projection, eligibility and agreement within a row. [Select](../../../lean/CRT/Representations/Feedback/SelectTree.lean) lexicographically maximises

```math
\left(\sum_{ij\in E}|R_i\cap R_j|,\quad -\sum_{ij\in E}n_i n_j\right).
```

Lean reverses the second order directly. Both stored numbers are natural. A zero domain makes every incident product zero. The input order breaks ties, with the first label as root. Empty input returns structural failure, a singleton needs no tests, equal regions keep their separate labels and zero intersections allow disconnected groups to be joined. Finite sums count each base state once even if the list used for ear replay repeats states.

This applies [Prim's cut rule](https://doi.org/10.1002/j.1538-7305.1957.tb01515.x) to the maximum-weight join-tree criterion above. In database terms the local rows behave like relations joined on shared endpoints. Yannakakis (*Algorithms for Acyclic Database Schemes*, 1981) studies acyclic join evaluation. Here the objective belongs specifically to the nested scans of the priced one-way message solver. It charges initial domain products even when pruning intervenes.

**Why every competitor is covered.** [Prim.optimal](../../../lean/CRT/Representations/Feedback/Prim.lean) works for any symmetric pair of weights. Ground the visited vertices at false. The remaining competitor edges must force all Boolean colours false by equality along edges. For a new vertex pick an inclusion-minimal subset forcing it false. This subset crosses the cut, since otherwise the outside could be coloured true. Delete one such crossing. Minimality supplies a colouring satisfying the remaining subset with the new vertex true, hence violating the deleted equality. If grounding the new vertex still allowed a violation, XOR the two colourings. This restores the equality while keeping the new vertex true, a contradiction. Thus [exchange](../../../lean/CRT/Representations/Feedback/CutExchange.lean) consumes one competitor edge per graft. Its orientation is immaterial. Each chosen edge is at least as good, and the competitor has exactly enough edges. The minimal subset is used only in the proof.

The [boundary sum](../../../lean/CRT/Representations/Feedback/PairBudget.lean) computes both totals on the actual shape. Distinct labels keep the two child edge sets disjoint and the new edge fresh. The primary deficit from the fibre target is the minimum possible sum of excess component counts. Zero is equivalent to uniform sufficiency by the earlier forest identity. A positive deficit leaves some fibre disconnected, so the chosen tree alone gives no universal guarantee. A particular market might still have a section. To recover the earlier local obstruction call `discover` separately, paying its full ledger again, including base preparation.

**Buy from the same rows.** [planned](../../../lean/CRT/Representations/Feedback/PlannedPurchase.lean) takes the runners, market and label list. Use a finite label enumeration (obtainable as `Fintype.ofList ids a.base.listed` under Ready). Ready also requires distinct complete labels, a charge-preserving projection, full concrete and base enumerations and reaching owners. Its base-state list is needed for comparison with discovery. No layout or bag product enters the computation.

[RowRun](../../../lean/CRT/Representations/Feedback/RowRun.lean) embeds every surviving start into its prepared endpoint list. It commutes with filtering, first minimum, trace merging, owner pricing and final lookup. The whole ordered run is preserved, including duplicates, ties and actual test count for a fixed shape. Outer none agrees with ear failure. Inside success, none excludes every allowed section. A returned function obeys the charged laws, eligibility and listed-start restrictions and minimises the original storage sum. Different traversals and valid owners can select different minimisers with the same optional bill. The selected budget is minimal over **all** sufficient spanning schedules, including the ear result. Actual tests can fall below budget. There is no optimality claim for pruned scans, storage across different markets, reconstruction time or other algorithms.

**Source ledger.** Use the unit costs and saturation bound above. Write $K$ for listed starts, $H$ for surviving occurrences, $P$ for the selected budget and $p$ for actual tests. [PlanWork](../../../lean/CRT/Representations/Feedback/PlanWork.lean) verifies cut-filter and graft bounds and the unpruned equality. The following expansions are paper upper bounds for strict evaluation with shared let-bound data.

- The counted banks make $r$ base and $K$ concrete preparations even if recognition fails. Allow $O(r(1+A(B))+K(1+A(S)+N(S+1)+N^2))$ for saturations, filtering the concrete enumeration, eligibility and self-tests. Equality and projection are unit operations. Stored endpoint lists contain at most $HN$ entries after filtering.
- The counted matrix stores $r^2$ ordered entries including diagonal padding. Each reads two domains by linear bank scans and counts lengths. For each of B states, reading a fibre filters r cached regions with linear finite-set membership, maps labels and scans the list. Allow $O((r+1)^2(1+r+d+B(r+1)(B+1)))$ including the target, which repeats fibre reads for each state and label.
- At most $r-1$ nonempty-input rounds each allocate and filter the full square, with two linear visited-set tests per entry. First argmax folds once over retained pairs, making at most one comparison and two value reads per entry. Each read folds over the entire matrix, comparing both labels. Allow $O((r+1)^5)$ for this simple representation. Each graft visits the current shape once. The final tally visits each join once with up to linear root walks and one matrix read. Together these add $O((r+1)^3)$. The optional relation query linksOf is absent.
- On success fetch r domains in quadratic time. Price H rows over B states with at most N entries per owned lookup. Allow $O((H+1)(B+1)(N+1))$. Pair tests scan at most two nested endpoint lists, after routing both traces. Allow $O((H+p+1)((N+1)^2+(r+1)^4))$ including repeated subtree sets, boundary walks, list lengths, child minima, merges and final selection. Each surviving boundary list is bounded by its initial domain and each right input is nonempty or causes immediate pruning. A conservative allowance for repeated left lists even with empty children is an additional $O(r(d+1))$. Reading all B outputs adds $O(B((r+1)^4+N+1))$. These bounds exclude proof checking and arithmetic bit costs.

**Strict savings.** In [StopBudget](../../../lean/CRT/Representations/Feedback/StopBudget.lean) there are $r=n+3$ roots. A unit-charge step erases colour and reaches the same terminal, where further steps reject. The projection forgets colour, every state is eligible, each root owns itself, the last owns the terminal and tariffs are zero. The first roots each offer $D=d+2$ different colours and the last offers only zero. All trees attain the primary target. Every pair between distinct roots agrees. [EarBudget](../../../lean/CRT/Representations/Feedback/EarBudget.lean) follows actual first-ear deletion and reverse grafting. [ScanGap](../../../lean/CRT/Representations/Feedback/ScanGap.lean) proves the resulting counts and purchased optimum.

```math
P_{\rm ear}=p_{\rm ear}=(r-2)D^2+D,\qquad
P_{\rm best}=p_{\rm best}=(r-1)D.
```

The path has one cheap link. A star at the last label attains the lower bound D per link. For any factor k, choosing $D=k(r-1)+2$ beats that factor even for fixed r. Planning overhead may outweigh these savings. [Replan](../../../lean/CRT/Representations/Feedback/Replan.lean) proves stability under preservation of all strict pair comparisons, including ties. With the base fixed, unchanged domain lengths suffice. For repeated tariffs, retain the bank and shape and call evaluate again with the new weights. Refresh any changed domains and recheck semantic premises before reuse.

**Replay.** Run from the repository root.

```sh
scripts/lean-dev exec lake build CRT.Representations.Feedback.ScanGap CRT.Representations.Feedback.Replan
cat >/tmp/reader413.lean <<'LEAN'
import CRT.Representations.Feedback.ScanGap
open Incidence Incidence.ChargedRunner Incidence.Stop Incidence.Stop.Budget
#eval (planned (erase 0 2) (base 1) (sale 0 2) (order 0)).map fun z => (z.1.map Prod.snd,z.2)
#check Incidence.Prim.selected
#check Incidence.Stop.Budget.saving
LEAN
scripts/lean-dev exec lake env lean /tmp/reader413.lean
python3 docs/mathematics/incidence/plan-check.py
```

Expect `some (some 0, 8)`. The [oracle](plan-check.py) compares actual Lean choices with every small spanning tree in seven cases and checks five purchases against full assignments. With only labels 0 and 2 sharing a state and sizes 3,1,3 the unconstrained minimum is 6 while the sufficient minimum is 12. A triangle has deficit one. A refusal uses one of three budgeted tests. The three colour runs compare 6 against 4, 12 against 6 and 20 against 8.

#### When does tree selection pay for itself?

For a single purchase on the measured inputs, **prepare the concrete endpoints first**. Keep the ear tree unless there is evidence for changing it. For repeated tariffs, retain both the prepared rows and the chosen shape. Selection helped most on imbalanced, unpruned workloads at longer horizons. A smaller guaranteed budget alone cannot predict a faster purchase.

**Hold everything except price fixed.** [prepareStage](../../../lean/CRT/Representations/Feedback/TariffStage.lean) closes over the runners, projection, base and concrete enumerations, root order, candidate lists, eligibility and owners. Its continuation accepts only a new storage tariff. Transition fees never change. Use the same state order and consume the whole returned function in every comparison.

| Route | Retained at setup | Per query |
| --- | --- | --- |
| A · fresh | Ear traversal | Fresh concrete exploration, evaluation and decoding |
| B · cached | Same ear traversal and measured concrete bank | Evaluate and decode from bank |
| C · selected | Minimum-budget traversal and same kind of bank | Evaluate and decode from bank |

A versus B isolates preparation. B versus C changes planning and the resulting tree. Rebuild after any other input change. Unchanged list lengths may justify retaining a shape but do not validate old representatives. The first-tie order of A and B agrees even with duplicate candidates. C may choose a different minimiser. [stagedPrice and stagedWinner](../../../lean/CRT/Representations/Feedback/TariffResult.lean) preserve outer structural failure, inner market refusal and the original charged optimum, with a legal function on success. No default solver changed.

**Why can prices change the output but leave the work count alone?** At a join, filter the surviving right boundary list for each surviving left row. An empty list deletes the left occurrence. Any nonempty list gives a cheapest child. If the left root is absent from the right subtree, routing still exposes the same left row. Induction therefore preserves the entire ordered boundary, including multiplicities, and the products of surviving lengths actually scanned. [Join.stable](../../../lean/CRT/Representations/Feedback/TariffScan.lean) needs equal ordered lists at used labels and equal tests only on scanned links. This applies at every subtree. Visibility at every join suffices, even without complete disjointness. Distinctness remains a separate optimisation premise.

[HiddenRoot.differs](../../../lean/CRT/Representations/Feedback/HiddenRoot.lean) repeats a root inside its child. Then the chosen child's bit becomes visible, giving two false versus two true entries and eventually eight versus six tests. On valid [forced paths](../../../lean/CRT/Representations/Feedback/TariffChange.lean) reversing a colour preference changes **every** representative under each of the three strategies while preserving the test count. Neither child minima nor total execution costs are invariant.

**A decision rule.** Choose common units first. Write B and C for setup charges, b and c for pair counts, u for the charge per pair, and f and g for all other costs per query. For tariffs indexed by j, selection wins strictly when

```math
C-B < \sum_{j=1}^q \left(u(b-c)+f_j-g_j\right).
```

[amortise and cumulative](../../../lean/CRT/Representations/Feedback/TariffWork.lean) use the actual staged counts. Signed differences handle cheaper setup and negative savings. With constant total saving s and nonnegative premium Δ, a positive s first wins at floor(Δ/s)+1. Equality ties. A nonpositive saving never overcomes that premium. With cheaper setup, zero savings preserve its lead and negative savings lose it at or after equality. For a finite horizon use the strict inequality at that horizon. For uncertain costs compare an upper bound on the premium with a lower bound on cumulative savings, or vice versa to exclude a win. Overlapping intervals leave the choice open. Charge any profiling, alternative planning or counter collection needed to choose. An observed scan count from a previous tariff transfers directly. A rival's actual count is generally unknown without analysis or a trial.

**What is counted?** Keep the [source ledger](#which-sufficient-tree-has-the-cheapest-pair-budget) and [ear costs](#can-the-base-runner-find-its-own-tree) separate. A and B pay ear recognition once, including base preparation, blocker queries and grafts. B and C have identical concrete preparation work, the same domain lists, local price inputs and target enumeration. Each prepares one concrete orbit per candidate occurrence. A repeats concrete searches for local checks, compatibility, pricing and every decoded target. Bank lookups and list filtering remain real work.

[MatrixReads](../../../lean/CRT/Representations/Feedback/MatrixReads.lean) refines the strict folds. With r distinct labels, the planner constructs r² entries once, including diagonal padding. On a cut of size k against r−k remaining labels, the ordered maximum starts with one candidate and compares the other k(r−k)−1. Each comparison reads **two entire lists** of length r². Tally adds one list per link. For K comparisons, the measured cut and tally cells total

```math
r^2(2K+r-1).
```

This closed form uses the spanning cut sizes on paper. Lean proves the counted choice and decision, two full folds per comparison, the comparison bound and the tally recurrence. The matrix is local to setup. It is never queried by a staged tariff evaluation. The earlier square filters, visited-set membership, value construction and grafts are additional work.

At evaluation, each row price scans base states and each owned lookup folds the cached list. Support filtering scans exactly the counted pairs. Each nonempty child choice list of length h takes h−1 bill comparisons, and the last root minimum has the same rule. Those lengths are fixed on repricing for protected roots, but chosen traces, endpoint list lengths and arithmetic costs can differ. Routing a requested label can visit a branch of depth r and reconstruct subtree sets. [consumed](../../../lean/CRT/Representations/Feedback/TariffWork.lean) proves the exact representative list and sum of chosen owner-list lengths for readback, excluding routing. The timings include that routing. No wall-time or bit-cost consequence follows from these source counts.

**A deliberately simple prediction.** In [StopPayoff](../../../lean/CRT/Representations/Feedback/StopPayoff.lean) charge one unit per matrix cell read and one per actual pair test. All other operations have weight zero in this diagnostic. The last-position shared stop saves (r−2)D(D−1) tests per query. The proved crossover uses the measured cut plus tally cells as premium. For r=3 and D=2 this predicts query 28 (54 cells, two saved tests). Moving the singleton from last to second replaces one more expensive ear edge by a cheap one, saving exactly D(D−1) on this path. At three roots this captures all the pair savings. At larger sizes routing can erase the advantage of fewer tests.

**Reader check.** Run from the repository root.

```sh
scripts/lean-dev exec lake build CRT.Representations.Feedback.StopPayoff
cat >/tmp/reader415.lean <<'LEAN'
import CRT.Representations.Feedback.StopPayoff
open Incidence Incidence.ChargedRunner Incidence.Stop.Budget
#eval [Route.cached, .selected].map fun route =>
  let z := staged 0 0 route
  [false,true].map fun reverse =>
    (answer z (fun x => if reverse then 1-x.2.val else x.2.val)).map fun a =>
      (a.1.map (fun p => ((p.1 (some (some 0))).2.val,p.2)),a.2)
#eval (premium 0 0, delta 0 0)
LEAN
scripts/lean-dev exec lake env lean /tmp/reader415.lean
```

The first leaf and bill change from (0,0) to (1,2). The two ear queries both scan six pairs and the two selected queries both scan four. The last line reports (54,2).

**Native observations.** [Observer](Payoff415.lean.in) · [launcher](payoff.sh) · [raw CSV](payoff.csv) · [oracle and summaries](payoff-check.py). The measured [revision](https://github.com/barriecooper/computational-representation-theory/tree/372c1e79be3fafd75cc63439b02eb03debfcc861) predates the additional result and example proofs and this report. No observer or measured implementation changed afterwards.

```sh
bash docs/mathematics/incidence/payoff.sh quick >/tmp/quick.csv
python3 docs/mathematics/incidence/payoff-check.py /tmp/quick.csv
bash docs/mathematics/incidence/payoff.sh full >/tmp/full.csv
python3 docs/mathematics/incidence/payoff-check.py /tmp/full.csv
python3 docs/mathematics/incidence/payoff-check.py docs/mathematics/incidence/payoff.csv
```

The launcher builds a temporary executable target using the pinned project and existing Lake artifacts. The first native build may take several minutes. The retained full run followed the quick build using `lean/.lake/build/bin/payoff full`. Linux 6.18.64 x86-64, AMD EPYC 9V74, two-CPU quota, Lean 4.36.0, Lake native defaults, single sequential observer. The full process took 141.54 seconds. No censoring or timeouts. No builds or startup are in the monotonic nanosecond intervals. This was a shared cloud machine without CPU affinity or isolation.

Quick uses two repetitions and horizons 1 and 4. Full uses six repetitions, rotating the first route, with a three-query warm-up per route. Each repetition times a fresh setup, a retained-stage loop (64 queries, three for A), then separate planner diagnostics and independent setup-plus-evaluation batches at 1, 4, 32, 256 and 1024 queries. A stops at four and runs only on small instances because of repeated saturation. The direct public calls automatic and planned cross-check the reversed tariff outside timing wherever A runs. The setup factory is read through an IO reference behind a non-inlined boundary for every cold batch. Cold means an unretained stage in a warm process. Fixed input data and the executable remain resident. Horizons run in increasing order, so drift remains possible.

Queries cycle through colour cost, reversed colour cost and zero cost. Every success folds all targets into an integer encoding bill and colours, reserving a digit for projection errors. Structural failure and refusal have different codes. The checksum adds each code and scan count. The Python oracle enumerates assignments up to 4096 independent choices, enforces each terminal write, checks prices and projection digits and uses separability for larger shared stops. It checks sums against the individually observed tariff cycle. The checksum is a consumption guard, not an injective encoding of the sequence. The additional output arithmetic is included equally by design. The shared-stop representatives are written in terminal then root order. Forced paths list roots, common terminals, then gap terminals. The refusal variant fixes the first two roots to opposite colours.

Each CSV row is one cold batch. Fields through warm_sum repeat across horizons of a repetition and are counted **once** there. The ear probes and selected ledger on every row are untimed diagnostics for both possible setups, not costs of every route. plan_ns isolates traversal or selection with the concrete bank already available, including a link count check. It is a separate sample, not a summand to add to setup_ns. The table gives medians ± median absolute deviation in microseconds, rounded. Warm is per query. Batch columns include setup and complete readback.

| Case | Route | Scans | Setup | Warm | One query | 1024 queries |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Last 3,2 | A | 6 | 36 ± 2 | 9126 ± 249 | 8794 ± 644 | — |
| Last 3,2 | B | 6 | 190 ± 23 | 10.6 ± 1.5 | 192 ± 18 | 10957 ± 577 |
| Last 3,2 | C | 4 | 203 ± 4 | 10.0 ± 1.1 | 194 ± 6 | 10262 ± 387 |
| Last 5,4 | B | 52 | 3839 ± 193 | 53.8 ± 2.4 | 3899 ± 333 | 59729 ± 1244 |
| Last 5,4 | C | 16 | 3976 ± 164 | 39.0 ± 2.5 | 4527 ± 143 | 42286 ± 621 |
| Last 8,8 | B | 392 | 95225 ± 2315 | 413 ± 25 | 97172 ± 5904 | 506273 ± 13363 |
| Last 8,8 | C | 56 | 99488 ± 3361 | 146 ± 4 | 97192 ± 2939 | 263573 ± 10080 |
| Path 5 | B | 16 | 29522 ± 828 | 84.9 ± 5.2 | 31547 ± 2126 | 115298 ± 5397 |
| Path 5 | C | 16 | 30894 ± 1155 | 83.3 ± 5.1 | 31337 ± 2142 | 115745 ± 4213 |
| Refusal 5 | B | 1 | 23781 ± 583 | 26.2 ± 0.9 | 23826 ± 338 | 53732 ± 1615 |
| Refusal 5 | C | 11 | 24847 ± 1488 | 46.5 ± 2.8 | 25068 ± 1662 | 78858 ± 6211 |

**How predictive was the counter rule?** For the nine last-position cells crossing r=3,5,8 with D=2,4,8, C had the lower batch median in 3, 4, 4, 9 and 9 cells respectively across increasing horizons. The model predicted 1, 1, 6, 8 and 9. It matched 35 of 45 strict signs. At 8,2 it predicts query 859, yet C already has the lower median at 256. At 8,8 it predicts 31, yet C is slower at 32. Order matters near parity. At 8,8 the one-shot medians in B-first repetitions were 95.1 versus 99.5 ms for B and C. In C-first repetitions they were 107.2 versus 95.9 ms. Treat small differences as unresolved. Moving the cheap label second at 8,8 cuts B from 392 to 336 tests, but the warm median rises from 413 to 467 µs. The observed difference does not establish a unique cause.

**Decision.** In the 3,2 last case the one-shot median falls about 46-fold from A to B. C adds no clear one-shot improvement over B. On 8,8 at 1024 queries C roughly halves B's batch time. Use B for one-offs or forced paths, and consider C for many repricings with severe imbalance and little pruning. On five-root refusal both budgets are eleven, yet opposite traversal directions encounter the contradiction at different times. A lower budget guarantee cannot replace an estimate of pruning.

As an optimistic sensitivity calculation, subtract C's entire isolated planner median from its cold median, keeping B unchanged. This changes the one-query win count from three to eight of nine. It gives no additional wins at 256 or 1024. It is a what-if estimate, not a timing bound. At 8,2 planning costs about 1.83 ms of C's 3.42 ms setup, while at 8,8 it costs 1.63 ms of 99.49 ms. Even eliminating all planning leaves the latter setup expensive. Prioritise indexed data access for the full-list matrix reads and endpoint preparation before maintaining incremental cut maxima. Preserve deterministic ties and measure again on the intended workload. No general timing crossover follows.

This separates access-path selection in the sense of Selinger et al. (1979) from reuse of prepared data and fixed-support min-sum evaluation on an acyclic join. The charged witness, deterministic traversal and concrete cost observations here concern these implementations.

### When must the choice be linear?

For total linear generators and fixed per-letter fees, the [linear comparison](../../../lean/CRT/Representations/Feedback/LinearLift.lean) uses the stable kernel $K$ of all future readouts. The exact sequence is

```math
0\longrightarrow K\longrightarrow V\longrightarrow V/K\longrightarrow 0.
```

The kernel carries restricted generators and the quotient carries `advance`. By `ordinary` the cosets are precisely the charged residual fibres. The bijection `residualEquiv` respects steps and observations. In these coordinates a linear coherent lift is a linear right inverse intertwining every generator. With unrestricted eligibility, `coreLinear` identifies its existence with vanishing of the [common-section defect](common-sections.md#one-correction-for-the-family). This imposes no vector space structure on optional answers. A nonzero class alone does not exclude nonlinear sections. Preimage choices and initial linear splittings here are classical.

[Matching assignments](#which-data-have-to-agree) glue already compatible data. [Prefix replacement](#when-is-it-safe-to-discard-a-prefix) can choose a different completion per request. [Probe reconstruction](probe-recovery.md) tests compatible maps. Here one representative must satisfy all transition equations simultaneously. Hidden state count, vector-space dimension, transmitted bits and execution charges are distinct. Effective search with history-dependent licences beyond a specified state model remains open.

## What must cross a time boundary

The [temporal comparison](https://github.com/barriecooper/computational-representation-theory/issues/225#issuecomment-7614497782) splits whole assignments. A deterministic trace forgets occurrence tags, so reversing it needs witnesses. Can the time copies be assembled by a canonical syntax pushout with the same assignments and charges? The [independent replay construction](https://github.com/barriecooper/computational-representation-theory/issues/229#issuecomment-7614498315) still reads baseline registers and slots. Determine when supplied input variations alone suffice for the downstream variation, with an inverse comparison on the retained witness data. [Forgetting histories](semantic-descent.md#which-histories-can-be-forgotten) tests a specified projection. It does not construct this interface.

For nonlinear feedback, compare the maximal domain of an observable with the domains carrying actual analytic state lifts. The two slit branches and the punctured-plane obstruction concern one square root. Which transition maps identify its sign obstruction with a chart lifting problem, and which preserve the marked kernel and cokernel under noninvertible transport? [Staged jet matching](interface-defect.md) tests finite orders. Analytic continuation, attraction basins and the relative costs of elimination, simulation and convergent iteration still require separate arguments.
