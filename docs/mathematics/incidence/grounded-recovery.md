# Where should we install the third sensor?

Install it at **2** on a uniform line with sites 0, 1, 2, 3, 4. Keep the two end sensors. Now make the first edge six times as resistive. Move the third sensor to **1**. This advice assumes two reads. With one read, sites 1 and 2 tie on both lines.

Why move towards the end? A long edge makes the left reading less informative about site 1. With sensors at 0 and 2, the distances from 1 are now 6 and 1. The squared error can reach $6/7$. Put the sensor at 1 instead. That query is exact, and the worst remaining split is 1 against 2, costing $2/3$.

[Lean statements](../../../lean/statements/incidence.md#where-to-install-a-sensor) · [Exact rational replay](pin-check.py) · [Evidence and scope](../../evidence/README.md#grounded-recovery)

## Four decisions

Each entry is the **least possible worst squared error**, including the worst query. The reader knows the query. The installer does not.

| Edge resistances | Read limit | Add 1 | Add 2 | Add 3 |
| --- | --- | ---: | ---: | ---: |
| 1, 1, 1, 1 | 2 | 2/3 | 1/2 | 2/3 |
| 6, 1, 1, 1 | 2 | 2/3 | 6/7 | 3/2 |
| 1, 1, 1, 1 | 1 | 1 | 1 | 1 |
| 6, 1, 1, 1 | 1 | 1 | 1 | 2 |

Take any connected finite network. Orient each edge once and give it resistance $r_e>0$. Let $D$ take the endpoint difference divided by $\sqrt{r_e}$. Allow every real field with

```math
E(x)=\|Dx\|^2=\sum_{e=ij}\frac{(x_j-x_i)^2}{r_e}\le 1.
```

Every translate by a constant is still possible. Reading a pin returns its exact value and costs one, including a reread. After each answer a deterministic rule may stop with any real estimate or choose another installed address. Bound reads on **every legal execution**. We first allow free selection and postprocessing. [Charging the implementation](#paying-for-the-chart) changes the decision again.

## Which energy can a reader see?

Let $P$ be any linear observation of the field. It could keep all installed values or just a subset. Work on its image. For attainable $y$ define the trace

```math
q_P(y)=\min_{Px=y} E(x).
```

Start with one preimage $x$. Orthogonally project $Dx$ onto the subspace $D(\ker P)$ and subtract a preimage of that projection in $\ker P$ from $x$. The result $u$ still gives $y$. For any other lift $w$,

```math
E(w)=E(u)+E(w-u).
```

The image subspace is closed in finite dimensions. Thus the construction attains the minimum even for a singular energy. The minimizing gradient is unique. The lifts differ by exactly $\ker D\cap\ker P$. The residual gradient depends linearly on $y$ because the projection kills changes of preimage. Consequently the trace is quadratic, with nullspace $P(\ker D)$. A linear section can select representatives. The checked existence proof needs no linear choice.

Any function on visible data bounded by $E$ after pullback is bounded by the trace, by testing the minimizing lift. The trace itself has that property. To forget more data via $Q$, minimize $q_P$ over **attainable** $y$ with $Qy=z$. Lifting in the two stages proves equality with $q_{QP}(z)$. If $u,w$ minimize for the finer and coarser observations of a given field, respectively, the finer price exceeds the coarser by $E(u-w)$. This is a comparison of extensions of specified data. A different experiment measures how well one can predict a missing value.

## Why the resistance is the exact error

Fix a nonempty set of read addresses $S$ and query $v$. Let $P$ restrict to $S$. The following three numbers agree when $v$ is unpinned.

1. The minimum over all decoders of the worst squared error on the ball.
2. The greatest $z_v^2$ on the ball subject to $Pz=0$.
3. The effective resistance from $v$ to the wired set $S$.

For the lower bound, a decoder sees the same zeros on $z$ and $-z$. The mean of its two squared errors is $b^2+z_v^2$ for its common answer $b$. For the upper bound return $u_v$ from the minimizing extension of the data. The residual $x-u$ vanishes on $S$ and has energy at most one by the splitting identity. Grounding concerns this residual. **No pin value was given for free.**

To see attainment, minimize energy with zero pins and unit value at $v$. Call the minimizing voltage $h$ and its energy $C$. This is another linear fibre. Connectivity and one pin imply $C>0$ since a zero-energy field is constant. Rescaling any perturbation with nonzero value at $v$ shows $z_v^2\le E(z)/C$. Equality on the ball occurs at $h/\sqrt C$. At a free vertex the derivative condition says net current is zero. Summing voltage times net outgoing current counts each edge's energy once, so unit voltage draws current $C$. Hence $1/C$ is the grounded resistance in this normalization. The electrical interpretation is a paper deduction from the checked variational identity.

At an observed query the residual vanishes and the exact answer is already available. More generally zero residual on the invisible subspace gives error zero. A null direction invisible to $P$ that moves the target gives unbounded error by scaling. This includes reading nothing on our translation-invariant ball.

**When does an extra pin help?** It reduces the maximum strictly precisely if no old maximizing perturbation vanishes at all the new pins. Both maxima are attained. On a connected grounded graph the unit-voltage minimizer is unique, so at an unpinned target just test whether $h$ is nonzero at a new pin. On the unit path with pins 0 and 2, adding 3 strictly refines information about the field on 0 through 3. It leaves the price at 1 equal to $1/2$ because the old maximizing tent is already zero at 3.

## Which observations can one execution acquire?

An observer is a map. A nested family of available maps gives a filtration when later data determine earlier data. Distinct price menus need not be nested this way. In an actual run, the ordered address-answer log, truncated after each read, gives another filtration. A rule for producing an estimate from that log is further structure. None of this supplies a probability law.

Run an arbitrary legal reader for $v$ on the zero field. Keep its list $s$, including repetitions. Every field zero at those addresses follows exactly that branch. The first address is fixed, then equal answers give the same next decision, including a decision to halt. Apply this argument to both signs of a grounded perturbation. Their common estimate forces at least the grounded price of $s$. Thus adaptation cannot beat the best jointly affordable set. Conversely, list that set once and return the minimizing extension at $v$. The reader proof compiles a function of the masked field by filling only the read coordinates. A zero in an unused slot is a placeholder.

This proves equality for each query, even with nonlinear postprocessing. Finite menus of installed addresses attain the best finite price. The Lean trees have arbitrary real continuations. Any rule with a uniform bound of $k$ reads on the ball can be unfolded to depth $k$, assigning dummy leaves to inconsistent histories. This preserves all legal outcomes. The bound charges actual reads, not that syntactic depth. No conclusion about randomized stopping or average charges follows.

## From one gap to the whole path

Write $p_i$ for cumulative resistance. Take successive pins $l,r$ and an interior query $v$, with $a=p_v-p_l$ and $b=p_r-p_v$. Telescoping the voltage drop and applying weighted Cauchy–Schwarz gives a lower bound on the energy between any two sites. The squared drop divided by their distance is attained by constant slope in resistance coordinates. The Lean proof sums completed squares. Thus with endpoint values $u,w$ and query value $t$, the two pieces cost at least

```math
\frac{(t-u)^2}{a}+\frac{(w-t)^2}{b}
=\frac{(w-u)^2}{a+b}+\frac{a+b}{ab}
\left(t-\frac{bu+aw}{a+b}\right)^2.
```

Read both and interpolate with the indicated weights. The squared error is at most $ab/(a+b)$. For equality on the zero branch, place a tent of height $\sqrt{ab/(a+b)}$ at $v$, interpolate to zero on each side and extend by zero. It has energy one and hides from **every** installed sensor. Extra reads cannot improve the bound.

For one read copy the nearer pin. The sharp price is $\min(a,b)$. If the zero branch reads on the left, rise from zero at $l$ to $\sqrt a$ at $v$, then stay constant, including at every right pin. This has energy one and hides from that branch. Reflect for a read on the right. An installed query needs one direct read. These cases also cover a gap containing no interior query.

### Reconstructing an optimal placement

For $n$ positive, install the endpoints of the $n$-edge path and at most $m$ interior pins before any query. Let $G(i,j)$ be the maximum interior price for the chosen read cap in a gap from $i$ to $j$, taking zero on an empty interior. For a proposed nonnegative squared error threshold $B$ mark a gap usable if $G(i,j)\le B$. With zero gaps left only $n$ can finish. With $d+1$ left a site $i<n$ can finish exactly if some $j$ with $i<j\le n$ makes a usable gap and can finish with $d$ left. Test 0 with $m+1$ gaps and retain a successful successor at each step.

For necessity, sort a competing installation. Each consecutive pair must pass the test by the local lower bounds. For sufficiency, the successor chain is a single installation. Interior charts give the upper bounds and every pin can answer itself. This is the equivalence in `placement`. For exactly $m\le n-1$ extra sensors split gaps as needed, ignoring the added sensors if necessary. The zero-edge case needs only the sole site.

For exact optimization the replay instead stores the least worst price of a prefix ending at $j$ with exactly $d+1$ gaps. Minimize $\max(F_d(i),G(i,j))$ over reachable predecessors $i<j$, starting at $F_0(0)=0$. Store a minimizing predecessor. The same last-gap argument proves optimality. Scanning all interior sites costs $O(n^3)$ arithmetic and comparisons up front. The recurrence takes $O((m+1)n^2)$ more, with $O(n^2+(m+1)n)$ words including predecessors. This counts unit-cost exact operations. Fraction bit lengths and solver costs for the independent test are separate.

## Paying for the chart

Store one row per query. In one pass across a sorted placement, record the nearer address (break ties to the left) or the two bracketing addresses and two precomputed weights. At installed sites store the direct address. With the resistance coordinate supplied, a mixed row needs two differences, one sum and two divisions at setup. One forward scan of the sites and sorted pins suffices, with linear comparisons and writes. In the table the query key costs one word and the evaluator costs one or four words. Count separately the shared installation of $m+2$ sensors and their addresses, a scan cursor and fixed control code. No field values are stored during planning.

On input, scan the rows in order. Compare only the natural-number query key, one test per visited row including the hit. A direct row reads once. A mixed row reads twice and pays two multiplications and one addition. Thus row number $j$ starting at one costs $j+1$ or $j+5$. [The checked hit theorem](../../../lean/CRT/Algebraic/Observation/PinChart.lean#L55) instantiates the [first-hit dispatcher](../../../lean/CRT/Execution/Atlases/Dispatch.lean#L163). These are source operations with exact real words, fixed loop control included in each test. No equality oracle on field values is needed.

The table defines a total approximation on the query set times the ball. Rows are disjoint by key. With duplicate keys the first takes priority and a later row's effective domain excludes earlier hits. There is no claim that competing recipes agree off those domains. Across different queries the answers need not describe one internal reconstruction satisfying the same constraints. For example, with just the two endpoint pins on four unit edges, nearest-pin copies at both ends of the line force a jump of size 2 when the endpoints differ by 2. The affine field is feasible at energy one. The assembled copies cost four in field energy.

**A selector can change the winner.** Take the uniform five-site example with tests ordered 0 through 4. Two-read interpolation with the three possible installations takes at most 9, 9 and 8 work units respectively. Each table needs 16 row words. At cap 8 the fourth row, for query 3, cannot use a mixed recipe. Adding 1 or 2 leaves it at distance one from the nearest pin and that forces error at least one in this architecture. Adding 3 makes that query exact and both earlier interior queries can mix. The least worst prices are now 1, 1 and $2/3$. The one-read and two-read lower bounds apply row by row because these are the only two instruction forms. Moving the two unpinned queries to the front lets site 2 attain $1/2$ again with maximum work 7. This tests a specific scan order and instruction set. There is no general lower bound here on arbitrary arithmetic circuits or indexing strategies.

## Which changes of mesh are invisible?

For the static question we minimise over unread temperatures. [Advancing heat](heat-atlas.md) instead starts from the actual temperatures. The two operations can disagree after one step.

An old site $i$ becomes $e(i)$ under a strictly increasing injection starting at zero and ending at the refined endpoint. Restrict a fine field by reading those coordinates. If their resistance coordinates agree up to a common translation, the trace is exactly the old energy. On every refined segment the drop bound gives one inequality and interpolation attains equality. Concatenate these lifts at their shared endpoints. Every old unit-ball field therefore has a fine realization and every fine field projects into the old ball. With transported query, installed set and read prices, the same transcripts and decisions are attainable. [Subdivision and target tests](../../../lean/CRT/Algebraic/Observation/ResistanceRefinement.lean) separate this assertion from changing the legal questions.

* Replace the length-6 edge by lengths 1, 2 and 3. The four old edges now occupy six edges. With the extra pin at old site 1 the worst old two-read error remains $2/3$. Admit the new midpoint as a query and it costs $3/2$.
* If each subedge instead has unit resistance, the old first resistance becomes 3. With a pin at old site 2, old query 1 costs $3/4$ instead of $6/7$.
* A drawing has no role in the formula. If physical lengths induce resistance at one unit per unit of arclength, bending a wire without stretching it preserves the result. Stretching the first wire from one to six gives the opening switch. Vertex masses could enter a different norm or an adjoint. They do not enter this energy. Computational work is another tariff. These comparisons make no curvature claim.

## Two shared vertices

Take a left bag with exterior A and a right bag with exterior B. Identify **both** shared vertices h and k, by the same names in both bags. The diagram shows resistances. Lowercase m and n are private.

```text
A --1/2-- m --1/2-- h --1/2-- B
|                              |
1                              1/2
|                              |
k -----------1/2-------------- n
```

Install A and one of h,k. Query B with two reads. Which shared value is more useful? Eliminating only m and n by series addition gives the visible form

```math
(A-h)^2+(A-k)^2+2(B-h)^2+(B-k)^2.
```

Here letters also denote values. The original energy exceeds this form by $4(m-(A+h)/2)^2+4(n-(B+k)/2)^2$. This identity both certifies the reduction and supplies a lift of **every** boundary assignment. The reduced graph need not literally be a quotient graph. The field map is restriction to A,B,h,k.

Before solving the six-edge graph, the reduced conductances predict a winner. With A and h grounded, B sees conductance 2 directly and another $1/2$ through k. With A and k grounded, it sees 1 directly and $2/3$ through h. Hence **install h**.

| Installed | Read and return | Sharp squared error | Other shared voltage when B has value t and pins are zero |
| --- | --- | ---: | --- |
| A, h | $(A+4h)/5$ | $2/5$ | $k=t/2$ |
| A, k | $(2A+3k)/5$ | $3/5$ | $h=2t/3$ |

Take $t$ equal to the square root of the corresponding price and lift the private midpoints. The opposite signs hide from both reads. Completing squares gives the matching upper bounds. With the weights stored as two fractions, each reader pays for two reads, two multiplications and one addition. The one-row scan costs six including its query test. [The Lean decision](../../../lean/CRT/Algebraic/Observation/SharedPins.lean#L129) bounds every legal adaptive competitor. The rational solver also checks the full graph directly.

### Which eliminations commute?

For fixed exterior data let the bags cost $L(s,u)$ and $R(s,w)$, with shared state $s$ and independent private coordinates $u,w$. Suppose the private minima $l(s),r(s)$ exist at each common feasible state. Then minimizing the sum jointly is equivalent to minimizing $l(s)+r(s)$ over that same state. One direction bounds any competitor, the other combines minimizing private witnesses. Coupling the private coordinates would invalidate the second step.

Eliminating $s$ twice gives the sum of separate minima when they exist. It is the **attained** joint minimum exactly when the two sets of minimizing states intersect. Indeed both excesses are nonnegative, so equality forces both to vanish. Here the left alone wants $h=k=A$ and the right wants $h=k=B$. Independent copies lose the entire coupling. With one shared pair the minimizing values are $(A+2B)/3$ and $(A+B)/2$ and the trace costs $7(A-B)^2/6$. Even if h is observed while k remains private to neither bag, duplicating k would discard the second route from B to A.

### What must be transported?

Equality of the attainable joint traces on the query and all installed values suffices. At the unit threshold it is enough to have the same projected ball. For each legal field on one side choose a legal matching field on the other. Replay uses only installed addresses and produces the same log, answer and target. Reverse the argument for equality. The [checked interface comparison](../../../lean/CRT/Algebraic/Observation/SharedPins.lean#L188) applies to every reader of the four retained sites on this graph. A whole design comparison also needs the same allowed installations and prices for the translated executions.

Move m so that its two resistances are $1/4$ and $3/4$ instead of equal halves. The four-site form is unchanged. Admit m itself as a query with A and h read and its error changes from $1/4$ to $3/16$. Or keep the query at B but charge three units to acquire h under a two-unit cap, leaving A and k at one apiece. The installation A,h can now use only A, giving $6/7$ by the terminal trace. A,k still gives $3/5$ and wins. Neither the cost nor the new probe was encoded in the four-site form.

## Provenance and boundaries

Minimum-energy extension, effective resistance, series reduction and the zero-information adversary are established methods. Useful reviewer leads are Doyle and Snell, *Random Walks and Electric Networks* (Dirichlet principle), Kigami, *Resistance Forms, Quasisymmetric Maps and Heat Kernel Estimates* (traces), Dörfler and Bullo, *Kron Reduction of Graphs with Applications to Electrical Networks*, and Bakhvalov, *On the optimality of linear methods for operator approximation in convex classes of functions*. For adaptive information on convex symmetric classes see also Traub, Wasilkowski and Woźniakowski, *Information-Based Complexity*. These are leads for comparing hypotheses. No priority claim or dependence on an unchecked external theorem is intended.

The contribution here is the connection between the [incidence energy](../../../lean/CRT/Algebraic/Affine/GraphEnergy.lean), exact feasible transcripts, sharp placement and a charged implementation. The projection uses the same finite-dimensional geometry as [orthogonal reconstruction](../../../lean/CRT/Algebraic/Deformation/Lifting/OrthogonalReconstruction.lean) without assuming invertibility of a hidden block. Compare [singular Schur elimination](../../../lean/CRT/Algebraic/Deformation/Lifting/SingularSchur.lean) and [folding and gluing](folding-and-sections.md). Unlike the [binary reader](../../../lean/CRT/Algebraic/Observation/AdaptiveParity.lean), the real reader accepts arbitrary real answers and estimates. The [stopped-risk problem](stopped-risk.md) instead prices reads on average under a supplied law. A filtration alone cannot make that choice.
