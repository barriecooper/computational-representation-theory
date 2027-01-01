# Which geometry sets the price of a read?

Install 16 entry points. You may take one local step and read once. Can you report the value at **any** requested site to within one unit if each step changes the value by at most one?

At depth ten the answer is yes around a puncture and no along a boundary. In both meshes you can travel to the finest layer in ten inward steps, over a bounded physical length. What differs is the number of queries one start can serve. Even an adaptive reader with extra reads under the same movement limit fails on the strip. Change the promise to one unit of variation per unit of **physical length** and both meshes admit bounded installations at every fixed positive tolerance, without moving.

[Lean statements](../../../lean/statements/incidence.md#access-and-recovery) · [Independent replay](../../evidence/README.md#mesh-access) · [Client](#can-i-use-the-decision-directly)

**What survives removal of both examples?** For the full Lipschitz class, thicken the actual reachable sites in the metric of field variation. Cover the queries by these regions. This gives an exact test for the whole deterministic reader class, a way to compare different representations, and a general counting obstruction. Neither rectangular coordinates nor a common time partition enter the proof. Computing which region to use is a separate question.

Lean checks the reader, cover, comparison and counting arguments, the discrete bounds, the directed example and the packet with its stated tariff. The smooth comparison, the embedding estimates supplied to the physical theorems, asymptotic deductions, hardware and baseline discussion are paper arguments. The replay tests selected cases.

## What does an entry point buy?

Use sites $X$, requests $Q\subseteq X$ and a finite installation $S\subseteq X$ of size at most $m$. Choose it before the query or field. It stores no values or field-dependent advice. A request names $x\in Q$. Return a real number within $\varepsilon$ of $f(x)$ for **every** real field satisfying

```math
|f(u)-f(v)|\le d(u,v).
```

The gauge $d$ is a finite-valued pseudometric. Symmetry and the triangle law imply nonnegativity by going out and back. Constants of arbitrary size are allowed.

A leg reserves a natural cost $k$, opens $s\in S$ and reads exactly one value at $y$ where $A_k(s,y)$ holds. This relation includes initialisation, permitted sample sites and legal travel. It persists at larger budgets. For example, realise it by a directed path with edge fees summing to at most $k$, ending in a permitted set. A site excluded as a start can have no legs. In the unit meshes opening is free in **movement**, and all sites are eligible. The first theorem allows free planning and postprocessing. It does not pay for arbitrary predicates as machine instructions.

Use the [existing reader](../../../lean/CRT/Algebraic/Observation/RealReader.lean), a well-founded tree which stops with a number or branches on an exact reply. Restart at an installed start for each acquisition. On each realised log, repetitions included, require at most $b$ reads and at most $r$ **in total** for the legs. No free en-route observations. No shared cache across requests. Each reader can depend on its query, and every legal field must meet both caps and the error guarantee on that same run.

### Can adaptive stopping help?

Run the reader on zero. If the log is empty, two arbitrarily far apart constants give identical outputs. Otherwise let $c$ be the smallest distance from the query to a sample in that finite log. Consider the two fields

```math
g_\pm(y)=\pm\max\{c-d(x,y),0\}.
```

Both satisfy the promise by the triangle inequality. Both vanish along the zero log. Reader replay follows the same branches through the very same stop, so a single output must approximate $c$ and $-c$. Thus $c\le\varepsilon$. The closest leg starts in $S$ and its own reservation is at most the sum, hence at most $r$. This proves `closeRead` and the necessary half of `oneRead`. Conversely perform that one legal leg and return the reply. With $b\ge1$, the exact region served from $s$ is therefore

```math
P_s=\{x:\exists y,\ A_r(s,y)\ \land\ d(x,y)\le\varepsilon\}.
```

This argument uses individual reachability without assuming that a collection of individually legal reads fits one run. It also extends on paper to other trace rules if each actual acquisition is individually realisable under the caps and every such singleton is permitted. A coupled history, forced observations, free anchors or a narrower field class needs its own justification. In [grounded energy recovery](grounded-recovery.md) there can be a gain from conditioning on several samples together. The two cones need not satisfy an energy budget.

For nonempty finite requests on finite $X$, positive read allowance and a nonempty reachable set $`T=\{y:\exists s\in S,\ A_r(s,y)\}`$, `radius` gives an attained minimum worst error

```math
\max_{x\in Q}\min_{y\in T} d(x,y).
```

A nearest endpoint exists and one can choose the least natural reservation reaching it. With no read or no reachable sample even one request defeats every finite error. Empty demands cost zero starts. At zero movement only $A_0$ is available. At zero error one must reach the query up to zero distance. On infinite sets use the existential patch test directly. A distance infimum need not be achieved.

### How many starts, and can we reuse them?

`install` identifies the entire feasible tail in $m$ with covers of $Q$ by the $P_s$, hence identifies their minima whenever finite. `relax` keeps the same witnesses as caps increase. Optimal placements need not nest. On a path with three vertices and no movement, the middle alone is optimal at tolerance one, either end alone works at tolerance two. A stronger conflict occurs on six consecutive vertices numbered 1 to 6. At radius one only 2 and 5 together can cover six sites with two balls. At radius three 3 or 4 alone works, neither in that pair.

`count` tests any $n$ named requests. If each patch gives its covered tests distinct local numbers from a set of size $w$, assign each test one owner and its local number. This injects into $S$ times the slots, so $n\le mw$. A packing with no pair in a common patch has $w=1$. For a cutoff family the precise uniform test at fixed caps is boundedness of the least patch count over **all** cutoffs. Unbounded ratios $n/w$ obstruct even unrelated choices at successive cutoffs. Compatible prefixes and one executable selection rule require construction.

In the special case of zero movement, self access and one fixed metric on a nested union, a finite net of the union works at the same radius on all sufficiently large cutoffs by including its finitely many centres. Conversely, uniform size $m$ at radius $a$ excludes $m+1$ points separated by more than $2a$, since they occur together eventually. Greedily taking separated points then gives a $2a$-net. Thus bounds at **every** positive radius amount here to total boundedness. One tolerance alone does not suffice (use an infinite discrete space of diameter one). Total boundedness gives compact completion, and compactness of the original metric space also requires completeness. None of these conclusions follows from finite truncations alone.

## How do budgets travel?

For `transfer`, lift each new request to an old request, send old starts and old sampling sites to new ones by possibly different maps, and verify two implications.

* Each legal old leg under $r$ gives a legal new leg under $r'$ between the corresponding images.
* If a sample lies within $\varepsilon$ of the lift, its image lies within $\varepsilon'$ of the actual request.

Image the installation, lift the request, select the corresponding leg and read afresh. The new service uses at most $m$ starts and one read. We need no identification of the old and new field values. Reverse comparisons give the converse budget inequalities when their own hypotheses hold. For instance, a smaller target minimum at given caps contradicts a source lower bound only if it can be brought back within those source caps.

On a connected undirected unit graph with every site readable and graph distance as $d$, let $e$ be an integer error cap and $R=r+e$. `Graph.patch` concatenates the paid walk with the reverse of a short walk from query to sample. Conversely split a path of length at most $R$ after at most $r$ moves, staying at its end if it ended early. Hence `Graph.budget` uses ordinary balls of radius $R$. With a directed edge from 0 to 1 alone, starting at 1 cannot give exact service at 0 even with one move and undirected variation distance one between them. General patches remain valid.

If a map simulates each edge in at most $c$ steps and each target is within $a$ of its lifted image, `Graph.compare` sends $(r,e)$ to $(cr,a+ce)$. Stretch controls both segments, rounding only the approximation. These are existence bounds. Neither computing the lift nor running the simulation is automatically cheap.

## Where do the two meshes disagree?

Take levels $0\le j\le N$, with $h_j=2^{-j}$. Include a layer of cells between heights or radii $h_j/2$ and $h_j$. Use the closures for adjacency and one representative per cell. If assigning arbitrary interior points on ties, take the coarser level and the smaller column or sector. The service queries below are the representatives themselves.

* **Strip.** In the unit width strip divide layer $j$ into $2^j$ equal columns. Site $(j,i)$ has centre $((i+1/2)h_j,3h_j/4)$. Link successive columns without wrapping. The parent has column $\lfloor i/2\rfloor$ one row up.
* **Rings.** In the punctured unit disk divide each annulus into $q=C+1$ equal angular sectors. Use radius $3h_j/4$ at the angular midpoint. Take radial neighbours at the same angle and consecutive sectors cyclically, including last to first. Use $q=4$ for the comparison.

Edges go both ways, a stationary step is harmless, and there is no step out of the truncated mesh. A parent chain from level $N$ to level zero costs exactly $N$ steps since one edge changes level by at most one. Its physical length is less than one by the parent calculation below.

### Do the steps measure smooth length?

Here is a paper comparison uniform in $N$. Measure strip curves by integrating $ds/y$ and ring curves by $ds/\rho$, with Euclidean arclength $ds$, height $y$ and radius $\rho$. The first density is the hyperbolic half-plane metric. The second gives the flat cylinder with line element squared $d(\log\rho)^2+d\theta^2$ and angle taken modulo a full turn. These are boundary-distance densities in the full upper half-plane and punctured plane respectively. Do **not** insert the sides or artificial cutoff as further singular boundaries.

Write $G$ for graph distance, $L$ for smooth ambient distance between representatives, and $I$ for the infimum of smooth lengths inside the closed truncation. On the strip a horizontal edge has length $4/3$. For a parent move go vertically then horizontally at the parent height, spending $\log 2+1/3$. On the rings radial edges cost $\log 2$ and lateral arcs at most $2\pi/q$. Thus $L\le I\le 2\pi G$. Integration of absolute change in log height or log radius also forces $N\log 2$ between the extreme layers.

For the reverse strip estimate take any ambient rectifiable connecting curve of finite weighted length $\ell$. Split it into at most $1+2\ell/\log 2$ pieces of length at most $(\log 2)/2$. Within each piece heights differ by a factor at most $\sqrt 2$. Project each endpoint to the band containing its height, clamping indices to $[0,N]$, and take its column after clamping the horizontal coordinate to $[0,1]$. Consecutive assigned levels differ by at most one. Ascend the finer endpoint to the coarser level $j$. If the piece stays at heights at most one, its maximum height is at most $\sqrt 2 h_j$ (also true below the cutoff). Horizontal change is at most this maximum times the weighted length, less than one column. Clamping cannot increase it, and the dyadic parent has the corresponding coarse column. Even allowing ties, two lateral moves suffice. If the curve rises above one, both assigned levels are zero. Joining the pieces yields $G\le 3(1+2L/\log 2)$ by taking the infimum. This allows shortcuts outside the truncation. On rings, moving radially then around the shorter arc in the graph gives $G\le L/\log 2+\lfloor q/2\rfloor$.

Each cell also lies a bounded weighted distance from its representative by the same vertical and horizontal or radial and angular paths. The comparisons concern coarse distance, with constants for fixed sector count. Neither mesh contains the limiting set. These estimates do not identify geodesics, equate physical and weighted completions, or assign curvature from refinement alone.

### How many finest cells can one start serve?

Let $M$ be the least installation at the chosen caps, with one or more reads. For the strip put $J=\max(N-R,0)$. Then

```math
\max(1,2^{N-R-1})\le M\le 2^{J+1}-1.
```

Install every row through $J$. Each other query has an ancestor there within $R$ moves. For necessity measure left edges in finest widths. Starting at a finest cell, a step moves the left edge by at most the current width and at most doubles that width. So even a path using sideways shortcuts moves it by at most $2^R-1$ in $R$ steps. Reverse a serving path to apply this estimate at its fine end. Relative to a given start, the finest columns have distinct slots after shifting the signed offset by $2^R$, all below $2\cdot 2^R$. Now apply `count` to the $2^N$ finest queries. We never bound the whole ball by a degree estimate.

For the rings test one ray with $N+1$ sites. A ball of radius $R$ projects into at most $2R+1$ consecutive levels, regardless of the seam. Conversely install all sectors at each multiple of $R+1$, rounding the query depth down and keeping its sector. Thus

```math
\max\left(1,\frac{N+1}{2R+1}\right)\le M
\le q\left(1+\left\lfloor\frac{N}{R+1}\right\rfloor\right).
```

The right side is at most $3q$ times the left. The block count is at most $1+N/(R+1)$ and $N/(R+1)\le 2(N+1)/(2R+1)$.

Both bounds include $N=0$, $R=0$ and $R\ge N$. In particular a fixed $m>0$ requires $r\ge N-e-1-\log_2 m$ on the strip and $r\ge ((N+1)/m-1)/2-e$ on the rings, rounded up and clipped at zero. For sufficient travel on the strip choose the deepest affordable prefix, on rings choose blocks fitting the available whole sets of sectors. Even a single ring start works at $R=N+\lfloor q/2\rfloor$. Neither mesh permits fixed $m,r,e$ for all cutoffs. The difference is exponential versus linear growth at fixed radius.

For rings `Ring.change` transports **any** service from cutoff $N$ to $M'$ by clipping the level in both directions and retaining the sector. Each edge maps to a step or wait. A target goes at most $\max(M'-N,0)$ steps to its round trip. Thus travel stays the same and error increases by at most this amount. Restricting to a shallower cutoff loses nothing. The block rule itself extends by adding new starts as needed.

## What if we change just one contract?

**Keep the mesh and price.** Promise Lipschitz variation in ambient Euclidean distance. A strip child differs from its parent by half a child width horizontally and three quarters vertically. The squared length is $13h_j^2/16$. A ring child differs by $3h_j/4$ on its ray. Both give the hypothesis of `shallow`. Choose depth $H$ with $2^{-H}\le\varepsilon$ for any positive tolerance. Install levels through $\min(H,N)$. Read a shallow request directly. Otherwise read its level $H$ ancestor, at zero travel. The triangle law and halving give distance at most $2^{-H}-2^{-j}$ for depth $j>H$. This costs at most $2^{H+1}-1$ or $q(H+1)$ starts. Old starts and choices persist, even when the cutoff first crosses $H$. With indices one can discard $j-H$ low column bits or keep the angle. The size of the original input can grow. This construction bounds installation, travel and reads without assuming constant bit time.

At exact accuracy the representatives are distinct. In either promise, with self access alone, every site must be installed. In the infinite physical mesh centres can approach a missing boundary point, whereas distinct graph sites are separated by at least one step. Bounded physical extent does not settle the computational question.

**Keep graph variation.** Allow a direct jump to a named sampling site at movement price $L$. Below $L$ all reachable sets are unchanged. From $L$ on one start and one read suffice for exact service. `jumpThreshold` includes the possibility that ordinary movement already suffices below the jump tariff. The new instruction assumes its address is available.

**Keep direction.** In the [open diagonal shift](moving-frame.md), take all sites with smaller coordinate zero as starts in a square of side $N+1$. A legal forward step to a destination comes from its specified predecessor. Depth, the smaller coordinate, increases by at most one, and the far corner has depth $N$. Tracing predecessors back and then following those edges forward gives real paths from the boundary. For any separating gauge `corner` proves exact service precisely at $r\ge N$ with positive read cap. This is an independent field on the sites. If the value is copied along the shift instead, computing and reading the responsible source can suffice. Planning backwards does not confer a reverse access right. Arrival deadlines, unavailable future values or shared state require recording their constraints in the sites and protocol before applying this reasoning.

## What does it cost to choose?

Suppose a padded binary message of $D$ bits must choose one start before movement. Every later read restarts there. The query remains available for planning. No side channel such as timing identifies the port. `binary` says that with free encoding, on a nonempty domain with all sites requested and at least one read, this works exactly when $2^D$ starts suffice. The decoder image covers by `oneRead`. Conversely number a covering installation and use one serving port per query. Unused words may alias ports. Hence an explicit tighter installation cap $m$ gives the effective bound $\min(m,2^D)$. `fullAddress` recovers the entire site count for exact graph service without movement. Padding also covers bounded-depth binary trees with a start fixed at each leaf. This is a bound on the alphabet. It does not make arbitrary tests free in an implementation.

### A charged program on the rings

Supply the pair $(j,i)$ in words. Fix public $N,q,r,e,D$, precompute $R+1$, and provision $K=q(1+\lfloor N/(R+1)\rfloor)$ ports. Use $2^D\ge K$. The following is the operation contract for `Ring.charged`.

| Stage | Action | Work |
| --- | --- | ---: |
| Pack | Compute $n=q\lfloor j/(R+1)\rfloor+i$ | 3 |
| Transfer | Emit $D$ low bits by extraction and shift, send each, reconstruct by doubling and adding from the high end | $5D$ |
| Unpack | Divide by $q$, multiply quotient by $R+1$, clip at $N$, take remainder for the sector | 4 |
| Open | Activate that provisioned port | 1 |
| Plan | From start depth $s$ compute $t=\min(r,j-s)$ | 2 |
| Walk | Make $t$ inward increments in the same sector | $t$ |
| Answer | Read that site once and return the exact reply | 2 |

All sent keys fit, so reconstruction is exact. The start is in the installed block and clipping is inactive. Only generated packets are used. A malformed word need not designate a provisioned port. At the end $j-s-t\le e$. `increments` and `arrive` relate the cursor to successive edges and to the selected sample. `execute` checks the reader. The existing event observer counts the recorded bits and the very same number of increments. Its total is $12+5D+t\le 12+5D+r$. This prices the specified algorithms and actions, including loop control in the tariff for each bit and hop. It is neither a compiler trace nor a bound on the cost of computing an exact real.

For four sectors, if **any** binary service with width $D$ works then $N+1\le 2^D(2R+1)$. Since $2R+1\le 2(R+1)$, the number of blocks is at most $2^{D+1}$. `overhead` therefore fits this program into $D+3$ bits with the same movement and error. It may require up to eight times the original alphabet size in physical ports. It need not fit an independently tighter port cap. This decides the width to additive constant, even allowing unlimited free encoder computation for the competitor. For $N=10$, $r=e=1$, four sectors give $K=16$ and four bits suffice. At the same caps on the strip $16\cdot 2\cdot 2^2<2^{10}$. No placement can work.

### What is shared?

One address record and activation per block-sector pair costs $K$ records and $K$ provisioning actions at unit installation price. Generate in order by stepping through multiples of $R+1$ and the sectors, using linear word work. The rule and public parameters occupy a constant number of words apart from these real entry points. A buffered packet needs $D$ bits plus counters and the arithmetic workspace. Use words large enough for inputs and intermediate arithmetic, for example enough to represent $2^D+(N+2)(q+1)(R+2)$. Query level and sector themselves need $\lceil\log_2(N+1)\rceil$ and $\lceil\log_2 q\rceil$ bits in separate fixed fields. Division, multiplication and random port activation are named unit actions. The rule is uniform, word precision can grow. Threshold access to a radius could require a separate search over bands and exact tie decisions. With arbitrary physical inputs near boundaries even fixed numerical precision may fail. Direct word addressing could bypass the serial channel entirely.

For a first-hit dispatcher give the same packed key and the same packet, posts and evaluator to both implementations. Scan numeric port labels for equality before opening instead of indexing the selected port directly. Even if the labels are implicit, at one per equality this adds $n+1$ tests, up to $K$ since the last key occurs. This compares two implementations, without asserting optimal arithmetic work. For repeated fresh requests provision once and sum the service invoices. A sweep of all sites still pays for each reply. A shared traversal reusing samples, or a requirement to glue choices into one history, changes the admissible traces.

## Can I use the decision directly?

The client imports the charged module alone. The first example excludes all strip installations at these caps. The second selects an actual ring reader and bounds its observed work.

```lean
import CRT.Algebraic.Observation.RingCharge

open Incidence.Access

example :
    Feasible (Ring.graph 10 3).gauge (travel Ring.Edge) Set.univ 16 1 1 1 ∧
    ¬Feasible (Strip.graph 10).gauge (travel Strip.Edge) Set.univ 16 1 1 1 :=
  Ring.contrast 10 1 1 16 (by decide) (by decide)

example (x : Ring.Cell 10 3) :
    let bits := Ring.send 4 (Ring.pack 2 x)
    let s := Ring.unpack 10 3 2 (Ring.receive bits)
    Works (Ring.graph 10 3).gauge (travel Ring.Edge) {s} 1 1 1 x (Ring.serve 1 x s) ∧
    (Ring.actions bits (Ring.steps 1 s x)).foldl Ring.meter.observe 0 ≤ 33 := by
  exact (Ring.charged 4 1 1 (by decide) x).2.2
```

## What is classical, and what remains open?

The cones are the familiar extremal functions of Lipschitz extension (McShane and Whitney). Zero-data indistinguishability belongs to optimal recovery and information-based complexity (see Novak, *Deterministic and Stochastic Error Bounds in Numerical Analysis*). With common undirected distance we encounter metric covering, packing and discrete facility location with $k$ centres (compare Gonzalez on minimising maximum intercluster distance). The proof here uses neither a greedy approximation ratio nor an optimal placement algorithm. A general directed patch need not be a ball of the kind counted by Mathlib's metric covering numbers.

Metric mesh design (Loseille and Alauzet on continuous mesh frameworks) motivates measuring steps in local units. Gehring and Palka's quasihyperbolic metric motivates the boundary integrals. Neither comparison supplies an access protocol. The contribution here is the connection from CRT's adaptive traces to the two geometries, transfer of actual caps, contrasting all-placement estimates and a charged selector with a converse. These are background comparisons, without a priority claim.

For [transport and repair](transport.md), affordable sites can help generate candidates for an observation menu. One still needs the common admissible inputs, legal route pairs and their shared prefixes, permitted probes and continuations, and the joint cost of obtaining and comparing the two answers. A single affordable read need not witness a loop defect. Changing representation must preserve those comparisons before their projected ranks can be transported. Nested affordable experiments alone give no probability law for [stopped innovations](stopped-risk.md) or price for random bits.
