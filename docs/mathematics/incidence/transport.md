# When does the route matter?

Take a connected network of finite-dimensional vector spaces over a field. Each edge carries a reversible linear map. **For any such connection**, the differences made by walking around loops generate a subspace. Removing that subspace gives the finest linear record independent of the route. To keep updating the record, remove its entire forward closure. This is possible precisely when the required readers miss all those differences.

**With prices**, we can say more. Fix a tree and pay separately to correct each remaining edge. Count the scalar channels needed to send a linear correction. At each observation budget, project the edge differences onto what the affordable tests can see. Their ranks add up to the exact repair price. For a named menu of comparisons the first positive sum also tells us when we can buy a witness. The square below demonstrates a delay. None of the general results needs a grid, a binary field or a finite group of loop actions.

[Lean statements and imports](../../../lean/statements/incidence.md#path-independent-messages) · [Replay](../../evidence/README.md#route-comparisons)

Lean checks the walk reduction, linear interval, budget tests, invertible minimum and square. The changes of local coordinates, comparisons of protocols and transfers to other geometries below are paper arguments.

## Which differences must disappear?

Work one component at a time. Use a finite graph, choose coordinates in each fibre and pick actual reference walks from a root to each vertex, stationary at the root. Write $B_i$ for their transports from the root space $V$. For each oriented edge $e:i\to j$ with map $M_e$, form

```math
H_e=B_j^{-1} M_e B_i,\qquad W=\sum_e \mathrm{im}(H_e-I).
```

This is a loop we can execute. With the paths of a spanning tree, tree edges give the identity even when traversed backwards. The other edges are called chords. General references also work for reduction, although they can involve more edges.

Why does the test suffice? Let $q$ kill $W$. Then $qH_e=q$. Substitute $H_e^{-1}x$ to obtain the reverse step. On a walk the reference maps at consecutive endpoints cancel. Thus for any path $p:i\to j$ with transport $P$,

```math
q B_j^{-1} P x = q B_i^{-1} x.
```

In particular any parallel paths agree in the receiving frame. Conversely, compare each reference loop with waiting. This proves equality with the span of **all** loop differences and independence of references at the same root. Even one rational edge acting by doubling can produce infinitely many loop maps. A linear root reader $A$ agrees on all loops exactly when it factors uniquely through $V/W$, by sending the class of $x$ to $Ax$. Readers elsewhere in this contract are $A B_i^{-1}$.

This is the standard coinvariant construction for the loop action. Compare [Mathlib's representation quotient](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Coinvariants.lean#L49-L60), which starts with a monoid representation. Here the walk proof builds the required comparison from edges. Fixed **states** solve $H_e x=x$. Invariant **linear observations** kill $W$ and hence belong to the dual of the coinvariants. There need be no splitting identifying the fixed states with this quotient.

Moving the root along a walk with transport $C$ sends $W$ to $CW$ by going back, looping and returning. Carry allowed inputs $S$ to $CS$, readers to $AC^{-1}$ and updates to $CT_aC^{-1}$. Likewise a change of coordinates $C_i$ at each vertex replaces $M_e$ by $C_j M_e C_i^{-1}$, so intermediate changes cancel and loops are conjugated at the root. Holding the numerical reader or the input set fixed through this operation can change the question. A nonidentity loop can record monodromy around a hole. It alone says nothing about intrinsic metric curvature.

### When reversal is illegal

For any named pair of legal routes with common source and destination, take the image of $P-Q$ in the receiving fibre. Sum only over comparisons the protocol promises. Projection modulo $N$ identifies the two results for all inputs exactly when that image lies in $N$. A zero difference is state equality. A nonzero difference killed by a reader is observational equality. A syntax identifying two composites already requires their interpretations to agree. Testing arbitrary maps on the underlying graph cannot establish that the syntax allows them.

On a restricted input set take the span of the actual differences instead. For example two source coordinates constrained to be equal defeat a test that treats them as independently variable. Correlations between a prefix and later legal actions can even change which reader is demanded on each difference.

## Can we keep computing?

Stack all present observations as a single linear map $A$ with kernel $K$. Updates $T_a$ act on the same space. Allow every finite word $w$, including the empty word, first letter first. Form

```math
K_\infty=\bigcap_w\ker(A T_w),\qquad
D=\sum_w T_w W.
```

The sum contains the empty-word term and is stable by appending letters. Every stable subspace containing $W$ contains the sum, so it equals the least stable hull used in Lean. The intersection is the largest stable subspace inside $K$, by prepending letters. A feasible kernel is exactly a **stable** $N$ with

```math
D\subseteq N\subseteq K_\infty.
```

Indeed on the quotient the update sends $[x]$ to $[T_a x]$ and the reader sends $[x]$ to $Ax$. Well-definedness forces stability and invisibility today. The same conditions suffice. An inclusion of stable kernels gives a unique surjection sending each old class to the new class and commuting with every update. Thus every solution receives a map from $V/D$ and maps onto $V/K_\infty$. The interval is inhabited precisely when $W\subseteq K_\infty$, equivalently $D\subseteq K$. Adding readers can shrink the upper endpoint. Adding updates can also grow the lower one. Once feasible, even inserting arbitrary loop words between updates is safe on this quotient because each loop leaves its class unchanged. This argument requires the updates in the declared common frame.

The [persistent-message algorithm](feedback.md#how-much-must-a-receiver-remember) starts at $K$ and intersects $K$ with all one-step preimages of the previous term. At equality it stops. At most $\dim K$ strict drops are possible. With a finite alphabet this decides feasibility by finite linear algebra. On failure a single comparison, common input and word of length at most $\dim K$ separate the answers. Otherwise retain coordinates of the joint future image, its induced updates and the decoder. The minimum transmitted width is $\dim V-\dim K_\infty$ field elements. This excludes codebooks, local arithmetic and storage. Compare the [one-system observability matrix](https://github.com/python-control/python-control/blob/main/control/statefbk.py) and [finite-horizon heat observations](heat-atlas.md). Here words may switch between several operators.

A fixed output schedule may require fewer directions. A licence allowing only one update need not allow a second, so stability under all words would overcharge it. A finite observation quotient is generally unsafe as reusable state.

## What does a detection cost?

Supply the connection, candidates, update and probe menus and prices. Pick any vector at preparation price $s$ including making it available to both branches. Run both routes, charging every traversal, even on shared segments. Reverse steps cost the same. A stationary route costs zero. Let $o_e$ include preparation and the two route bills. For a common word pay the positive integer step price $c_a$ on **each** branch, then pay twice for the same probe $R_j$ at price $p_j$ and once for comparison at $f$. All charges are natural numbers. Search, local bookkeeping and choosing the input are free. Disagreement on a chosen input need not diagnose a fault on an unknown input. Certifying universal agreement by computing subspaces is separate work.

Intersect the kernels of $R_j T_w$ with $2\sum_{a\in w}c_a+2p_j+f\le b$, counting occurrences. Call this $K_b$, using the whole space for an empty intersection. Splitting at the first letter gives

```math
K_b=\bigcap_{2p_j+f\le b}\ker R_j
\ \cap\!
\bigcap_{2c_a\le b} T_a^{-1}(K_{b-2c_a}).
```

Here inverse image works for singular updates too. This recurrence terminates for finite menus. One plateau can precede a costly new test. If step prices are at most $u$ and probes at most $v$, the finite horizon proves saturation by $2u\dim K+2v+f$. Individual alternatives need not fit together in one purchase or define a probabilistic filtration.

At total cap $B$, set $N_e=V$ if $B<o_e$ and $N_e=K_{B-o_e}$ otherwise. Write $q_e$ for projection modulo $N_e$. Compute

```math
r_e(B)=\mathrm{rank}\big(q_e(P_e-Q_e)\big),\qquad L(B)=\sum_e r_e(B).
```

For directed comparisons this sum is a detection statistic. Its interpretation as an edit price below requires independently editable invertible chords.

A positive rank gives an input whose difference lies outside the intersection. Some jointly affordable word and probe therefore witness it. Conversely any successful trace has nonzero projected difference. Ranks grow weakly since the kernels shrink. Thus the **first detection** is exactly a positive sum at zero, or a positive sum immediately preceded by zero. This also covers never detecting anything. A persistent obstruction with finite overhead eventually appears.

## How many correction channels?

Fix the reference tree, frames, updates and probes. Compare each fundamental loop $H_e$ with waiting. Replace each chord independently by an invertible $G_e$ in these frames, setting reverse transport by inversion. In the original fibre coordinates use $B_jG_eB_i^{-1}$. The tree paths stay fixed. Charge the rank of $H_e-G_e$. A correction sent linearly in $k$ scalar channels and decoded linearly has rank at most $k$. Coordinates on the correction image attain equality. Subtract the decoded correction from the original output. We charge neither computation of the linear maps and inverse, reverse use, setup nor storage.

**The minimum sum of correction widths is precisely $L(B)$.** For one chord suppress the index, and write $N$ for the invisible space. Feasibility means $qG=q$, so $q(H-G)=q(H-I)$ gives the lower bound. For attainment take a common complement $C$ to $N$ and $HN$. To see why this works even over a small field, maximise the dimension of a space disjoint from both. If its sums with both subspaces are proper, some vector is outside both sums. Indeed if two chosen outsiders lie in opposite sums, add them. Adjoining the resulting direction preserves disjointness, a contradiction. Equal dimensions then give both complements.

Invert the restriction of $q$ to $C$ to get a section $s_C$. Set

```math
G=H-s_C q(H-I).
```

Now $qG=q$. If $Gx=0$ then $x\in N$, and $Hx$ belongs to both $HN$ and $C$. Thus $x=0$. Finite dimension makes $G$ invertible. Its correction factors through the projected defect, attaining the bound. The construction handles $N=V$ by leaving the chord alone, and $N=0$ by restoring the identity. Even when $H$ fails to preserve $N$, this argument works. Independent choices add, so a repair allowance $m$ suffices exactly when $L(B)\le m$.

There are two distinct contracts.

* For **all loops against one observation menu**, take the same $N=K_b$ everywhere. Zero overhead in the formula implements this residual convention. Checking all generators suffices for arbitrary loop words by the inverse and composition proof. In tree coordinates the tree identities cost zero. No further update is licensed by this argument.
* For **named comparisons under one total cap**, use the guarded residuals. Different chords can have different $N_e$. This ensures agreement on every purchased generator test. It gives no cheapest-loop theorem. For example, two vertices have a tree edge costing ten and two parallel edges costing one each. Let one cheap map be nontrivial and the others identities. Compare the cheap pair for two instead of paying eleven for the distinguishing fundamental loop. This can beat the named menu even with identical observation charges.

A frozen visible chord makes the independent problem infeasible. A broadcast channel shared by repeated copies with a common input could instead serve all copies once. Neither price optimises over changes to tree edges or shared circuitry. Conjugation cannot turn a nonidentity into identity. Removing a reader or quotienting away state changes the promise.

## A sharp change in intervention

Suppose each nonzero defect has rank one, is invisible to every present probe and is exposed by one cheapest letter followed by a cheapest probe. Then each term jumps from zero to one exactly at $o_e+2c_{\min}+2p_{\min}+f$. A cheaper successful word cannot be empty and cannot pay for its first letter and probe. The single letter attains the bound. Thus the number of thresholds crossed is the exact repair allowance required, even with unequal route prices.

For a concrete control over the two-element field, start at the bottom left of a square. Go right, up, then return along the top and left sides. Only the right side acts by $(x,y)\mapsto(x,y+x)$. An unconditional second-bit toggle would be affine. The fixed line is the second axis and equals the defect line. Its image in the one-dimensional coinvariant quotient is zero. Reading the first coordinate hides the discrepancy until a swap. A swap reveals it for $(1,0)$ and misses it for inputs with $x=0$. Hence the persistent interval is empty. In particular the first-coordinate kernel at a budget allowing only present observation is unstable.

At unit preparation and traversal, swap price two, read price three and comparison one, the first purchase costs $1+4+4+6+1=16$. At 15 no correction is needed. At 16 restore the right edge to identity for one channel. A supplied joint test priced at two in place of both reads and comparison gives 11. This changes the interface.

To separate observation repair from full repair, take $m$ independently charged chords acting by the same shear on **two** disjoint pairs of coordinates. Swap only in the first pair and read only its first coordinate. Before the threshold no edit is required. At a common threshold one witness detects a discrepancy, but every chord must change. Correcting just the first pair costs $m$, exactly optimal by the single visible direction per chord. Restoring the state costs $2m$ since the two image directions are independent. This block extension is a paper deduction with a [finite replay](transport-check.py). Lean checks the general theorem, rank-one step and square.

## Where can we transfer the test?

A [space-time dependency](moving-frame.md) may permit only causal paths. For legal linear composites use receiving differences directly. To transfer a numerical budget one still needs to derive which routes a cover can implement, what is reused, and how communication, addressing and deadlines pay for the experiment. Reversing a dependency can be illegal, and editing a composite can change other routes. Rectangle prices for a shift do not supply independent chord edits. Nor does stability under this update alphabet imply closure under all diagram compositions and tensor products.
