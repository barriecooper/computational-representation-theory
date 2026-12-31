# Which repairs and executions survive a forest fold?

[Issue #314](https://github.com/barriecooper/computational-representation-theory/issues/314) · [Semantic descent](semantic-descent.md) · [Two-product classification](two-product-jets.md) · [Evidence and timings](../../evidence/2026-12-16-forest-jets.md)

A stored multiplication can have several output-rooted paths. The full forest uses one vertex per path. The intermediate representation shares leaves. The final fold also identifies gate copies, landing on the covered vertices. The same fold transports equations, admissible changes and executions under different hypotheses.

## Eliminate first, then compare

[ForestResponse](../../../lean/CRT/Algebraic/Deformation/ForestResponse.lean) builds ordered, decorated ports from the copy families and actual vertex functions of [FullForest](../../../lean/CRT/Representations/Unfolding/FullForest.lean). The stored rank decreases along operands in every copy family. Arity, repeated ports, labels and ordered outputs are preserved. The final projection is onto the reachable part. No surjectivity onto dead work is presumed.

Over a commutative ring let $T$ be the internal Jacobian of state minus gate value, $B$ the input and parameter columns, and $O$ ordered readout. Well-foundedness makes $T$ invertible. The eliminated external derivative is

$$
H=-OT^{-1}B.
$$

`read_pull` commutes with copying both external banks, up to the output index cast. `forest_response` gives the composite with the original output indices. Tying by a linear map $S$ restricts the image to $\mathop{\mathrm{im}}\nolimits(HS)$. The induced map of output quotients kills exactly the classes represented by $\mathop{\mathrm{im}}\nolimits H$. Invertible internal response does not imply surjectivity at the boundary.

### Higher coefficients

[HigherResponse](../../../lean/CRT/Algebraic/Deformation/HigherResponse.lean) compares polynomial arcs $a$ and $a+t^ne$ for $n>0$. The gate evaluation difference factors as $t^n q(t)$ with $q(0)$ the derivative at $a(0)$ applied to $e$. Induction on multivariate polynomials constructs the factor without cancellation or division. Hence earlier residual coefficients are unchanged and the new coefficient is $r_n+Je$, where $r_n$ was the old coefficient. Given lower-order solutions and allowed corrections $e=Su$, lifting is equivalent to $-r_n\in\mathop{\mathrm{im}}\nolimits(JS)$. For $a=z+td$ at a compatible base and tangent, this gives the quadratic obstruction without dividing by two.

[BoundaryLifts](../../../lean/CRT/Algebraic/Deformation/BoundaryLifts.lean) eliminates the internal correction at every order. For requested output **increment** $y$ and external constraint $S$, the criterion becomes

$$
y+OT^{-1}r_n\in\mathop{\mathrm{im}}\nolimits(HS).
$$

`demand_pull` and `tied_iff` preserve this test on a copied arc with copied external corrections. Untying can only enlarge the image. The recursion tests the next coefficient given a chosen history. It neither chooses compatible solutions across all orders nor proves convergence. Analytic EML would require a local domain, fixed logarithm branches avoiding singularities, compatible analytic derivatives and separate control of continuation.

[SquareLifts](../../../lean/CRT/Examples/Representations/Unfolding/SquareLifts.lean) checks both failure modes. At zero input and unit gain the first-order output vanishes, but a nonzero leading input $d$ over a domain forces output coefficient $d^2$ at order two even with free second-order inputs and gains. For two singular feedback components $x=x+x^2+b$, the same leading parameter zero allows arbitrary leading states. Independent second parameters cancel each negative square. A tied parameter works exactly when the squares agree. Here only the second parameters are tied, so the first states need not descend.

The [budget comparison](repair-budget.md#three-actual-banks) uses the eliminated gain response with two different label maps on fixed slots. These are parameter policies. No decorated fold is inferred from the labels.

## Quantitative loss

Use positive finite real row weights. Copying a coarse forcing by $j$ sums weights over its fibres on the coarse side. Let $J$ be the fine response, $L$ the tied response in fine coordinates and $\mathop{\mathrm{im}}\nolimits L\subseteq\mathop{\mathrm{im}}\nolimits J$. Let $r$ be the residual after optimal tied repair. [RepairGain](../../../lean/CRT/Algebraic/Deformation/RepairGain.lean) projects $r$ to a unique response $d$ in the fine image. It lies perpendicular to the tied image. The new residual is $r-d$ and

```math
\|r\|_w^2-\|r-d\|_w^2=\|d\|_w^2.
```

Thus one forcing gains nothing exactly when $r$ annihilates every fine response. With covered rows and compatible copying, uniform equality is equivalent to weighted averaging of the fine image into the coarse image. [GainBound](../../../lean/CRT/Algebraic/Deformation/GainBound.lean) proves this via `average_range_iff`. Empty fibres have zero aggregate weight and must be removed before treating the coarse pairing as positive definite.

For $c\ge0$, improvement is at most $`c\|r\|_w^2`$ exactly when every fine response $v$ perpendicular to the tied image satisfies

```math
|\langle v,r\rangle_w|^2\le c\|v\|_w^2\|r\|_w^2.
```

The reverse implication tests $v=d$. This squared correlation formulation includes zero vectors. Independently choose positive direction masses $m$. If $`\|Jx\|_w\ge\sigma\|x\|_m`$ on the mass-orthogonal complement of the kernel for $\sigma>0$, a minimum-energy lift of $d$ has squared norm at most $`\|r\|_w^2/\sigma^2`$. No uniform gap across witnesses is assumed.

[SquareForest](../../../lean/CRT/Examples/Representations/Unfolding/SquareForest.lean) computes the response of $m$ copies of $kx^2$ as $`x^2\,dk_j+2kx\,dx`$. At unit input and fixed input direction zero, independent gains give the identity, tied gains the diagonal. For one output they coincide. With two outputs, target $(1,0)$ and weights $a,b>0$, choose the tied gain $a/(a+b)$. The checked gain removes exactly $ab/(a+b)$. [ArithmeticBridge](../../../lean/CRT/Examples/Representations/Unfolding/ArithmeticBridge.lean) also identifies the unit gain request with the sampled square in [SlotEnergy](../../../lean/CRT/Algebraic/Deformation/Results/SlotEnergy.lean). That redundant-product example has a different parameter bank and minimum direction energy $|a^{-1}|^2$ for nonzero readout coefficient $a$.

## One arithmetic witness under three storage policies

[NestedSquare](../../../lean/CRT/Examples/Representations/Unfolding/NestedSquare.lean) computes $(x^2,x^4)$. Vary the inner multiplication gain independently between roots but tie the two inner copies under the outer product. The resulting pair is $(x^2 u_0,2x^4 u_1)$. Tied gains require $u_0=u_1$. The images coincide exactly when $2x^4=0$, including characteristic two. Over the complex numbers `gain_slot` realizes the tied direction by changing one actual input coefficient. `every_witness` proves that moving the readouts of **any** minimum implementation already absorbs all split gain requests, simultaneously for all inputs. This is why a marked gain-image gap does not by itself prove a product lower bound.

| Representation | Optimal (computations, peak slots) | Certificate |
| --- | --- | --- |
| Full paths | (10, 4) | [TowerReplay](../../../lean/CRT/Examples/Representations/Unfolding/TowerReplay.lean) |
| Shared leaves only | (6, 3) or (5, 4) | [SharedLeaves](../../../lean/CRT/Examples/Representations/Unfolding/SharedLeaves.lean) |
| Shared gates and leaves | (3, 2) | [TowerReplay](../../../lean/CRT/Examples/Representations/Unfolding/TowerReplay.lean) |

The numbered full and intermediate substitutions are bijective onto the corresponding occurrence ports. The full lower bound uses the paid dependency footprint and the impossibility of holding both inner children under budget three. With one shared input, allocating the outer product at budget three requires exactly its two operands beforehand, leaving neither the first output nor the shared input live. The input must be paid for again. The fully shared plan computes the source and two gates once each. Product complexity counts only the two gates.

## Replay and simulation

[ReplayTransport](../../../lean/CRT/Execution/Observers/ReplayTransport.lean) compares grouped release with separate free deletion of any nonoutput subset. Start empty, charge every fresh computation including inputs, require all operands, allocate before release, retain available outputs and specify the exact final set. The conversion preserves work and feasibility at the given peak budget. With an initial nonempty store a leading deletion may matter. For a fixed suffix, work adds and peak takes the maximum. Histories ending at the same available set can still differ in accumulated costs.

For pebbling bounds on a supplied plan, start with [ReplayBounds](../../../lean/CRT/Execution/Observers/ReplayBounds.lean). A repeated input needs only one parent slot. Even if the parent is prepaid and discarded immediately, allocating its child still needs a second slot. [Check this example and the exact hypotheses](../../../lean/statements/incidence.md#work-and-storage-for-replay).

[ReplaySearch](../../../lean/CRT/Execution/Observers/ReplaySearch.lean) stores one shortest plan per available set. Each round scans the table but expands only new states, enumerating deletion subsets for feasible allocations. It stops on success, saturation or the finite cutoff. `table_size` identifies the number of stored keys with the reachable-state count. [ReplayFrontier](../../../lean/CRT/Examples/Representations/Unfolding/ReplayFrontier.lean) separately proves the six-vertex frontier $(7,3),(6,4)$ by a remaining-work lower bound, and both costs $n+1$ for a join of $n$ sources with duplicate output. A minimum-work result at a fixed storage bound need not minimize peak among ties.

Projection skips computations whose image is present. If every deletion retains coarse outputs, `skip` spends no extra slots. Otherwise [StickyProjection](../../../lean/CRT/Execution/Observers/StickyProjection.lean) keeps outputs after their last fine copy dies, adding at most the number of distinct coarse outputs and no work. Conversely, [FibreCost](../../../lean/CRT/Execution/Observers/FibreCost.lean) computes each selected fibre as a batch. Work sums fibre sizes over computations and the peak bound counts the union of fibres before each release. Closed fine work and the prescribed image work set are required. The largest fibre size bounds both multiplicative overheads.

[FoldPrices](../../../lean/CRT/Examples/Representations/Unfolding/FoldPrices.lean) checks projected work and sufficient peak. The optimal full plan gives $(5,3)$ under complete folding and $(7,3)$ under leaf sharing. A full plan retaining extra representatives spends six slots but projects to $(3,2)$ and $(5,4)$ respectively. Lifting the fully shared plan in whole batches takes ten computations with a nine-slot bound. This bound exceeds the optimal four. [ReplayValues](../../../lean/CRT/Execution/Observers/ReplayValues.lean) proves agreement of valid executions with deterministic solutions, independent of stale cells. The syntactic costs alone say nothing about side effects or nondeterministic witness choices.
