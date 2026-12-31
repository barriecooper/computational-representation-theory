# What survives identifying two uses?

[Issue #312](https://github.com/barriecooper/computational-representation-theory/issues/312) · [Operand incidence](operand-incidence.md) · [Evidence](../../evidence/2026-12-16-semantic-descent.md)

A fold can copy a solution exactly, preserve its quadratic penalty on copied directions and still change both the best repair and the storage needed to execute it. Each comparison fixes different data.

## Changing the diagram

[Descent](../../../lean/CRT/Representations/Morphisms/Descent.lean) starts with unrestricted directed incidence. For a graph map from fine to coarse, pull the coarse edge relation back along the edge map. If both maps are onto, a fine realization descends uniquely exactly when values agree on vertex fibres and chosen witnesses agree on edge fibres. The proof factors each function and tests each equation on a preimage. Two parallel edges can carry different witnesses even when their endpoints agree. Existence of some witness per edge loses that information.

An ordered substitution additionally fixes arities, each operand position and each output occurrence. Forgetting gives a graph map. A decorated map also preserves labels. Assignment pullback reverses composition, including for boundary states with an external input and a possibly repeated selection of outputs. A change of value carrier instead acts forwards under the operation compatibility of `interpret`. A renaming has an inverse. A forest fold can identify occurrences and miss dead vertices. Restrict to covered data before using surjective descent.

[Diagram syntax](../../../lean/CRT/Foundations/Presentations/Syntax.lean) records occurrences and interfaces. Parallel and serial assembly describe how to build diagrams. Fixing a diagram and interpreting its operations, solving its constraints and observing a boundary are further choices. The [presentation descent theorem](../../../lean/CRT/Representations/Unfolding/Descent.lean) already gives factorization for its kernel pair. The new realization result gives a fibre criterion for pulled relations. It makes no categorical coequalizer claim for arbitrary nonlinear models.

## Residuals and the boundary target

[Actual forest folds](forest-repair.md) extend this calculation to tied external banks, successive orders, repair bounds and replay frontiers.

[PortJet](../../../lean/CRT/Algebraic/Deformation/PortJet.lean) works over a commutative ring. At vertex $v$ let $a_v,b_v$ be external input and label parameter. Write $s(v,i)$ for operand $i$. The rule at its label and arity defines

$$
F_v=x_v-p_v(a_v,b_v,(x_{s(v,i)})_i).
$$

Both external arrays are independent per vertex. Global parameters require tying their directions. A nullary rule can read its input. Dual evaluation gives the constant and linear coefficients, and substitution gives the chain rule. Differentiate before tying ports. The [gain row](../../../lean/CRT/Algebraic/Deformation/Feedback.lean) for $kxx$ contributes $`2kx\,dx+x^2\,dk`$ to the gate value, including in characteristic two. Pulling back base and direction commutes with the residual and Jacobian off shell. At a solution the dual solutions form the Jacobian kernel.

Well-founded dependencies give unique nonlinear and linear responses for any fixed external data and residual forcing by recursion over predecessors. No ranking or finite vertex enumeration is required. Write $T$ for the fixed-external internal Jacobian and $O$ for ordered readout. Then $T$ is invertible. The [augmented cokernel](../../../lean/CRT/Algebraic/Deformation/BoundaryResponse.lean) is explicitly the output bank via

$$
[(r,y)]\longmapsto y-OT^{-1}r.
$$

The kernel of this mismatch is the image of $x\mapsto(Tx,Ox)$ and every mismatch occurs with zero forcing. Repeated outputs still count separately in the request space. With prescribed nonzero external directions subtract their row contribution first. Changing the domain to allow free external corrections changes the quotient.

For instantaneous feedback $x=x+x^2+b$ at zero the Jacobian row is $-db$. At fixed parameter, unit forcing is impossible and every internal direction is tangent. Yet the second coefficient at $x=td+t^2e$ is $-d^2$, independently of $e$. Over a domain this excludes any nonzero leading direction. The same wiring admits two fixed points for squaring and none for translation by one over a nontrivial ring. These last two checks are scalar equations.

## Which corrections survive splitting?

For a commuting square $Li=jJ$ with coarse $J$ and fine $L$, [linear arrows](../../../lean/CRT/Representations/Morphisms/Linear.lean) form an additive space of squares with componentwise kernel and cokernel constructions. A class modulo $\mathop{\mathrm{im}}\nolimits i$ represented by $u$ has a tangent representative precisely if $Lu$ lies in $\mathop{\mathrm{im}}\nolimits(jJ)$. For injective $j$ and $Lu=jy$ this is vanishing of $[y]$ in the coarse cokernel. The induced map between residual cokernels is injective exactly when fine solvability of every transported forcing implies coarse solvability.

For [weighted operators](../../../lean/CRT/Algebraic/Deformation/SemanticEnergy.lean) use finite real banks. Now $i,j$ duplicate coordinates. Sum fine masses and row weights over the respective fibres. Bilinear pullback requires only commutation. Positive masses and weights and onto maps give genuine inner products on both sides. Empty fibres would have zero aggregate weight. With mass adjoint $i^*$ given by averaging, the normal operators satisfy

$$
N_J=i^* N_L i,\qquad N_L=M^{-1}L^\top W L.
$$

The fine normal intertwines exactly when it preserves copied directions. Positive weights give $\ker N_L=\ker L$. The graph supplies the vertex map for averaging. Its endpoint differences need not equal the gate rows.

Weighted Euclidean projection supplies a least-squares repair even for singular maps. The excess cost is the squared norm of the response difference. Thus optimal responses are unique and optimal directions can differ by the kernel. [ObstructionRepair](../../../lean/CRT/Algebraic/Deformation/ObstructionRepair.lean) gives the stronger comparison

$$
j^*(\mathop{\mathrm{im}}\nolimits L)\subseteq\mathop{\mathrm{im}}\nolimits J
\iff j((\mathop{\mathrm{im}}\nolimits J)^\perp)\subseteq(\mathop{\mathrm{im}}\nolimits L)^\perp.
$$

Here $j^*$ averages with row weights. Test the forward inclusion against a coarse orthogonal residual. Conversely project each averaged response onto the coarse image and test against its own remainder. The squared norm of the remainder vanishes. This criterion reflects solvability and preserves optimality of every copied repair for copied data. For a difference row on two inputs the tied map vanishes but independent directions attain one. Even exact normal intertwining on the tied line cannot prevent this gain.

## Which histories can be forgotten?

[History and Replay](../../../lean/CRT/Execution/Observers/Recompute.lean) separate two policies. For fixed closed work under once-only execution with immediate release after last use, the remaining set determines suffix legality and incremental events. Prefix events concatenate and total peak takes the maximum of prefix and suffix peaks. Equal pending sets suffice for future decisions. They need not determine past cost.

Replay starts empty. One instruction computes a missing vertex in the allowed set with every operand present, charges one allocation, then deletes any subset except available outputs. Deletions are encoded by an explicit post-state. This groups deletions between computations with the preceding allocation. There is no overwrite, input exemption or free replay. Work counts computations. Success here means ending with exactly the output set. The search may skip dead work. The once-only comparison includes all selected work.

The observer sees exactly the recorded final cardinality and the maximum of incoming peak and successive pre-deletion sizes. Inflationary search retains each reachable available set at most once per round. After at most $2^{|S|}$ rounds it stabilizes by strict growth until equality. Each expansion itself enumerates deletion choices. This is a state bound only. The once-only embedding uses live sets, preserves peak and yields a replay within $|S|$ computations. Projection along a substitution is sound when every image computation is fresh and deletions keep all coarse outputs. Image cardinalities can shrink. The [extended simulation](forest-repair.md#replay-and-simulation) skips live images, keeps coarse outputs with explicit overhead and lifts closed work in batches.

[Strict example](../../../lean/CRT/Examples/Representations/Unfolding/ReplayChecks.lean) uses $0\to1$, $1\to2,3$, $(2,3)\to4$, $(4,0)\to5$. The final join forces source 0 to stay live through both branches under once-only execution. The optimum is four. Replay computes $0,1,2,3,4,0,5$ with successive retained sets

```math
\{0\},\{1\},\{1,2\},\{2,3\},\{4\},\{4,0\},\{5\}.
```

The peak is three. Every vertex is needed. Dead-code elimination cannot explain this separation.

## Consequences for representation fibres

Fix an observation and restrict its witnesses by a resource budget. Descent tests equality of specified data on fibres. Weighted compression tests a linear subspace and an inner product. Continuation equivalence tests all legal suffixes under a policy. Each permits forgetting only after proving that the desired observation factors. The difference row separates tied geometry from independent repair. The replay example changes admissible schedules without changing a single equation. Neither test supplies the other.

For Boolean sharing one still needs a compiler preserving the chosen observation and charging sequential gates. For arithmetic systems, externally shared parameters require a specified diagonal. For EML, analytic branches and domain conditions need their own derivative and lifting theorems. No spectral, Boolean complexity or analytic continuation bound follows here.
