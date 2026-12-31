# Which features of an operand graph depend on rank?

[Issue #310](https://github.com/barriecooper/computational-representation-theory/issues/310) · [Original commission](https://github.com/barriecooper/computational-representation-theory/issues/302#issuecomment-7769042459) · [Representation questions](https://github.com/barriecooper/computational-representation-theory/issues/302#issuecomment-7732306988) · [Lean statements](../../../lean/statements/incidence.md#ordered-operand-dags-and-unfolding-counts)

The same computation can have two different termination certificates. Forgetting the certificate preserves every output-rooted path, including the choice between two uses of a shared operand. Choosing when to evaluate an independent gate can still change peak storage. These statements concern different choices over the same incidence.

## What comes before ports?

The [directed multigraph](../../../lean/CRT/Foundations/DAG/Graph.lean) has independent vertex and edge universes. Its entire data are two maps $s,t:E→V$. There are no finiteness, decidability or termination fields. The historical name `Incidence.AffineGraph.Graph` remains available. The foundation module needs no field or graph operator.

[Maps and orderings](../../../lean/CRT/Foundations/DAG/Multigraph.lean) separate three choices.

* A map commutes with both endpoints. An isomorphism is invertible on both types. A vertex bijection alone can collapse two parallel uses. Edge predicates pull back along the edge map, with values pulled back along the vertex map.
* A boundary is a map $B→V$ for any index type. An output-rooted walk remembers its boundary occurrence and each individual edge. Its inductive construction makes each walk finite even when there are infinitely many choices.
* An ordering chooses a finite ordinal equivalent to each incoming edge fibre. The sigma of those ordinals recovers the edge type by an isomorphism, including loops and parallel edges. A one-vertex bouquet indexed by the naturals has no such ordering. Conversely [ordering_ports and walkEquiv](../../../lean/CRT/Foundations/DAG/Walks.lean) recover the native ports and compare ordered paths to walks in the endpoint graph.

The existing [Diagram](../../../lean/CRT/Foundations/Presentations/Syntax.lean) supports arbitrary vertex and occurrence types over a signature with finite sort and label types and fixed finite arities. A binary endpoint encoding can have infinitely many incident occurrences at one vertex. A gate encoding puts the result and ordered operands together in one occurrence. Passing to endpoint incidence alone forgets that grouping and the chosen order. `Presentation` adds finiteness proofs. Execution still needs an appropriate traversal and operations.

## What the comparison keeps

[OperandPorts and RootedPorts](../../../lean/CRT/Foundations/DAG/Intrinsic.lean) specialize incidence to one producing vertex per ordered family of operands. The edge $(v,i)$ goes from operand $i$ to consumer $v$. Its name survives even when endpoints agree with another edge. The dependency relation existentially forgets the port. A root adds an output **index**, so repeated selections remain distinct. A path starts there and extends against edge orientation.

| Construction | Sufficient data and boundary |
| --- | --- |
| Port, finite walk, reachability | Ordered ports, plus ordered outputs for walks. No vertex enumeration, labels, rank or equality test. |
| Finite edge type | Finite vertices suffice since each fibre is a finite ordinal. |
| Finite path types | Finite acyclic incidence suffices by `RootedPorts.finitePath`. One output at a self-loop already has walks of every length. An unreachable cycle need not create any walks. |
| Multiplicity and recurrence | Existing ranked API counts by abstract cardinality. `multiplicity_unique` certifies candidate counts from the local equations. A finite sum uses enumeration. The abstract cardinality does not execute a traversal. |
| Gate counts and costs | `counts_ports` needs agreement of the gate predicate as well as rooted ports. A nullary gate and a leaf have identical arity. Weighted costs additionally require weights transported along the gate correspondence. |
| Fold and descent | [Unfolding](../../../lean/CRT/Representations/Unfolding/Unfolding.lean) uses gate kinds, result ports, ordered operands and finite copy fibres. [Descent](../../../lean/CRT/Representations/Unfolding/Descent.lean) concerns maps and compatible witnesses. A path equivalence alone supplies no model or assignment. |

The old [OperandDAG](../../../lean/CRT/Foundations/DAG/Syntax.lean) bundles a vertex enumeration even though its fields need no traversal. Its rank decreases along operand lookup. The old path finiteness proof instead recurses towards consumers using the complementary rank. The prototype reuses that proof. Its auxiliary section `asRanked` temporarily labels every vertex as a gate and forgets that decoration immediately. Only the path theorem uses this section. Actual gate counts use the original decoration.

For finite vertices, absence of positive closed walks, well-founded dependency and existence of a bounded ranking are equivalent. Strict ancestors of an operand form a proper subset of those of its consumer, witnessed by the operand itself. Counting them gives a rank bounded by the vertex count. The constructor takes a `Fintype` and decidable transitive closure. The existence proof obtains the data classically from `Finite` and classical decisions. An executable caller must supply effective data, including reachability decisions. Concrete indices alone do not choose an evaluation order.

For arbitrary vertices a supplied ranking still proves well-foundedness. On the naturals, giving $n$ the operand $n+1$ is acyclic with infinite descent. Reversing those edges gives well-founded dependencies of unbounded depth. These two examples are checked in [Multigraph](../../../lean/CRT/Foundations/DAG/Multigraph.lean).

[The exact cone criterion](../../../lean/CRT/Foundations/DAG/Cone.lean) on finite vertices says all output path types are finite exactly when no reachable vertex lies on a positive closed walk. A reachable cycle extends any path around it, contradicting maximal length. Conversely the set of strict reachable consumers shrinks on each recursive call towards an output. This proof ignores disconnected cycles.

## Renaming, assignments and evaluation

An [ordered substitution](../../../lean/CRT/Foundations/DAG/Transport.lean) fixes the position of every port and every output. Its vertex map may identify two producers. Forgetting to endpoint maps respects composition. A two-sided inverse gives a renaming, a path equivalence at each vertex and transport of the gate counts when gate predicates agree. This works across vertex types. Repeating an output preserves two indices, and arity zero leaves an empty argument vector. A gate predicate still distinguishes a nullary gate from a leaf.

Decoration assigns labels independently of the termination certificate. A common operation family takes a label, arity and ordered vector of operand values. The simultaneous equations pull back along label-preserving substitutions. Renamings give an equivalence of solution types even with cycles. Well-foundedness gives existence by recursion and uniqueness by induction, hence equality of corresponding values and ordered readouts. In the ranked interface the labels can be the original `OperandNode` values. [PolynomialTransport](../../../lean/CRT/Representations/Sections/PolynomialTransport.lean) checks this comparison against the existing ranked complex polynomial evaluator. Its binary proof rules out the fallback case. Equality at a point does not assert any converse from output agreement to syntactic agreement.

For arbitrary type-valued relations the [full presentation](../../../lean/CRT/Representations/Unfolding/FullForest.lean) first identifies leaf copies, then folds gate occurrences into the reachable presentation. Both maps are surjective on vertices and occurrences and preserve output selections. Pullback in stages equals pullback along the composite. The [descent equivalence](../../../lean/CRT/Representations/Unfolding/Descent.lean) requires agreement of occurrence witnesses as well as vertex values on fold fibres. Thus a mere endpoint map supplies insufficient information for assignment descent.

## Six vertices and two schedules

[Checked example](../../../lean/CRT/Examples/Representations/Unfolding/SixVertices.lean). Take $u=x+y$, $v=u^2$, $w=v+u$, $d=xy$ with outputs $(w,u)$. The labels record syntax. No ring identities are needed.

| Vertex | x | y | u | v | w | d |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Serial rank | 0 | 1 | 2 | 3 | 4 | 5 |
| Layer | 0 | 0 | 1 | 2 | 3 | 1 |
| Output paths | 4 | 4 | 4 | 1 | 1 | 0 |

The four paths at $u$ come from one root, one direct use in $w$ and two ports in $v$. Thus four stored gates yield three reachable gates and six unfolded gate occurrences. The full forest has eight leaf occurrences and two roots. CRT's existing `UnfoldCopy` identifies the four copies of each input. The comparison sends a full path through `restorePath` then `copyOfPath`. On gates `gateCopyEquiv` preserves each copy, while `leafCopyEquiv` retains just reachability. The checked map is `shareLeaves` on ranked paths.

For a once-only execution including dead code, $x,y$ come first in either order. Then $d$ can occupy any of four positions around the chain $u,v,w$. The checked enumeration gives eight orders. The checked `schedules` theorem tests two. Allocate one slot per value, including inputs, before releasing dead values. Retain outputs until the end and other values while a future consumer needs them. There is no overwrite, recomputation or cost for reading a repeated port. The [existing observer](../../../lean/CRT/Execution/Observers/EventResources.lean) records peak three for $x,y,d,u,v,w$ and five for $x,y,u,v,w,d$. In the latter, both inputs remain needed at the allocation of $w$, alongside $u,v$. Both finish with two retained outputs. These peaks describe this policy only.

## Exact space under a fixed execution policy

Choose a finite work set $S$ containing every output and closed under operands. The [schedule model](../../../lean/CRT/Execution/Observers/Schedule.lean) permits the entire stored graph, the reachable cone or intermediate closed choices. For a pending set $R⊆S$, the live frontier is

```math
L_S(R)=\{u∈S\setminus R: u\text{ is an output or supplies some }v∈R\}.
```

Remove a vertex from $R$ only when all its operands are outside $R$. The prefix is then a dependency ideal. The next live set is contained in the old one plus the newly computed vertex. The observer allocates one slot first, then releases the difference. [Prefix accounting](../../../lean/CRT/Execution/Observers/Frontier.lean) proves the live count after every such pair. The final count is the number of distinct output vertices. Repeated operands cost one slot. The peak is the maximum of $|L_S(R)|+1$ over nonempty suffixes, zero for empty work. It is at most $|S|$ and at least one plus the number of distinct operands of each scheduled vertex.

This is a directed vertex separation calculation restricted to topological orders with additional retention of finished outputs. In pebbling language a vertex is placed once with predecessors present, before clearing unneeded pebbles. Free input access, overwriting, recomputation, multiple values per slot and different output release rules would change the comparison. There is no claim about a minimum across those models.

Three checked algorithms use finite sets and actual equality decisions.

1. `greedy` deletes the least ready vertex using a supplied linear order. The proof uses well-founded dependencies. The algorithm needs no transitive-closure oracle.
2. `orders` branches over all ready vertices. Membership is equivalent to a complete legal schedule. `optimal` gives attainment on nonempty search results. `Renaming.costs_eq` preserves **all** attainable peaks under transported work sets.
3. `fits` tests a budget by retaining each feasible pending set once at every layer. The same remaining set fixes all subsequent charges. `fits_minimum` proves agreement with the exhaustive minimum, and `fits_all_iff` decides acyclicity on all finite vertices with the full storage budget. Each layer has at most $2^{|S|}$ distinct sets. This bound excludes the work of constructing unions and testing membership. [The optimizer](../../../lean/CRT/Execution/Observers/Optimize.lean) tests budgets from zero through $|S|$ and reconstructs a witness by recomputing suffix feasibility. `optimize_observed` verifies its returned cost against the existing observer for closed work. An empty search reports no legal order. Closure is a caller obligation for physical execution, since an omitted operand otherwise appears to be already computed.

[Checked controls](../../../lean/CRT/Examples/Representations/Unfolding/ScheduleChecks.lean) distinguish three cases.

| Work | All vertices | Reachable only |
| --- | --- | --- |
| Shared square | Attainable peaks 3, 4, 5 | Peak 3 |
| Dead ternary gate and repeated input output | Peak 4 | Peak 1 |
| Disconnected self-loop and one observed leaf | No schedule | Peak 1 |

The optimizer returns $x,y,d,u,v,w$ on the shared square. The least-ready rule gives peak five. The [timing probe](../../evidence/operand-schedules.md) separates interpreter measurements from these Lean theorems.

## Which geometry survives folding?

[OperandGraph](../../../lean/CRT/Algebraic/Affine/OperandGraph.lean) maps ordered ports to the existing directed multigraph and binary endpoint [Diagram](../../../lean/CRT/Foundations/Presentations/Syntax.lean). A supplied binary marking partitions the edge occurrences. With finite vertices this is definitionally the diagram of the existing graph presentation. This view differs from the gate presentation, where one occurrence relates the result and all operands together.

In the full forest each consumer path $p$ contributes a copy of every incoming edge $e$. For a potential $z$ on stored vertices, pull back by forgetting paths. Every copy has the same endpoint difference, so `fold_energy` gives

```math
Q_{\rm forest}(z\circ\pi)=\sum_{e=(v,i)}\left(\sum_{p\in P(v)} w_{e,p}\right)(z_v-z_{\mathrm{operand}(v,i)})^2.
```

This holds for arbitrary real weights and supplied finite enumerations. Unit weights give the consumer multiplicity per port, zero on unused edges. The projection can miss unused vertices. Identifying only the leaves also preserves this value on pulled-back potentials by endpoint substitution. Aggregating conductances is distinct from charging once per stored gate.

For arbitrary incidence maps [FoldCompression](../../../lean/CRT/Algebraic/Affine/FoldCompression.lean) sums both vertex masses and edge conductances over fibres using the existing `pushMass`. Here $T$ pulls a coarse potential back to the fine vertices. Endpoint compatibility gives $B_f T=T_E B_c$, where $B$ takes endpoint differences and $T_E$ pulls back edge signals. The bilinear identity follows even with zero or signed edge weights.

For strictly positive fine masses, the mass adjoint $`T^*`$ averages over each vertex fibre, with zero on empty fibres. The checked operator identity is

```math
L_c=T^* L_f T.
```

An unused coarse vertex gets zero mass and a zero row by the explicit zero-division convention of the real-valued implementation. The coarse pairing can be degenerate there. On the image of the fold each block has positive mass. For a given $y$, equality $L_f Ty=T L_c y$ holds exactly when $L_f Ty$ is itself a pullback. A checked counterexample identifies an isolated vertex with the source of a unit edge. The endpoint difference is shared under pullback, while the isolated copy feels zero force. Even a surjection with positive weights can therefore fail to intertwine.

Rayleigh quotients agree on pulled-back potentials of positive squared mass. A supplied Poincaré bound on the fine mean-zero space restricts to the coarse mean-zero space. This is conditional. For instance, extra disconnected positive-mass components can prevent a positive bound after removing only global constants. No spectral ordering of arbitrary unrelated graphs follows.

### Gate residuals

The stored endpoint differences are $u-x,u-y,v-u,v-u,w-v,w-u,d-x,d-y$. The [semantic calculation](../../../lean/CRT/Algebraic/Deformation/SharedResidual.lean) instead uses the reachable equations $u=x+y$, $v=ku^2$, $w=v+u$. For the original coefficient $k=1$ the linearized residuals are

```math
δu-δx-δy,\qquad δv-2uδu,\qquad δw-δv-δu.
```

The formal derivative is checked by dual numbers at the specified base values. Varying the product coefficient adds $-u^2δk$ in the middle row while incidence stays fixed. The concrete expanded system has four separate copies of $x,y,u$, one each for the two product ports, the direct addend and the second output. On copied base points and directions its Jacobian is the row duplication of the shared Jacobian. Summing row weights therefore preserves the entire residual bilinear form. At a compatible base point with positive weights, vanishing penalty on copied directions is equivalent to membership in the shared linearized kernel.

This calculation explicitly indexes the four uses. [Generic scalar rows](semantic-descent.md) now cover arbitrary ordered polynomial gate systems and weighted repair. A general compiler from arbitrary labelled path presentations to these residual matrices remains open. Linearized compatibility alone does not imply integrability at singular points. Real positivity has no automatic counterpart over finite fields.

## Cycles and finite time

[Graph windows](../../../lean/CRT/Representations/Feedback/GraphWindows.lean) delay **every** edge by one tick. The time coordinate proves acyclicity of the window even over infinite spatial incidence. For $n$ transitions there are $n+1$ banks and a specified initial assignment. The checked trajectory equivalence keeps all transition predicates, and a stationary assignment gives a constant solution starting from its own bank. Separately, `Slice.initialEquiv` restricts the existing typed feedback equivalence to a fixed initial bank, including occurrence witnesses. Instantaneous constraints, state transitions and stationary assignments have different semantics. Neither existence nor uniqueness is automatic. Finite windows over infinite vertex types supply no convergence theorem or finite enumeration.

## Migration boundary

The ranked syntax, existing evaluation paths, operator namespace and assignment APIs remain available. The bare graph definition moved to Foundations. The port graph realization moved out of the real-energy module. Those old imports still expose the definitions. Only the endpoint layer and intrinsic path comparisons are universe-general throughout. The concrete real graph operators and explicit residual banks use small types. Signature universes, finite presentations, effective enumeration, decidable equality and the order used for tie breaking should be introduced where needed.

A next comparison could transport arbitrary relational gate models with changing signatures or certify a compiler from labelled incidence to residual operators. The [recomputation search](semantic-descent.md#which-histories-can-be-forgotten) uses available values and permits charged replay. No general feedback trace, runtime lower bound or identification of geometric mass with storage slots is assumed.
