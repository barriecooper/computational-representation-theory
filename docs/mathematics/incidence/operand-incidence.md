# Which features of an operand graph depend on rank?

[Commission](https://github.com/barriecooper/computational-representation-theory/issues/302#issuecomment-7769042459) · [Representation questions](https://github.com/barriecooper/computational-representation-theory/issues/302#issuecomment-7732306988) · [Lean statements](../../../lean/statements/incidence.md#ordered-operand-dags-and-unfolding-counts)

The same computation can have two different termination certificates. Forgetting the certificate preserves every output-rooted path, including the choice between two uses of a shared operand. Choosing when to evaluate an independent gate can still change peak storage. These statements concern different choices over the same incidence.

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

For arbitrary vertices a supplied ranking still proves well-foundedness. On the naturals, giving $n$ the operand $n+1$ is acyclic with infinite descent. Reversing those edges gives well-founded dependencies of unbounded depth. These separating examples are paper observations.

## Six vertices and two schedules

[Checked example](../../../lean/CRT/Examples/Representations/Unfolding/SixVertices.lean). Take $u=x+y$, $v=u^2$, $w=v+u$, $d=xy$ with outputs $(w,u)$. The labels record syntax. No ring identities are needed.

| Vertex | x | y | u | v | w | d |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Serial rank | 0 | 1 | 2 | 3 | 4 | 5 |
| Layer | 0 | 0 | 1 | 2 | 3 | 1 |
| Output paths | 4 | 4 | 4 | 1 | 1 | 0 |

The four paths at $u$ come from one root, one direct use in $w$ and two ports in $v$. Thus four stored gates yield three reachable gates and six unfolded gate occurrences. The full forest has eight leaf occurrences and two roots. CRT's existing `UnfoldCopy` identifies the four copies of each input. The comparison sends a full path through `restorePath` then `copyOfPath`. On gates `gateCopyEquiv` preserves each copy, while `leafCopyEquiv` retains just reachability. This description of the composite is a paper comparison.

For a once-only execution including dead code, $x,y$ come first in either order. Then $d$ can occupy any of four positions around the chain $u,v,w$. This gives eight orders by inspection. The checked `schedules` theorem tests two. Allocate one slot per value, including inputs, before releasing dead values. Retain outputs until the end and other values while a future consumer needs them. There is no overwrite, recomputation or cost for reading a repeated port. The [existing observer](../../../lean/CRT/Execution/Observers/EventResources.lean) records peak three for $x,y,d,u,v,w$ and five for $x,y,u,v,w,d$. In the latter, both inputs remain needed at the allocation of $w$, alongside $u,v$. Both finish with two retained outputs. These peaks describe this policy only.

## Which geometry survives folding?

[OperandGraph](../../../lean/CRT/Algebraic/Affine/OperandGraph.lean) maps ordered ports to the existing directed multigraph and binary endpoint [Diagram](../../../lean/CRT/Foundations/Presentations/Syntax.lean). A supplied binary marking partitions the edge occurrences. With finite vertices this is definitionally the diagram of the existing graph presentation. This view differs from the gate presentation, where one occurrence relates the result and all operands together.

In the full forest each consumer path $p$ contributes a copy of every incoming edge $e$. For a potential $z$ on stored vertices, pull back by forgetting paths. Every copy has the same endpoint difference, so `fold_energy` gives
$$
Q_{\rm forest}(z\circ\pi)=\sum_{e=(v,i)}\left(\sum_{p\in P(v)} w_{e,p}\right)(z_v-z_{\mathrm{operand}(v,i)})^2.
$$
This holds for arbitrary real weights and supplied finite enumerations. Unit weights give the consumer multiplicity per port, zero on unused edges. The projection can miss unused vertices. Identifying only the leaves also preserves this value on pulled-back potentials by endpoint substitution. Aggregating conductances is distinct from charging once per stored gate.

For the example the rows of the stored incidence matrix act by $u-x,u-y,v-u,v-u,w-v,w-u,d-x,d-y$. In contrast the reachable semantic residuals over the reals differentiate to $δu-δx-δy,δv-2uδu,δw-δv-δu$. This paper calculation depends on labels and a base point. A positive residual metric detects the linearized kernel. Neither the graph identity nor this calculation establishes integrability, semantic descent or a complexity bound.

## Migration boundary

All former constructors, evaluation paths and imports of the old syntax remain available. New results compare the same vertex type by equality of rooted ports. Transport under renaming, a constructive reachability algorithm and a comparison of gate assignments under relabelling remain separate work. A future migration could move consumers of paths first and keep ranked recursion at execution boundaries. The current adapter duplicates the path constructors to preserve the old inductive API. No general category of folds or feedback operator is assumed. Cyclic diagrams still admit [relational interpretations](feedback.md) without implying solutions, uniqueness or terminating execution.
