# Finite presentations, representation spaces and gluing

[Topic overview](README.md) · [Computations and their observations](../../research/programme.md#computations-and-their-observations)

When two diagrams share an interface, which pairs of states give a state of the glued diagram? Fix a signature and a semantic model. Gluing identifies wires and occurrences, so a pair of assignments must agree on the interface. For the finite presentations below, that agreement also suffices.

The [checked incidence statements](../../../lean/statements/incidence.md#concrete-pushouts-and-assignment-gluing) cover concrete finite incidence, type-valued assignments and weighted gluing. The broader categorical formulation and feedback discussion are paper arguments. The choices of syntax, morphisms and cost are specific to this account.

## Presentations and maps

Fix a finite many-sorted relational signature. Each constraint label $r$ has a finite ordered list of port sorts $s(r,1),\ldots,s(r,k_r)$, possibly empty. A presentation $G$ has finite vertex sets $V_s(G)$, finite occurrence sets $E_r(G)$, and functions $p_{r,i}:E_r(G)\to V_{s(r,i)}(G)$. Different ports may name the same vertex. Different occurrences may have identical labels and port tuples. A map is a function in each sort and label commuting with every port function. Maps can identify vertices or occurrences. A constant can be imposed by a unary constraint interpreted by a chosen point, or supplied as a boundary vertex whose value is fixed by pulling back along a chosen point. With a fixed finite signature the unary-label option names only a fixed finite collection of constants.

Let $I$ have an object for each vertex sort and occurrence label, and one arrow from label to sort per port, with parallel arrows retained. Then the syntax is the category of finite-set-valued covariant functors on $I$. Finite colimits are computed componentwise. Indeed, for each incidence arrow the colimit injections induce its new port function by the universal property of the component colimit. Compatible maps out of the component colimits then commute with these port functions because the original maps did. Thus the initial presentation is empty, coproduct is disjoint union, and a pushout is the componentwise disjoint union modulo the pairs identified by the interface maps. Inclusions here mean componentwise injections.

The category admits cycles. Even the one-label directed-edge example shows why the DAG restriction needs separate hypotheses. Take an interface with two isolated vertices $u,v$. One factor adds $u\to v$ and the other adds $v\to u$. Both factors are DAGs and both legs are inclusions, yet their pushout has a directed cycle.

## Representation and finite colimits

Take a locally small finitely complete category $C$. A model $X$ assigns an object $X_s$ to each sort and an object $R_r$ with port maps $R_r\to X_{s(r,i)}$ to each label. It therefore gives a functor $I\to C$. When the combined port map $R_r\to \prod_i X_{s(r,i)}$ is monic, it describes a relation. In general points of $R_r$ supply witnesses, even when their port values coincide.

Define $\mathrm{Rep}_X(G)$ as the limit of one copy of $X_s$ per vertex and of $R_r$ per occurrence, with the port arrows prescribed by $G$. Equivalently, take the equaliser of the two maps from the product of all vertex and occurrence objects to the product of the sort objects over all occurrence ports. One map reads each vertex and the other reads each occurrence's port. Empty products are terminal. For each test object $T$, a map $T\to \mathrm{Rep}_X(G)$ is a family of maps $T\to X_s$ and $T\to R_r$ satisfying the incidence equations. This gives the natural model-functor description

```math
 C(T,\mathrm{Rep}_X(G)) \cong \mathrm{Nat}(G,C(T,X(-))).
```

In sets, taking $T=1$ gives ordinary presentation-to-model maps. With monic relations only the vertex values need to be specified, subject to satisfaction, since their occurrence witnesses are unique when they exist. Arbitrary witnesses for duplicate occurrences remain independently specifiable. For example, a unary label interpreted by the map from a two-element set to a singleton gives four assignments to two duplicate occurrences on one vertex, and two assignments after merging them.

**Proposition.** Restriction defines a functor $\mathrm{Rep}_X:\mathrm{Pres}^{op}\to C$ carrying finite colimits to limits.

**Proof.** A map $G\to H$ reindexes both families of assignments for $H$. Port preservation makes the restricted assignments satisfy the equations for $G$. Identity and composition follow from reindexing, or from uniqueness in the limit. For a pushout $P=G_1\amalg_H G_2$, a pair of $T$-assignments is compatible precisely when its restrictions to $H$ agree on vertices and occurrences. The pushout of sets at each component gives a unique glued family. Every port equation holds on that family's image from either factor, and every glued occurrence comes from a factor. Conversely any assignment on $P$ restricts to a compatible pair. This bijection is natural in $T$, so the restriction maps exhibit

```math
 \mathrm{Rep}_X(P) \cong \mathrm{Rep}_X(G_1) \times_{\mathrm{Rep}_X(H)} \mathrm{Rep}_X(G_2).
```

More generally, compatible assignments along a finite diagram are exactly natural transformations out of its colimit into $C(T,X(-))$, by the colimit universal property in set-valued diagrams. Representability gives the stated comparison isomorphism for every finite diagram. ∎

In particular the empty presentation represents the terminal object, disjoint union gives product, and identifying vertices or occurrences by a coequaliser gives an equaliser. An occurrence with a repeated port imposes the same vertex value at each repetition. Identifying two occurrences with common ports imposes equality of their witnesses. With monic relations that equality is automatic, so merging duplicate occurrences can preserve semantics while changing stored cost.

## Boundaries and feedback

Use finite sort-indexed vertex sets as boundaries, embedded by the functor $L$ giving them empty occurrence sets. This is left adjoint to forgetting the occurrences, since a map from $L(A)$ is exactly a sortwise vertex map. A presentation with boundary is a cospan $L(A)\to G\leftarrow L(B)$. Its representation is a span from $X_A$ to $X_B$ with apex $\mathrm{Rep}_X(G)$, where $X_A$ is the product of the sort objects indexed by $A$. Both legs restrict assignments to boundary values. Sequential composition is pushout along the common boundary and gives the span obtained by pullback of the restriction maps. The identity cospan on $L(A)$ gives the identity span on $X_A$. Disjoint union corresponds to products of spans.

These comparisons respect associativity and units. Each iterated pushout describes the same compatible maps out of the chain, and each iterated pullback describes the same compatible assignments into the chain. The canonical comparisons are uniquely determined by their injections or projections, so either route through a coherence diagram gives the same comparison. In particular there is a functor on isomorphism classes of such cospans and spans, preserving parallel composition up to the canonical product isomorphisms.

For feedback along a boundary $L(D)$, coequalise its two maps into $G$. The representation is the equaliser of the two restrictions to $X_D$. This expresses simultaneous relational constraints, including equality of fed-back values. Selecting a fixed point or assigning a time evolution takes additional semantics. For example, feedback through Boolean negation gives no solution, whereas feedback through the identity admits both Boolean values.

## Stored cost under gluing

Fix finite nonnegative weights $a_s,b_r$ on vertex sorts and occurrence labels. Set $c(G)=\sum_s a_s|V_s(G)|+\sum_r b_r|E_r(G)|$.

**Proposition.** For inclusions $G_1\leftarrow H\to G_2$,

```math
 c(G_1\amalg_H G_2)=c(G_1)+c(G_2)-c(H).
```

The Lean formula also holds when just the right leg is injective on vertices and occurrences. [Checked one-leg formula](../../../lean/CRT/Foundations/Presentations/Cost.lean#L143)

For arbitrary maps in the same fixed signature the pushout cost is at most $c(G_1)+c(G_2)$.

**Proof.** For inclusions the identified pairs in each component are disjoint, one pair per interface element. Each identification removes one element of that component. For arbitrary maps the pushout component is a quotient of the disjoint union and can only lose elements. Summing with the fixed nonnegative weights gives both assertions. ∎

With explicit finite lists, dense vertex and occurrence IDs (or references already indexed into those lists), a fixed finite signature and arrays encoding both interface maps, construct the pushout by union–find on the disjoint union, merging each pair supplied by the interface, then rewriting the ports to the new representatives. With $N$ the number of records and map entries, this takes $O(N\alpha(N))$ word operations using path compression and union by rank, plus linear scans and output writing. Dense IDs can be stored in $O(\log(N+2))$ bits. Resolving arbitrary external IDs requires separate lookup or indexing costs. The count $c$ omits interface-map encoding and may assign zero weight to many records. It does not measure that algorithm's runtime.

This cost is for stored syntax. A reachable-cost convention requires output choices and a reachability rule. For arithmetic circuits, gate and leaf costs, literal descriptions and uniform construction of a family require separate accounting. Arbitrary complex constants can be interpreted mathematically here. An effective semantics requires specified scalar encodings and operations, including an equality policy. Chosen analytic branches also require descriptions and domains. Existence, exact construction, approximation and verification each have separate resource questions.

**Counterexamples.** With a positively weighted unary constraint interpreted by the identity map $X\to X$, attach $n$ copies of this occurrence to a single boundary vertex. The span is isomorphic over its boundaries to that of the bare vertex for every $n$. The stored cost grows linearly. The same phenomenon for gates is obtained by chaining deterministic identity gates between input and output. Thus a quotient by semantic isomorphism can erase arbitrary padding cost.

For a fixed Boolean model take one ternary relation for each of the eight clause sign patterns, with tuples satisfying that signed clause. Use the variables as vertices and add one occurrence per clause. Glue the clause pieces incrementally along the sets of variables they mention, adding previously unseen variables separately. Equivalently, form a single pushout of the disjoint clause pieces and the discrete variable set, with interface the disjoint union of the clause ports. This construction uses linear incidence and map records in the number of variables and clauses, and the resulting representation is the satisfying assignment set. Its nonemptiness is NP-complete by direct reduction from 3SAT and polynomial-time checking of an assignment. Cheap syntactic gluing gives no polynomial-time decision guarantee unless P = NP. Unit-cost record counts here allow variable IDs of logarithmic bit length.

For comparison, given a tree decomposition of the primal graph of width $w$ and a fixed finite domain of size $q$, assign each constraint to a bag containing its scope. Such a bag exists because the scope forms a clique and the connected bag subtrees for its variables intersect pairwise, hence have a common node. Process bags from the leaves, retaining assignments satisfying the local constraints and matching an extendible child assignment on each separator. Projecting child tables to separators and indexing those projections yields a running time polynomial in the input and decomposition sizes times $q^{w+1}$. Correctness follows by induction: distinct child subtrees share variables only through the parent bag, by the connectedness axiom. The relevant width is that of the constraint scopes. Even the Boolean instance above has a two-layer orientation from variable nodes to constraint nodes, so acyclicity of that orientation provides no comparable width bound.

## Running examples

- **Arithmetic DAG.** For a commutative ring $k$, work in affine $k$-schemes, using copies of the affine line for scalar vertices and graphs of addition, subtraction and multiplication for gates. The fixed signature names finitely many constants by unary point constraints. For other fixed scalars, use a scalar boundary and pull back along the specified point, accounting separately for the scalar encodings and specialization. Each gate has one designated output port, and the circuit also designates its observable output vertices. With only gate constraints and the stated scalar conditions, suppose every vertex is an input, a prescribed constant or the output of exactly one gate, with these classes disjoint and the gate dependency graph acyclic. On each test scheme a topological ordering uniquely determines all gate outputs and witnesses from the input maps. Thus the input projection is an isomorphism and the output projection is the tuple of evaluated polynomials. A gate using one input twice, such as $u\mapsto u^2$, is represented by repeated ports.
- **Square root.** Over $\mathbb C$, take the subobject $y^2=x$ of the affine plane and project to $x$. The fibre has two distinct points for $x\ne 0$ and a single underlying point at zero, with scheme fibre $\mathop{\mathrm{Spec}}(\mathbb C[y]/(y^2))$. The Boolean and arithmetic examples alone would miss this distinction between geometric points and generalised assignments.
- **Logarithm and EML.** In sets, the constraint $\exp(z)=x$ has possible lifts $z$ differing by $2\pi i$ and none for $x=0$. On $`\mathbb C^*`$, local holomorphic logarithms exist, while a global one would have derivative $1/x$, whose integral around the unit circle is $2\pi i$ despite the zero integral of a global derivative around that circle. Adding the output $\exp(z)$ therefore recovers the global observable $x$ from local lifts. For EML use the ternary relation $y=\exp(\exp(x)-z)$. With inputs $x,y$ and output $z$, its solutions are $z=\exp(x)-\ell$ for logarithms $\ell$ of $y\ne 0$. This example uses point sets and local holomorphic branches. A category of analytic manifolds alone need not admit all the incidence limits. See the [evidence index](../../evidence/README.md) for the scope of upstream certified EML results.

## Scope for review

The propositions fix occurrence-preserving maps and a fixed model. Substitution, weighted morphisms, cost-sensitive equivalence, and conditions for DAG-preserving gluing remain open design choices. Observable equivalence and extension require a domain and a notion of section. The [follow-on note](folding-and-sections.md) treats coherent folding, section transport, fibred extension and bounded gluing in an explicit admissible class. See the [focused literature audit](../../evidence/README.md#foundational-literature-audit).
