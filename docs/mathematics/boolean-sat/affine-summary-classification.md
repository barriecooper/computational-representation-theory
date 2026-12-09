# Classification of graph-difference boundary relations

Fix the ordered boundary slots `Fin k`. The graph may use any finite vertex set, and the boundary map may repeat vertices. A relation is the set of Boolean boundary assignments that extend to a solution of all labelled edge differences. [Issue #161](https://github.com/barriecooper/computational-representation-theory/issues/161)

## Canonical graph summaries

Every successful normalized table admits independent root bits. Two slots have a constant XOR over its members exactly when they share a root. The constant is the XOR of their stored offsets. Different roots admit witnesses for both parities. Thus the relation determines the partition and within-block relative labels. Choosing the least slot in each block as root, with offset zero, fixes the actual record. The empty relation has the unique canonical value `none`. At zero slots the successful table instead admits the unique empty assignment.

The existing summarizer returns canonical tables and gives equal records under edge permutations. The existing decoder accepts normalized tables with alternate roots. Applying `canonicalize` preserves membership, fixes canonical tables and is idempotent. Equal relations therefore yield the same encoded canonical table. Stars on the boundary vertices realize each canonical successful table as binary affine equations. A contradictory self-loop on one vertex realizes the empty relation, with that vertex hidden at zero slots. Realizability here ranges over arbitrary finite graphs and boundary maps. [Lean canonical proofs](../../../lean/CRT/SAT/Affine/Canonical.lean) · [Existing codec](affine-boundary-summaries.md)

The canonical table retains the boundary relation, its component partition and relative labels, and the dimension of a nonempty relation, which is the number of represented components. It forgets the hidden graph, edge order, extension witnesses and construction cost. Record equality establishes equality of boundary behavior. Comparisons of witnesses and costs require their own maps and hypotheses.

## Exact count and bit bounds

`relationEquiv` gives a bijection between actual graph boundary relations and optional canonical tables. For each idempotent root map with roots at most their slots, there is one free relative bit at each nonroot slot. If the associated partition has `c` blocks, this contributes `2^(k-c)` relations. The total is `1 + Σπ 2^(k-c(π))`, with the sum formalized over canonical root maps. The executable sum over root lists gives `2, 2, 4, 12, 50` for `k = 0, 1, 2, 3, 4`. At one slot the two relations are empty and unconstrained.

For a fixed length `b`, any code with exact membership for the whole graph family must distinguish its relations, so the count is at most `2^b`. At `k = m + m`, independently attaching each right-half slot to one of the left-half roots gives the checked lower bound `m^m ≤ 2^b`. The existing successful encoding uses exactly `1 + k * (indexWidth k + 1)` bits, and rejection uses one bit. Padding to the successful length for an exact fixed-length representation gives the matching order `Θ(k log k)` along even sizes. This comparison concerns worst-case representation lengths for exact membership. The unrestricted Boolean family has `2^(2^k)` relations and requires at least `2^k` bits under the corresponding fixed-length hypothesis. [Lean family and bit bounds](../../../lean/CRT/Algebraic/Affine/Family.lean) · [Unrestricted theorem](bounded-interface-sat.md)

## Affine expressivity and composition

With Boolean slots identified with the two-element field, every graph relation is empty or a translate of a linear subspace. Graph equations preserve simultaneous complement, which excludes ternary even parity. Four-slot even parity is itself linear and preserves complement, but every distinct pair takes both relative parities. A graph table for it would therefore have only singleton components and accept every assignment. Four-slot even parity excludes an assignment of odd weight.

The affine class including the empty relation is closed under intersection, preimage under linear identifications, and existential image under linear projection. This gives the coset-level counterpart of the existing graph summary composition and projection laws. Issue #163 supplies an effective dense row representation with projection, composition and back substitution, and calibrates its field and operation counts. [Effective affine rows](affine-row-calibration.md) [Lean affine comparison](../../../lean/CRT/SAT/Affine/Results/Expressivity.lean) · [Graph composition and incidence semantics](affine-boundary-summaries.md)

[Executable controls](../../../lean/CRT/Controls/SAT/Affine/Classification.lean) cover encoded edge permutations, accepted alternate roots and their canonicalization, aliases, empty and rejected boundaries, parity and the small count sequence.
