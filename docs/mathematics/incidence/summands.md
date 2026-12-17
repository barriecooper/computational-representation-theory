# Counting summands and separating repairs

How many copies of a [four-register diamond](diamond-quiver-invariants.md) occur in a larger diagram? Solving for maps into the diagram can overcount. Solve in **both directions**, compose the maps and take a matrix rank. This works without decomposing the input. For a [common-section problem](common-sections.md) one needs more information. Chosen inclusions and projections give independent correction equations for every ordered pair of endpoint summands.

[Checked statements](../../../lean/statements/incidence.md#summands-and-ordered-repairs) · [Evidence and limits](../../evidence/2026-12-17-summands.md)

[Reconstruction by probes](probe-reconstruction.md) derives brick evaluation from a balanced sum, makes the count functorial modulo the radical and tests tied corrections in the ordered coordinates.

## Read a diamond from arrow equations

Write $D_a$ for the actual diamond at input one. Its arrows $0\to1$, $0\to2$, $1\to3$, $2\to3$ have weights $1,1,1,-a$. Keep this labeled quiver fixed. For any finite-dimensional representation $X$ of it, take bases $f_j:D_a\to X$ and $g_i:X\to D_a$ of the two intertwiner spaces. For example the first system has one vector $f_{j,v}(1)$ per vertex and equations
$X_e f_{j,s(e)}=f_{j,t(e)}(D_a)_e$.
The reverse system uses covectors. Then

$$
m_a(X)=\mathop{\mathrm{rank}}\nolimits\big[g_{i,0}(f_{j,0}(1))\big]_{ij}.
$$

Every composite acts by the same scalar at all four vertices, so vertex zero suffices. The result counts direct summands isomorphic to $D_a$, even at $a=0$ and in the presence of arbitrary other summands. For instance $D_a\oplus D_b\oplus D_a$ gives two when $a\ne b$. The three unit arrows force the vertex scalars to agree. The fourth equation kills that common value between distinct parameters. These are **bricks** (scalar endomorphisms). The subrepresentation supported at the sink shows why they need not be simple in the ambient category.

The checked comparison sends a diagram to the total space of vertex vectors with all vertex projections and each arrow extended by zero. Commutation with the projectors forces a map to act vertexwise. Testing an extended arrow on vectors supported at its source gives its square. Conversely the squares give all commutations, with composition computed vertexwise. This works for arbitrary finite vertex sets, including cycles. Fixed path relations restrict objects and leave these Hom equations unchanged. The argument about relations is a paper consequence of restriction to a full subcategory. Dropping the vertex projections could allow mixing even between isolated vertices.

## Why the rank counts copies

Work over $\mathbb C$ with a fixed indexed family of operators and all simultaneous intertwiners. Only the vector space dimension must be finite. Linear sums and invariant direct summands stay in this category. Prescribed dimensions, program shapes and resource budgets require separate closure checks.

1. **Split.** The image and kernel of an intertwining idempotent are complementary invariant spaces. Conversely projection along an invariant complement intertwines. A nonzero object is indecomposable exactly when its only such idempotents are zero and one. Splitting by dimension descent gives a finite resolution of the identity, empty for zero.
2. **Take the residue.** For an indecomposable $W$, Fitting gives complementary kernel and image of a sufficiently high power of each endomorphism. A singular one must therefore be nilpotent. Subtract an eigenvalue from $u$ to obtain a singular map. Nilpotent trace vanishes, so the eigenvalue is $\rho(u)=\mathop{\mathrm{tr}}\nolimits(u)/\dim W$. This functional vanishes precisely on the nonunits. Multiplying $u-\rho(u)1$ on the left still gives a singular map. Linearity now gives multiplicativity. The commutant is local and $\rho$ identifies its Jacobson quotient with $\mathbb C$.
3. **Pair.** Send $f:W\to X$ to the functional $g\mapsto\rho(gf)$. Its kernel consists exactly of maps with no left inverse. Indeed, a nonzero value makes $gf$ invertible in the commutant, giving a left inverse. Membership in the kernel is equivalent to requiring that every $1-gf$ is invertible, the categorical radical test. Thus the rank measures the dimension of the quotient of $\mathop{\mathrm{Hom}}\nolimits(W,X)$ by this radical.
4. **Count.** In any indecomposable decomposition, a nonzero pairing through one summand makes $W$ a retract of it, hence isomorphic to it. Identify each matching summand with $W$. Projection onto these copies followed by $\rho$ gives independent scalar coordinates, since the inclusions realize the coordinate vectors. Multiplicativity and the resolution of identity give exactly the same kernel as the whole pairing. This proves the count and equality of the multisets of isomorphism classes. Matching coordinates depend on choices. The count survives any intertwining isomorphism.

**Extract a retract.** Select independent columns and a scalar left inverse of their pairing matrix. Combining rows gives maps $r_i$ with $\rho(r_i f_j)=\delta_{ij}$. At step $k$ put $p=(r_k f_k)^{-1}r_k$. Update every row by

$$
r_i\longleftarrow r_i+(\delta_{ik}1-r_i f_k)p .
$$

The added coefficient has zero residue, so duality survives. The pivot fixes column $k$ exactly and kills previously fixed columns. At termination $r_i f_j=\delta_{ij}1$ gives an actual retract with the supplied columns. This is a constructive mathematical procedure with **noncomputable** Lean witnesses. It tests a supplied candidate and does not discover all types.

## Where evaluation is canonical

For a finite family of pairwise Hom-orthogonal bricks $W_t$, evaluation is an equivariant natural isomorphism on their additive closure,

$$
\bigoplus_t W_t\otimes_{\mathbb C}\mathop{\mathrm{Hom}}\nolimits(W_t,X)
  \longrightarrow X,\qquad w\otimes f\longmapsto f(w).
$$

A presentation of the identity as a sum of maps through the bricks gives an inverse. Cross terms vanish and same-type scalars balance across the tensor. The forward map needs no choice of basis or decomposition. This applies to repeated actual diamonds indexed by distinct parameters and, by Schur's lemma, to finite split semisimple sums. The latter specialization uses the stated brick hypotheses.

For the shift $(x,y)\mapsto(0,x)$ the line with zero operator includes as the second coordinate, and projection to the first gives another copy as quotient. The middle term is indecomposable with a nonscalar endomorphism. Every reverse composite on the line is zero. There is one socle line, two line composition factors and zero line summands. In particular, replacing Hom by its radical quotient cannot generally define evaluation on actual vectors. The inclusion and zero define the same class and evaluate differently.

**Paper interpretation of the [clarification](https://github.com/barriecooper/computational-representation-theory/issues/328#issuecomment-7801834259).** In the additive radical quotient, indecomposable types become orthogonal with scalar endomorphisms. For a Hom-finite, idempotent-complete additive complex-linear category with a small skeleton, the matrix description yields finite-support multiplicity spaces there. Both structure maps of the shear vanish in that quotient. Exactness need not survive. A natural projector selecting the line upstairs would already contradict naturality on its inclusion. Reconstruction upstairs must retain the arrows between types. In a coend formulation, impose $ga\otimes w=g\otimes a(w)$ for every intertwiner $a$. On an indecomposable target this reduces a generator to the identity tensored with its value. Finite sums then give reconstruction. No general quotient-category or coend theorem is formalized here.

## Ordered repairs for a marked extension

Fix $0\to N\to E\to Q\to0$ with the compatible actions of [CommonSection](common-sections.md#one-correction-for-the-family). Choose invariant decompositions of $N$ and $Q$. Write $i_j,p_j$ for kernel inclusions and projections and $u_k,v_k$ for quotient inclusions and projections. A correction $h:Q\to N$ has entries $h_{jk}=p_j h u_k$ and inverse reconstruction $\sum_{jk}i_j h_{jk}v_k$. For each generator $r$,

$$
p_j(N_rh-hQ_r)u_k=N_{j,r}h_{jk}-h_{jk}Q_{k,r}.
$$

Thus the whole ambient cokernel is a product of ordered-pair cokernels. Cutting the discrepancy of any initial linear section gives the same tuple of classes. A common section exists exactly when **every** component vanishes. No invariant splitting of $E$ is assumed. Keep one correction across all generators of each pair. Separate corrections per generator can fail the [pencil test](common-sections.md#a-certificate-invisible-to-single-operators). For repeated types, conjugating each entry to chosen representatives uses the same differential for that ordered type pair with different right sides. This permits reuse of a linear solve. The ambient cokernel still has the [relation caveat](common-sections.md#comparison-with-extensions-paper-argument).

For each pair encode its discrepancy family by a linear chart $C_{jk}$ into a finite-dimensional inner product space. The projected residual uses only the range of $C_{jk}$ composed with the small differential. One section realizes all these separate minima by reassembling the corrections. For any global chart whose squared norm is the sum of the squared chart norms, the minimum squared error is the sum of the local minima. The checked Hilbert direct sum chart has exactly this property and its residual is the tuple of local residuals. Injective charts make zero price detect splitting. Arbitrary changes of splitting need not preserve the metric.

**Limits (paper deductions).** Coupled admissibility requires the product of the local solution sets to meet the allowed set. For one generator take two kernel lines with action one and a quotient line with action zero. The boundary is the identity on two coordinates. Discrepancy $(0,1)$ is removable freely but inaccessible with equal corrections. Separately, take zero actions on both endpoints and discrepancy $(1,1)$, so no correction changes it. The positive definite Gram matrix with diagonal one and off-diagonal $1/2$ gives squared price three instead of two. Both discrepancies occur as upper right blocks of the middle action.

Finally a summand projector belongs to the **commutant**. On two copies of a scalar representation the generated algebra is scalar and omits a single-copy projector. The [minimum-cost restriction argument](regular-pencils.md#restriction-and-recombination-at-minimum-cost) requires membership in the generated algebra and its own budget hypotheses. No general execution saving or all-witness cost bound follows here.
