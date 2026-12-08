# Polynomial differential lifts by strongly connected components

[Topic overview](README.md)

Exploratory prose for [Issue #62](https://github.com/barriecooper/computational-representation-theory/issues/62), building on the [regular implicit lift](regular-implicit-differential-presentations.md) accepted in [PR #61](https://github.com/barriecooper/computational-representation-theory/pull/61). The arguments were independently reviewed and accepted in [PR #63](https://github.com/barriecooper/computational-representation-theory/pull/63). The later Lean development checks fixed ordered block recursion, consistency and degree bounds. The analytic correspondence and general construction discussion here remain reviewed prose. [Checked ordered blocks](../../../lean/statements/transformations.md#ordered-block-polynomial-lifts)

## Graph and regularity

Take a square polynomial system $F(x,y)=0$ over $\mathbb C$, with one input $x$ and a specified bijection between equations and internal coordinates. Label each equation by its paired coordinate. Draw $a\to b$ when $\partial F_b/\partial y_a$ is a nonzero polynomial. This is structural dependence, assessed before evaluation at a point. Self-loops do not affect the partition. Every off-diagonal block of $J=D_yF$ whose column block supplies a row block corresponds to an incoming dependency in the condensation graph.

Simultaneously order the paired rows and columns by a topological ordering of the strongly connected components (SCCs). Write $y_i,F_i$ for the blocks, $s_i$ for their sizes, $J_{ij}=D_{y_j}F_i$, and $\Delta_i=\det J_{ii}$. Then $J_{ij}=0$ for $j>i$, and $\det J=\prod_i\Delta_i$ in paired order. Returning to independent original row and column orderings may add a sign. Thus at every point the full internal Jacobian is invertible exactly when all diagonal block determinants are nonzero. If a diagonal determinant vanishes identically, the regular locus is empty. A graph with a supplied pairing describes the chosen equations and coordinates. Its SCCs provide neither a test for numerical regularity by themselves nor an invariant under arbitrary changes of presentation.

## Ambient field and consistent trajectories

Let $P_i$ be the incoming neighbours of $i$ in the condensation graph. Define polynomial expressions in order by

```math
W_i=F_{i,x}+\sum_{j\in P_i}J_{ij}V_j,\qquad
V_i=-R_i\mathop{\mathrm{adj}}(J_{ii})W_i .
```

After defining the $V_i$, set
```math
H_i=\Delta_{i,x}+\sum_{j\in P_i\cup\{i\}}D_{y_j}\Delta_i\,V_j,
\qquad (\dot x,\dot y_i,\dot R_i)=(1,V_i,-R_i^2H_i).
```
The determinant depends only on variables already appearing in the block residual, so the listed directions include all contributions. The diagonal term uses the already defined algebraic expression $V_i$. No definition of a velocity requires any $\dot R_j$.

Set $C_i=R_i\Delta_i-1$. Along every ambient trajectory, the chain rule gives $\dot\Delta_i=H_i$, and the product rule and adjugate identity yield

```math
\dot C_i=-R_iH_i C_i,\qquad
\dot F_i=W_i+J_{ii}V_i=-C_i W_i .
```

These identities hold even at singular points of the residual system. Scalar linear uniqueness gives $C_i=0$ from consistent initial reciprocals. Each $F_i$ then keeps its initial value. In particular, initial $F=0$ gives a trajectory in the regular constraint locus after projection, since $R_i\Delta_i=1$ forces $\Delta_i\ne0$ at every finite state. The argument applies on connected continuations by local uniqueness.

At a regular zero, the holomorphic implicit function theorem gives the unique graph germ through the specified point. Its derivative solves $JV=-F_x$ by block forward substitution. With $R_i=1/\Delta_i$ along the graph, reciprocal differentiation gives the lifted equation. Conversely the holomorphic ODE theorem gives a unique ambient germ through the consistent lifted point and the defect identities place its projection on the implicit graph. Since $x=x_0+t$, projection and lifting are inverse on these germs. They commute with restriction and recover every chosen coordinate or polynomial observable in $(x,y)$ by projection. The same correspondence holds for the global determinant lift in the preceding note, with paired-order reciprocal $R=\prod_i R_i$ and $R_i=R\prod_{j\ne i}\Delta_j$ on consistent states.

## State and total degree

Count the input coordinate, the $m=\sum_i s_i$ internal coordinates and one reciprocal per block with nonconstant determinant. A nonzero constant $\Delta_i$ allows immediate substitution $R_i=1/\Delta_i$ and omission of its stationary equation. Put $\epsilon_i=1$ for a retained reciprocal and $0$ otherwise. The reduced field has $n=1+m+\sum_i\epsilon_i$ coordinates. The raw construction has $1+m+k$ for $k$ blocks. For an explicit arithmetic DAG with one output per equation $y_i=p_i(x,y_{P_i})$, the singleton pivots are all $1$ and
$\dot y_i=p_{i,x}+\sum_{j\in P_i}p_{i,y_j}V_j$. Constant determinant blocks can also have size greater than one.

Assume the residuals in block $i$ have total degree at most $d_i$. On the regular locus $d_i\ge1$. Put $q_i=d_i-1$, $a_i=s_i q_i$, and $w_i=a_i+\epsilon_i$. Use total degree in the retained ambient coordinates, ignoring zero polynomials in upper bounds. Set
```math
M_i=\max(\{0\}\cup\{L_j:j\in P_i\}),\qquad L_i=w_i+M_i .
```
Entries of $J_{ij}$ and $F_{i,x}$ have degree at most $q_i$. The adjugate has degree at most $(s_i-1)q_i$ by minor expansion, including the empty minor $1$. Hence $\deg W_i\le q_i+M_i$ and induction gives $\deg V_i\le L_i$. The recurrence for $L_i$ is the maximum sum of vertex weights on any directed path ending at $i$, allowing a singleton path. For a retained reciprocal let $\delta_i=\deg\Delta_i$, with $1\le\delta_i\le a_i$. Then

```math
\deg\dot R_i\le 2+(\delta_i-1)+L_i=\delta_i+1+L_i .
```

Indeed the differentiated determinant coefficients have degree at most $\delta_i-1$ and all incoming velocities have bound at most $L_i$. The maximum of $0$ (from $\dot x=1$), these bounds and the $L_i$ bounds the full field. Affine blocks have constant Jacobian entries and zero determinant derivative. An entirely affine regular system reduces to a constant field. The empty system has $\dot x=1$.

For the global reciprocal lift the same block row estimates bound the determinant degree by $A=\sum_i a_i$ and the adjugate times $F_x$ by $A$, by replacement-column determinants. A nonconstant global determinant therefore gives the bound $A+\deg(\prod_i\Delta_i)+2\le2A+2$ in $m+2$ coordinates. With constant nonzero product the reduced bound is $A$ in $m+1$ coordinates. For uniform $d\ge2$ and independent equally sized nonlinear blocks of size $s$, the block bound is $2s(d-1)+2$ compared with the coarse global bound $2m(d-1)+2$. The block construction stores more reciprocals when several determinants vary. The reduced path bound is at most the stated global bound since each retained reciprocal contributes at most its determinant degree, and the degree of the product is the sum of determinant degrees. Equality of bounds is possible for a single SCC, where the lifts coincide. Long chains can still have growing degree, and even a single SCC can contain substantial sparsity. These comparisons concern the stated upper bounds and the specified ambient fields.

## Diagonal block inverse variant

Use $s_i^2$ entries of $B_i$ for each diagonal block and replace $V_i$ by $-B_iW_i$ in the same order. Set $`K_i=(J_{ii})_x+\sum_{j\in P_i\cup\{i\}} D_{y_j}J_{ii}[V_j]`$, and $\dot B_i=-B_iK_iB_i$. Then $E_i=B_iJ_{ii}-I$ satisfies $\dot E_i=-B_iK_iE_i$, and $\dot F_i=(I-J_{ii}B_i)W_i$. With $E_i=0$, a square left inverse is also a right inverse, so consistency and the same germ correspondence follow.

The raw dimension is $1+m+\sum_i s_i^2$. Constant invertible diagonal matrices can be substituted and omitted. For degree stratification use $`T_i=q_i+b_i+\max(\{0\}\cup\{T_j:j\in P_i\})`$ with $b_i=1$ for a stored inverse and $0$ for a substituted constant matrix. Then $\deg V_i\le T_i$. For nonconstant $J_{ii}$, $q_i\ge1$ and $\deg \dot B_i\le q_i+1+T_i$ by differentiating entries and counting the two inverse factors. Stored constant matrices have zero derivative. The full inverse in the preceding note instead uses $1+m+m^2$ coordinates and degree at most $2d$ for $d=\max_i d_i\ge2$, since every velocity uses a single multiplication by the full inverse. Independent blocks satisfy the same degree bound for the block inverse construction with fewer coordinates whenever there is more than one block. Long chains can lose this degree advantage. Storing the full inverse incorporates off-diagonal effects into state, whereas the block inverse still propagates them in the velocity expressions.

## Representation costs

For each output polynomial with degree bound $D$ and $N$ available variables, there are at most $\binom{N+D}{N}$ expanded monomials, including the constant. One can use just $x$, the internal coordinates in the block and its ancestors, and the retained reciprocals of those blocks for $N$. Multiplying a block coefficient by an incoming velocity can generate many cross-products. For example, in the explicit chain $y_0=x,\ y_i=y_{i-1}(x+y_{i-1})$ for $1\le i\le k$, $V_i=y_{i-1}+(x+2y_{i-1})V_{i-1}$. Here $y_0$ is a retained ambient coordinate constrained to copy $x$. If it is eliminated as an input alias, the first factor becomes $3x$ and the count below becomes $2^{k-1}$ for $k\ge1$. With the copy retained, the product of all $k$ linear factors in $V_k$ has $2^k$ distinct monomials of degree $k$. All terms have nonnegative coefficients, so none cancel. A shared circuit computes every velocity in $O(k)$ arithmetic operations. Even a single expanded coefficient can grow, as the coefficient $2^k$ illustrates.

For an explicit division-free circuit upper bound, suppose the residual derivatives $F_x,J$ and the directional derivatives of the entries of each $J_{ii}$ are supplied as shared subcircuits. Count scalar additions, subtractions and multiplications with unrestricted reuse and unit arithmetic costs. Assembling all incoming products costs $O(\sum_{j\to i}s_i s_j)$ in dense block arithmetic. Given adjugates, applying the diagonal blocks costs $O(\sum_i s_i^2)$ plus scalar scaling. With Leibniz expansion, computing determinants and adjugates takes at most $O(\sum_i s_i^2 s_i!)$ operations. Once $V_i$ is available, the determinant circuit can be differentiated in one direction with a constant-factor operation overhead by the sum and product rules. Each wire carries its value and its directional derivative, using entry directions from $K_i$. There is no need to construct a separate determinant partial derivative polynomial for every variable. If these entry directions are computed by explicit derivative contractions instead, they take $O(\sum_i s_i^2(1+s_i+\sum_{j\in P_i}s_j))$ operations given the arrays of partial derivatives. This excludes constructing those arrays and evaluating the supplied coefficient circuits. The block inverse variant skips determinants and uses $O(\sum_i s_i^3)$ additional operations for dense inverse updates. A full inverse uses $O(m^3)$ for its updates under the same dense multiplication convention and needs the direction of every entry of $J$. The analogous Leibniz bound for a direct global determinant and adjugate is $O(m^2m!)$. A global determinant implementation can also exploit the block product and reuse forward propagation. The direct counts do not establish an intrinsic speedup or optimal circuit size.

Expanded propagation can introduce dependence along a whole path even where the corresponding Jacobian block is zero. For instance a bidiagonal Jacobian with nonzero pivots and nonzero subdiagonals has an inverse with all positions below the diagonal structurally occupied over the rational function field. Diagonal blocks may also acquire fill during elimination, depending on within-block ordering and cancellations. These phenomena differ from monomial growth within a single entry. The operation bounds treat coefficients as field elements. Bit complexity would require a coefficient encoding, bounds on coefficient heights or an evaluation and precision model, and costs for operations on intermediate values. Arbitrary complex coefficients need not come with such an encoding.

## Examples and gluing

- **Long triangular chain.** Let $y_0=x$ and $y_i=y_{i-1}^2$ for $1\le i\le k$. Every block is a singleton with determinant $1$. In ambient coordinates $V_i=2^i\prod_{j=0}^{i-1}y_j$ has degree $i$ even though all residuals have degree at most two. The reduced global reciprocal construction solves the same triangular system and gives exactly this field. Substitution of the constraint equations changes the degree measure.
- **Independent cyclic pairs.** For each $i$, take $u_i=x+v_i^2,\ v_i=u_i^2$. Each determinant is $1-4u_i v_i$, and the origin is regular. With $r$ pairs the exact maximum degree of the block reciprocal field is five, since $V_{u_i}=R_i$, $V_{v_i}=2u_iR_i$ and $\dot R_i=4R_i^3(v_i+2u_i^2)$. The exact degree for the global reciprocal field is $4r+1$. Indeed $V_{u_i}=R\prod_{\ell\ne i}\Delta_\ell$ and $V_{v_i}=2u_iV_{u_i}$. The top-degree terms in $\dot R=4R^3\sum_i(v_i+2u_i^2)\prod_{\ell\ne i}\Delta_\ell^2$ are distinct and have degree $4r+1$.
- **Coupled cyclic pairs.** Replace $x$ in pair $i>1$ by $u_{i-1}$, retaining $x$ for the first pair. The origin stays regular and the SCCs form a chain. Forward substitution gives $V_{u_i}=\prod_{\ell\le i}R_\ell$ and $V_{v_i}=2u_iV_{u_i}$. The corresponding reciprocal derivative $4R_i^2(v_i+2u_i^2)V_{u_i}$ has degree $i+4$. In the block inverse variant $V_{u_i}=\prod_{\ell\le i}(B_\ell)_{11}$, so its degree also grows with chain length. The full inverse field retains the degree-four bound for these quadratic residuals.
- **One large SCC.** Let $y_i=x+y_{i-1}^2$ with indices cyclic modulo $m\ge2$. The origin has Jacobian $I$. The determinant is $1-2^m\prod_i y_i$. The block construction is the global reciprocal lift, with the same state dimension and field. The cyclic sparsity still gives a short determinant expression.
- **Pairing and regularity.** For the equations $u-x=0,\ v-u^2=0$, pairing in this order with $u,v$ gives singleton blocks. Swapping the pairing gives edges in both directions, hence one SCC, with determinant $-1$ in paired order. The observable $v=x^2$ is unchanged and both pairings are regular. Replacing the second equation by $(v-u^2)^2=0$ preserves the same observable and zero set, but its second Jacobian row vanishes on the graph. This change of regularity comes from the residual choice.

In serial gluing take $F(x,y)$ and $G(h(x,y),z)$, with disjoint internal variables and each original pairing retained. The only new cross-edges go from $y$ to $z$, so no SCC can straddle the two systems. The second internal graph is also preserved when $h$ is nonconstant, because substitution of a nonconstant polynomial for the scalar input is injective on $\mathbb C[t,z]$. If $h$ is constant, specialization can delete edges and split downstream SCCs. For example $G(t,z)=(z_1-tz_2,z_2-tz_1)$ has a cycle before specialization and none at $t=0$. On regular serial germs, the second velocity is pulled back and multiplied by $\dot h$ as in the preceding note, including when $\dot h=0$. Identifications that feed outputs back to inputs can create cycles or destroy regularity altogether. Identifying $y$ with $x$ in $y-x=0$ makes the residual identically zero. The argument establishes compatibility for the stated serial construction. General incidence maps would require a separate description of pairings, equations and regular loci under identification.

## Literature and scope

- **Block triangular form and sparse elimination.** Davis and Natarajan's *Algorithm 907: KLU* uses a block triangular permutation, fill-reducing within-block orderings and sparse LU for numerical solves. The present graph starts with a supplied pairing, and the construction produces an ambient polynomial field. The algorithm comparison uses the article record and the full KLU/BTF user guide, specifically its BTF interface documentation. [Article record](https://scholars.library.tamu.edu/vivo/display/n325391SE) · [User guide](https://fossies.org/linux/SuiteSparse/KLU/Doc/KLU_UserGuide.pdf)
- **Structural DAE analysis.** Nedialkov, Pryce and Tan's DAESA work uses equation-variable structure and block triangular forms in structural analysis of DAEs. Its scope includes highest derivative orders and structural offsets. Here one differentiation of the residual suffices under pointwise invertibility of the internal Jacobian. The construction assumes that invertibility and does not compute a structural index. [Published record](https://doi.org/10.1145/2689664) · [Full theory preprint, §5](https://www.cas.mcmaster.ca/~nedialk/PAPERS/DAEs/daesa_theory/daesaTheory.pdf)
- **Automatic differentiation.** Baydin et al., §3.1, describe forward-mode propagation of a directional derivative through an evaluation trace. That is the circuit operation used above to compute $H_i$ from the directions already obtained for the entries of $J_{ii}$. [Full text](https://jmlr.org/papers/volume18/17-468/17-468.pdf)

This comparison does not establish novelty. Deformation and singular limits, effective complexity, and classification of presentations remain future investigations. Independent review of the defect identities, bounds and examples precedes selection of any formalisation target.
