# Scalar extension of the diamond source resolution

What changes when an arrow survives as a formal symbol but acts as zero? Use the [diamond family and its specialization](diamond-specialization.md) with $A_a$ the abstract family algebra, $B_0$ the actual zero image, and $\pi:A_0\twoheadrightarrow B_0$ the actual comparison. Its kernel is $\mathbb C e$, where $e:2\to3$ is the terminal right arrow. Write $b_L,b_R$ for the initial arrows, $c:1\to3$ for the terminal left arrow, and $p=c b_L,\ q=e b_R$. Products are composed from right to left.

## Projective columns and resolutions

For each vertex idempotent $\varepsilon_i$ of either algebra $T$, Lean defines $P_i$ as the fixed submodule of the endomorphism $x\mapsto x\varepsilon_i$ of the regular left module. It checks the idempotents' orthogonality and sum, the projection $T\to P_i$, its splitting with the inclusion, and `Module.Projective` via the split. The column is exactly $T\varepsilon_i$. Each simple $S_i$ has underlying space $\mathbb C$, with scalar action through the character that reads the $i$-th diagonal entry. The character is surjective, and Lean checks simplicity by restriction along that character.

The actual $A_a$-linear source sequence is

$$
0\longrightarrow P_3\xrightarrow{d_2} P_1\oplus P_2
  \xrightarrow{d_1} P_0\xrightarrow{h_0}S_0\longrightarrow 0 .
$$

Here $d_2(z)=(azc,ze)$ in sink coordinates, $d_1(v,w)=v b_L+w b_R$, and $h_0$ reads the source diagonal. The checked coordinate sequences from Issue #196 are transported via the actual column constructors; these proofs establish exactness of the bundled module maps, including injectivity and surjectivity at the ends. The actual $B_0$ source sequence has the same shape starting at $P_1\oplus P_2$, where $P_2$ now has only its diagonal coordinate. Lean checks exact sequences at the other middle vertices by right multiplication by the surviving terminal arrow. The sink head and the head at vertex $2$ of $B_0$ are isomorphisms. The degree checks assign vertex generators degree zero before shifting. The source middle terms shift by one and its relation term by two. The terminal resolutions shift the sink term by one. These are degree checks in the finite coordinates of the actual maps.

## Scalar extension across the exceptional quotient

The comparison on each column is the actual semilinear map $x\mapsto\pi(x)$ into $B_0\pi(\varepsilon_i)$. It is surjective: lift an element of the target and multiply the lift on the right by $\varepsilon_i$. An element $x$ lies in the kernel exactly when $x=k\varepsilon_i$ with $\pi(k)=0$. This is the ideal-action quotient on that column. The proof uses $x=x\varepsilon_i$, so a single product suffices.

Lean verifies the universal property for maps into any left $B_0$-module $M$. Given a $\pi$-semilinear map $f$ from the original column, its unique $B_0$-linear factor sends $y$ to $y\cdot f(\varepsilon_i)$. The equality on the original column follows from $x=x\varepsilon_i$. Surjectivity gives uniqueness. This is a scalar extension specified by its module universal property. In the balanced tensor description on paper, $`b\otimes x\mapsto b\,\pi(x)`$ has inverse $y\mapsto y\otimes\varepsilon_i$. The right $A_0$-action on $B_0$ is $b\cdot x=b\pi(x)$; the balance relation and the idempotent identities give both inverse equations.

The columns at vertices $0,1,3$ retain all coordinates. Vertex $2$ loses exactly its terminal-arrow coordinate. The middle differential commutes with comparison by multiplicativity, and the augmentation commutes through the identity on the underlying simple coordinate. The relation map at $a=0$ lands entirely in the lost terminal-arrow line. Its induced map is zero, uniquely so by surjectivity of the sink-column comparison. The sink column still maps bijectively to its corresponding column over $B_0$.

Consequently the extended complex has all of $P_3^{B_0}$ as degree-two cycles, with zero boundaries. The sink head identifies this module with $S_3$. In degree one the cycles and boundaries both vanish because the actual $B_0$ middle differential is injective. In degree zero the quotient of the source column by the middle image is linearly equivalent to $S_0$ over $B_0$. Lean proves these claims about the extended complex, with its degree-zero quotient and the equality of kernel and range at degree one.

In standard derived-functor language on paper, the extended complex computes $`\mathop{\mathrm{Tor}}^{A_0}_*(B_0,S_0)`$ and its degree-two group is $S_3$, as a left $B_0$-module. In particular $B_0$ is nonflat as a right $A_0$-module. This obstruction is across the exceptional quotient of two complex algebras. The earlier $\mathop{\mathrm{Tor}}_1^{\mathbb C[t]}$ calculation concerns the inclusion of the free polynomial image into the ambient matrix module. The nonzero-parameter comparison is an algebra isomorphism and gives the exact scalar-extension control there.

## Hom, duality and linear resolutions

Evaluation of a module map $P_i\to S_j$ at the idempotent gives a scalar fixed by the action of $\varepsilon_i$ on $S_j$. Lean checks the inverse formula $x\mapsto\chi_j(x)z$ and the condition on $z$: it is arbitrary for $i=j$ and zero otherwise. Precomposition with right multiplication by a positive-degree arrow is zero because $\chi_j$ kills the arrow. The module-map calculations and the actual projective source sequences give the usual paper Ext comparison. $\mathop{\mathrm{Ext}}^2_{A_a}(S_0,S_3)$ is one-dimensional for every $a$, and $\mathop{\mathrm{Ext}}^2_{B_0}(S_0,S_3)=0$. Degree one counts the arrows and degree zero counts the coincident vertices. These groups concern the quotient algebras, separate from the earlier quiver Hom complex over the unrestricted path algebra.

With the reversed paths indexed by the original paths that they pair with, Lean checks that the diagonal pairing against $(a,1)$ vanishes precisely on the line spanned by $(1,-a)$. Thus the paper quadratic dual relation is $p^\vee-a q^\vee$, including $p^\vee+q^\vee$ at $a=-1$ and $p^\vee$ at zero. For the actual tree the primal relation space is zero, so the dual kills its sole length-two path. The polynomial Hilbert matrix identity is checked using target–source adjacency and the endpoint entry. The primal matrix is $I+sD+s^2L$; the dual transpose at $-s$ has the long entry for the diamond and omits it for the tree. The degree components have dimensions $(4,4,1)$ for the diamond dual and $(4,3,0)$ for the tree dual. A bundled algebra construction of these quadratic duals is outside the checked result.

The researcher prefers an intrinsic algebra–coalgebra formulation when it fits the next problem. The pairing and Hilbert identities above remain calibration, and a second algebra by dualization is optional when it supplies a specific advantage. [Researcher clarification](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7458765618)

Over $\mathbb C$, the positive-degree ideal is nilpotent with quotient $\mathbb C^4$. On paper that identifies the four diagonal simples as all the simple modules. The checked resolutions are linear with the indicated shifts. The standard linear-resolution criterion gives ordinary Koszulity for these graded algebras. This criterion uses the resolutions, independently of the Hilbert matrix identity. The scalar-extension homology illustrates a nonexact change of algebra between ordinary Koszul examples.

## Research scope

The exceptional arrow supplies a new obstruction from a marked comparison of algebras. It shows how a relation in one actual resolution can vanish under a quotient while its entire source term survives. This is a small example for the thesis-inspired diagram-ideal question, alongside the earlier representation and deformation invariants. It supports pursuing analogous comparisons on richer examples and returning to analytic and geometric extension and resource questions. General diagram tensor ideals, derived APIs, and classical complexity consequences remain open. [Research programme](../../research/programme.md) · [Researcher direction](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7454701902)

## Harmonic comparison of the column complexes

The existing complex-linear column coordinates carry a Hermitian
metric. Reverse degree locally to apply the overlap Hodge theory, keeping
both actual differentials and their commuting specialized maps. At the
middle column the harmonic space is zero in the abstract family and in
the actual exceptional image. At the sink the family relation map
sends \(z\) to \((0,az,0,z)\) with squared norm
\((1+|a|^2)|z|^2\). Its range projection is obtained by the coefficient
\((\bar a x_1+x_3)/(1+|a|^2)\).

At the exceptional image the middle-coordinate comparison erases the
terminal direction and kills the relation, while the sink coordinate
survives. The zero quotient-induced relation makes the unit sink
harmonic and gives a nonzero degree-two class. This describes ordinary
homology of the supplied column complex. Independent parameter torsion
and derived comparisons retain their earlier scope.
[Checked statements](../../../lean/statements/incidence.md#hermitian-deformation-and-boundary-relations)


[Issue #198](https://github.com/barriecooper/computational-representation-theory/issues/198) starts from the accepted merge `c27dd7417e10df9040b038e1bd624cef40caaa19`.
