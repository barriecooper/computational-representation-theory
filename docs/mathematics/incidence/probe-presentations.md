# Recovering maps from relations and lifting them to diagrams

A quotient without a section can still carry enough information to recover every map out of it. Conversely, even perfect recovery of linear maps can produce a projector that no diagram substitution realizes. The two tests concern different Hom spaces.

[Statements](../../../lean/statements/incidence.md#presentations-and-port-maps) · [Evidence](../../evidence/2026-12-17-presentations.md) · [Split case](probe-reconstruction.md)

| Question | Decisive test here |
| --- | --- |
| Does a probe family give an arrow out of a presented object? | Descend the recovered map through the relations |
| Does balanced evaluation recover vectors? | Test surjectivity and exactness after realization |
| Is a port intertwiner a substitution pullback? | Check outputs and evaluation rows |
| Does an idempotent substitution split? | Restrict to its fixed vertices |

## Recovering arrows without a section

Use the same full probes $P_i$ in a linear category over a field $k$ as in [split reconstruction](probe-reconstruction.md). Let $h_X(i)=C(P_i,X)$. Suppose $A,B$ have finite split probe identities and consider

```math
A\xrightarrow{d}B\xrightarrow{q}X\longrightarrow 0.
```

Assume $q$ is a cokernel of $d$ and every $P_i\to X$ lifts through $q$. In Lean `Presents` uses $qd=0$ and unique factorization of every arrow killing $d$ as the cokernel property. For a natural linear family $t:h_X\to h_Y$, recover $b:B\to Y$ from $t h_q$ using the split identity on $B$. For every $a:P_i\to A$,

```math
bda=t_i(qda)=0 .
```

Detection on $A$ gives $bd=0$. Hence $b=gq$ uniquely. For $f=qu$ from a probe, $gf=bu=t_i(f)$. Any competing arrow gives the same map on $B$ by detection, hence equals $g$. This is `presented`. No section of $q$, exactness at $h_B$, or restriction on $Y$ was used. The split theorem itself is recovered by $B=X$, $q=1$, $A=B$, $d=0$ when $X$ is resolved.

## What balanced evaluation preserves

For a covariant linear realization $F$ let $E(X)$ be the [balanced coend](probe-reconstruction.md#balanced-reconstruction) with generators $[f,v]$ and evaluation $\epsilon_X[f,v]=F(f)v$. Assume only that $B$ is resolved and the probe lifts exist. Then

```math
\mathop{\mathrm{im}}\nolimits\epsilon_X=\mathop{\mathrm{im}}\nolimits F(q).
```

Every generator evaluates into this image. Conversely transport the inverse expansion on $B$ through $q$. Thus surjectivity is decided before introducing any relations object.

For the full comparison suppose $A$ is also resolved, $qd=0$ and the probe sequence is pointwise right exact. That is, in addition to lifts, each $b:P_i\to B$ killed by $q$ factors through $d$. This time the ambient cokernel property is unnecessary. The checked linear equivalence and evaluation formula are

```math
E(X)\ \simeq\ F(B)/\mathop{\mathrm{im}}\nolimits F(d),\qquad
[qu,v]\longmapsto [F(u)v],\qquad
\epsilon_X=\overline{F(q)}\circ\text{comparison}.
```

Differences of lifts factor through $d$, so the class is independent of the lift. Comparing chosen lifts with sums, scalar multiples and precompositions gives linearity and every balancing relation. In reverse expand a vector in $F(B)$ and transport to $X$. This kills $F(d)$ by expanding first on $A$ and using $qd=0$. The inverse equations reduce to generators in one direction and the split expansion on $B$ in the other.

Thus evaluation is injective exactly when $\ker F(q)\subseteq\mathop{\mathrm{im}}\nolimits F(d)$, with reverse inclusion automatic. It is bijective exactly when the realized sequence is right exact. The arbitrary choices in the construction produce the same comparison on all generators.

## The same nonsplit presentation, two realizations

Take the [shear](probe-reconstruction.md#a-map-lost-twice) $B=\mathbb C^2$ with $N(x,y)=(0,x)$ and the line $L$ with zero action. Use the single full probe $B$. The sequence is

```math
B\xrightarrow{N} B\xrightarrow{q} L\longrightarrow0,\qquad q(x,y)=x .
```

An intertwiner killing $N$ depends only on $x$ and factors through $q$ by $x\mapsto(x,0)$ followed by that intertwiner. The coordinate inclusion alone is not equivariant. Every $B\to L$ is a scalar multiple of $q$, hence lifts by a scalar identity. A commuting endomorphism has rows $(a,0),(b,a)$, so if killed by $q$ it is $bN$. This checks both hypotheses in the category of all single-operator actions. Every composite $L\to B\to L$ vanishes, ruling out even a finite split identity through copies of $B$.

The underlying vector realization gives bijective evaluation. For $F=C(L,-)$ the identity of $L$ is missing because it would give a section. Arrow recovery still holds for **every target**. This realizes the [regular dual-number control from the #332 review](https://github.com/barriecooper/computational-representation-theory/pull/332#issuecomment-7813008772) on the existing CRT block. The proof needs no claim that the regular probe is projective among arbitrary single-operator actions.

## From linear maps to ordered substitutions

Use [RootedPorts.Substitution](../../../lean/CRT/Foundations/DAG/Transport.lean) exactly as defined. Vertices may be identified. Arity, ordered operands, output count and each output occurrence must be preserved. There are no operation labels in this interface. For a diagram $P$ on $V$ use the functions $k^V$. For each natural number $n$ starting at zero define

```math
(D^P_n x)(v)=
\begin{cases}
x(P_n(v)) & n < \mathop{\mathrm{arity}}\nolimits_P(v),\\
0 & \text{otherwise}.
\end{cases}
```

Here $P_n(v)$ is operand $n$. A substitution $f:P\to Q$ on vertices $V\to W$ gives the contravariant pullback $f^*x=x\circ f$. Pullback preserves identities, reverses composition and satisfies $f^*D^Q_n=D^P_n f^*$. The boundary condition is separate. Counts agree and output $j$ of the result reads output $j$ of the argument.

**Single-arrow test.** A linear map $b:k^W\to k^V$ is a pullback precisely when it intertwines all these operators, preserves the boundary and each row is an evaluation $x\mapsto x(w)$. To see sufficiency choose the vertex $w=f(v)$ for each row. Applying commutation to the constant one detects the presence of each port and thus the exact arity. Applying it to arbitrary functions identifies the operand vertices, since indicators separate points. The output equations follow by the same separation. Uniqueness gives faithfulness.

**Reachable case.** Start at an output and follow ordered operands. Each step propagates an evaluation to the matching vertex or gives the zero row at a missing port. A zero row stays zero. Thus on a fully reachable source $P$, a boundary-preserving intertwiner lifts iff $b1=1$. For an endomorphism the two paths coincide, so every reachable row is already the identity row, even without assuming $b1=1$. In particular a fully reachable diagram admits only the identity boundary-preserving endomorphism of this action. This uses finite paths and does not require a ranking.

**Idempotent and splitting.** Once $b=f^*$ and $b^2=b$, faithfulness forces $f^2=f$. Its fixed vertices are exactly its image. They contain the outputs and are closed under every operand. Restrict arity, operands and outputs to this subtype. Inclusion $s$ and $r(v)=f(v)$ into the subtype are substitutions with $sr=f$ and $rs=1$. A ranking restricts and a finite vertex set gives a finite subtype. This supplies an actual splitting in the stated category. Extra restrictions such as labels or a prescribed object list require their own check. Formal idempotent completion splits arrows already present. It cannot supply a missing old endomorphism.

## A genuine projector outside the span

Take two disjoint unary edges $r_i\to l_i$ in consumer-to-operand order, $i=0,1$, with the sole output $r_1$. The vertices in Lean are pairs of Booleans, component first and root flag second. Keep the two coordinates of component one and set both coordinates of component zero to zero. This nonzero proper projector preserves the output. It commutes with $D_0$ because both ends of every edge have the same component. All higher port operators vanish.

Every pullback maps one to one, hence every linear combination maps one to a **constant**. The projector produces the component indicator. It fails even membership in the linear span, before any question of lifting idempotence or splitting. On the same diagram the substitution folding both components onto component one is idempotent and splits through the retained edge. Its pullback duplicates that component instead of zeroing the other one.

For finite vertices over $\mathbb C$ the operators define an actual [simultaneous action](../../../lean/CRT/Representations/Summands/ActionProbes.lean). Use the full singleton probe given by the source action $Q$ of the linear map. The comparison sends $f$ to postcomposition by $f^*$ on probe maps. The split inverse of #332 recovers every intertwiner here. `observed_iff` and `recovered_without_lift` test membership of the **recovered family** in the substitution image. The presentation theorem likewise recovers arrows of its specified linear category. Bare substitutions need not even contain a zero map on functions. Free linearization enlarges the syntax and maps into the span tested above. Neither construction assigns an execution cost to a linear combination. Passing further to [residue matrices](probe-reconstruction.md#what-multiplicities-remember) forgets radical maps.

## Between single maps and intertwiners

[Dot’s observation relayed by the researcher](https://github.com/barriecooper/computational-representation-theory/issues/333#issuecomment-7813774191) also gives the path argument for endomorphisms above. For the complementary control adjoin two isolated nullary vertices to any diagram, leaving outputs and all old operands unchanged. Exchange them by a substitution $s$. Over $\mathbb C$ put

```math
T=\tfrac12 I+\tfrac12 s^*.
```

For any involutive substitution this is a projector, intertwines and fixes the output evaluations. The displayed coefficients sum to one, so it belongs to the affine hull. At a moved vertex its value on the indicator of that vertex is one half. Any single pullback would give zero or one. Lean checks the general involution test, span membership and the actual isolated swap.

Thus single pullbacks can be strictly contained in the linear span **intersected with the output equations**, which can in turn be strictly contained in boundary-preserving intertwiners. Arbitrary linear combinations need not preserve outputs. Both strict inclusions hold on one diagram by adjoining the pair to the two edges and extending the deletion projector by the identity on the pair (paper deduction). The constant test still excludes this extended projector.

**Limit of the constant test (paper deduction).** Take a leaf $l$ as sole output, two unreachable unary consumers $r,s$ of that same leaf and an isolated leaf $u$. Add to the identity the correction $x(r)-x(s)$ only at $u$, keeping the identity on all other coordinates. The correction annihilates the port image since the two consumers read the same leaf, and its image is killed by every port since $u$ is unused. The resulting map intertwines, preserves one and fixes the output. No combination of substitutions can send consumer coefficients to the row at $u$, since arity must be preserved. Thus the constant test is only a necessary span condition away from reachability.

[The signed image test](port-rows.md) resolves the span question on join trees. Even a constant-preserving intertwiner whose every supported entry extends individually can fail agreement on a shared ordered pair.

## Classical inputs and further questions

The proofs use the universal properties directly. Compare pinned Mathlib's [cokernel cofork factorization](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/Kernels.lean), [linear Yoneda](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Linear/Yoneda.lean), [finite module presentations](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/FinitePresentation.lean), [quotient lifts](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Quotient/Basic.lean) and [Karoubi objects](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Idempotents/Karoubi.lean). The finite probe assumption replaces finite free terms by retracts of finite probe sums. Compare the existing [diamond resolution](../../../lean/CRT/Homological/Quivers/Results/Diamond/SourceResolution.lean) and [semantic descent](../../../lean/CRT/Representations/Morphisms/Descent.lean). The current test concerns linear observations of ordered incidence, without deterministic operation values or additional witnesses.

**Paper interpretation.** The first syzygy of the presented presheaf is the kernel of $h_B\to h_X$. Relations among the chosen generators of this kernel form $\ker h_d$. A next term $h_U$ covering that latter kernel gives a test for residual cycles $\ker F(d)/\mathop{\mathrm{im}}\nolimits F(U\to A)$. In a projective resolution of modules on the probe category this computes first derived tensor homology. It measures exactness one step earlier than the cokernel comparison. No such resolution or grading is asserted here. The researcher's [Koszul motivation](https://github.com/barriecooper/computational-representation-theory/issues/331) still needs graded generators, relations and exactness in the proposed degrees. General existence of residue data and [second-order repair](repair-budget.md) remain separate.
