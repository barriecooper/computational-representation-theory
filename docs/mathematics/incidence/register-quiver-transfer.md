# Register quivers and coefficient response

A linearized register quiver describes how an existing register perturbation propagates. To recover the coefficient differential of a shared product program, it also needs the maps that inject coefficient variations and read the outputs. Two minimum-cost witnesses for the same tuple show that the internal quiver alone can lose this information. [Issue #192](https://github.com/barriecooper/computational-representation-theory/issues/192) · [Researcher direction](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7454701902)

## Actual registers and the transfer equation

Fix an indexed shared product program over $R=\mathbb C[x_1,\dots,x_r]$, with $t$ products. The program stores the most recent register first. Reversing $\mathrm{Fin}(t)$ orders the registers chronologically, so an earlier register in a prefix retains its chronological index when a product is appended.

For gate $v$ with evaluated operands $L,M$, let $\ell_u,m_u$ be the coefficients of an earlier register $R_u$ in the two affine operand forms. The arrow $u\to v$ acts on one copy of $R$ by multiplication by

$$
 A_{vu}=\ell_u M+m_u L.
$$

Both occurrences count when both forms use the same register. The represented quiver has a permitted arrow for every earlier register slot, including slots with zero arrow maps. This aggregates the two affine forms into one arrow per register pair. The ordered-port incidence model retains the separate references and their positions. [Actual arrow maps and stage indexing](../../../lean/CRT/Algebraic/Deformation/Quivers/Transfer.lean) · [Ordered operand ports](../../../lean/CRT/Foundations/DAG/Syntax.lean)

The local coefficient map $B_v$ evaluates the varied forms on the baseline basis and sends them to $(\delta L_{\mathrm{coeff}})M+L(\delta M_{\mathrm{coeff}})$. A readout has a register map $C$ using its baseline coefficients and a direct coefficient map $D$ using the baseline values. The homogeneous maps $A,C$ are $R$-linear. The coefficient maps $B,D$ are complex-linear on the original scalar slots. They would require scalar extension to be $R$-linear.

The actual chronological register derivative satisfies $\delta R=A\delta R+B\delta c$, and the actual readout derivative is $C\delta R+D\delta f$. A path of length $k$ must advance by at least $k$ stages. Lean checks the corresponding vanishing of matrix entries, $A^t=0$ including the empty program, and the weighted path recurrence by summing over the last earlier vertex. Length-zero paths act by the identity. Thus

```math
 S=\sum_{k<t}A^k,\qquad S(I-A)=(I-A)S=I,\qquad
 J(\delta c,\delta f)=CSB\,\delta c+D\,\delta f.
```

The existing split-contraction interface checks that the register state residual alone contracts to the empty complex with homotopy `S`. In the earlier based equation complex, $I-A$ solves the homogeneous state residuals once sources are supplied. Here the image of the subsequent map to outputs can still be proper. This explains why elimination of state variables does not eliminate coefficient lifting obstructions. [Checked transfer and path recurrence](../../../lean/CRT/Algebraic/Deformation/Quivers/Transfer.lean) · [Based equations and contraction](deformation-and-obstruction.md) · [Presentation contractions](../../../lean/CRT/Transformations/PresentationContraction.lean)

## Information lost by forgetting sources or evaluating inputs

The square and mixed minimum-cost witnesses for $(x^2,xy)$ each have $A=0$. Neither second product uses the first register at its baseline coefficient point. Their homogeneous register representations agree, but their coefficient images have ranks 13 and 14 and their kernels have dimensions 11 and 10. With $S=I$, the distinction already appears in $CB+D$. Perturbing an initially zero register coefficient is permitted and enters $B$ using that register's baseline value. The comparison concerns the register quiver. The full ordered-port record can still distinguish the two witnesses. [Checked control](../../../lean/CRT/Algebraic/Deformation/Results/BinaryQuiverComparisons.lean) · [Exact ranks](witness-coefficient-tangents.md#exact-ranks-and-the-two-term-complexes)

At a numerical input, point evaluation commutes with the local maps and the finite transfer. This gives a representation by copies of $\mathbb C$ and the evaluated coefficient response. At $x=y=0$, the two witnesses above have zero direct product injections. Only the constant readout coefficients contribute, so both numerical responses have rank two. Evaluation forgets their different global ranks. This is a specified transport of response maps, in the same sense that earlier observer transport required an actual commuting law. It supplies no converse lifting criterion or cost recovery from a numerical image. [Numerical response](../../../lean/CRT/Algebraic/Deformation/Quivers/Transfer.lean) · [Origin comparison](../../../lean/CRT/Algebraic/Deformation/Results/BinaryQuiverComparisons.lean) · [Observer transport](../../../lean/CRT/Execution/Observers/EventExecution.lean)

## A two-vertex specialization

Take $R_1=x^2$ and $R_2=(aR_1)R_1$ with the second register as the readout. The single permitted register arrow has weight $2ax^2$, the sum of two equal contributions. Vary the constant coefficient in the first left operand by one. The early injection is then $x$, and the output response is exactly $2ax^3$. At $a=0$ this particular upstream response vanishes. Varying the last left operand by $x$ at the zero parameter still gives $x^3$ by a direct injection. The vanishing arrow predicts loss of propagation along that arrow. It does not by itself decide the image of the full coefficient response. [Actual family and upstream response](../../../lean/CRT/Algebraic/Deformation/Results/SquareTransfer.lean) · [Direct injection and kernel check](../../../lean/CRT/Algebraic/Deformation/Results/QuiverSpecialization.lean)

At numerical input $x=1$, the trivial paths act by diagonal coordinate projections and the arrow acts by an off-diagonal entry of weight $2a$. Lean checks unit, multiplication, and the zero-action criterion for these three coordinates. For $a\ne0$ the kernel is zero. At $a=0$ it is exactly the arrow line, which is a two-sided ideal for this path multiplication. This elementary relation arises in an actual family, but the calculation concerns a one-arrow path algebra.

## Two active paths can cancel

Use four actual products $R_1=x^2$, $R_2=R_1x$, $R_3=R_1x$, and $R_4=(R_2-R_3)x$. The length-two routes from the first to the fourth product have weights $x^2$ and $-x^2$. Both weights are nonzero. Their sum vanishes, and there is no other length with a nonzero contribution between these endpoints. The full transfer entry is therefore zero. This is a relation between different paths with the same endpoints, whereas specialization in the two-vertex case annihilates the arrow itself. [Checked path cancellation](../../../lean/CRT/Algebraic/Deformation/Results/QuiverSpecialization.lean)

## Relation to the broader programme

For representations $M,N$ of a finite acyclic quiver over a field, the standard Hom–Ext calculation compares vertex maps $f_v$ with the arrow differences $N_e f_{s(e)}-f_{t(e)}M_e$. Its kernel gives the intertwiners, and its cokernel gives $\mathop{\mathrm{Ext}}^1$ of the two representations. The source of $J$ instead varies coefficients at a marked computational witness, and its target is the space of readout variations. The equality of internal quiver representations and inequality of $J$-ranks above give a concrete reason to keep these comparisons distinct. The classical finite, tame and wild classification concerns the unrestricted representation category of the relevant path algebra. The examples here have rank-one signal spaces, prescribed polynomial arrow values and specified coefficient and readout maps. They give no classification of that realized class or of effective computation. [Mozgovoy, Quiver representations and the path algebra](https://www.maths.tcd.ie/~mozgovoy/2014_seminar/talks/Quiver_Notes.pdf) · [Gabriel, Unzerlegbare Darstellungen I](https://doi.org/10.1007/BF01298413) · [Drozd, Matrix problems and representations of algebras](https://imath.kiev.ua/~drozd/drozd-100.pdf)

Circuit differentiation provides adjacent product-rule and chain-rule methods. Diagram categories provide methods for presenting computational composition. The researcher’s thesis motivates asking when specialization produces algebraic relations, but the arrow ideal above is an ordinary ideal in a path algebra. A tensor ideal needs a monoidal interpretation, a negligible ideal needs compatible trace data, and a Koszul claim needs its own graded algebra and exactness statements. The product tariff supplies none of these by itself. [Baur and Strassen, The complexity of partial derivatives](https://doi.org/10.1016/0304-3975(83)90110-X) · [Wilson and Zanasi, Categories of Differentiable Polynomial Circuits for Machine Learning](https://doi.org/10.1007/978-3-031-09843-7_5) · [Almost Koszul duality and rational conformal field theory](https://researchportal.bath.ac.uk/en/studentTheses/almost-koszul-duality-and-rational-conformal-field-theory/)

The parameter comparison is analogous to exceptional specialization and to the distinction between extending a marked witness and retaining an observable on larger domains. Semantic overlap and common output budgets alone cannot reconstruct the framed maps, just as semantic intersection need not supply a reusable prefix. General path-algebra module infrastructure, morphisms and classification of the realized framed representations, and computational diagram ideals remain exploratory. [Exceptional order](weighted-chart-product-cost.md) · [Maximal nonglobal domains](../eml/maximal-mel-domains.md) · [Semantic overlap](semantic-overlap-and-graded-support.md)

Issue #194 varies the last operand coefficient of the actual four-product diagram. At numerical input one, the resulting fixed-label representations carry a path ratio and parameter-dependent annihilators in the same path algebra. [Diamond quiver invariants](diamond-quiver-invariants.md)
