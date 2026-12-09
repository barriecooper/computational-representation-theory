# Quantitative transformations

[Statement index and pinned verification](../README.md) · [Topic exposition](../../docs/mathematics/transformations/README.md)

## Algebraic polynomial lifts

[PolynomialLift.lean](../CRT/Transformations/PolynomialLift.lean) fixes a square residual
$F$ over $\mathbb C$ with variables $x,y_1,\ldots,y_m$. The Jacobian $J=D_yF$,
determinant $\Delta=\det J$ and partial $F_x$ are formed in the base ring.
The two ambient rings rename the base variables and adjoin independent
coordinates $R$ or $B_{ij}$. The derivation sends each generator to its
field component and agrees with $D_U P=\sum_i U_i\partial_i P$.

| Lift | Field and defect | Checked ambient identities |
| --- | --- | --- |
| Reciprocal | $V=-R\mathop{\mathrm{adj}}(J)F_x$, $`H=\Delta_x+D_y\Delta\,V`$, $U=(1,V,-R^2H)$, $C=R\Delta-1$ | $D_U C=-RHC$, $D_U F=-CF_x$ |
| Inverse matrix | $V=-BF_x$, $K=D_U J$ computed from $(1,V)$, $U=(1,V,-BKB)$, $E=BJ-I$ | $D_U E=-BKE$, $D_U F=(I-JB)F_x$ |

The inverse-locus theorem evaluates the polynomials at an ambient point
and uses $BJ=I$ to obtain $JB=I$ over $\mathbb C$, so $D_U F=0$ there.
Analytic germ correspondence is covered by the
[reviewed mathematical argument](../../docs/mathematics/transformations/regular-implicit-differential-presentations.md#local-correspondence).

[PolynomialLiftDegree.lean](../CRT/Transformations/PolynomialLiftDegree.lean) bounds
total degree componentwise. For $m\ge1$ and $\deg F_i\le d$ with $d\ge2$,
put $a=m(d-1)$. The determinant and adjugate bounds are $a$ and
$(m-1)(d-1)$, respectively. The reciprocal velocity and slope bounds are
$a+1$ and $2a$. The inverse velocity and slope bounds are $d$ and $2d-2$.
The resulting dimension and degree profiles are $(m+2,2a+2)$ and
$(1+m+m^2,2d)$. A profile lists the exact ambient coordinate count and
the upper bound for the degree of every field component.

The partial-derivative bound uses truncated natural subtraction and
includes zero and constant polynomials. The determinant proof starts
with the empty determinant, which also covers the $1\times1$ adjugate
minor. For affine residuals, both slopes vanish and each full field has
degree at most one. General constant-pivot reductions remain deferred.

## Ordered block polynomial lifts

[BlockPolynomialLift.lean](../CRT/Transformations/BlockPolynomialLift.lean) fixes finitely
many blocks in a supplied topological order. Coordinates are tagged by block, and
the input and auxiliary coordinates embed by the two injections into a sum.
The support condition on each residual permits the input, its own block and
its declared parents. `jacobian_zero` and `jacobian_zero_above` prove the
corresponding zero blocks. `velocity_eq` gives the forward recursion with the
two branch formulas `reciprocal_velocity` and `inverse_velocity`.

The `reciprocal_residual` and `inverse_residual` identities use the forcing
term with all parent velocities. The `reciprocal_defect` and `inverse_defect`
identities use the full ambient derivation, including auxiliary directions.
The two `eval_…_residual` theorems show that the evaluated residual
derivative vanishes wherever the corresponding evaluated defect vanishes.

[BlockPolynomialLiftDegree.lean](../CRT/Transformations/BlockPolynomialLiftDegree.lean)
checks the exact raw coordinate count in `card_ambient`. `degree_velocity`
bounds each velocity by `bound`, with weights $s_iq_i+1$ or $q_i+1$ and
parent maximum including zero. Here block $i$ has $s_i$ coordinates and
residual degrees at most $q_i+1$. `degree_delta` gives the determinant bound.
The update theorems give the bounds $\delta_i+1+L_i$ for a determinant of
positive degree $\delta_i$ and $q_i+1+L_i$ for inverse updates when $q_i>0$.
All auxiliary coordinates are retained in this construction. Omitting a
constant pivot requires a separate invariant substitution proof.

[IndependentPairProfiles.lean](../CRT/Transformations/IndependentPairProfiles.lean) checks
the six-pair counts and nondominance in the mixed group model with the reviewed
degree labels $4g+1$ and $3$ for reciprocal and inverse groups of $g$ pairs.
The label comparison quantifies over all lists of nonempty groups covering
six pairs. Its scope is the stated construction family.

[IndependentPairDegree.lean](../CRT/Transformations/IndependentPairDegree.lean) proves
exact degree $4g+1$ for the expanded reciprocal update when $g>0$.
Specializing one $v$ to zero and all other variables to a single variable
leaves one term of strictly highest degree. The proof also bounds every
monomial in the unspecialized update. The link from the expanded expression
to the recursively assembled field and the exact inverse-group degree
remain reviewed mathematical calculations.
[Reviewed block and coarsening calculations](../../docs/mathematics/transformations/admissible-block-coarsenings.md) ·
[Issue #82](https://github.com/barriecooper/computational-representation-theory/issues/82)


## Based presentation contractions

[`Contraction`](../CRT/Transformations/PresentationContraction.lean#L20) packages maps
in both directions, the two split identities and an endpoint homotopy for
rectangular matrices over a commutative ring. [`Contraction.trans_assoc`](../CRT/Transformations/PresentationContraction.lean#L87)
and [`Contraction.map_trans`](../CRT/Transformations/PresentationContraction.lean#L116)
check composition and entrywise base change. The constructors are
[`rowChange`](../CRT/Transformations/PresentationContraction.lean#L125),
[`schur`](../CRT/Transformations/PresentationContraction.lean#L193) and
[`append`](../CRT/Transformations/PresentationContraction.lean#L209), with supplied
inverses where required. [`ChargedOperation.counts_append`](../CRT/Transformations/PresentationContraction.lean#L291)
and [`counts_output_sum`](../CRT/Transformations/PresentationContraction.lean#L299) concern
operand-erased operation lists. The nonlinear graph comparison and full
schedules are reviewed prose. [Mathematical scope](../../docs/mathematics/transformations/presentation-contraction-composition.md) · [Acceptance](https://github.com/barriecooper/computational-representation-theory/issues/86#issuecomment-7344599900)

## Reciprocal partition transport

For a fixed independent-pair partition over a commutative ring with the
specified determinant units, [`fiberEquiv`](../CRT/Transformations/PartitionWitness.lean#L23)
keeps retained pair values fixed. The common localization, corrected
polynomial representatives and selected evaluated chain maps and homotopies
have separate certificates. [`partitionTransportCharge_eq`](../CRT/Transformations/PartitionWitness.lean#L133)
charges $4n$ multiplications for the two ordered reconstructions with
supplied determinants and reciprocals. Preparation, inverse generation,
Jacobian and homotopy application have separate schedules and costs.
[Definitions, dependencies and scope](../../docs/mathematics/transformations/reciprocal-partition-certification.md)

## Specialization and reciprocal obstructions

The module [CRT.Transformations.Specialization](../CRT/Transformations/Specialization.lean) checks coefficient
specialization of polynomial readings, residuals and evaluated Jacobians.
The scaled-row example gives extra solutions at zero and the duplicated row
has a cokernel obstruction despite identical solutions. The graph append
contracts in every fibre. The localized reciprocal section loses its witness
at zero while its square reading extends algebraically. The
[declaration index](../../docs/mathematics/transformations/specialization-certification.md) gives the
explicit witness classes and schedule assumptions.


## Affine Jacobian comparison and degeneration

For ordered graph edge residuals, `Graph.jacobian_action` identifies the linear action of actual evaluated partial derivatives with the binary graph coboundary. The cokernel equivalence takes each edge representative to the same graph class. `Graph.eval_dual_residual` computes first-order errors at a solution, and `glued_defect_class` identifies the interface residual class with the negative of the connecting class. In the parallel-edge family, specializing both scaled rows gives rank one away from zero and rank zero at zero, with an explicit base-ring torsion class. [Definitions and controls](../../docs/mathematics/transformations/affine-jacobian-comparison.md)
