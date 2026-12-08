# Analytic formalisation frontier

[Research overview](README.md)

This is the historical Issue #74 planning and inspection record. Follow the [current analytic statements](../../lean/statements/eml.md) for outcomes of later commissions and the [roadmap](../../ROADMAP.md) for priorities.

[Issue #36](https://github.com/barriecooper/computational-representation-theory/issues/36)
implements the planning portion of the [strategic checkpoint](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7313051394).
The [claim dependencies](../evidence/README.md#claim-dependencies) identify accepted
evidence and what remains to formalise. The proposals below require
researcher approval before implementation, dependency changes, builds or CI changes.

## Source audit and dependency direction

Static inspection used upstream
[EML theory at `ef17fcf2b2177ddc542d16a4a453faa1a0a774bc`](https://github.com/barriecooper/eml-theory/tree/ef17fcf2b2177ddc542d16a4a453faa1a0a774bc)
and [Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).
Both Lake configurations name that Mathlib commit and both toolchain files
specify Lean 4.36.0. The source trees were accessible in this workspace.
No imports were elaborated and no builds or axiom audits were run for this
checkpoint. Prior CI evidence is linked in the claim map.

| Source and declarations | Hypotheses and application |
| --- | --- |
| [Upstream circuit syntax](https://github.com/barriecooper/eml-theory/blob/ef17fcf2b2177ddc542d16a4a453faa1a0a774bc/lean/Formalisation/Circuit.lean) | `DAG Var Const Gate n` has `Fin n` nodes, a designated output and two strictly earlier operands per gate. `DAG.gateCount` counts stored gates and `DAG.reachableGateCount` restricts to the output cone. `DAG.fold_unfoldAt` uses a common interpretation and `DAG.occurrenceTags_unfoldAt` preserves source tags. Neither cost includes scalar encoding. |
| [Upstream pointed evaluation](https://github.com/barriecooper/eml-theory/blob/ef17fcf2b2177ddc542d16a4a453faa1a0a774bc/lean/Formalisation/PointedEvaluation.lean) | `DAG.evalPointed` returns an optional holomorphic germ at a common base point given variable germs, constant germs and a lift value at each node. `liftedEML_defined` checks `exp lift = right.eval`. `CompatibleGerms` imposes leaf and gate equations on the root cone. `DAG.existsUnique_pointed` uses `PointedRegular` for the prescribed lifts. `DAG.evalPointed_unfold` pulls those lifts back along source tags. These signatures quantify over germs and specified lift values. They supply a candidate comparison *after* principal domain evaluation, by taking each lift to be the principal log value at the base point. |
| [Pointed subtraction](https://github.com/barriecooper/eml-theory/blob/ef17fcf2b2177ddc542d16a4a453faa1a0a774bc/lean/Formalisation/PointedSubtraction.lean) · [Multiplication](https://github.com/barriecooper/eml-theory/blob/ef17fcf2b2177ddc542d16a4a453faa1a0a774bc/lean/Formalisation/PointedMultiplication.lean) · [Arithmetic gadgets](https://github.com/barriecooper/eml-theory/blob/ef17fcf2b2177ddc542d16a4a453faa1a0a774bc/lean/Formalisation/PointedArithmeticGadgets.lean) | `pointedSubtraction_gateCount` gives 16 for either Boolean syntax choice. The zero-minuend case uses a shift. Multiplication uses a base-value-dependent shift to keep a needed sum nonzero and stores correction gates. These nonvanishing checks and chosen local lifts do not imply that the right operands stay in the slit plane on a prescribed domain. The principal small-wire fragments use uniform inequalities and different syntax. |
| [Upstream compiler](https://github.com/barriecooper/eml-theory/blob/ef17fcf2b2177ddc542d16a4a453faa1a0a774bc/lean/Formalisation/PointedArithmeticCompiler.lean) | `compiled_eval` requires the candidate germ to have the source output's germ value and uses the compiler's stored lifts. `compiled_allStored` succeeds at each stored index. `compiled_literal_origin` permits one and source literals. `compiled_gateCount` is exactly 3 + 13·sub + 26·add + 109·mul over stored source operations, giving at most 3 + 109·source gate count. These results support the local existential multiplication substitution. Principal safety, constant elimination and bit cost require separate arguments. |
| [Mathlib complex log](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Complex/Log.lean) · [Argument](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Complex/Arg.lean) · [Periodicity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Basic.lean) | `Complex.exp_log` takes a nonzero argument, and `Complex.log_exp` allows −π < im ≤ π. The principal evaluator must separately demand `Complex.slitPlane`, excluding the nonpositive real axis including zero. `Complex.exp_mem_slitPlane` checks that the normalised imaginary part avoids π. `Complex.mem_slitPlane_iff_arg` requires argument different from π and a nonzero input. `Complex.exp_periodic` supplies the period 2πi. |
| [Mathlib analytic log](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Complex/Analytic.lean) · [Analytic exp](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/ExpDeriv.lean) | `Complex.analyticAt_clog` requires slit-plane membership. `Complex.analyticAt_cexp` holds at every complex point. Compose at each point of the open defined locus, then use subtraction; this avoids demanding globally analytic extensions for individual wires. |
| [Mathlib polynomial identity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Roots.lean) · [Composition coefficients](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Eval/Degree.lean) | `Polynomial.eq_of_infinite_eval_eq` over a domain requires infinitely many agreement points. Apply over ℂ to the polynomial and its translate. `coeff_comp_degree_mul_degree` requires positive inner degree (expressed as nonzero `natDegree`), but gives only the leading coefficient. The nonperiodicity proof needs the next coefficient of the translated polynomial minus the original, or a separate growth argument. |
| [Upstream directional jets](https://github.com/barriecooper/eml-theory/blob/ef17fcf2b2177ddc542d16a4a453faa1a0a774bc/lean/Formalisation/DirectionalJets.lean) · [Polynomial recovery](https://github.com/barriecooper/eml-theory/blob/ef17fcf2b2177ddc542d16a4a453faa1a0a774bc/lean/Formalisation/PolynomialRecovery.lean) | `compileDirectionalJets_homogeneous` requires compatible germs and reachability and proves homogeneity in the input direction at each Taylor order. `recoverPolynomialDAG_cost` gives the stored count `c.gateCount * emlBinaryCost d + m + d` for arity `m` and truncation degree `d`. Semantic recovery in `recoverPolynomial_computes_freeLeaf` also requires compatible base values and pointed output equal to the germ of a polynomial of degree at most `d`. |
| [Upstream permanent transfer](https://github.com/barriecooper/eml-theory/blob/ef17fcf2b2177ddc542d16a4a453faa1a0a774bc/lean/Formalisation/PermanentTransfer.lean) | `permanent_no_polynomial_size_regularPointed_of_no_freeLeaf` assumes exclusion of polynomial-size free-leaf witnesses for the permanent. `permanent_eventually_no_regularPointed` assumes a polynomially bounded budget and eventual arithmetic lower bounds exceeding every polynomial power. The external certificate and verified adapter into this witness model are unresolved. This reduction is outside the vertical slice. |

### Reuse options

- **Pinned upstream syntax.** A one-way dependency would avoid duplicating
  binary DAG syntax and permit direct comparison with pointed evaluation.
  The shared pins support a compatibility hypothesis. The upstream
  `formalisation` package exports the broad `Formalisation` library and sets
  `warningAsError`. Transitive resolution, selected-import build cost and
  audit coverage remain untested. Mathlib ships an Apache-2.0 licence.
  The pinned upstream tree has no tracked licence or notice file, so
  confirm reuse and distribution rights before adopting it as a dependency
  or copying code. Clone access here establishes source availability for
  this workspace.
- **Small adapter.** When a result actually needs both models, map a binary
  single-output circuit to the project operand DAG, preserve the two port
  positions, output, reachable cone and gate count, and interpret scalar
  boundaries with explicit values. A separate comparison can send a
  principal assignment on an open domain to compatible pointed germs at
  one point. Requiring the converse would conflate local lift data with
  domain-wide branch safety. Place the incidence bridge at the point where
  assignment transport, unfolding or cost accounting is needed.
- **Principal domain layer over existing project syntax (recommended first).**
  Specialise `OperandDAG` to one coordinate, scalar labels, one output and
  binary EML gates. Define the domain-specific partial operation once and
  use it in analytic proofs. This reuses existing project reachability
  and ordered ports with the existing Mathlib dependency. Compare with
  upstream by specification until a checked bridge justifies the
  dependency and its cost. Scope the first pilot to one output and avoid
  translating proofs through general incidence assignments.

## Proposed bounded commissions

Use `D(1,r) = {z : ℂ | ‖z-1‖ < r}`. A principal circuit has a coordinate leaf,
constant leaves of the chosen scalar convention and binary gates
`exp(u) − Log(v)`. Define `DefinedOn(C,U)` by successful partial evaluation
of the designated output at each point of `U`, requiring both operands
recursively and checking every reachable right operand against the slit
plane. Representation also requires equality with the requested function
throughout `U`. Use stored gate count for constructed circuits and state
reachable gate count separately when pruning or proving a lower bound.

### 1. Principal evaluation and the first semantic pilot

**Statements.** For every circuit the defined locus of its output is open
and the output is analytic at every point of that locus. Equivalent
evaluation on the retained cone preserves output and definedness.
The main pilot uses
`E(1,E(z,1))`: it is defined at `z` iff `exp z ∈ slitPlane`, and for every
`z` with `|im z| < π` its output is `exp 1 − z`.
For the one-only convention, a defined evaluation at real input
has real values at every reachable vertex.

**Proof and acceptance.** Induct on operand rank using continuity and
analytic composition. Use the strict strip bound for the displayed
identity, and the positive-real log for real preservation. Test a negative
real right operand, zero, and `z = ±πi` for the reflection, including the
endpoint where Mathlib's total log-exp identity still holds. Include an
unreachable invalid gate that cannot poison the output. Review that a fixed
wrong scalar assignment cannot be accepted under the one-only convention,
and that the reflection theorem covers an entire nonempty strip. This gives
a reusable branch-sensitive semantic theorem before any compiler work.

### 2. Safe arithmetic fragments

**Statements.** On an open domain on which input circuits are defined,
prove the following uniform extensions by constant-size EML fragments
above supplied constant wires.

- If `|im W| < π` throughout, a real shift fragment returns `W+δ` given
  closed real log wires for positive `A,B` with `B−A=δ`.
- For a right-half-plane wire `F` and positive real `c`, the scaling
  fragment returns `cF` with the appropriate closed real log and shift
  parameters. For `Re A > 0` and `|im B| < π`, subtraction returns `A−B`.
- For `‖u‖, ‖v‖ < 1/2`, the shifted fragments return `u+v`, `u−v` and
  `uv`. In particular `‖u²‖ < 1/2`. Closed principal constant-one
  circuits produce each rational scalar and the required real logs of
  positive constants used in these constructions.

**Proof and acceptance.** Use the [small-wire recipe](../mathematics/eml/bounded-strip-polynomials.md#arithmetic-on-small-wires)
and check every inner right operand. The main inequalities place `1+u`
and `1+v` in the sector of angle less than π/4 in absolute value, so the
product is in the right half-plane. Prove substitution for shared input
references and count added gates with the scalar overhead explicit.
Test zero, both signs of a rational, and a large positive scaling whose
output leaves the small-wire region. Keep the reciprocal and real-log
scalar proof small enough to split into its own PR if needed. The centred
strip normalisation can be shared with the disk construction. General
polynomial compilation and translated-strip rotation are optional successors.

### 3. Constant-one powers on disks

**Statement.** For each real `0 < r ≤ π` there exist natural `a,b` such that
for every `n ≥ 1` there is a constant-one principal circuit with at most
`a*n+b` stored gates, defined throughout `D(1,r)), with output
`z ↦ z^(2^n)`.

**Proof and acceptance.** Use the [disk construction](../mathematics/eml/principal-power-domains.md#a-construction-on-disks-up-to-radius-pi).
Choose integers `C>r` and `B>2(1+r)`, normalise to `z/B`, iterate small
squaring, and restore using a closed `B^(2^n)` built by n positive-real
squarings. Review sharing and charge the restoration log and scalar wires.
Test the open disk at π, the boundary case `r=1`, and evaluation at zero
when `r>1`. A construction for each point using a different local circuit
would fail acceptance. The faster cutoff-domain bound and minimality of
gate count are separate targets.

### 4. Periodicity and the sharp threshold

**Statements.** If `U` contains zero, a principal circuit defined on `U`
has no reachable use of the coordinate as a right operand. For any
`z,w ∈ U` with `exp z = exp w`, every reachable gate has equal values at
`z,w`. If `U` is open, contains zero and has a pair differing by `2πi`, any polynomial
represented by a gate output is constant. Consequently for `r>0` and
`n≥1`, a constant-one principal circuit represents `z ↦ z^(2^n)` on
`D(1,r)` iff `r≤π`. The impossibility half allows arbitrary fixed scalar
leaves.

**Proof and acceptance.** Induct on rank, treating the direct coordinate
on the left via equality of exponentials. For `r>π`, the points
`1−πi, 1+πi` belong to the disk and give a nonempty open overlap with its
translate. For a polynomial of degree `d≥1` and nonzero period candidate
`t`, the coefficient of degree `d−1` in `p(X+t)−p(X)` is
`d*t*leadingCoeff(p)`, nonzero over ℂ. This coefficient step and the
infinite overlap are the main library proof obligations. Test a
coordinate-leaf output, which can represent `z`, and a constant-leaf
output. Check the excluded application to existential lifts, for which
`exp z` admits the domain-wide lift `z` even when principal safety fails.
The upper-bound proof joins this obstruction only after its independent
review.

### 5. Later polynomial ODE and conditional multiplicity

**Statements.** Let a circuit with at most `s` reachable gates have a
holomorphic existential witness on a neighbourhood of zero. Construct
a polynomial vector field of degree at most `2s+1` and an analytic
trajectory through a nonsingular point in dimension `N=5s+2` with
arbitrary scalars or `N=3s+2` with scalar one. A polynomial of degree at
most one along the trajectory gives the output germ. Separately, assume
as a theorem parameter that every degree-at-most-`p` polynomial along a
nonsingular complex polynomial trajectory of dimension `N` and field
degree at most `q` has order at most `2^(N+1)*(p*q)^N` whenever its germ
is nonzero, `p=N−1` and `q≥1`. For an output `z^(2^n)`, conclude
`2^n ≤ 2^(N+1)*((N−1)*(2s+1))^N`. The asymptotic consequence can follow
as a separate arithmetic estimate.

**Proof and acceptance.** Use the [local ODE construction](../mathematics/eml/bounded-strip-polynomials.md#local-multiplicity-bound-at-zero)
with input derivative one, exponential and reciprocal coordinates, and
zero padding. Audit the degree induction and scalar-leaf counts.
Check leaf output, zero output germ (excluded by the order premise),
and failure to apply at a boundary point. Match the explicit parameter
to Binyamini’s Corollary 1 before relying on the numerical bound.
A Lean declaration must take that hypothesis explicitly and pass the
transitive axiom audit. Global classification and the Brownawell
independence input need a separately approved statement of the functions,
coefficient class and independence hypotheses.

## Checkpoints and decisions

Approve the domain representation, scalar convention, exact first
statement, dependencies and bounded proof budget before starting. At the
first review require definedness, analyticity and the reflection identity
with boundary controls at the exact reviewed revision. After safe
fragments, check that the disk proof uses those statements directly with
explicit closed scalar costs. Before returning to broader exploration,
review both directions of the sharp threshold and enumerate which
dependency edges still rely on prose or external hypotheses. The ODE
encoding stands on its own after that review. A blocked permanent
certificate does not gate this sequence.

For approved Lean work use the [existing project verification policy](../../lean/README.md#reproduce-the-verification)
and agree how any new modules enter the audited closure. Record exact
commands, revisions, results and limitations in each proof PR. The
researcher decides any upstream dependency, licence or audit changes, and
whether the later incidence bridge or broader strip work justifies a
separate commission.

## Selective formalisation after PR #73

These are candidate statements in mathematical notation for [Issue #74](https://github.com/barriecooper/computational-representation-theory/issues/74). Source inspection uses the unchanged Lean 4.36.0 toolchain and Mathlib revision listed above. The statements and proposed proofs await independent review and separate implementation approval.

### Principal EML on disks

The two analytic statements below were checked on the pinned toolchain and accepted in [PR #77](https://github.com/barriecooper/computational-representation-theory/pull/77), at merge commit `1e2e4e516e2c6ffd736a385232c5a297dacdc1fe`. The conditional lower bound retains the external multiplicity premise. Radius one is covered by a separate [exploratory note](../mathematics/eml/principal-power-domains.md#the-radius-one-boundary). [Lean evidence](../../lean/README.md#logarithmic-disk-power-bounds) · [Independent review](https://github.com/barriecooper/computational-representation-theory/pull/77#issuecomment-7339414349)

**Logarithmic upper construction.** For every real $0<r<1$, there exist natural numbers $A_r,B$ (with $B$ independent of $r$) such that for every $n\ge0$ there is a finite ranked principal circuit $C$ with one coordinate input and scalar valuation `scalarOne`, with

```math
 C.\mathrm{Represents}(\mathrm{scalarOne},D(1,r),z\mapsto z^{2^n}),
 \qquad \mathrm{storedGateCount}(C)\le A_r+B(1+\mathrm{Nat.log}_2(n+1)).
```

For uniformity, the statement may quantify $B$ before $r$. The fixed synthesis cost for the shift belongs in $A_r$. There is a coordinate-only case at $n=0$.

Use the [shifted-log proof](../mathematics/eml/principal-power-domains.md#a-fast-construction-away-from-zero) with $a\in\mathbb N_{>0}$ and $a+\log(1-r)>0$. The triangle inequality gives $`\|z\|>1-r`$ and $\mathop{\mathrm{Re}} z>0$ on the entire disk. `Complex.log_re`, real log monotonicity and the principal argument bounds give the strip and half-plane hypotheses for `log_represents`, `subtraction_represents` and `zeroSubtraction_represents`. Use the latter two to form $S=a+\mathop{\mathrm{Log}}z$. A candidate implementation of $P=2^nS$ reuses the existing eight-gate positive scaling certificate with $p=1$, $q=1+t$ and $t=n\log2$. Build $t$ from the bootstrap wires by binary doubling and addition of $\log2$ with a shared accumulator, replacing the linear iteration in the [scale-data pattern](../../lean/README.md#principal-eml-scale-data). All accumulator values are nonnegative reals. The general positive-minuend addition has a strict positivity hypothesis, so start at the highest nonzero bit, or handle zero separately. Use the supplied zero wire for $\log p$ and a shift and log for $\log q$. Construct $2^na$ by applying the same scaling data to the fixed positive wire $a$. Subtract it from $P$ with `subtraction_represents` and exponentiate the resulting $2^n\mathop{\mathrm{Log}}z$ on the left of an EML gate. Its imaginary part can exceed $\pi$. The right input to the final gate is one. The identity follows from the exponential natural-power rule and `Complex.exp_log`.

The [existing fragment interface](../../lean/Incidence/PrincipalEMLFragments.lean) preserves old evaluations and adds stored counts. The [shift and scale proofs](../../lean/README.md#principal-eml-arithmetic-and-scaling) supply fixed increments; the new cost argument should bound binary iteration length using Mathlib's `Nat.log` and count old wires once. The existing integer bank is suitable for $a$, whose size depends on $r$. Building $2^n$ by that bank or repeatedly doubling $t$ would miss the target. Check $n=0$, a power-of-two boundary, a nonzero trailing bit and a disk near radius one. The checked construction uses the shared binary accumulator and the universal coefficient $B=44$.

**Conditional lower consequence.** Given `PolynomialMultiplicityEstimate`, $n>0$, a principal circuit with any fixed scalar valuation, and `Represents` for $z\mapsto z^{2^n}$ on a neighbourhood of zero, let $s$ be its distinct reachable gate count. Prove

```math
 (\log 2)n\le 17s\log(n+2)
 \quad\text{and hence}\quad
 s\ge\frac{(\log 2)n}{17\log(n+2)}.
```

Corollaries use the stored count and $1<r\le\pi$. The neighbourhood and valuation may vary with $n$. Use [`Represents.power_multiplicity_bound`](../../lean/Incidence/HolomorphicEMLODE.lean) and its positive count. For the numerical lemma split $s<n$ and $s\ge n$. In the first case use $3s+2\le5s$, $3s+1\le4s$, $3s(s+1)\le(n+2)^3$ and $\log 2\le\log(n+2)$. Check positivity before using Mathlib's `Real.log_le_log_iff`, `Real.log_mul`, `Real.log_pow` and dividing. The second case uses $\log 2\le\log(n+2)$ directly. The logarithmic inequality and the quotient bound are checked in Lean conditional on the external Binyamini estimate. The external permanent certificate and adapter and effective scalar and branch costs remain outside these statements.

### Algebraic polynomial lifts

[Issue #80](https://github.com/barriecooper/computational-representation-theory/issues/80) implements the fixed square case with local pinned verification. The [Lean statement index](../../lean/README.md#algebraic-polynomial-lifts) records the checked scope and pending independent review.

Work over $\mathbb C$ with $m\ge1$, $F$ an $m$-tuple of polynomials in $x,y$, $J=D_yF$, $\Delta=\det J$. Embed coefficients into the enlarged polynomial ring before introducing independent coordinates $R$ or $B_{ij}$. For a field $U$ let $D_U P=\sum_i U_i\partial_iP$. Propose the following universal polynomial identities, valid throughout the ambient polynomial ring.

- Reciprocal field $U=(1,V,-R^2H)$, $V=-R\mathop{\mathrm{adj}}(J)F_x$, $`H=\Delta_x+D_y\Delta\,V`$. For $C=R\Delta-1$, $D_U C=-RHC$ and $D_U F=-CF_x$.
- Inverse field $U=(1,-BF_x,-BKB)$, $K=D_U J$ computed from the $x,y$ components. For $E=BJ-I$, $D_U E=-BKE$. On evaluation at a point with $E=0$, infer $D_U F=0$ using that a square left inverse over $\mathbb C$ is also a right inverse.
- For component total degrees at most $d\ge2$ set $a=m(d-1)$. Bound the reciprocal profile by $(m+2,2a+2)$ and the inverse profile by $(1+m+m^2,2d)$, with the first coordinate the exact dimension. Intermediate bounds for the reciprocal case are $\deg\Delta\le a$, $\deg V\le a+1$, $\deg H\le2a$. The inverse case has $\deg V\le d$ and $\deg K\le2d-2$. Treat constant nonzero pivots by substitution in separate lemmas, with affine, empty and empty-regular-locus cases as controls. Use upper bounds componentwise, including zero components.

Use pinned Mathlib's `Matrix.mul_adjugate` and `Matrix.adjugate_mul`, `MvPolynomial.pderiv_mul`, `pderiv_monomial`, `totalDegree_add` and `totalDegree_mul`. The derivative degree drop needs a support/monomial argument unless a reusable bound is found. Determinant and adjugate degree bounds need a finite-product bound and a minor expansion, including the $1\times1$ empty minor. Reuse the polynomial-coordinate conventions of the [existing ODE encoding](../../lean/Incidence/HolomorphicEMLODE.lean) where they fit. This first commission targets the claims in the [reviewed lift note](../mathematics/transformations/regular-implicit-differential-presentations.md#local-correspondence) at the algebraic level. Germ correspondence additionally requires local holomorphic existence and uniqueness and the analytic chain rule. General IFT and singular-locus geometry are outside the first commission. The overlap with Binyamini’s implicit Noetherian systems is recorded in the lift note.

### Block recursion and controls

After the algebraic lift, take a finite topological ordering of nonempty paired square blocks, with each residual depending only on $x$, its own block and earlier parents. For every choice of reciprocal and inverse pivots, build $W_i=F_{i,x}+\sum_{j\in P_i}J_{ij}V_j$ and its velocity by the corresponding single-block formula with $W_i$ in place of $F_x$. Prove the defect identities above blockwise for the assembled field. For nonempty regular locus and residual degree bound $q_i+1$ in block $i$, use weights $w_i=s_iq_i+\epsilon_i$ (reciprocal) and $w_i=q_i+b_i$ (inverse), with $s_i$ the block size and retention indicators $\epsilon_i,b_i$. Prove $`\deg V_i\le L_i=w_i+\max(\{0\}\cup\{L_j:j\in P_i\})`$ by topological induction, and prove degree bounds $\delta_i+1+L_i$ for retained reciprocal updates and $q_i+1+L_i$ for retained inverse updates, with $\delta_i=\deg\Delta_i$. The coordinate count is $1+\sum_i s_i+\sum_{i\in R}\epsilon_i+\sum_{i\in B}b_is_i^2$. Constant pivots must satisfy the substitution hypotheses of the [reviewed mixed-lift calculation](../mathematics/transformations/admissible-block-coarsenings.md#mixed-lifts).

Start with a fixed topological order supplied as data. Verify parent-variable support explicitly and separate ancestor bounds from exact degree after cancellation. The graph algorithm and admissibility of SCC coarsening can follow after this interface stabilises. A subsequent small commission can reproduce the six independent pairs with reciprocal groups of sizes $1,2,3,6$ and exact profiles $(19,5),(16,9),(15,13),(14,25)$. To recover the reviewed mixed-family trade-off, show a nonzero highest coefficient for each reciprocal group and use the auxiliary lower count at each degree cap, including dense inverse groups of size $g$ pairs costing $4g^2$ auxiliaries. This compares a fixed residual system, pairing and construction family. Shared operation costs and optimisation over presentations require separate specifications.
