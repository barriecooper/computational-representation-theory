# Domain-dependent EML complexity

[Statement index and pinned verification](../README.md) · [Topic exposition](../../docs/mathematics/eml/README.md)

## Shared analytic corrections

[Jet matching](../../docs/mathematics/eml/jet-matching.md) · [Interface sequence](incidence.md#interface-exactness-and-symmetry)

For every positive order, [CompositionalTest.tables](../CRT/Analytic/EML/CompositionalTest.lean) identifies a two-table polynomial test with existence of convergent germs realizing a requested increment. [MatchedCircuits](../CRT/Analytic/EML/MatchedCircuits.lean) checks common branch safety for finite ranked circuit families. [JetRepair.best](../CRT/Analytic/EML/JetRepair.lean) transfers the exact minimum squared error. [SignalExtension](../CRT/Analytic/EML/Results/SignalExtension.lean) transfers failure of equivariant splitting at regular pairs. These results keep the circuit and base data fixed.

## Principal EML evaluation

The [principal semantics](../CRT/Analytic/EML/Principal.lean) interprets a one-output
binary DAG with one complex coordinate and fixed complex values for its scalar
labels. `eval_eq_of_reachable` characterizes the partial output by the equations
on the reachable cone. `isOpen_defined`, `analyticOnNhd_output`, and
`eval_eq_some_of_safe` give an analytic complex-valued extension on the safe
locus. `real_on_reachable` applies when all scalar labels have value one, the
input is real, and the output is defined. The [reflection and controls](../CRT/Examples/Analytic/EML/Examples.lean)
give the two-gate count, exact principal definedness, the strip identity
`exp 1 - x`, and the excluded cases.

The binary syntax carries no logarithm branch data. In general semantics a
reachable gate can have an operand-domain branch or a holomorphic lift on the
input domain that satisfies `exp (ell_g x) = v_g x`. Such a lift need not factor
through a logarithm on the operand image. Distinct occurrences can have
different lifts, with one coherent lift at each shared gate. A future
principal-to-existential inclusion can use the principal log of each reachable
right operand where the principal evaluator is defined. See [Issue #38](https://github.com/barriecooper/computational-representation-theory/issues/38).

## Principal EML fragments

[Issue #41](https://github.com/barriecooper/computational-representation-theory/issues/41)
extends a base DAG with [ranked gate fragments](../CRT/Analytic/EML/Fragments.lean).
Each original vertex is embedded once, with its node, ordered operand edges and
partial evaluation preserved. New gate operands select existing wires or
earlier new gates. This permits repeated operands and shared constants without
duplicating their producers. The stored gate count increases by exactly the
number of appended vertices.

| Fragment | Added stored gates | Hypotheses throughout the domain |
| --- | ---: | --- |
| Real shift by `b - a` | 4 | The operand is in the open strip `abs (im w) < π`. Supplied wires give `Log a`, `Log b`, and one, with `a, b > 0` real. |
| Principal logarithm | 3 | The operand lies in the slit plane. A supplied wire gives one. |
| Subtraction | 5 | The minuend has positive real part and the subtrahend is in the open strip. A supplied wire gives one. The three-gate logarithm is included. |
| Subtraction from zero | 9 | The subtrahend is in the open strip. Supplied wires give a real `r > 0`, `Log (r + 1)`, zero, and one. |

The circuit and scalar valuation are fixed throughout the domain. Each
representation theorem implies uniform definedness via `Represents.definedOn`.
The counts start above the supplied wires, whose existing producers belong to
the base circuit. Closed synthesis from one is outside this result. The
certificates use principal logarithms on the slit plane. General holomorphic
lifts require their own witnesses and can use different values.

The [controls](../CRT/Examples/Analytic/EML/Examples.lean) check a nonzero real shift,
rejection at both strip boundaries, rejection of zero as the input of the
logarithm fragment, subtraction from zero using `r = exp 1 - 1`, and subtraction
with a shared operand wire.

## Principal EML arithmetic and scaling

[`PrincipalEMLArithmetic.lean`](../CRT/Analytic/EML/Arithmetic.lean) reuses
the ranked fragments with the original wires embedded in each extension.
`WireValue` gives the supplied wire values throughout the input domain under
one fixed scalar valuation. Each `Represents` theorem gives uniform principal
definedness via `Represents.definedOn`.

| Circuit | Added stored gates | Required supplied wires besides operands |
| --- | ---: | --- |
| Small subtraction | 13 | Zero, `Log 3`, one |
| Small addition | 22 | Two, zero, `Log 3`, one |
| Small multiplication | 68 | Two, zero, `Log 2`, `Log 3`, one |
| Positive scaling on the right half-plane | 8 | `Log p`, `Log q`, one, with `p,q > 0` and `q - p = log c` |
| Positive scaling of a small wire | 17 | Zero, `Log 2`, `Log p`, `Log q`, `c`, one, with the same relation |

Small operands have norm strictly less than one half. Shifting the minuend
by two makes its real part positive. Subtracting the second operand, or its
negation for addition, leaves the imaginary part strictly below one in
magnitude before the downward shift. For scaling, any `c > 0` admits the
required shift data, for example `p = 1 + max 0 (-log c)` and
`q = 1 + max 0 (log c)`. The principal logarithm of the right-half-plane
input has imaginary part strictly below `π/2` in magnitude. For small
scaling, the initial real shift by one makes the input's real part greater
than one half. The scaled intermediate still has positive real part, and
the final subtrahend is the supplied real scale. The scaled result has no
strip or magnitude bound.

The costs are increments above the supplied circuit. Producing any supplied
wire, including the scale-dependent logarithms, is outside these increments.
The results concern principal evaluation. Closed synthesis from one and
general holomorphic lifts require separate evidence. The examples exercise
shared input wires on the whole small disk and scaling `i/4` by `100` to
`25i`, whose imaginary part exceeds `π`. The multiplication controls cover zero, opposite signs, a nonreal
product and a square that uses the same input wire twice.

Multiplication forms `A = u + 1` and `B = v + 1`, both with real part
greater than one half and argument magnitude less than `π/4`. The general
shifted addition applies to `Q = Log A` and `R = Log B` because
`Re Q > -log 2 > -2` and the imaginary part of their sum has magnitude
less than `π/2`. Exponentiating gives `AB` with positive real part.
The final subtraction uses the separately constructed `u + v + 1`,
whose imaginary part has magnitude less than one. The gate count includes
22 for the original sum, 4 to shift that sum, 14 for the two shifted logs,
22 for their sum, 1 for exponentiation and 5 for the final subtraction.

## Closed constant-one scalars

[Issue #46](https://github.com/barriecooper/computational-representation-theory/issues/46)
commissions [scalar synthesis](../CRT/Analytic/EML/Scalars.lean) with
one scalar leaf under `scalarOne`, accepted in [PR #47](https://github.com/barriecooper/computational-representation-theory/pull/47). The `Closed` predicate rules out
coordinate vertices throughout the stored graph. Each representation
theorem uses the same valuation for every complex input.

The bootstrap computes `e = E(1,1)`, `0 = E(1,E(e,1))`,
`t = E(1,e) = e-1`, and the three-gate principal logarithm of `t`.
Then `d = E(Log t,e) = e-2` and `2 = E(1,E(d,1))`.
The log of two and zero supply the two log wires for the shift by one.
The shift gives three, followed by its principal log. Every right operand
is one, a positive real, or the exponential of a real, so all branch
checks use the positive real axis. The bootstrap stores exactly 20 gates.

`positiveIntegers n` supplies all integers from one through `n+1`, using
the existing one, two and three wires. Each successor above three adds
four gates and embeds every old vertex once, preserving its ordered
operand edges and evaluation. `positiveInteger n` selects the last wire
as output at no added gate cost, for a total of `20 + 4 * (n - 2)`.

`positiveRational m n` selects the positive numerator `m+1` and denominator
`n+1` from a single bank. Two three-gate logarithms, a 13-gate shifted
subtraction and a one-gate exponential implement
`exp(Log(m+1) - Log(n+1))`. Both logs are real and the first is
nonnegative, which gives the shifted subtraction's half-plane and strip
hypotheses. The total is `40 + 4 * (max m n - 2)`. `positiveReciprocal n`
uses numerator one for a total of `40 + 4 * (n - 2)`. These are stored
counts with natural-number subtraction. The
[controls](../CRT/Examples/Analytic/EML/ScalarExamples.lean) also check five,
one quarter and five thirds.

## Principal EML scale data

[Issue #48](https://github.com/barriecooper/computational-representation-theory/issues/48)
uses the [scale data module](../CRT/Analytic/EML/ScaleData.lean) above
an existing circuit with wires for one, zero, $\log 2$, $\log 3$, and a
positive real base $B \ge 1$. The circuit and valuation are fixed throughout
the domain. The three-gate principal logarithm computes the real
$t = \log B \ge 0$, and one exponential of the supplied log of two gives
the shared wire for two.

| Construction | Output scale $c$ | Shift parameters $(p,q)$ | Added stored gates |
| --- | --- | --- | ---: |
| Normalization | $B^{-1}$ | $(1+t,1)$ | $21$ |
| Restoration after $k$ doublings | $B^{2^k}$ | $(1,1+2^k t)$ | $12 + 22k$ |

Each certificate supplies wires for both shift parameters and their
principal logarithms, and proves $q-p = \log c$. Both constructions
reuse zero as the principal logarithm of one. A four-gate shift followed
by a three-gate logarithm produces the other parameter and its log.
Normalization uses the same $t$ for the shift and for the nine-gate
negation followed by a single exponential. At each restoration step
`shiftedAddition` selects the same prior log wire at both operands and
adds exactly 22 gates. The iteration type records the value
$2^k t$, its nonnegativity, and the exact accumulated count for every $k$.
One final exponential computes the restoration scale.

Each inclusion preserves every stored vertex, its node, its ordered operands,
and its partial evaluation at any input and valuation. The resulting
scale output and auxiliary logs can be used by `positiveScaling` on the
right half-plane and `smallScaling` on the small disk. The
[controls](../CRT/Examples/Analytic/EML/ScaleExamples.lean) use both scaling
theorems on a circuit with a coordinate input and check the earlier
wire values. They also check base one, base two with zero and two
doublings, and reciprocal values.

The closed instances use one `IntegerBank` for base $B=n+1$ and the
constant-one valuation on all complex inputs. The total stored counts are
$41 + 4\max(n-2,0)$ for normalization and
$32 + 4\max(n-2,0) + 22k$ for restoration. The integer bank cost is
linear in the base magnitude, and the restoration increment is linear
in $k$. The scale-data module certifies the auxiliary wires and their
counts for the disk-power construction below. Arbitrary real synthesis
and in-circuit sign testing remain outside the certified scope.

## Principal EML disk powers

[Issue #50](https://github.com/barriecooper/computational-representation-theory/issues/50)
commissions the [disk-power construction](../CRT/Analytic/EML/Results/DiskPower.lean).
For every real $0<r\le\pi$ and natural $n$, `diskPower` constructs one
finite principal EML DAG with fixed valuation `scalarOne`. Its output
is defined throughout the open disk $`\|z-1\|<r`$ and equals $z^{2^n}$ there.
The constructed circuit has exactly $90n+126$ stored gates.

The construction takes $C=5$ and $B=11$ for all radii, using $\pi\le 4$.
It shifts the coordinate by five with the synthesized log of six and
zero as the log of one. Even at $r=\pi$, the open disk implies
$|\mathop{\mathrm{Im}}z|<\pi$, which is sufficient for the shift.
The shifted coordinate has positive real part and can be scaled by
$1/11$. The same normalization data scale the synthesized five to
$5/11$. Direct subtraction gives $w=z/11$, with $`\|w\|<1/2`$ by the
triangle inequality. Each squaring selects the same wire at both
operands of the certified small multiplication and preserves that
norm bound. The original scale log is doubled $n$ times and restored
with its shift data. Small scaling multiplies the final small wire by
$11^{2^n}$.

| Stored producers | Gates |
| --- | ---: |
| One integer bank through eleven, with a coordinate leaf | 52 |
| Scale seed and reciprocal data | 21 |
| Log of six and coordinate shift | 7 |
| Scaling the shifted coordinate and five, then subtracting | 21 |
| Small multiplication and logarithm doubling | $68n + 22n$ |
| Final scale data and small scaling | 25 |

The count includes all stored producers, including the reciprocal output
that is unused by positive scaling. The [controls](../CRT/Examples/Analytic/EML/DiskPowerExamples.lean)
cover $r=\pi$, $r=1$, evaluation at zero when $r>1$, and zero, one and
two squarings. This is an upper bound on minimum stored cost.

## Principal EML periodicity and the sharp radius

[Issue #52](https://github.com/barriecooper/computational-representation-theory/issues/52)
uses safety at zero to exclude a coordinate leaf at the right port of every
reachable gate. Rank induction gives equality of reachable non-coordinate
values at inputs with the same exponential. For a coordinate at a left
port, the gate only uses its exponential. Repeated ports select the same
operand independently, and safety is propagated only along reachable paths.
The partial evaluations agree when both inputs belong to the defined domain.

The [sharp-radius module](../CRT/Analytic/EML/Periodicity.lean) proves that
for $r>0$ and $n>0$, a single finite principal EML circuit with a fixed
complex scalar valuation represents $z^{2^n}$ throughout the open disk
about one exactly when $r\le\pi$. The same criterion holds with all scalar
values fixed to one. For $r>\pi$ the overlap with the period translate is
open and contains $1-\pi i$. Two points above that midpoint and its
translate have different moduli, so their positive powers differ.
A scalar output would have to agree at zero and one. A coordinate
output disagrees at minus one since the exponent is even. The general
polynomial consequence remains in the prose proof.

The [controls](../CRT/Examples/Analytic/EML/PeriodicityExamples.lean) use the
coordinate output for $n=0$ at every radius, with an unreachable repeated-port
gate that is unsafe at zero. They also check reflection periodicity, coordinate nonperiodicity, and
the open endpoint $r=\pi$ for positive $n$.

## Polynomial ODE for compatible holomorphic EML lifts

[Issue #54](https://github.com/barriecooper/computational-representation-theory/issues/54)
uses [compatible assignments](../CRT/Analytic/EML/ODE.lean) on an open set
containing the chosen basepoint. At each reachable gate with ordered operands
`u, v`, a holomorphic lift `ell` satisfies `exp ell = v` and
`g = exp u - ell`. A shared producer has one assigned value and one lift.
Principal-safe evaluation supplies such an assignment on its open safe locus.

The state has the input coordinate and, for each distinct reachable gate,
the three coordinates `g, H = exp u, R = 1/v`. Each gate's derivative
polynomial references its producers in their ordered ports. The field uses
`x' = 1`, `g' = H u' - R v'`, `H' = H u'` and `R' = -R² v'`.
These are equations for the holomorphic trajectory, and the first component
makes the field nonsingular. An output projection recovers a gate or input
output. A scalar output uses a constant polynomial.

With `s` distinct reachable gates, the dimension is exactly `3s+1` because
fixed scalars are complex coefficients, including in the constant-one case.
The construction makes no claim about computing arbitrary scalar values.
The degree induction counts reachable gates at or below each rank. For
every gate, its own membership witnesses a strict increase in the count
from either producer. The field has degree at most `s+1` and the output
has degree at most one. With zero reachable gates the sole field component
is the constant one. The dimensions and degree bound are for the original
DAG and do not use an unfolded tree or count expanded monomials.

## Conditional multiplicity lower bound

[Issue #56](https://github.com/barriecooper/computational-representation-theory/issues/56)
uses Gal Binyamini’s *Multiplicity Estimates: A Morse-Theoretic Approach*,
arXiv:1406.1858v2 (13 August 2015), §1.3, Corollary 1, equation (4).
The title in the issue differs from the title on this version. In the
paper’s notation, equation (1) uses component degrees at most δ and
polynomial degree at most d. Corollary 1 assumes d ≥ N−1, a nonsingular
point and finite multiplicity along its local complex trajectory. The
Lean proposition `PolynomialMultiplicityEstimate` uses upper bounds
`p, q` corresponding to d, δ, with q ≥ 1, and labels the complex
coordinates by a nonempty finite type of cardinality N. The analytic
solution is parameterized by complex time with basepoint at time zero.
Finite analytic order expresses that the restriction has a nonzero germ.
[Source](https://arxiv.org/pdf/1406.1858v2#page=4)

The ODE, dimension, degree and reachable gate count are proved in Lean.
The numerical bound takes the external estimate as an explicit theorem
parameter. For n > 0, a coordinate or scalar leaf cannot have order
2ⁿ at zero, so the count s of distinct reachable gates is positive.
With N = 3s+1, p = 3s and q = s+1, the estimate gives
`2^n ≤ 2^(3s+2) * (3s(s+1))^(3s+1)`.
The principal representation supplies a compatible assignment on
its open safe locus. A representation on any neighbourhood of zero
supplies the required germ equality there. The bound increases with
positive s and thus also holds with the stored gate count. It applies
for any fixed scalar valuation, including constant one, on open disks
about one with 1 < r ≤ π. At r = 1 zero lies on the boundary.

The logarithmic consequence is checked in `HolomorphicEMLLogBound.lean`. If s < n,
then 3s+2 ≤ 5s, 3s+1 ≤ 4s and 3s(s+1) ≤ (n+2)³. Taking natural
logarithms gives n log 2 ≤ 17s log(n+2). If s ≥ n, the same inequality
follows from log(n+2) ≥ log 2. Hence s ≥ (log 2 / 17) n / log(n+2),
uniformly even when the neighbourhood and scalar valuation vary with n.
The stored count satisfies the same lower bound.

Future work can assess what the DAG-to-dynamics construction contributes
to feedback models and deformation arguments. Those connections remain
exploratory.

### Logarithmic disk-power bounds

[`exists_diskPower_log_upper`](../CRT/Analytic/EML/Results/LogDiskPower.lean#L139) constructs a ranked principal EML circuit for
`z ^ (2 ^ n)` on the whole disk `oneDisk r` when `0 < r < 1`. It uses
`scalarOne` and at most `A + 44 * (1 + Nat.log 2 (n + 1))` stored gates,
where `A` depends only on the radius. The `n = 0` circuit has one coordinate
vertex and zero gates. For positive `n`, a binary accumulator builds
`n * Real.log 2` by recursively halving the index, then doubling the shared
prefix and adding the shared log-two wire if the low bit is set. The exact
increment `binaryLogCost n` includes its seed. The construction synthesizes
the positive integer shift, scales both the shifted logarithm and the shift
using shared data, subtracts, and exponentiates.

[`exists_diskInversePower_log_upper`](../CRT/Analytic/EML/Results/LogDiskPower.lean#L183)
constructs a ranked principal EML circuit for `(z ^ (2 ^ n))⁻¹` on all of
`oneDisk 1` with `scalarOne` and at most
`40 + 44 * (1 + Nat.log 2 (n + 1))` stored gates. The circuit forms
`1 - log z` by principal-safe reflection, shares the binary scale data for
the shifted log and the constant one, subtracts the scaled constant, and
exponentiates. Strict positivity of the shifted log's real part follows from
`‖z‖ < 2`; the argument needs no uniform lower bound on `‖z‖`. The checked
specializations at `n = 0, 1, 9` give `z⁻¹`, `(z ^ 2)⁻¹`, and
`(z ^ 512)⁻¹`. [Issue #94](https://github.com/barriecooper/computational-representation-theory/issues/94)

[`Represents.reachable_power_log_bound`](../CRT/Analytic/EML/LogBound.lean#L61) and
[`Represents.reachable_power_lower_bound`](../CRT/Analytic/EML/LogBound.lean#L68) give the logarithmic inequality and
quotient bound for the distinct reachable gate count, respectively. They
retain the explicit `PolynomialMultiplicityEstimate` hypothesis, an
arbitrary fixed scalar valuation, `0 < n` and a neighbourhood of zero. The
stored-count and disk corollaries follow. The disk versions apply for every
`r > 1`, including `1 < r ≤ Real.pi`. [Issue #76](https://github.com/barriecooper/computational-representation-theory/issues/76)


### Radius-one boundary growth

[`DefinedOn.differentiableOn_reachable`](../CRT/Analytic/EML/Boundary.lean#L104),
[`DefinedOn.reachable_value_im_eq_zero`](../CRT/Analytic/EML/Boundary.lean#L115),
[`DefinedOn.mapsTo_right_slitPlane`](../CRT/Analytic/EML/Boundary.lean#L109) and
[`DefinedOn.right_re_pos`](../CRT/Analytic/EML/Boundary.lean#L121)
use output definedness to get holomorphicity and real-valuedness of reachable
wires and positivity of the logarithm operands on the real interval.
[`slitPlane_boundary_bounds`](../CRT/Analytic/EML/Boundary.lean#L28)
uses Mathlib's Schwarz lemma to bound a positive real restriction of a
holomorphic slit-plane map between the two squared ratios in the
[boundary argument](../../docs/mathematics/eml/principal-power-domains.md#a-boundary-bound-for-reachable-logarithm-operands).

[`DefinedOn.exp_re_ge_boundary`](../CRT/Analytic/EML/Boundary.lean#L131)
gives a wire-dependent constant `c > 0` with `c * x ^ 2 ≤ exp (Re Y(x))`
for `0 < x < 1`. [`not_represents_power_final_exp`](../CRT/Analytic/EML/Boundary.lean#L360)
rules out `z ^ m` for natural `m > 2` on the full disk when the output is a
gate whose right wire has value one throughout the disk.
[`DefinedOn.not_reachable_mul_log`](../CRT/Analytic/EML/Boundary.lean#L379)
rules out agreement of a reachable wire with `m * Log z` even on the
positive radius alone. [`exists_inverse_square_boundary_control`](../CRT/Analytic/EML/Boundary.lean#L498)
checks the sharp growth exponent using the inverse-square construction.
The original shifted inverse-square recipe for the positive square is a prose argument. [Issue #96](https://github.com/barriecooper/computational-representation-theory/issues/96)


[Issue #112](https://github.com/barriecooper/computational-representation-theory/issues/112)
adds the following radius-one checks in [PrincipalEMLBoundary.lean](../CRT/Analytic/EML/Boundary.lean).

| Declaration | Checked statement |
| --- | --- |
| `Represents.power_output_gate` | The coordinate and literal-one leaves cannot represent `z ^ m` for `m ≥ 2`. |
| `Represents.final_power_boundary_bounds`, `Represents.final_power_exp_le_log` | On `0 < x < 1`, both final operands are real, the right operand is positive, and the represented power gives the real exponential-minus-log identity. The left exponential lies between `c * x ^ 2` and `1 + log (4 * V(1)) + 2 * log (1/x)`. A constant multiple of `log (1/x)` bounds it on `0 < x ≤ exp (-1)`. |
| `Represents.final_power_relative_error`, `Represents.final_power_ratio_tendsto` | The ratio `log(V)/exp(Y)` has positive error from one at most `(1/c) * x ^ (m-2)` for `m ≥ 2`. For `m > 2` the ratio tends to one from below and the right operand is eventually greater than one. |
| `exists_square_final_exp` | Degree two is attained by a final pure-exponential gate. The checked square, its principal log and the exponential fragment give the witness. |
| `slit_growth_allows_scaled_power` | Slit-plane holomorphic data and the real-axis growth estimates allow residuals of arbitrarily high nonzero order, given by `(z/2)^m`. The data carry no stored-syntax hypothesis. |

## Finite principal EML tables and concentric exhaustion

[Bounded tables are finite](../CRT/Analytic/EML/Exhaustion.lean#L38). Each
table has a coordinate leaf, a literal-one leaf, ordered binary gates with
earlier references, and a designated output. Normalization orders gates by
rank with a finite tie-breaker, identifies duplicate leaves, and retains the
exact stored gate count. [`normalize_eval`](../CRT/Analytic/EML/Exhaustion.lean#L276)
preserves the partial result at every complex input, including undefinedness.
[`realize_storedGateCount`](../CRT/Analytic/EML/Exhaustion.lean#L132) and
[`realize_eval`](../CRT/Analytic/EML/Exhaustion.lean#L152) show that the
realized circuit has exactly the table's count and the same partial evaluation.

[`hasBoundedPrincipalEML_oneDisk_iff`](../CRT/Analytic/EML/Exhaustion.lean#L398)
gives the exact stored-budget equivalence for an arbitrary fixed observable.
A single circuit on the full open disk restricts to every smaller concentric
disk. Conversely, if every table failed somewhere on the full disk, one
smaller concentric disk would contain a counterexample for each table, which
would contradict its circuit witness at the same budget. The
[controls](../CRT/Analytic/EML/Exhaustion.lean#L456-L489) cover both zero-budget
leaf outputs and an unused undefined gate with repeated operands.
[Issue #98](https://github.com/barriecooper/computational-representation-theory/issues/98)

The [finite counting declarations](../CRT/Analytic/EML/Exhaustion.lean) in
[Issue #112](https://github.com/barriecooper/computational-representation-theory/issues/112)
use `EMLTable.pad_eval` to preserve partial evaluation under padding and
`EMLTable.card_le` to count the padded tables by their ordered operands and
output. `card_boundedPowerIndices_le` injects budget-feasible indices into
these tables by evaluation at a point in `(0,1)`. The disk corollary works at
every positive radius about one. `most_powerIndices_beyond_budget` certifies
the finite threshold and the [boundary note](../../docs/mathematics/eml/principal-power-domains.md#exhaustion-and-gate-counts)
derives the most-index asymptotic in prose.
