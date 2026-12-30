# 3 · What did a zero path sum forget?

Two routes carry a signal from 0 to 3. The meter adds their contributions and reads zero. Did a wire fail? Would you bet that you can still send a signal from 2 to 3?

    Upper     0 ── 1 ──▶ 1 ── 1 ──▶ 3
    Lower     0 ── 1 ──▶ 2 ─ −a ──▶ 3

The labels along each route are multipliers. Start with a = 1. Try 0 next, then 1/8. Keep the factor −a on the last arrow for now. Can you choose a number to send on that arrow so the receiver gets exactly 1?

<!-- try:paths -->

## What can you send?

You have ten independent input knobs. Four mean “stay at this vertex”, four select single arrows, and two select whole two-step paths. Give each knob a coefficient. Multiply it by the weights along its path, then record the contribution at **(end, start)** in a table. Add contributions landing in the same cell. Staying put has weight one. Each experiment starts with all unused knobs at zero.

Call the upper path P and the lower one Q. Their products are 1 × 1 and 1 × (−a). Both feed (3,0). Turn both knobs to one and the cell reads **1 − a**. Turn the upper knob to a instead and the cell reads **a − a = 0** for every a. That second experiment is the weighted relation aP + Q. It tells you little about the last arrow alone. To test that, turn just the 2 → 3 knob to one and watch **(3,2)**.

| a | P + Q | aP + Q | Last arrow −a |
|---|---|---|---|
| 1 | 0 | 0 | −1 |
| 0 | 1 | 0 | 0 |
| 1/8 | 7/8 | 0 | −1/8 |

At one, two live routes cancel. You can still reach the endpoint cell using P alone. At zero, 2 → 3 really does vanish, yet the upper path keeps delivering one.

## Count what remains accessible

Which table entries can you set independently? Fix a and allow arbitrary complex coefficients. Here is the whole table of possible positions. A dot means there is no path. The star marks the arrow under investigation.

| End ↓ / Start → | 0 | 1 | 2 | 3 |
|---|---|---|---|---|
| 0 | stay | · | · | · |
| 1 | arrow | stay | · | · |
| 2 | arrow | · | stay | · |
| 3 | P or Q | arrow | ★ | stay |

Four diagonal entries come from staying put. Each of four arrows has its own cell. The two paths supply just **one** further position. No other cell can appear by addition. Conversely each listed position with a nonzero weight can be set to one by dividing by that weight, independently of the others.

This collection of reachable tables is the **image**. Its dimension is 4 + 4 + 1 = **9** for nonzero a, even at cancellation. At zero the star disappears and 4 + 3 + 1 = **8** remain. The numerical tests below use rational values inside this complex model.

## Test a smaller coefficient

Ask for one particular table, a single 1 in the starred cell and zeros everywhere else. Call it the **terminal unit**. Any input producing it is an exact lift. Could a clever mixture of paths keep the input small?

Only the terminal arrow reaches (3,2). If its coefficient is u, every lift must solve **−au = 1**. For nonzero a, choosing u = −1/a and turning off all other knobs works. Every solution has that same coordinate, however much you mix elsewhere.

| a | Required u | Magnitude |
|---|---|---|
| 1 | −1 | 1 |
| 1/2 | −2 | 2 |
| 1/4 | −4 | 4 |
| 1/8 | −8 | 8 |
| 0 | Impossible | No lift |

The price **1/|a|** grows before the dimension drops. This is the size of a marked coefficient in fixed coordinates. Changing the input unit changes its numerical size. For instance if one dial step sends two old units, the dial reading halves. This calculation predicts no running time.

**Change one assumption.** In the experiment move −a to 0 → 2, leaving 2 → 3 with weight 1. Both path tests are unchanged. At zero it is now the first lower arrow that disappears. The terminal unit costs one. An endpoint sum cannot diagnose the location of the failure.

## Follow the lost coordinate

At zero compare two inputs that stay at 2 with coefficient zero. One sends coefficient 1 on the last arrow, the other sends 0. As pairs these are (0,1) and (0,0). They are distinct yet produce identical zero tables. That collision explains why the order of two operations matters.

<details>
<summary>What survives specialization, quotient and homology?</summary>

First **identify** inputs differing by a multiple of the known relation aP + Q. This quotient keeps four stay, four arrow and one path coordinate. Now specialize, meaning set a to zero. The relation becomes Q alone. It does not identify the two arrow inputs above. If you instead take the actual matrix image at zero, both Q and the terminal arrow vanish. The map comparing the two constructions loses the arrow direction.

With the usual complex inner product on matrix entries, perpendicular projection onto the reachable tables keeps the terminal unit at one and sends it to zero at zero. The [column complex](../docs/mathematics/incidence/diamond-column-homology.md) records what fails. Consecutive maps compose to zero. Homology counts what the next map kills after removing what the previous map supplied. In the extended complex degree one is exact and the sink survives in degree two. A separate metric sink complex places the class in degree one, with perpendicular representative 1. These are different index conventions for the two calculations.

</details>

Using [action](../lean/CRT/Homological/Quivers/Results/Diamond/PathAlgebra.lean), display the four [arrow matrices](Diamond.lean.in) in an [editable copy](README.md). Add 1/8 to the parameter list. Check the dimension and both sums. Compare the alternate weights at the end of the file.

See [actual_sum_relation_iff](../lean/CRT/Homological/Quivers/Results/Diamond/PathAlgebra.lean), [terminal_unit_in_image](../lean/CRT/Homological/Quivers/Results/Diamond/MetricSpecialization.lean), [terminal_preimage_size](../lean/CRT/Homological/Quivers/Results/Diamond/MetricSpecialization.lean), [compareRight_eq_iff](../lean/CRT/Homological/Quivers/Results/Diamond/QuotientHomology.lean) and [exceptional_terminal_projection](../lean/CRT/Homological/Quivers/Results/Diamond/MetricSpecialization.lean). Import `CRT.Homological.Quivers.Results.Diamond.MetricDefect` and `CRT.Homological.Quivers.Results.Diamond.MetricSpecialization`. For [specialization and sensitivity](../docs/mathematics/incidence/diamond-specialization.md#hermitian-image-projections-and-inverse-sensitivity) distinguish an exact lift here from the separate **lift a solution** search route about a parameter expansion.

## Back to computation

A blank event still counts. The [cycle](Cycle.md) loses an absolute height. Here an entire arrow can be lost, or remain accessible only at a high coefficient price. Each conclusion depends on what we observe and what we charge.

**Research question.** For several vanishing arrows, how much about marked recovery costs could the collisions at zero alone predict? A related [open question about local prices](../docs/mathematics/incidence/folding-and-sections.md#what-a-local-price-buys) asks what extra data makes local computations agree internally and what reconstruction costs.
