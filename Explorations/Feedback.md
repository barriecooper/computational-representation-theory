# Can a loop be solved?

A single wire returns a gate’s output to its input. Try writing 0 or 1 on the wire. Which labels survive the gate unchanged? Now insert memory and start at 0. Each tick reads the old bit and stores the new one.

| Gate | Simultaneous labels | Initial bit and four ticks |
|---|---|---|
| Negation | none | 0 → 1 → 0 → 1 → 0 |
| Identity | 0 and 1 | 0 → 0 → 0 → 0 → 0 |
| Constant one | 1 | 0 → 1 → 1 → 1 → 1 |

An equilibrium returns to the starting state after a single tick. See [equilibrium_iff_one_tick](../lean/CRT/Execution/Feedback/Delayed.lean). Two ticks can conceal a change. Compare [negation_has_no_closed_assignment](../lean/CRT/Examples/Feedback/Controls.lean) with [toggle_two](../lean/CRT/Examples/Feedback/Controls.lean).

Try replacing the bit by a number. Halving and doubling both fix only zero. From eight the first gives four, two, one and the other gives sixteen, thirty-two, sixty-four. What extra condition would justify a claim about the limit? Check [scalar_converges](../lean/CRT/Analytic/Feedback/ScalarDynamics.lean) for the absolute multiplier bound.

Change the gate in [Feedback.lean.in](Feedback.lean.in) using an [editable copy](README.md). Read about [feedback and finite dynamics](../docs/mathematics/incidence/feedback.md). Or ask what two programs with identical answers can hide in [Sharing](Sharing.md).
