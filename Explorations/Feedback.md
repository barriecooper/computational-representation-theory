# Can a loop be solved?

A gate flips a bit. Bend its output wire back to its input. You have a pencil and **one label** for the whole wire. Would you write 0 or 1? Would your answer change if you could keep yesterday’s bit?

<!-- try:loop -->

## One wire, two times

Write 0 and the gate demands 1 on the same wire. Write 1 and it demands 0. Those are all the possibilities. This rule, called negation, has no simultaneous solution.

Memory splits the question in two. Read the **old** bit and store the answer as the **next** bit. Starting at 0 gives the following runs. The first number is the starting state.

| Rule | Labels that work without memory | Start and four ticks |
|---|---|---|
| Flip | None | 0 → 1 → 0 → 1 → 0 |
| Copy | 0 and 1 | 0 → 0 → 0 → 0 → 0 |
| Always 1 | 1 | 0 → 1 → 1 → 1 → 1 |

With a fixed rule, a state that returns after **one** tick is an equilibrium. Feed it back and it stays there. The flip returns after **two** ticks yet keeps moving forever. Always 1 reaches equilibrium from either start. Existence, return and settling down answer different questions.

Even a unique equilibrium need not attract you. From 8, repeated halving gives 4, 2, 1, … while doubling gives 16, 32, 64, … . Both fix only zero. For the scalar rule “multiply by a and add b”, subtract an equilibrium e satisfying ae + b = e. Each tick multiplies the error by a. After t ticks its size is |a|ᵗ times the initial distance. **|a| < 1** guarantees convergence, including for complex scalars. Halving can approach zero without ever reaching it.

## Would you pay to see a second bit?

Now the memory works. A different problem begins. A stream of requests says **0 to copy** the stored bit or **1 to flip** it. Install one of those instructions as the default for the whole run. At every tick issue it. On a mismatch issue one extra flip. Two flips copy, so either installation always delivers the requested update. Each step also records which default you installed, a hidden tag that must stay fixed.

You may look at the first k of n requests, choose once and then **replay all n**, including those first k. Looking, buffering, installation and dispatch are free. You know both lengths. You cannot see the suffix when choosing. With five requests, would a second preview bit always improve your worst loss?

<!-- try:preview -->

Count one unit for the initial stored state, one for each new state and one for every issued instruction. Even an empty run costs one. On any legal execution the locked tag forces exactly one correction per miss. Conversely the recipe above gives such an execution.

> Bill = (n + 1) state banks + n default instructions + misses.
> Regret = your bill minus the cheaper of the two **fixed** bills on the finished word.

See **01**, install 0 and let the last three requests be 111. On 01111 the corrections are at positions 2 through 5. You pay 6 + 5 + 4 = 15. Installing 1 would cost 6 + 5 + 1 = 12. You regret 3. Pick 1 instead and 000 can hurt you just as much. If the suffix matches your installation, you pay 12 and regret nothing.

## Why every rule hits the same wall

Suppose you hit h requests over the whole word. The opposite default misses exactly h times. After the common charges cancel, regret is the larger of zero and **n − 2h**.

* **A guarantee.** Choose the more frequent preview bit, breaking a tie either way. Even if every hidden request goes against you, you have at least half the preview rounded up in hits.
* **A matching challenge.** Show any deterministic chooser a preview split as evenly as possible. Neither choice can hit more than half rounded up. Once the rule is known, complete the word entirely against its choice. That is a possible word for this rule. No guess about the future can guarantee more hits.

So the smallest possible worst regret is **max(0, n − 2⌈k/2⌉)**, where the brackets round up. The second bit can force a tie, leaving just one secure hit. An odd step buys another hit, the following even step buys none, until regret reaches zero.

| Bits seen | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|---|
| Five requests | 5 | 3 | 3 | 1 | 1 | 0 | — |
| Six requests | 6 | 4 | 4 | 2 | 2 | 0 | 0 |

With no preview the entire word can oppose you. With full preview you can match hindsight. The bound covers deterministic locked choices only. If you could switch for free **after reading each request**, you could issue exactly the requested instruction every time. That would change the allowed tags and might even beat the fixed comparator.

**Exercise.** For seven requests, find two completions of the same three-bit preview that favour opposite installations. What would you have to specify to price a switch?

## Check the reasoning or change a gate

Follow [equilibrium_iff_one_tick](../lean/CRT/Execution/Feedback/Delayed.lean), [negation_has_no_closed_assignment](../lean/CRT/Examples/Feedback/Controls.lean), [toggle_two](../lean/CRT/Examples/Feedback/Controls.lean) and [scalar_converges](../lean/CRT/Analytic/Feedback/ScalarDynamics.lean). Try a constant-zero gate in an [editable copy](README.md) of [Feedback.lean.in](Feedback.lean.in).

For the separate game, [price_iff](../lean/CRT/Examples/Feedback/Preview.lean) connects legal executions to bills and [paid_minimax](../lean/CRT/Examples/Feedback/Preview.lean) proves the guarantee. See [feedback and finite dynamics](../docs/mathematics/incidence/feedback.md) or search **close a loop** for the import. Can the final answer alone tell which instructions you paid for? Try [Sharing](Sharing.md).
