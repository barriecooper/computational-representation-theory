# 1 · Does the answer count the work?

Suppose a recorder gets a packet every time a product is formed. At input 2 it sees **4, 4, 16**. Replace every number with a blank slip. Three slips still arrive. Throw every slip away instead and the same counter reads zero. A counter can ignore the payload while depending on the occurrence.

[Observer laws](../docs/mathematics/execution/event-observer-laws.md) explain the distinction. In Lean, [fold_project](../lean/CRT/Execution/Observers/EventObserver.lean) says that projecting during the fold has the effect of filtering and mapping before it. Returning `some ()` retains a blank slip. Returning `none` skips the update. The trace records newest first. [fromTrace](../lean/CRT/Execution/Observers/EventObserver.lean) reverses that list and replays it from the observer's initial state. Reversal matters to an order-sensitive reader even though our counter cannot detect it.

## Two machines for the fourth power

Start with one variable. Each instruction stores the product of two affine combinations of the input and earlier registers. A final affine readout is free in the product budget. To compute the fourth power, square once and use that register twice, or store two copies of the square and multiply them.

| At input 2 | Products in execution order | Answer | Stored products | Dense gates before readout |
| --- | --- | ---: | ---: | ---: |
| Share | 4, 16 | 16 | 2 | 5 + 9 = 14 |
| Copy | 4, 4, 16 | 16 | 3 | 5 + 9 + 13 = 27 |

Why 5, 9, 13? With one input and k previous registers, [instructionGates](../lean/CRT/Algebraic/Programs/MultivariateProduct.lean) charges four gates per available input or register for the two dense forms and one for their product. Zero coefficients still occupy slots. Reading an earlier square instead gives 4 at input 2. At input 1 even that wrong readout agrees.

## Predict, then edit

Open [Sharing.lean.in](Sharing.lean.in) as an [editable copy](README.md). In the `#eval` line replace **both** occurrences of `true` with `false`. Will either program need fewer registers?

The replay changes from `[2, 3]` to `[0, 0]`. Change only the first switch back to see `[2, 0]`. The same recipe selects operands for the symbolic program and for a numerical register bank. The lab proves agreement in every register and reverses the bank to obtain a chronological list. Replaying their observations neither reruns the multiplications nor measures native time. The proof `counts` separately reads the actual program types and their dense gate counts. The two polynomial identities [sharedSquare_output](../lean/CRT/Algebraic/Deformation/Results/SquareFold.lean) and [copiedSquare_output](../lean/CRT/Algebraic/Deformation/Results/SquareFold.lean) still give the fourth power for every complex input.

## Build a sixth power

Start by storing the square. Multiply it by the input and square that result. Alternatively square the square and multiply by the first stored value. Predict the middle packet at input two. The lists are 4, 8, 64 and 4, 16, 64. Both take three product layers. Two products could only reach degree four. Can you get the fifth power by changing just the last pair of operands?

## Can a cleverer witness use one product?

Affine combinations cannot increase the largest degree, and one multiplication can at most double it. Starting at degree one, n products give degree at most 2ⁿ by [output_degree_le](../lean/CRT/Algebraic/Programs/MultivariateProduct.lean). One gives at most two. The lab's `tooSmall` applies this bound to an arbitrary one-product witness. Degree four therefore requires at least two, and sharing attains two. This says nothing about the best dense gate count or algorithms with different primitives.

Import `CRT.Algebraic.Deformation.Results.SquareFold` and `CRT.Execution.Observers.EventObserver`. The [fold comparison](../docs/mathematics/incidence/forest-repair.md) asks what survives identification of copies. If we only keep differences between local values, can we recover any consistent global values at all? Continue to [Cycle](Cycle.md).
