# 2 · Do three rises make a height?

[Sharing](Sharing.md) discarded the distinction between two copies. Now forget the absolute heights at three vertices and record rises along **0 → 1 → 2 → 0**. Shifting every height by the same amount changes nothing. Can we at least recover one assignment?

Take rises 1, 2 and c. Starting at zero forces heights 0, 1 and 3, so the closing edge must fall by three. Every height occurs once with each sign in the sum around the loop. The observed total 3 + c is therefore an obstruction, and walking along the first two edges proves it is the only one.

| Last rise | Total | Integrated heights | Forced last rise |
| ---: | ---: | --- | ---: |
| −3 | 0 | 0, 1, 3 | −3 |
| −2 | 1 | 0, 1, 3 | −3 |
| 0 | 3 | 0, 1, 3 | −3 |

## Change the mark

In an [editable copy](README.md) of [Cycle.lean.in](Cycle.lean.in), replace the final 0 in `[-3, -2, 0]` with 1. Predict which column changes. The last result becomes `(4, [0, 1, 3], -3)`. The rational solver ignores the closing mark when integrating. The proof `closes` combines [total_delta](../lean/CRT/Algebraic/Affine/CycleCorrection.lean) and [potential_exact](../lean/CRT/Algebraic/Affine/CycleCorrection.lean) for necessity and sufficiency.

## A second closing test

The rows of [deltaOver](../lean/CRT/Algebraic/Affine/CycleCorrection.lean) subtract the starting height from the ending height. Add an edge from 0 to 2 with mark 4. Even when the original loop closes, the path predicts 3 instead. Reversing this new edge changes the required mark to −3.

For positive lengths, weight each squared error by the reciprocal length. At a minimum, the weighted errors balance at each vertex. With closing length two, the matrix of the resulting height equations is the vertex Laplacian below. Row sums vanish because a common shift changes no rise.

| Vertex | 0 | 1 | 2 |
|---|---:|---:|---:|
| 0 | 3/2 | −1 | −1/2 |
| 1 | −1 | 2 | −1 |
| 2 | −1/2 | −1 | 3/2 |

## Change the price instead

Return to c = −2. Subtract the differences of the integrated heights. The residual is now (0, 0, 1). Choosing other heights can move the unit around the cycle, but its sum stays one. Give the edges positive lengths 1, 1 and b. How cheaply can that unit be spread?

If every absolute residual per unit length is at most r, their absolute sum is at most r times the total length. Thus r must be at least 1/(2+b). Allocate the residual in proportion to length to attain this bound. [harmonic_attained](../lean/CRT/Algebraic/Affine/CycleHarmonic.lean) supplies actual heights for the required change. The same allocation uniquely minimizes the sum of squared residuals divided by their respective lengths, by [unique_energy_minimum](../lean/CRT/Algebraic/Affine/CycleHarmonic.lean).

| b | Closing component | Maximum per length | Energy |
| ---: | ---: | ---: | ---: |
| 1 | 1/3 | 1/3 | 1/3 |
| 2 | 1/2 | 1/4 | 1/4 |
| 4 | 2/3 | 1/6 | 1/6 |

Change 2 to 4 in the length list just above `let r`. The closing component grows even as both prices fall. This line evaluates the formulas over the rationals. The real theorem `prices` requires positive b. Zero length would invalidate the divisions. For a general total s, [repairInf_eq](../lean/CRT/Algebraic/Affine/WeightedRepair.lean) gives absolute s divided by total length, while [harmonic_energy](../lean/CRT/Algebraic/Affine/CycleHarmonic.lean) gives s squared divided by total length. Doubling s doubles the first price and quadruples the second. Neither measures the work of running a solver.

Import `CRT.Algebraic.Affine.CycleHarmonic`. See [cycle repair](../docs/mathematics/incidence/folding-and-sections.md#higher-overlap-descent-and-cycle-repair) for the underlying graph. A zero sum here certifies consistency. What if a sum vanishes because two routes cancel? Follow the [Diamond](Diamond.md).
