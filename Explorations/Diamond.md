# 3 · What did a zero path sum forget?

In the [cycle](Cycle.md) we summed differences. Now multiply weights along paths and add the two contributions to the same matrix entry. Both routes start at 0 and end at 3.

| Path | First arrow | Second arrow | Contribution |
| --- | ---: | ---: | ---: |
| 0 → 1 → 3 | 1 | 1 | 1 |
| 0 → 2 → 3 | 1 | −a | −a |

The combined entry in row 3, column 0 is 1 − a. Look separately at row 3, column 2 for the last arrow of the lower path. At a = 1 the paths cancel while the arrow survives. At a = 0 the arrow disappears while the sum survives.

## Test a smaller coefficient

Use [action](../lean/CRT/Homological/Quivers/Results/Diamond/PathAlgebra.lean) to display the four [arrow matrices](Diamond.lean.in). Add `1/8` to the parameter list in your [saved copy](README.md). Predict the next row. The relation column tests a times the upper path plus the lower path.

| Parameter | Image dimension | Sum | Relation | Last arrow |
|---|---:|---:|---:|---:|
| 1 | 9 | 0 | 0 | −1 |
| 0 | 8 | 1 | 0 | 0 |
| 1/8 | 9 | 7/8 | 0 | −1/8 |

At one eighth both the sum and the last arrow survive. Could recovering a fixed unit entry nevertheless become expensive?

The samples use rational weights. The complex statements [actual_sum_relation_iff](../lean/CRT/Homological/Quivers/Results/Diamond/PathAlgebra.lean) and [terminal_unit_in_image](../lean/CRT/Homological/Quivers/Results/Diamond/MetricSpecialization.lean) characterize cancellation at one and availability of the terminal matrix unit away from zero. The marked unit has a single 1 at (3, 2).

## Follow the lost coordinate

Specializing the family quotient at zero still leaves two coordinates in the right column. Passing instead to the image at zero identifies (0, 1) and (0, 0). The proof `collision` uses [compareRight_eq_iff](../lean/CRT/Homological/Quivers/Results/Diamond/QuotientHomology.lean) to show exactly where this happens. The [column complex](../docs/mathematics/incidence/diamond-column-homology.md) keeps track of the defect. Degree two of the extended complex and degree one of the separate metric sink complex use different indexing.

In the chosen Hermitian matrix coordinates the image rank falls from nine to eight. The orthogonal projection retains the terminal unit at one and sends it to zero at zero, as [exceptional_terminal_projection](../lean/CRT/Homological/Quivers/Results/Diamond/MetricSpecialization.lean) shows. Before the drop, producing the unit forces the terminal coefficient u to satisfy −a times u = 1. At a = 1/2 this costs magnitude two. At a = 1/4 it costs four. [terminal_preimage_size](../lean/CRT/Homological/Quivers/Results/Diamond/MetricSpecialization.lean) quantifies over **every exact lift of that unit** for nonzero complex a. The coordinate norm depends on the framing. It gives no running time. At zero there is no such lift to price.

Import `CRT.Homological.Quivers.Results.Diamond.MetricDefect` and `CRT.Homological.Quivers.Results.Diamond.MetricSpecialization`. See [specialization and sensitivity](../docs/mathematics/incidence/diamond-specialization.md#hermitian-image-projections-and-inverse-sensitivity).

## Back to computation

A blank event can still be counted. Compatible differences can recover heights up to a constant. Even a recoverable matrix entry can demand large coefficients. Each answer depends on the chosen observation and price. What additional data would let independently chosen local computations agree internally, and how many stored operations would reconstruction cost? These are [open questions about local prices](../docs/mathematics/incidence/folding-and-sections.md#what-a-local-price-buys).
