# 2 · Do three rises make a height?

A surveyor walks **0 → 1 → 2 → 0**. Up one, up two, down two. Can you put a height on each corner that makes all three readings true? Try changing the starting height before you blame an instrument.

<!-- try:rises -->

## Change the mark

In [Sharing](Sharing.md), a receipt count could hide the values. Here one specific piece of information is missing. Starting at zero, the first two rises force heights 0, 1, 3. The closing edge must fall by three. Start at five instead and the heights become 5, 6, 8. You still need −3. Differences forget a common additive constant. Once you choose the start, there is no other freedom.

| Last rise c | Total 3 + c | Heights from 0 | Required last rise |
|---|---|---|---|
| −3 | 0 | 0, 1, 3 | −3 |
| −2 | 1 | 0, 1, 3 | −3 |
| 0 | 3 | 0, 1, 3 | −3 |

On a closed walk each visit contributes the height once with each sign, so the heights cancel even when we revisit a corner. The rises must sum to zero. Conversely, just adding the first two rises constructs a solution whenever the sum is zero. This running sum is what **integrating** the rises means here.

## A second closing test

Set c = −3. Now draw one extra edge directly from 0 to 2 and mark it 4. The triangle closes, yet the path through 1 predicts 3. A new independent test just failed. Give that edge 3 instead and both tests pass. Reverse its direction and it needs −3.

**Remove the test edge now.** All remaining calculations use the original three edges only, even if you left the test switched on above.

## Change the price instead

Keep the readings 1, 2, −2. Subtract the rises predicted by heights 0, 1, 3. The leftover errors, called residuals, are 0, 0, 1. Choosing different heights can move that unit around. Their signed total, the **defect**, stays one.

Suppose a long stretch can absorb more error. Give the edges lengths 1, 1, b. Try b = 1 and then 4. Will the best repair put **more** or **less** error on the last edge? Will it cost more?

* **Uniform rate.** Divide each absolute residual by its length and take the largest result.
* **Energy.** Square each residual, divide by its length and add the three results.

<!-- try:repair -->

| Last length b | Signed residuals | Best rate | Least energy |
|---|---|---|---|
| 1 | 1/3, 1/3, 1/3 | 1/3 | 1/3 |
| 2 | 1/4, 1/4, 1/2 | 1/4 | 1/4 |
| 4 | 1/6, 1/6, 2/3 | 1/6 | 1/6 |

At b = 4 the last error doubles from 1/3 to 2/3. Its rate is now (2/3)/4 = 1/6. Its energy contribution is (2/3)²/4 = 1/9. Add the two contributions of 1/36 and the whole bill is 1/6. Both prices have halved. Check that heights **0, 5/6, 8/3** give precisely these residuals.

## Why neither bill can be beaten

Let the signed total be s and the total length be L = 2 + b. Every length must be positive.

1. A rate cap r allows absolute error at most r times the length on each edge. Hence |s| ≤ sum of absolute errors ≤ rL. No change of heights can beat **|s|/L**.
2. Give an edge of length ℓ the signed residual ℓs/L. These residuals add to s. Subtract them from the readings and the corrected rises sum to zero. Integrate them to obtain actual heights. All three rates attain the bound.
3. For any rival residuals, write each as ℓs/L + d, where d is the change on that edge. The changes sum to zero. Expand each square divided by ℓ. The cross terms add to (2s/L) times zero. The energy is **s²/L plus the sum of d²/ℓ**. It increases strictly if any residual changes.

At lengths 1, 1, 2, change the last rise from −2 to −1. Doubling s from one to two doubles the rate from 1/4 to 1/2 but quadruples the energy from 1/4 to 1. A zero length breaks the division. A finite rate cap would require zero error there, a separate constraint that cannot be tested by simply returning zero for a quotient.

<details>
<summary>Where does the three-edge matrix come from?</summary>

Put the heights in a column h. Subtract source from destination on each edge. The rows of the resulting matrix D are

    −1   1   0
     0  −1   1
     1   0  −1

Let y hold the measured rises. Weight the errors y − Dh by a diagonal matrix W with entries 1, 1, 1/b. Move just one height slightly. The linear part of the energy change must vanish at a minimum, otherwise moving a little in one direction saves energy. Thus each column of D has zero dot product with W(y − Dh). Writing the columns as rows gives DᵀWDh = DᵀWy.

Each edge adds its reciprocal length to both endpoint diagonals and subtracts it at both crossing positions. At b = 2, vertex 0 touches weights 1 and 1/2 so its row is 3/2, −1, −1/2. All three rows of this **vertex Laplacian** are

    3/2   −1   −1/2
     −1    2    −1
    −1/2  −1    3/2

Every row sums to zero, exactly the forgotten shift. Including a direct test edge of length one would add another 1 at both end diagonals and subtract another 1 at (0,2) and (2,0).

</details>

The observation discards absolute height. The chosen lengths tell us which errors are close to zero. This is a choice of [geometry for the observable data](../docs/mathematics/incidence/observable-geometry-and-resources.md). The calculation gives neither a curvature measurement nor the time a solver takes.

**Exercise.** Try a negative defect. Which signs change? Which of the two prices can tell the direction of the error?

## Check the repair

In an [editable copy](README.md) of [Cycle.lean.in](Cycle.lean.in), replace the last 0 in `[-3, -2, 0]` by 1. Expect `(4, [0, 1, 3], -3)`. Change 2 to 4 in the list just above `let r`. Compare the rational calculations with the positive real premise of `prices`.

Read [deltaOver](../lean/CRT/Algebraic/Affine/CycleCorrection.lean), [total_delta](../lean/CRT/Algebraic/Affine/CycleCorrection.lean) and [potential_exact](../lean/CRT/Algebraic/Affine/CycleCorrection.lean) for integration. Search **repair cost** for both prices. Compare [repairInf_eq](../lean/CRT/Algebraic/Affine/WeightedRepair.lean), [harmonic_attained](../lean/CRT/Algebraic/Affine/CycleHarmonic.lean), [harmonic_energy](../lean/CRT/Algebraic/Affine/CycleHarmonic.lean) and [unique_energy_minimum](../lean/CRT/Algebraic/Affine/CycleHarmonic.lean). Import `CRT.Algebraic.Affine.CycleHarmonic`. See [cycle repair](../docs/mathematics/incidence/folding-and-sections.md#higher-overlap-descent-and-cycle-repair).

Here a zero sum certified consistency. What if two paths cancel? Follow the [Diamond](Diamond.md).
