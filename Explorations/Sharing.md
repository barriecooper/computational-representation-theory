# 1 · Does the answer count the work?

You need the fourth power of a number. **Reuse** one square as both inputs of a multiplication, or **copy** the recipe for the square and run it twice. If you see only the answer, can you tell which machine ran? What if you get one blank receipt per product?

## Two machines for the fourth power

Read from top to bottom. Each numbered box stores one product. Two wires can leave the same box. The last box gives the answer. Try replacing the receipts with blanks, then discarding them. Choose a route via the cube or fourth power to compare two ways to make a sixth power instead.

<!-- try:recipes -->

| Step at x = 2 | Reuse | Copy |
|---|---|---|
| 1 | A = x × x = 4 | A = x × x = 4 |
| 2 | B = A × A = 16 | B = x × x = 4 |
| 3 | — | C = A × B = 16 |
| Receipts in order | 4, 16 | 4, 4, 16 |
| Stored products | 2 | 3 |
| Dense gates | 5 + 9 = 14 | 5 + 9 + 13 = 27 |

Both return x⁴ for **every** input. Reading A too early would give 4 instead of 16 here. At x = 1 even that mistake gives the right number. One successful trial proves little.

## Predict, then edit

A recorder can keep a number, replace it with a blank slip, or throw the slip away. For the copy machine these policies give three numbers, three blanks or nothing. A counter increments once per arriving slip. Blank events still count. Discarding all receipts makes both counters read zero while the machines still store two and three products. Changing the observer did nothing to the recipe.

There is a second way to price the **machine**. Allow each input to a multiplication to be a constant plus a weighted sum of x and prior products. Call this an affine form. A dense implementation budgets a multiply and an add for each available value in each of the two forms, even for zero coefficients. With k prior products the next instruction costs 4(1 + k) + 1 gates, including the final multiply. The table stops before reading out the answer. A stored product counts once however many times you use it. These prices say nothing about elapsed time.

## Can a cleverer witness use one product?

Allow arbitrary complex coefficients in those forms and even a free affine combination at the end. Start with constants and x. The largest exponent (degree) is at most one. Sums can cancel leading terms but cannot create a higher power. Multiplying two degree-at-most-d expressions reaches at most 2d. Repeat this argument after **every** instruction, whatever operands the programmer chooses.

> With n stored products the degree is at most 2ⁿ. One product cannot reach four. The reuse recipe attains the minimum of two.

This proves optimality in the product budget. It does not optimize the dense charge. Allow a primitive that raises to the fourth power and the doubling argument no longer applies.

## Build a sixth power

Guess the **middle** receipt at 2. Square, multiply by x, then square the cube to get 4, 8, 64. Or square twice, then multiply by the first square to get 4, 16, 64. Both store three products and cost 27 dense gates. Two products reach at most degree four, so three are necessary. **Exercise.** Keep the second route but change its last operands to obtain the fifth power. Can the blank-slip counter detect your edit?

## A deeper challenge · Can temporary work save a gate?

Change the rules. Work with bits. Write + for XOR (equal bits cancel) and multiplication for AND. Now x² = x. XOR, constants and copying are free. Charge each stored AND once. In a parallel bank every AND must take affine combinations of the **original bits**. A chronological machine may also use earlier ANDs.

Suppose all five requested answers use terms of degree at most two. Why ever make a four-bit product? It can appear inside two useful calculations and vanish when you combine them. [Yuki Obuchi’s earlier example](../docs/mathematics/boolean-sat/quadratic-sharing.md#do-quadratic-outputs-always-admit-an-optimal-one-layer-circuit) has minimum six with sharing in sequence and seven in parallel. Can you see where the saving comes from in [CRT’s different example](../docs/mathematics/boolean-sat/quadratic-sharing.md#comparing-the-two-examples)?

On independent bits x, y, z, a, b, c store three products and form two free sums.

    u = x(y+z)    v = (x+a)z    w = ay
    H = u+v       K = u+w

Spend three more ANDs on these products. The five answers are **u, v, w, P₁+P₀ and P₂+P₀**.

    P₀ = (H+b)(K+c)
    P₁ = (H+b+z+a)(K+c+x+y+z+a)
    P₂ = (H+b+x+a)(K+c+x)

Look at H = xy + az and K = xy + xz + ay. The term az times xy contributes xyza to HK. It occurs once in each P and cancels in each paired sum. Try expanding just the shorter difference. Set A = H+b and B = K+c.

    P₂+P₀ = Ax + (x+a)B + (x+a)x
           = xz + xa + ya + bx + c(x+a) + x

Here Ax contributes xy + xaz + bx. The xaz cancels against axz in (x+a)K, and the two axy terms there cancel each other. The first difference reduces to yz + xa + b(x+y+z+a) + c(z+a) + z + a. The expensive intermediate is real even though none of the five answers displays it.

**Why can’t six parallel gates do the same job?** Ignore free linear terms and record one bit per distinct pair of variables in each answer. The five lists are independent. A parallel AND makes a very special list, because it comes from just two linear factors. Within the five-dimensional target only the first three nonzero product lists are available. Six gates can add at most one direction outside it. The checked obstruction below shows that whichever outside product you choose, products in the enlarged space still miss a required direction. This rules out redesigning the whole bank, even replacing u, v and w.

<details>
<summary>Check the five-output lower bounds and the seventh gate</summary>

Write d,e for the coefficients of the two differences. The yb and xc entries read d,e directly. After subtraction, xy, za and ya recover the three remaining coefficients. For a product with linear coefficients f and g the pair entry sᵢⱼ equals fᵢgⱼ + fⱼgᵢ. Expanding gives the test

    sᵢⱼ s_bc + s_ib s_jc + s_ic s_jb = 0.

Within the target the tests for yz and xa force d = e = 0 in turn. Even a chronological machine with only five gates would have to span exactly the five directions modulo affine terms. It has no room for a higher term. The [tight-store theorem](../docs/mathematics/boolean-sat/quadratic-sharing.md#why-a-tight-chronological-store-flattens) then reduces it to parallel products.

For six parallel gates fix an outside product s. Each other product list must be internal or s plus a target list. Applying the same tests to both s and the latter sum gives d(1+L) = 0 and dM + eL = 0 for two bits L,M determined by s. See the [two tests and their derivation](../docs/mathematics/boolean-sat/chronological-defect.md#two-tests-for-every-extension). Either d is always zero or e = Md. No XOR can recover both independent demands.

Seven suffice. Keep u,v,w and add these four products in parallel.

    D = (y+z)(x+a)    E = (x+y+b+c)(z+a+b)
    F = (x+a+b)(x+c)  G = bc

Put J = u+v+D+G. The last two answers are J+E+z+a+b and J+F. The exact minima [six_vs_seven](../lean/CRT/Boolean/Quadratic/Separation.lean) concern this five-output Boolean example. The [general pair question](../docs/mathematics/boolean-sat/quadratic-sharing.md#when-can-a-pair-save-a-product) is separate. Neither follows from the complex polynomial degree bound.

</details>

## Check the machines

In an [editable copy](README.md) of [Sharing.lean.in](Sharing.lean.in), change both replay switches from true to false. Counts [2, 3] become [0, 0]. Restore only the first for [2, 0]. The lab checks agreement of the numeric bank with symbolic registers. Its proof `counts` reads program sizes and dense charges independently.

[Observer laws](../docs/mathematics/execution/event-observer-laws.md) explain [fold_project](../lean/CRT/Execution/Observers/EventObserver.lean). Returning `some ()` retains a blank and `none` skips the update. The trace stores newest first. [fromTrace](../lean/CRT/Execution/Observers/EventObserver.lean) reverses it for chronological replay. A counter hides that reversal, a list reader can detect it.

Check [instructionGates](../lean/CRT/Algebraic/Programs/MultivariateProduct.lean), [sharedSquare_output](../lean/CRT/Algebraic/Deformation/Results/SquareFold.lean), [copiedSquare_output](../lean/CRT/Algebraic/Deformation/Results/SquareFold.lean) and [output_degree_le](../lean/CRT/Algebraic/Programs/MultivariateProduct.lean). Import `CRT.Algebraic.Deformation.Results.SquareFold` and `CRT.Execution.Observers.EventObserver`. For a different sharing problem search **share multiplications** in the full reference. The [fold comparison](../docs/mathematics/incidence/forest-repair.md) asks what survives identification of copies.

If we keep only differences between local readings, can we recover consistent values? Continue to [Cycle](Cycle.md).
