# A closed output set with a nonclosed tangent family

[Issue #314](https://github.com/barriecooper/computational-representation-theory/issues/314) · [Coefficient differential](witness-coefficient-tangents.md) · [Marked forest comparison](forest-repair.md) · [Checks](../../evidence/2026-12-16-forest-jets.md)

A univariate complex program computes shared products of affine combinations of the input, constants and earlier registers. It reads each output by another affine combination. Count products only. A first jet is the pair of the output $u$ and its variation $v$ under **one simultaneous change of the actual slots**, including readouts. Closure uses coordinatewise convergence of complex coefficients. In joint closure the base output can move too.

For a tuple $u$, put $A_i=[x^3]u_i$ and $B_i=[x^4]u_i$. Use $C,D$ for the corresponding columns of $v$. All entries in the following table require component degrees at most four.

| Two-product question | Necessary and sufficient condition |
| --- | --- |
| Output, exact or in closure | $A_i B_j=B_i A_j$ for every pair |
| Joint closure | Output condition and $C_i B_j+A_i D_j=D_i A_j+B_i C_j$ |
| Actual joint realization | Joint closure condition and, if $A=B=0$, also $C_i D_j=D_i C_j$ |

The [output compiler and closedness proof](../../../lean/CRT/Algebraic/Deformation/UnivariateTwo.lean), [first-jet compiler](../../../lean/CRT/Algebraic/Deformation/UnivariateJets.lean) and [joint classification](../../../lean/CRT/Algebraic/Deformation/UnivariateBorder.lean) allow any output index type. The conditions concern all implementations at this product budget. A spare product may be padded with zero.

## How the compiler works

Every term above degree two comes from the last register. Its high coefficients $(a,b)$ and the readout weights $c_i$ give $(A_i,B_i)=c_i(a,b)$. Conversely, form $x^2$ and then $x^2(ax+bx^2)$. Constant, linear and quadratic readout terms are free. The minor equations give a common factorization by pivoting on either nonzero column. The degree cutoff is also closed, so even in the full product space of coefficient sequences no extra limits appear.

Differentiate the factorization. If the last register changes by $(h,k)$ in high degrees and the readout changes by $d_i$, then

$$
(C_i,D_i)=d_i(a,b)+c_i(h,k).
$$

`actual_iff` proves sufficiency on the same two stages. Vary the second factor of the last product by $hx+kx^2$, keep the first register fixed, and solve the remaining variation by readout slots. The proof pins $c_i$ even when the last register vanishes.

When some $A_j$ is nonzero, set $a=1$, $b=B_j/A_j$, $c_i=A_i$, $d_i=C_i$, $h=0$, $k=(D_j-C_j b)/A_j$. The differentiated minors give the required $D_i$. Interchange the columns if necessary. At a zero high block either the readout column or the high register pair vanishes. Hence actual velocities there have rank at most one. Conversely every such velocity is attainable by a suitable witness.

Joint closure at that same block allows arbitrary $C,D$. Perturb $u_i$ by $sD_i x^3$ and take $(a,b)=(1,0)$, $c_i=sD_i$, $d_i=C_i$, $(h,k)=(0,1/s)$ for $s\ne0$. The velocity stays fixed. This proves the reverse closure inclusion and explains why taking closure and fixing the base give different answers.

## Two exact gaps

* For $u=(x^2,x)$ and $v=(x^3,x^4)$ the actual minimum is **three** and the joint border minimum is **two**. The two high velocity columns are independent. Three products store the square, fourth power and cube, then move the readouts. A single product cannot produce even the quartic variation in a limit. See `Escape.minima` and `Escape.not_closed`.
* For $u=(x^2,x^4)$ and $v=(x^3,0)$ the output minimum is **two**, but both joint minima are **three**. Here the differentiated minor already fails. [FinalProduct](../../../lean/CRT/Algebraic/Deformation/FinalProduct.lean) proves that minor for arbitrary input count and any two linear observables vanishing through degree $2^n$ at budget $n+1$. [FinalProductClosure](../../../lean/CRT/Algebraic/Deformation/FinalProductClosure.lean) applies continuity without requiring a convergent choice of slots.

There is a stronger fixed-witness result in the second case. [FourthTangent.image](../../../lean/CRT/Algebraic/Deformation/FourthTangent.lean) identifies the tangent image of **every** minimum implementation of $(x^2,x^4)$ with the degree-four box cut out by $[x^3]v_0=0$. [InputTranslation](../../../lean/CRT/Algebraic/Deformation/InputTranslation.lean) realizes the derivative $(2x,4x^3)$ by changing the constant slots in chronological order. Subtract a multiple to cancel the second cubic. Both remaining components lie in the readout span of $1,x,x^2,x^4$. The cokernel in the box is explicitly one complex line. Its dimension persists for an injective batch with codomain restricted to the sample image.

`contrasting_batch` uses the [existing 25-point experiment](../../../lean/CRT/Algebraic/Deformation/Results/BatchWitness.lean). On one fibre the request $(y^2,0)$ distinguishes two implementations of $(x^2,xy)$. On the other fibre $(y^3,0)$ is impossible at every two-product implementation of $(y^2,y^4)$, even with an extra input $x$. The second fibre is nonempty by `pair_realized`.

## A forced second coefficient

The [parabolic slice](../../../lean/CRT/Algebraic/Deformation/QuadraticSlice.lean) consists of

$$
(x^2+s x^4+c x^3,\ x^4+s x^3).
$$

The exact and border minimum is two on $c=s^2$ and three elsewhere. A two-product realization uses $x^2$ and $x^2(x^2+sx)$, adding $s$ times the latter to the first readout. With three registers one can also add an independent cubic. The checked slot variation `slope_realized` gives $(x^4,x^3)$ at zero. The straight line with this slope leaves the two-product locus at every nonzero parameter.

More generally, let $a,b,c,d$ now denote polynomial families of the four high entries in row order, starting at $(0,0,0,1)$ with $a_1=0$. At every parameter allow a different limiting witness. Comparing coefficients of $ad=bc$ forces $a_2=b_1c_1$. This is a necessary second-order condition even without a continuous choice of implementations.

## How large must the variations become?

[JetEscape](../../../lean/CRT/Algebraic/Deformation/JetEscape.lean) bounds a velocity minor by $4\varepsilon M N$ when every base high entry has magnitude at most $\varepsilon$, the newest readout-slot variations have magnitude at most $M$, and the two high coefficients of the newest register variation have magnitude at most $N$. Expand the determinant using the shared factorization. The pure readout and pure register terms cancel.

For the approaching output $(x^2,x+s^2x^3)$ with velocity $(x^3,x^4)$ every two-product implementation satisfies

```math
|s|^2\,|d_0|\,|k|=1.
```

Thus at least one magnitude reaches $1/|s|$. The checked `arc` and `moving` attain equality in both, using the last product $s x^3$ and its variation $x^4/s$. This controls one readout slot and one internal coefficient. It does not estimate the height of the whole stored program, the norm of all its direction slots or a replay peak.

The univariate proof uses the fact that the first square supplies all missing low degrees. With more inputs the final-register minor remains necessary, but the low span is constrained. The multivariate classification and the corresponding three-stage joint closure remain open.
