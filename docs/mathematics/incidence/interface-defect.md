# What prevents local lifts from matching?

[Incidence](README.md) · [Analytic transfer](../eml/jet-matching.md) · [Evidence](../../evidence/2026-12-16-interface-defect.md)

[Relative Hodge comparison](relative-hodge.md) identifies the attainable quotient with the new harmonic summand and computes its metric price.

A local solver can choose the wrong representative of a perfectly good solution. Which part of the mismatch survives *every* choice? Fix a bank of linear equations $A:X\to Y$ and an interface test $D:X\to H$ over a commutative ring. A matched solution of $Ax=y$ also satisfies $Dx=0$. Write $A_D$ for the restriction to $\ker D$.

For two modules take $A=A_1\oplus A_2$ and $D(x_1,x_2)=r_1x_1-r_2x_2$. First solve each equation locally. Two choices for the same right hand side differ by an element of $\ker A$. Thus the mismatch is well defined in

$$
B(A,D)=\mathop{\mathrm{im}}\nolimits D / D(\ker A).
$$

Here $D(\ker A)=r_1(\ker A_1)+r_2(\ker A_2)$. A zero class means one can subtract a homogeneous solution to match the lifts. A nonzero class excludes every matched lift **of this system**. If local solving failed, there is no representative to test. These quantifiers are important when $A$ comes from a particular circuit.

## The exact sequence

[`Gluing`](../../../lean/CRT/Algebraic/Deformation/Gluing.lean) proves the classical exact sequence

$$
0\longrightarrow\ker A_D\longrightarrow\ker A
\xrightarrow{D}\mathop{\mathrm{im}}\nolimits D
\xrightarrow{\delta}\mathop{\mathrm{coker}}\nolimits A_D
\longrightarrow\mathop{\mathrm{coker}}\nolimits A\longrightarrow 0 .
$$

The connecting map sends $Dx$ to $[Ax]$. Changing $x$ by a matched vector adds an element of $\mathop{\mathrm{im}}\nolimits A_D$. The kernel of $\delta$ consists of differences of local homogeneous solutions. Its image consists precisely of the global obstructions lost by forgetting matching. Using all of $H$ here would require a further argument whenever some signals cannot occur.

A comparison transports states, targets and signals by $s,t,r$ with $A's=tA$ and $D's=rD$. The [cochain map](../../../lean/CRT/Algebraic/Deformation/InterfaceMaps.lean) sends $[Dx]$ to $[D'sx]$. [SequenceSquares](../../../lean/CRT/Algebraic/Deformation/SequenceSquares.lean) checks all the kernel and quotient squares using the existing linear representation of an arrow. The overlap complex has incoming map $D|_{\ker A}$ into $\mathop{\mathrm{im}}\nolimits D$ and outgoing map zero. [DescentDefect](../../../lean/CRT/Algebraic/Deformation/DescentDefect.lean) identifies $B$ with the **image** of the [two-chart](../../../lean/CRT/Algebraic/Deformation/Lifting/Descent.lean) or [higher-descent](../../../lean/CRT/Algebraic/Deformation/Lifting/HigherDescent.lean) connecting map on its corresponding system. In higher descent the pre-existing triple condition is already in the cocycle space. No claim says that every ambient cohomology class occurs.

## Several tests on the same states

`network` allows a family of local operators on different modules and any bank of linear interface rows. The equation $x_1+x_2+x_3=1$ over a nontrivial ring survives setting any two coordinates to zero. Setting all three to zero fails. Keeping just pairwise success flags loses the obstruction.

Let $F$ be a second bank of rows, $F_D=F|_{\ker D}$. Retaining the whole fibre after the first stage gives the same outputs as imposing both at once. The [successive sequence](../../../lean/CRT/Algebraic/Deformation/StagedObstruction.lean) refines this statement to

$$
0\longrightarrow B(A_D,F_D)\longrightarrow B(A,(D,F))
\longrightarrow B(A,D)\longrightarrow 0 .
$$

The arrows insert a zero first signal and forget the second. A joint class with vanishing first image has a representative with first signal zero. This is why new classes must be measured with only the remaining homogeneous adjustments. Rebracketing or permuting tests preserves the final defect via `reindex` whenever the joint kernels agree. Intermediate spaces can change.

The precise test for losing information by checking $D$ and $F$ separately is injectivity of the relaxation

$$
B(A_D,F_D)\longrightarrow B(A,F).
$$

A nonzero element in its kernel represents a second-stage failure that disappears when one is allowed to spoil the first match. Conversely, any such hidden failure supplies a kernel element. The [analytic version](../eml/jet-matching.md#transfer-of-the-interface-test) works at every positive order.

## From a diagram to the sequence

For a well-founded [decorated polynomial diagram](forest-repair.md), let $J$ be the internal Jacobian, $N$ the effect of admissible external slots, and $O$ the output selector. At a fixed base the full correction map is

$$
(x,u)\longmapsto(Jx+Nu,Ox).
$$

When matching reads only $u$, projection to $u$ and restoration by $x=-J^{-1}Nu$ induce inverse maps on defects. On targets elimination sends $(b,y)$ to $y-OJ^{-1}b$. The round trip can change internal states but fixes interface values. [EliminatedDefect](../../../lean/CRT/Algebraic/Deformation/EliminatedDefect.lean) verifies the equivalence and the equality with the actual port Jacobian. [PortMatching](../../../lean/CRT/Algebraic/Deformation/PortMatching.lean) applies the eliminated test to all coefficients through the requested order given compatible lower equations and an adjusted local lift. Tied port copying preserves and reflects vanishing. Singular feedback or a constraint reading internal states needs a separate comparison.

## Which decompositions respect the action?

A compatible projector splits the obstruction test. For an action on a two-stage problem, the first observation must be autonomous. The second may depend on the first. [StagedAction](../../../lean/CRT/Algebraic/Deformation/StagedAction.lean) induces the action on the new classes by setting the first signal to zero.

* With a finite group over a field in which its order is invertible, averaging gives a fixed matched lift for invariant forcing whenever a matched lift exists. [SignalAction](../../../lean/CRT/Algebraic/Deformation/SignalAction.lean) derives the action on solved signals from decorated maps, a fixed base and compatible slots, policy and observer. [EquivariantSection](../../../lean/CRT/Algebraic/Deformation/EquivariantSection.lean) averages conjugates of one linear section to split the successive sequence for the **whole group**. In characteristic two swapping coordinates preserves the sum, but a fixed pair cannot sum to one. See [InterfaceSymmetry](../../../lean/CRT/Algebraic/Deformation/InterfaceSymmetry.lean).
* For one complex endomorphism and finite-dimensional new classes, the section exists exactly when the inclusion reflects [socle depth](diamond-specialization.md#reflection-detects-splitting). For each scalar $z$ and eigenvector in the new space, membership after inclusion in the image of the shifted action raised to power $m$ must imply membership before inclusion. It suffices to test through the dimension of the new space.
* [ShearDefect](../../../lean/CRT/Algebraic/Deformation/ShearDefect.lean) gives a failure for any injective local operator intertwining $(a,b)\mapsto(0,a)$ with an output action. Test the first coordinate and then the second. The action on the first defect is zero. Any lift of its unit class has first coordinate one and therefore maps to a nonzero second class. The sequence splits linearly but admits no intertwining section. This endomorphism is nilpotent. It is outside the finite group argument.

For several endomorphisms even reflection for **every element of the generated algebra** can miss joint failure. [Common sections](common-sections.md) derives the single correction equation, proves rigidity for reachable observations and realizes the failure for internal signals with tied gains. The distinction survives internal elimination.

These are actions on correction spaces. A [generated-algebra idempotent](regular-pencils.md#the-generated-algebra) can carry additional witness information in a mixed-budget problem. An arbitrary commuting projector supplies no such budget theorem.

## What does repair cost?

Use finite-dimensional real or complex inner product spaces for the correction variables. Put the chosen metric on the observed interface, absorbing weights into the linear map if needed. [InterfaceMetric](../../../lean/CRT/Algebraic/Deformation/InterfaceMetric.lean) applies the existing [harmonic representative](../../../lean/CRT/Algebraic/Deformation/Lifting/OverlapHodge.lean) to $Dx$. It gives an attained signal $r$ such that for every $Av=Ax$,

```math
\|Dv\|^2=\|r\|^2+\|Dv-r\|^2 .
```

Thus $r=0$ exactly for a match. For a comparison with signal map $S$, [MetricComparison](../../../lean/CRT/Algebraic/Deformation/MetricComparison.lean) gives $`\|Sr\|^2=\|r'\|^2+\|Sr-r'\|^2`$ for the target optimum $r'$. A bound on $S$ over attainable signals descends to the optimum. Even an isometry preserves the minimum exactly only when $Sr=r'$.

Price the direction separately by $`\|Cu\|^2`$. An injective cost embedding gives a unique minimizer, fixed by every fibre-preserving isometry. Adding matching leaves its price unchanged exactly when this minimizer matches already. For feasible nested constraints, let $u,v,w$ minimize the local, first-stage and fully matched prices. [StagedPrice](../../../lean/CRT/Algebraic/Deformation/StagedPrice.lean) proves

```math
\|Cw\|^2=\|Cu\|^2+\|C(v-u)\|^2+\|C(w-v)\|^2.
```

These increments can depend on the order. For an idempotent $P$ compatible with both maps and with $CPX$ orthogonal to $C(1-P)X$, [SplitPrice](../../../lean/CRT/Algebraic/Deformation/SplitPrice.lean) proves optimality exactly componentwise and adds the two squared prices. The proof completes a competitor with the unchanged complementary component. Compare [Schur elimination](../../../lean/CRT/Algebraic/Deformation/Lifting/SchurEnergy.lean), which minimizes over internal variables, and [repair gain](forest-repair.md#quantitative-loss), which relaxes ties. None of these norms counts gates, storage or execution steps.
