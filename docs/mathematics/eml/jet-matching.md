# Predicting shared holomorphic lifts from polynomial data

[Analytic models](README.md) · [Interface sequence](../incidence/interface-defect.md) · [Evidence](../../evidence/2026-12-16-interface-defect.md)

Can several components realize their requested changes using compatible input corrections? For a fixed bank of holomorphic functions of one variable, two polynomial tables per component suffice at any positive order. The same linear test determines the best weighted output repair. The functions can be outputs of ranked principal exp-minus-log (EML) circuits.

## Data and quantifiers

Fix analytic input arcs $h_i(t)$ near zero and functions $f_i$ holomorphic near $c_i=h_i(0)$. Fix $n>0$. A linear map $T$ distributes a correction $u$ to the inputs. A second map $D$ imposes $Du=0$. The required output increments $y_i$ are relative to the existing arcs.

[`Realizes`](../../../lean/CRT/Analytic/EML/Interface.lean) quantifies over analytic arcs $g_i$ agreeing with $h_i$ below order $n$, with input coefficient changes $(Tu)_i$ at order $n$. Outputs must agree below that order and change by $y_i$ there. Higher coefficients are free. One may always take $g_i=h_i+t^n(Tu)_i$ when the request is feasible. Tying one coefficient allows different higher terms. For a common baseline and one diagonal correction, [`shared`](../../../lean/CRT/Analytic/EML/MatchedCircuits.lean) supplies a single actual germ for all components.

## Two polynomial tables

Write $`[\,\cdot\,]_{\le n}`$ for Taylor truncation. Form

$$
H_i=[h_i]_{\le n},\qquad P_i=[z\mapsto f_i(c_i+z)]_{\le n}.
$$

[`tables`](../../../lean/CRT/Analytic/EML/CompositionalTest.lean) proves that the following polynomial identity modulo $t^{n+1}$ for each $i$ is equivalent to realization for $u$.

$$
P_i(H_i-c_i+t^n(Tu)_i)-P_i(H_i-c_i)
\equiv t^n y_i .
$$

The inner argument has zero constant term after centring. Omitting the translation would allow discarded outer coefficients to affect the answer. No separate table of the composed output is required.

[Divided differences](../../../lean/CRT/Analytic/EML/GermCorrection.lean) supply the proof. Successive removable quotients by $t$ extract ordinary coefficients. They are independent of the chosen germ representative. Agreement below $n$ factors $g-h=t^n q$ with $q$ analytic. Expanding the outer function around $h(0)$ gives $f(g)-f(h)=t^n r$ with $r(0)=f'(h(0))q(0)$. At each recursive step the factor $h-h(0)$ supplies one power of $t$. [TruncatedSubstitution](../../../lean/CRT/Analytic/EML/TruncatedSubstitution.lean) identifies the extracted coefficients on polynomials and proves that centred ordinary polynomial composition agrees with actual analytic composition through every cutoff.

## Transfer of the interface test

The result is an equality of feasible sets for the **same** $u$. The linear response is

$$
(Au)_i=f_i'(c_i)(Tu)_i .
$$

The shift of the output polynomial is exactly [the polynomial arc increment](../../../lean/CRT/Algebraic/Deformation/HigherResponse.lean). Thus a local solution $Au=y$ gives the class $[Du]$ in [the interface defect](../incidence/interface-defect.md#the-exact-sequence). Its vanishing characterizes matched realizability. [`staged_criterion`](../../../lean/CRT/Analytic/EML/CompositionalTest.lean) proves that for every output request, separate success for policies $D,F$ implies joint success exactly when the relaxation from second-stage classes to isolated $F$ classes is injective. For fixed base points and policies this criterion is independent of the order and lower arc history. Absolute output coefficients still depend on that history.

[MatchedCircuits](../../../lean/CRT/Analytic/EML/MatchedCircuits.lean) takes the actual ranked circuit values at fixed scalar assignments. Safety at the base requires each reachable logarithm argument to lie off the nonpositive real axis. Openness and finiteness give a common neighbourhood on which the partial evaluator returns those values along the shifted arcs. Internal gates can share operands. No global branch, convergence of an infinite hierarchy of chosen lifts, or effective computation of exact complex constants follows.

## Two consequences beyond feasibility

**Failure of equivariant splitting.** Give two regular components independent input slots, then pin the first increment and finally both. Write $\alpha,\beta$ for their nonzero derivatives. The shear of input increments $(a,b)\mapsto(0,a)$ acts on output increments by $(u,v)\mapsto(0,\beta u/\alpha)$. [SignalExtension](../../../lean/CRT/Analytic/EML/Results/SignalExtension.lean) proves realizability after this change and transfers the [nonsplit extension](../incidence/interface-defect.md#which-decompositions-respect-the-action) to the analytic response. The finite-depth reflection criterion fails, even though the unrestricted linear response is invertible. This is a symmetry question about coefficient signals. The shear need not be a circuit automorphism.

**Minimum repair.** [JetRepair](../../../lean/CRT/Analytic/EML/JetRepair.lean) projects a requested $Cy$ onto the image of $CA$ restricted to $\ker D$ for a finite-dimensional input space. The residual $r$ is attained by analytic arcs. Every feasible increment $b$ satisfies

```math
\|C(y-b)\|^2=\|r\|^2+\|C(y-b)-r\|^2.
```

An injective output embedding makes zero residual a feasibility test. Alternatively, keep the output exact and minimize the interface error first, then an injectively weighted input cost among all minimizers. The theorem `two_prices` supplies a simultaneous witness. These are prices for a marked bank of functions. No claim minimizes over all circuit implementations.

## Calibration on actual principal gates

For $E(x,y)=\exp(x)-\mathop{\mathrm{Log}}\nolimits y$, use [two one-gate tables](../../../lean/CRT/Analytic/EML/Results/SharedCorrection.lean) in opposite orientations $E(x,1),E(1,x)$ at constant input one. Their derivatives are $e$ and $-1$. The output increments $(p,q)$ from one input are exactly the line $p=-eq$ at every positive order. In particular at order two, $(e,0)$ works separately and fails jointly, while $(e,-1)$ works jointly. The baseline fixes the first input coefficient at zero.

Suppose the separate input requests are $u,v$, so the output request is $(eu,-v)$. For positive output weights $a,b$, set $w=a|e|^2$. With a common input change $x$ the loss is

$$
w|x-u|^2+b|x-v|^2
=\frac{wb}{w+b}|u-v|^2+(w+b)\left|x-\frac{wu+bv}{w+b}\right|^2 .
$$

[SharedPrice](../../../lean/CRT/Analytic/EML/Results/SharedPrice.lean) proves the exact minimum and the unique optimal **output pair**. For equal output weights the first input request exerts greater influence because its derivative amplifies errors. With unit weights the impossible request $(e,0)$ costs $e^2/(e^2+1)$ in squared output error.
