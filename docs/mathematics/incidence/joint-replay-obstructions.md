# Joint coefficient replay and relative obstructions

What happens if both programs vary? We extend [polynomial prefix replay](replay-and-fold-transport.md) to simultaneous coefficient directions of the two marked witnesses.

## The joint replay

Let $Q$ be the supplied $k$-product prefix with $r$ affine readouts $T_i$ and $P$ a $t$-product target whose inputs receive those readouts. Let $\phi$ be polynomial substitution at the baseline outputs of $Q$. The actual composite is the existing replay, with the $k+t$ stage count and original prefix from Issue #200. This count assumes $Q,T_i$ are supplied.

The joint direction map $L$ takes $(d_Q,d_P)$ to directions of that actual composite. It copies $d_Q$'s stage directions once. For a later affine form $f$, it pulls its variation $df$ through the baseline readouts and adds $`\sum_i f_i\,dT_i`$, where $f_i$ is the coefficient of target input $i$. That extra term occupies the prefix affine slots. The target-register slots of the extra term are zero. This formula also applies to output forms, handles all permitted zero slots, and uses newest-first register storage. The map is complex-linear at the fixed marked witnesses.

Lean verifies the exact dual-number identities on registers and outputs. The prefix registers carry their actual dual values. The later registers are computed with dual coefficients of the target and with each input given by the corresponding dual output of $Q$. The moving-input homomorphism substitutes those dual inputs into the baseline polynomial. It substitutes the baseline inputs into an already present epsilon coefficient, since the product of two epsilon terms is zero. A separate induction identifies the input jet with the evaluated sum of formal partial derivatives. Taking epsilon coefficients gives

```math
J_{\mathrm{replay}}L(d_Q,d_P)=
D(P.\mathrm{output})\bigr|_{Q.\mathrm{output}}\, (J_Q d_Q)
+\phi_* (J_P d_P).
```

The first operator differentiates the target polynomial with respect to its inputs. $J_P$ and $J_Q$ differentiate the actual witnesses with respect to their coefficients. Setting $d_Q=0$ recovers the previous direction map itself, and setting $d_P=0$ leaves the prefix contribution.

## Instruction-based ranked replay

The instruction construction starts with the source propagation and forcing. For each target multiplication, it pulls both affine forms through the prefix readouts. It evaluates them on the source registers and the target registers after baseline polynomial substitution. The new propagation row uses the two pulled register coefficients weighted by the opposite baseline operand. The new forcing row evaluates the joint slot variation of each operand, again weighted by the other baseline operand. The direct readout comes from the joint variation of the pulled target readout, while its register coefficients give the state-dependent readout. These definitions use the source and target instructions and their substitution data. [Instruction assembly](../../../lean/CRT/Algebraic/Deformation/Lifting/Ranked.lean)

In chronological coordinates the state equation is lower triangular across the seam. If the prefix and target register variations are $u$ and $v$, the downstream residual is $v-Cu-Dv$, where $C$ is the prefix-to-target propagation block and $D$ is the target propagation block after substitution. The prefix equation uses only the source stage directions, and no target column contributes to a prefix row. The checked lift criterion is exactly the conjunction of the prefix equation and the downstream equations at the supplied $u$. The seam uses the baseline substitution, the prefix register variation and the prefix readout coefficient variation from the joint direction. The coefficient variation can move a target input even if the prefix register variation is zero.

The assembled system equals the restricted replay in the original frame and is isomorphic to the split system by joining the chronological state and residual coordinates. The parameter and observation maps of the isomorphism are identities. The map onwards to unrestricted replay uses the actual joint direction map. The assembled lift has the actual dual-register components and its observed response is the sum of the two replay responses. In the checked two-square control, varying the prefix readout by the original input and the target readout by a constant gives the output variation $2x^3+1$. [Framed and lift comparisons](../../../lean/CRT/Algebraic/Deformation/Lifting/Ranked.lean) · [Two-square control](../../../lean/CRT/Algebraic/Deformation/Results/JointSquare.lean)

The displayed lift criterion gives a constrained pair of block witnesses over the shared prefix variation. Factoring this seam through a smaller interface of input variations and comparing actual chart obstructions under noninvertible maps remain open. The [temporal seam](feedback.md#whole-witnesses-across-the-temporal-seam) has a certified compatibility condition on actual banks. Each comparison preserves its own witness data.

## The two relative kernels

Write $V$ for the replay output-polynomial tuple space, $U$ for the transported target response space, $W$ for the prefix response space, and $Z$ for the full composite coefficient image. The joint image is $U+W\subseteq Z$. Lean checks the surjective maps

$$
V/U\longrightarrow V/(U+W)\longrightarrow V/Z .
$$

The first kernel is the image of $W$ in $V/U$, linearly equivalent to $W/(U\cap W)$ by the checked class map and first isomorphism theorem. The second kernel is the image of $Z$ in $V/(U+W)$. This is the residual contributed by allowing the full composite coefficient directions. At the response level the kernel of the joint map consists of pairs whose two contributions cancel.

For $T=x^2$ and the zero-product identity target, the transported target supplies $1,x^2$. The prefix contributes $1,x,x^2$, by the actual one-square differential, and reaches the full composite image. The linear direction $x$ is the new class over the frozen-prefix image.

For $T=x^2$ and $F(y)=y^2$, Lean checks all four response spaces by explicit polynomial forms.

| Space | Powers spanning the space |
| --- | --- |
| $U$ | $1,x^2,x^4$ |
| $W$ | $x^2,x^3,x^4$ |
| $U+W$ | $1,x^2,x^3,x^4$ |
| $Z$ | $1,x,x^2,x^3,x^4$ |

The prefix gain is the cubic direction modulo $U$; the remaining full-composite gain is the linear direction modulo $U+W$. The coefficient of $x$ proves the strict inclusion. The full replay can vary its readout directly at the original input. The table uses responses of the actual one-square witnesses, and the degree bound for any direction of the two-product composite. Lean checks that the overlap is exactly the span of the quadratic and quartic powers. The dimensions follow by coefficient independence.

## Ramification in the weighted chart

For the earlier transverse power chart $(a,b)\mapsto(a^n,b)$, positive $n$ gives an injective polynomial substitution. The checked coefficient formula recovers an original transverse coefficient at index $j$ from index $nj$ after substitution. For $n=2^m$, the pair of coordinates has an actual $m$-product supplier from the earlier repeated-squaring block. The total-degree bound shows that $m$ is exact for this pair.

The polynomial input Jacobian sends $(u,v)$ to $(n a^{n-1}u,v)$. At the exceptional axis $a=0$ and $n>1$, the transverse component vanishes and the second component survives. The first-component lift condition is divisibility by $a^{n-1}$, which means the coefficients of degrees below $n-1$ in $a$ vanish. Lean identifies the geometric obstruction quotient with the tuple of these transverse coefficients, each a polynomial in $b$. In the univariate version this is the ordinary truncated jet space of dimension $n-1$. The checked quotient here keeps the chart direction. It concerns arbitrary polynomial input variations. Actual bounded-witness prefix contributions are obtained by composing the input Jacobian with the corresponding $J_Q$.

A constant change in the transverse output has a coefficient lift by varying the actual readout constant, even on the exceptional axis. It has no polynomial input lift for $n>1$. This separates geometric input lifting from deformation of the marked witness and from injectivity of substitution on polynomials. [Weighted charts](weighted-chart-product-cost.md)

The comparison tracks what happens under one specified composition, consistent with the earlier distinction between extension of a chosen witness and existence of an observable lift. Analytic maximal domains, geometric extensions, and effective construction and verification remain separate strands. General suffix tangent transport and arbitrary unfolding remain open. [Research programme](../../research/programme.md)


[Issue #202](https://github.com/barriecooper/computational-representation-theory/issues/202) starts from the accepted [merge of PR #201](https://github.com/barriecooper/computational-representation-theory/commit/6137fbdbd8aa6e03e6099c7452e8577d2795662c).
