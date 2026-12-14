# One function, many ways to compute it

The function $x\mapsto x^4$ tells us the answer for every input. It leaves out how the answer was obtained. Write it as $(x\cdot x)\cdot(x\cdot x)$ and there are three multiplication occurrences. Store $u=x\cdot x$ once and use it twice in $v=u\cdot u$, and there are two. For input $2$, both give $16$.

Each multiplication is a **gate**. A **circuit** connects gates by wires carrying values. In the second circuit the value $u$ is saved in a **register**, so two wires can carry the same result. The first circuit has a separate copy at each use.

Counting stored gates leaves out the size of the numbers, the time to multiply them and the memory needed to hold them. The count is useful precisely because it singles out the effect of sharing work.

A **computational representation** is a way to realize a function, including the data and rules used to produce it. Knowing only the function, what can we say about its cheapest representation? If we change the function a little, can we keep using the same recipe?

Follow the shared value into a larger calculation, or jump to [local logarithms](#a-cheap-computation-that-exists-only-locally), [changing a formula](#when-an-output-can-move-but-a-witness-cannot) or [the cost of approximation](#how-cheap-can-a-representation-be).

## What must agree when computations meet?

Imagine handing the first multiplication to one person and the second to another. They need to agree on the value of $u$. Both input positions of the second multiplication use it. With subtraction the order of those positions would matter too.

A **presentation** lists wires, operations and constraints. An **assignment** gives values to the wires and supplies the relation data required at each operation, respecting the order of its inputs. At $x=2$ the assignment $u=4$, $v=16$ witnesses that the constraints can be met. A **readout** might report only $v$. When we [join two computations](incidence/presentations-and-gluing.md), their assignments must agree on everything they share, even the parts the readout hides.

## From one input to a whole domain

Let $W$ be the space of possible assignments and let $p:W\to D$ report the input. At one input $x$, the possible assignments form the **fibre** $p^{-1}(x)$. A **section** chooses one of them for each input in the domain. It is a map $s:D\to W$ satisfying

$$
p\circ s=\mathrm{id}_D.
$$

The word **witness** refers to the data that establish a particular claim. One assignment can witness solvability at one input. If the readout is $q$, the section reports the function $q\circ s$. The section itself can witness that this function is realized throughout the domain. Some problems require the choice to be continuous or holomorphic.

Consider the assignments $(x,y)$ satisfying $y^2=x$. On the positive real numbers, $s(x)=(x,\sqrt{x})$ is a continuous section for $p(x,y)=x$. On the punctured plane $\mathbb C^*$, the set of nonzero complex numbers, every input has two square roots. Can we choose one continuously?

Start at $x=1$ and travel once around zero along $x=e^{it}$ for $0\le t\le 2\pi$. A continuous root divided by $e^{it/2}$ takes only the values $1$ and $-1$, so the ratio stays constant. The root ends at the negative of its starting value. The input is back at $1$, so a section would have to give the original value. Thus every fibre is nonempty but there is no continuous global section.

The [formal definition of a section](../../lean/CRT/Representations/Sections/Core.lean#L20) also allows a specified input map $j:U\to D$, for instance the inclusion of a smaller domain. The condition then reads $p\circ s=j$. This lets us ask how much work we save by choosing solutions locally.

## A cheap computation that exists only locally

Now consider $z^8$ on the same punctured plane. Near each input, choose a holomorphic logarithm $L$, so that $\exp(L(z))=z$. Scaling $L$ by eight and exponentiating gives
```math
\exp(8L(z))=(\exp L(z))^8=z^8.
```
The chosen logarithm cannot extend to the whole punctured plane. To see why, suppose it could. On the circle $z=e^{it}$, exponentiating $L(e^{it})$ gives $e^{it}$. Hence $L(e^{it})-it$ lies in the discrete set $2\pi i\mathbb Z$. It must stay constant as $t$ goes from $0$ to $2\pi$, by continuity. The two endpoints describe the same input, yet the formula makes the logarithm increase by $2\pi i$. Winding once around zero is the obstruction. It applies to the internal logarithm even though $z^8$ itself is defined everywhere.

Could a different two-gate recipe work everywhere? In the ranked **multiplication–exponential–logarithm (MEL)** model, each operand is available before its gate. Inputs and fixed constants are free, as is nonzero scaling at ports and output. Each stored gate counts. The wires used to produce the answer must vary holomorphically, meaning complex differentiably.

Locally the logarithm and exponential cost two gates. Globally three successive squares give $z^2,z^4,z^8$. The loop argument only rules out a particular choice of logarithm. The [classification of cheap circuits](eml/README.md#two-local-gates-and-three-global-gates-for-x8) rules out every cheaper recipe in each domain. A different model, [exp-minus-log (EML)](eml/principal-power-domains.md), combines two operations in one gate and has its own counting rules.

## When an output can move but a witness cannot

Domains were the variable in the logarithm example. Now keep the input variables $x,y$ and vary the coefficients of a program. Here a **program** is an ordered list of multiplication steps followed by readouts. Each step saves its product in a register. Its two operands are **affine expressions**, constants plus linear combinations such as $a+bx+cy+dr_1$, where $r_1$ is an earlier register. Each coefficient is a separately adjustable scalar slot. The final readouts may use affine expressions in the inputs and all registers. This counting rule charges one per stored product and leaves forming the affine expressions uncharged. Consider two such programs:
```math
R=(x^2,xy),\qquad S=(x(x+y),xy).
```
Read $R$ directly and read $S$ as $(S_1-S_2,S_2)$. Both outputs are $(x^2,xy)$. With just one product, each affine readout has quadratic part proportional to that same product’s quadratic part. The polynomials $x^2$ and $xy$ are linearly independent, so one product cannot supply both. These programs attain the minimum of two.

Can we vary the operand and readout coefficients to produce the family $(x^2+\tau y^2,xy)$ while starting from the given program at $\tau=0$? Fixing the baseline coefficients specifies a **marked witness**. A polynomial parameter path fills each coefficient slot with a polynomial in $\tau$ that has the fixed value at zero. Such a path would **lift** the target output path to actual programs. A first-order lift needs only the coefficient of $\tau$ to agree.

At the mixed program $S$, change the first product to $(x+\tau y)(x+y)$ and read it as $S_1-(1+\tau)S_2$. Expanding cancels both terms in $xy$ and leaves $x^2+\tau y^2$.

At the square program $R$, differentiating the first product at zero gives $x$ times the sum of the operand variations. Changing the first readout can add a linear combination of $1,x,y,x^2,xy$. Even allowing the other coefficient slots to vary, no first-coordinate term proportional to $y^2$ can appear at first order. The required derivative is therefore impossible at that marked witness. Taking the coefficient of $\tau$ rules out a polynomial path starting there. For a complex differentiable path the same reasoning applies to the first term of its Taylor expansion.

The first-order changes available at a fixed program form the image of a linear map called the **coefficient differential**. Its rank measures how many independent directions are available. [The two programs have ranks 13 and 14](incidence/witness-coefficient-tangents.md#exact-ranks-and-the-two-term-complexes). Equal cost and equal output still leave different possibilities for change.

## How cheap can a representation be?

The marked examples fix a particular program. To find the cost of an output, we minimize over all programs in the affine-operand model just introduced, allowing arbitrary complex constants. How many products does it take to compute $x^2+y^2+z^2$? The three squares use three products, and the following expression uses two.
```math
(x+iy)(x-iy)+z\cdot z=x^2+y^2+z^2.
```

Lean certifies a general answer for every scalar output $f$ of total degree at most two. Let $H_2(f)$ be the symmetric matrix obtained by polarizing its homogeneous quadratic part. The minimum number of products is
```math
\left\lceil \frac{\mathrm{rank}(H_2(f))}{2} \right\rceil.
```
For the three squares, $H_2=2I_3$ has rank three, which rules out one product.

The lower bound applies even if a program creates higher-degree intermediates and cancels them at readout. The quadratic component of a product consists of a new product of linear parts together with earlier quadratic components multiplied by constants. Inductively every stored product can add at most two to the polarization rank.

For the upper bound, over $\mathbb C$ a symmetric quadratic form can be written as a sum of squares with one square per unit of rank by a change of coordinates and absorption of the diagonal coefficients into complex square roots. Pairing the squares gives the displayed product count.

The same minimum holds if one admits limits of budgeted outputs in a common finite coefficient space. For example, a sequence of one-product outputs cannot tend coefficientwise to the three squares. The rank minors still vanish in the limit, and the coordinates above degree two must vanish at a quadratic target. To retain every coefficient of unrestricted outputs at a given budget, the common box must contain the support permitted by that budget’s output-degree bound. The theorem also applies to the projected coefficient image in a smaller box that still contains all quadratic monomials. [Certified exact and border statements](../../lean/statements/incidence.md#framed-lifting-and-coefficient-geometry) · [Coefficient geometry and verification scope](incidence/coefficient-geometry.md)

What if several outputs share the same products? Multiply $x_0+x_1X$ by $y_0+y_1X$ and keep only the constant and linear coefficients. They are $x_0y_0$ and $x_0y_1+x_1y_0$. This is the example called $W$, up to output order.

Matching the entire polynomial output requires three products even with affine operands and earlier registers. Two suffice in the limit in any fixed coefficient box containing the quadratics. Why can two products suffice exactly if we only check terms involving both an $x$ and a $y$? Keep $x_0y_0$ and use $(x_0+y_0)(x_1+y_1)$ for the second product. Its two cross terms give the desired answer. It also produces $x_0x_1$ and $y_0y_1$. Ignoring those terms changes the problem.

[The general multiplication problem](incidence/observable-geometry-and-resources.md#truncated-multiplication) explains why the choice of coefficients matters.

## What an invariant is allowed to see

An **invariant** is a property that a specified kind of change must preserve. For example, simply renaming registers preserves the number of stored products. Replacing one program by any other with the same answer need not preserve that number.

To track more than the answer, draw an arrow whenever one register affects another. Attach to each arrow the linear map that tells how a small change propagates. This is a representation of a directed graph, also called a **quiver**. A change of coordinates that respects all those maps preserves their ranks.

For instance, if $r_2=a r_1^2$, a small change $h$ in $r_1$ contributes $2a r_1 h$ to first order. At $a=0$ the arrow still exists but it transmits nothing. Follow [a change through several registers](incidence/register-quiver-transfer.md), or see how [two routes through four registers](incidence/diamond-column-homology.md) lead to a question about homology.

## From shared variables to shared observations

Can two individually solvable problems disagree on their shared input? In Boolean satisfiability (SAT), every clause must be true. Take the clauses $a\lor b$ and $\neg b\lor c$, where $\lor$ means “or” and $\neg$ means “not”. If $a$ and $c$ are false, the first demands that $b$ be true and the second that it be false. Each clause has a solution, but the solutions cannot be joined.

The [SAT solver](boolean-sat/bounded-interface-sat.md) keeps tables of assignments on shared variables for a supplied valid decomposition. The table must retain enough information for the next join.

Now consider a countdown from three to zero. A counter needs to know that each step occurred. A more detailed **observer** may also record the state at each step. If the update uses only retained data and skipped events leave it unchanged, the runner can [omit unnecessary event data](execution/README.md#matched-observations-and-producer-cost) while preserving the result and the observation. A count of transitions alone does not give a bit-level running time.

## A question to carry forward

If two recipes agree today, which further uses of them will still agree? Try [feeding a value back into its own computation](incidence/feedback.md), [changing coordinates](transformations/README.md) or [measuring disagreement](incidence/folding-and-sections.md#restricted-graph-sections-and-uniform-subdivision).

Lean checks proofs against precise definitions and hypotheses. Checking that those definitions capture the intended question also takes mathematical review. Compare the [overview](overview.md), [formal statements](../../lean/statements/README.md) and [evidence](../evidence/README.md).
