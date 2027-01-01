# Can we forget a vertex and still advance the heat?

Insert a vertex halfway along the first edge of a two-edge rod. Pin both ends at zero. Whatever temperature we prescribe at the old middle vertex, the least energy is unchanged. Now give the new vertex temperature $+1$ or $-1$ and leave the old one at zero. After just $1/32$ unit of time, one Euler step gives $+1/3$ or $-1/3$ at the old vertex. A program reading only the old temperature has to give the same answer in both experiments.

What information should the program keep? The answer depends on **which later observations we promise**. We will recover an exact one-number continuation on a different family of meshes, then ask whether changing the schedule saves enough work to pay for the test.

[Lean statements and imports](../../../lean/statements/incidence.md#heat-on-variable-meshes) · [Exact arithmetic replay](heat-check.py) · [Static recovery](grounded-recovery.md)

## How much memory does an observation need?

Let $A$ advance a finite-dimensional real state and let $R$ be a linear observation. Start with every initial state admissible. Take the range as the observation space. An update $B$ there must satisfy $BR=RA$. Two states in the same fibre differ by a vector in $\ker R$. Thus such a linear $B$ exists exactly when $A$ preserves $\ker R$. In that case take any lift, advance it and observe. The value is independent of the lift, linear, unique by surjectivity and correct for all later steps.

A right inverse $L$ alone lets us write $B=RAL$. This agrees for the first step **from the chosen lift**. After a step, replacing $ALu$ by $LRALu$ may change a later answer. An invariant lift satisfying $AL=LB$ suffices for iteration on its image. For initial data restricted to a linear subspace one can restrict the history maps below to that subspace. Reusing an update there also requires accounting for the states reached later.

### Seeing a word and being able to continue it

To promise outputs through time $N$, put

```math
H_0=\ker R,\qquad H_{n+1}=\ker R\cap A^{-1}H_n
       =\bigcap_{j=0}^{n+1}\ker(RA^j).
```

Every output in the word factors through $V/H_N$. A linear measurement $S$ suffices exactly when $\ker S\subseteq H_N$. Necessity holds even with nonlinear decoding, by comparing an invisible vector with zero. Conversely there is a unique linear map from the attainable summaries onto this quotient sending $Sx$ to $[x]$. The minimum extra rank beyond the current observation is

```math
\dim(V/H_N)-\mathrm{rank}\,R
=\dim\ker R-\dim H_N.
```

Knowing a finite word need not tell us how to shift it. On triples with update $(x,y,z)\mapsto(y,z,0)$, the first coordinate observed now and once more gives $(x,y)$. Shifting that pair needs $z$. The quotient supports an autonomous update precisely when $H_{N+1}=H_N$. Each strict drop uses at least one hidden dimension, so equality occurs by $N=\dim\ker R$. See [finite observation and closure](../../../lean/CRT/Algebraic/Observation/FutureState.lean).

Dimension measures information. Acquisition has its own price. On two arbitrary vertex values the mean has rank one. If only individual values are sold, any first reading leaves two completions with different means. Even an adaptive reader must buy both for exact recovery. A supplied mean would take one read. In the heat calculation below both values are already in registers, but we still pay for the arithmetic.

### When exact transfer fails

If $Sx=Sy$, any single answer to that transcript incurs error at least half the distance between the requested outputs on one of the inputs. This applies to any admissible pair. For an upper bound compare $RA^j x$ with computed states $y_j$. Let $B$ have gain $g$ and suppose along the reference and computed trajectories respectively that

```math
\begin{aligned}
\|RA^{j+1}x-BRA^jx\|&\le d,\\
\|By_j-y_{j+1}\|&\le t.
\end{aligned}
```

The triangle inequality gives $e_{j+1}\le g e_j+d+t$. Starting with an error at most $e_0$, the bound after $n$ steps is $g^n e_0+(d+t)\sum_{i=0}^{n-1}g^i$. Here the first allowance measures $RA-BR$ on actual inputs. It cannot be estimated from static energy agreement alone.

[Transport](../../../lean/CRT/Algebraic/Observation/TransportError.lean) uses the [atlas envelopes](../../../lean/CRT/Execution/Atlases/ErrorPropagation.lean). The existing run theorem certifies a scan and a common invariant in one space. Here the fine orbit can live elsewhere. The single-leg inequality even allows a different outgoing observer and metric space. A transfer with gain $g_j$ and error $t_j$ contributes its own envelope, so its error is amplified only by later gains. The repeated theorem checks the constant-bound version, with the scan charges treated separately below.

## Which lengths determine the step?

Write the positions as $p_0<\cdots<p_n$ with edge lengths $h_i=p_{i+1}-p_i$. For unit diffusivity take one directed difference per edge, $`(Du)_i=u_{i+1}-u_i`$. With endpoint values fixed at zero, use

```math
Q(u)=\sum_{i=0}^{n-1}\frac{(u_{i+1}-u_i)^2}{h_i},
\qquad K=D^\top\mathrm{diag}(1/h_i)D.
```

The derivative of $Q/2$ in a free direction $v$ is $v^\top Ku$. Restrict to the interior rows after inserting zero endpoints. With positive diagonal masses $M$, the negative gradient for the mass pairing is $-M^{-1}Ku$. The mass-lumped piecewise linear element assigns each end half the length of each incident edge. Indeed the element mass matrix is a two by two matrix with diagonal entries $h/3$ and off-diagonal entries $h/6$ and its row sums are $h/2$. Lump before eliminating the fixed ends.

At a free vertex with left and right lengths $a,b$, mass $m$ and consecutive values $l,u,r$, forward Euler at time increment $\tau$ gives

```math
u^+=\frac{\tau}{am}l+
\left(1-\frac{\tau}{m}\left(\frac1a+\frac1b\right)\right)u+
\frac{\tau}{bm}r.
```

This is the [interior row](../../../lean/CRT/Algebraic/Observation/HeatStep.lean) of the existing [incidence Laplacian](../../../lean/CRT/Algebraic/Affine/GraphEnergy.lean) on the [resistance path](../../../lean/CRT/Algebraic/Observation/SeriesPath.lean). The boundary rows stay zero. For $\tau\ge0$ only the middle coefficient can become negative. Comparing zero with a unit pulse there gives necessity. Consequently order is preserved exactly up to the minimum over free sites of

```math
\frac{m}{1/a+1/b}=\frac{ab}{2}
\quad\text{when }m=(a+b)/2.
```

At the bound equality is allowed. Nonnegative weights summing to one before boundary restriction also give a maximum-norm contraction in the nonexpansive sense. The converse can fail. On the one-free-site half mesh the multiplier is $1-8\tau$. At $\tau=3/16$ signs reverse while magnitudes halve. In the mass norm spectral nonexpansion instead tests $\tau\lambda_{\max}\le2$ by diagonalising $M^{-1/2}KM^{-1/2}$ on the interior. These norm and spectral comparisons are paper consequences. None tests whether a particular output tolerance is met.

## Why does harmonic elimination fail?

Split an edge of length $a+b$ into $a,b$. For old values $0,u$ the minimum of $v^2/a+(u-v)^2/b$ occurs at $v=au/(a+b)$ and equals $u^2/(a+b)$. The excess is $((a+b)v-au)^2/(ab(a+b))$. The [subdivision theorem](../../../lean/CRT/Algebraic/Observation/ResistanceRefinement.lean) does this simultaneously on all old edges. Adding the right edge to ground preserves the old minimum for every $u$.

For any positive left split $a,b$ and positive last length $c$, the two states $(\pm1,0)$ in the unit box force worst absolute error at least $\tau/(b m)$ at the old site, where $m=(b+c)/2$. For any fixed old value the uncertainty interval from the hidden value in $[-1,1]$ has exactly that radius. It is attained by using zero for the missing entry. A smaller uniform cap therefore forces an extra measurement if only exact vertex readings are offered. The old value and its next reading also recover the missing entry by subtraction and division when $\tau>0$. Acquiring a future reading in advance is a different service.

For halves the order threshold is $1/8$. For quarters followed by a half it is $1/32$. At the common step $1/32$, write the inserted and old values as $(v,u)$. The [fine update](../../../lean/CRT/Algebraic/Observation/SplitHeat.lean) is

```math
(v,u)\longmapsto (u/2,\ v/3+u/2).
```

Starting at $(u/2,u)$ gives $(u/2,2u/3)$, off the harmonic line for nonzero $u$. Rediscretising on the coarse mesh gives $3u/4$. Even using the induced first multiplier $2/3$ twice gives $4u/9$ while the true second reading is $u/2$. Relative to that induced update, the one-step defect is $(v-u/2)/3$. The repeated bound above uses gain $2/3$ and applies with allowance $d$ whenever $|v-u/2|\le3d$ along the fine orbit. On the unit box one can always use $d=1/2$ under this step. Setting it to zero from the initial lift alone would miss the second-step error.

A work coordinate labels the three edges by equal increments. Carry their physical conductances and masses along and nothing changes. Reversing the labels requires reversing the weights, input and observation together. Replacing lengths by thirds and recomputing instead changes the threshold to $1/18$. Doubling all masses at fixed stiffness doubles the threshold and halves the generator. For a many-to-one identification the [graph compression identity](../../../lean/CRT/Algebraic/Affine/GraphDeformation.lean) uses block-constant pullback $P$ and pushed mass $P^\top MP$. Its stiffness is $P^\top KP$. This gives a compressed bilinear form. Harmonic elimination uses a different lift, and neither construction alone proves dynamic closure. Relabelling a line makes no assertion about surface curvature.

## When can we discard a mode exactly?

Now choose the mesh **before** choosing a schedule. Use the interval $[0,1]$ with lengths $(a,1-2a,a)$, $1/6\le a\le1/4$, and the same lumped rule. Write the nodal temperatures as $(u+v,u-v)$ and allow $|u|,|v|\le1$. At time $1/32$ report both nodal values. At $1/16$ report just their mean. Thus the odd mode matters at the interface even though we can drop it afterwards.

Let $b=1-2a$ and $m=(1-a)/2$. On equal values the middle edge carries no flux. Opposite values double its contribution. The even and odd decay rates are therefore $1/(am)$ and $(1/a+2/b)/m$. Supply as mesh data their products with the reference increment $1/64$,

```math
x=\frac{1}{32a(1-a)},\qquad y=\frac{x}{1-2a}.
```

For a positive integer $k$ take $k$ equal Euler steps per half. One step multiplies the mean by $s=1-2x/k$ and the half difference by $q=1-2y/k$. In vertex coordinates use diagonal $d=(s+q)/2$ and cross weight $c=(s-q)/2$. The [physical identity and transfer](../../../lean/CRT/Algebraic/Observation/HeatModes.lean) check both rows against the earlier stencil. Since $0<x\le1/4$ and $x\le y\le2x$, both weights are nonnegative and sum to $s\le1$.

After $k$ nodal steps, write the two answers, take their mean and perform $k$ scalar multiplications by $s$. This is exact continuation for the requested mean at **every** subsequent step of that schedule. The odd line is the invariant kernel of the mean. An individual vertex cannot in general be recovered after this transfer. For example, with $a=1/4$ and $k=2$ the odd multiplier is $2/3$, so opposite perturbations remain distinguishable at a vertex. Changing the observation contract would change the algorithm.

## How many steps buy the promised accuracy?

Compare with four full nodal Euler steps on the supplied mesh, two in each half. Use exact arithmetic. Take the maximum of the two absolute midpoint errors divided by five and the absolute final mean error. The tolerance is $31/625$. This values the final report five times as strongly as either intermediate value. The comparison measures temporal discrepancy against a **specified discrete evolution**. There is no spatial mesh approximation, continuum error guarantee or roundoff allowance in this decision.

Two steps per half give zero discrepancy. Can we take just one? The midpoint even discrepancy is $((1-2x)-(1-x)^2)u=-x^2u$, and the odd one is $-y^2v$. Each vertex error is at most $x^2+y^2\le5x^2$. At the end the mean discrepancy is

```math
\big((1-2x)^2-(1-x)^4\big)u=-f(x)u,\qquad
f(x)=x^2(2-4x+x^2).
```

Here $f(x)\ge x^2$. The input $u=1,v=0$ attains the bound, so $f(x)$ is the **actual worst error** for this schedule. The tolerance is $f(1/5)$. Factoring the difference gives

```math
f(x)-f(1/5)=(x-1/5)
\left(x^3+x(31/25-19x/5)+31/125\right).
```

The second factor is positive throughout the range. Thus an easy job ($x\le1/5$) needs only one step per half, and a hard one needs two. At $a=1/4$ we have $x=1/6$ and at $a=1/6$ we have $x=9/40$. Both schedules preserve order on **both** meshes. Only the accuracy test distinguishes them here. [Sharp test and least count](../../../lean/CRT/Algebraic/Observation/HeatAccuracy.lean)

## Does dispatch pay?

Fix a batch with $e$ easy and $h$ hard jobs before choosing a plan. Use positive multiplicities and supply the counts for planning. The order and the data of individual jobs are unknown. Require every plan to meet the guarantee on the entire mesh family, even if later used on a different mix. The same fixed plan handles each arrival independently. There is no result cache or access to reference answers.

A common plan stores one positive count. A split plan stores a count for each region, tests membership in one of the two regions and uses the other count on failure. Permit either orientation and any positive counts, even equal ones. Both use the same stencil, interface, readout and arithmetic. They receive the two rates scaled as above and two temperatures. Constructing these supplied mesh data from raw coordinates is outside the workload. Neither receives an easy/hard bit. The selector uses the same paid read of $x$ as assembly.

| Charge per job | Units | Operation |
|---|---:|---|
| Acquisition | 4 | Read the two scaled rates and two nodal values |
| Assembly | 9 | Form $2/k$, two products and subtractions for $s,q$, then a sum, difference and two halvings |
| First half | $6k$ | Four products and two additions per simultaneous stencil |
| Interface | 2 | Add the nodal values and halve |
| Second half | $k$ | Multiply the retained mean once per step |
| Reports | 3 | Write both interface values and the final mean |
| Selection | 1, 2 or 3 | Unconditional hit costs one. Comparison and branch cost two. A fallback costs one more |

Use a scalar register tariff with one unit for each listed primitive. Local moves and loop indexing are included in the operations. One implementation uses ten common cells for the two rate slots, two current and two next values, three coefficients and a counter. Reuse dead slots during assembly and transfer. Pay one unit to install each cell and one to keep it for the batch. The common count adds one cell. The two counts, cutoff and orientation add four for a split plan. Thus the setup charges are 22 and 28. This is a stated allocation and tariff, with no lower bound claimed for a different representation of code or storage.

The [first-hit evaluator](../../../lean/CRT/Algebraic/Observation/HeatDispatch.lean) records the failed prefix, hit and selected evaluation. Each evaluator runs the indicated stencil and scalar continuation. The scalar tariff is assigned to the evaluation event. The [replay](heat-check.py) logs individual operations independently. These are source counts, with no claim about machine time or bit complexity.

Both invoices increase with the selected count on each nonempty class. The hard witness forces the common count to be at least two. The exact counts one and two work for the split plan. Put the larger class first to minimise fallback charges. The [least invoices](../../../lean/CRT/Algebraic/Observation/HeatDecision.lean) are

```math
\begin{aligned}
C &=22+33(e+h),\\
D &=28+27e+34h+\min(e,h).
\end{aligned}
```

At the stated tolerance the feasible budgets begin at $\min(C,D)$. **Dispatch wins exactly when $7e>6+e+h+\min(e,h)$.** Equality gives a tie. Seven arithmetic operations saved per easy job must cover six extra setup units, an extra selector unit per job and a fallback for the smaller class.

| Easy | Hard | Common | Easy first | Hard first |
|---:|---:|---:|---:|---:|
| 1 | 3 | 154 | 160 | 158 |
| 2 | 4 | 220 | 222 | 220 |
| 4 | 1 | 187 | 171 | 174 |

With a worst-case single arrival the hard mesh already costs the common plan 33 recurrent units and the table at least 34. The gain comes from the mix. It is a decision about the declared equal-step family. Different observations, priced preprocessing or variable steps within a half would need new bounds.

## What carries over?

[Constrained lumping](https://github.com/pogudingleb/CLUE/blob/0576e9b8477bc511e3fea29a3c296c5d30b688aa/README.md#L7-L30) asks for closed combinations in differential systems. The [observability matrix](https://github.com/python-control/python-control/blob/bfe9380eedcfbc6e57c0a7117e77e633575e3a18/control/statefbk.py#L1100-L1117) stacks successive linear observations, capping the stack at state dimension. Here the kernel test distinguishes a finite output word from reusable state, then asks which measurements the machine can buy.

[Static condensation](https://github.com/mfem/mfem/blob/bc863b16ef06f7d263daf1b3fb7aa05d6f623775/fem/staticcond.hpp#L46-L68) eliminates a solvable interior block. [Element lumping](https://github.com/mfem/mfem/blob/bc863b16ef06f7d263daf1b3fb7aa05d6f623775/fem/bilininteg.cpp#L356-L362) by [row sums](https://github.com/mfem/mfem/blob/bc863b16ef06f7d263daf1b3fb7aa05d6f623775/linalg/densemat.cpp#L1490-L1502) concerns the mass pairing. Neither operation guarantees that hidden heat will stay hidden. The [uniform Fourier calculation](https://github.com/hplgit/fdm-book/blob/39278301a32c4b3e1ed79c89711f0c3015a5dff9/doc/.src/chapters/diffu/diffu_analysis.do.txt#L382-L410) gives the familiar half bound for the diffusion number. The nonuniform order test instead uses individual rows. An [adaptive Runge–Kutta controller](https://github.com/scipy/scipy/blob/c8c136b1b166a24080e1e5fa9880344b19c4d67b/scipy/integrate/_ivp/rk.py#L145-L167) may reject and retry using local error estimates. Our selector sees only supplied mesh data and commits to an entire schedule.

The reusable test is to ask whether the discarded direction stays invisible to **each promised observation**. If it does, charge the map that removes it. If it does not, the separation of two possible futures puts a price on neglecting it before any schedule is chosen.
