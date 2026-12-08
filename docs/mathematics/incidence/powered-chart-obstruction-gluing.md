# Gluing the ramification obstruction on two weighted charts

Let $n>0$. On the overlap of the two source charts write $c=ab$ and $d=b^{-1}$. The target uses $C=A b^n$ and $D=b^{-1}$. The chart maps take $A=a^n$ and $C=c^n$. The direction is unchanged. This uses the same weight-one transition as the plane blow-up and the same weighted target transition as the earlier ordered chart projections. At $n=2$ the target is the sign-quotient chart. The overlap inverts only $b$, so the exceptional axis $a=0$ is included. [Commission](https://github.com/barriecooper/computational-representation-theory/issues/205) · [Blow-up and sign quotient](blowup-product-transport.md) · [Local ramification quotient](joint-replay-obstructions.md#ramification-in-the-weighted-chart)

## The overlap and its tangent maps

The first-chart overlap ring is $\mathbb C[b,b^{-1}][a]$, with Laurent coefficients implemented by the additive monoid algebra on the integers. In the opposite frame the inverse transition is $a=cd$, $b=d^{-1}$, and for the target it is $A=CD^n$, $b=D^{-1}$. Lean checks the actual chart equations over complex points and the commuting power square over a general commutative ring with the direction inverse supplied. The Laurent coefficient substitution $f(c,d)\mapsto f(ab,b^{-1})$ is itself involutive after exchanging frame names. [Chart equations and tangent square](../../../lean/Incidence/PoweredChartTransition.lean) · [Laurent overlap substitution](../../../lean/Incidence/ChartObstructionGluing.lean)

For a variation $(u,v)$ of $(a,b)$, the source transition has tangent components $bu+av$ and $-b^{-2}v$. For a variation $(g,h)$ at the powered image $(a^n,b)$, the target transition has components $b^n g+n a^n b^{n-1}h$ and $-b^{-2}h$. The powered chart map sends $(u,v)$ to $(n a^{n-1}u,v)$. Lean checks the polynomial parts against the input Jacobians, the reciprocal formula by multiplying the two dual numbers to obtain one, and the naturality square by equality of the two composites. These formulas remain valid at $a=0$. [Input jet and naturality statements](../../../lean/Incidence/PoweredChartTransition.lean)

## The induced transition on obstruction classes

The local geometric quotient is $\mathbb C[a,b]/(a^{n-1})$ in the first transverse output component, with the second chart obtained by relabelling. The direction component lifts freely. The mixed term in the target transition is divisible by $a^n$ and vanishes in this quotient. Write the two classes as sums of transverse powers with coefficient rows $g_j(b)$ and $g'_j(d)$ for $0\le j<n-1$. The actual compatibility equation is

$$
b^j g'_j(b^{-1})=b^n g_j(b),\qquad
g_j(b)=b^{j-n}g'_j(b^{-1}).
$$

The implementation proves that equation from the Laurent pullback and the target differential. Over the overlap, writing $w=n-j$, the inverse-frame operation on the coefficient of $b^i$ reads the second row at exponent $-w-i$. Reflection about $-w/2$ is involutive, so this is an invertible linear transport of truncated Laurent jets. The earlier graded support models used scalar chart gluing $F(a,b)=G(ab^n,b^{-1})$, which gives the factor $b^{nj}$ in the first frame. Here the tangent output also changes frame with weight $n$ while the source transverse coordinate changes with weight one. That produces $b^{j-n}$ and reverses the sign of the relevant exponent bound. [Induced transport and comparison](../../../lean/Incidence/ChartObstructionGluing.lean) · [Scalar chart compatibility](semantic-overlap-and-graded-support.md)

## Compatible sections and the Čech quotient

For row $j$, the two-chart difference is first minus second in the first frame. The first polynomial contributes only exponents $i\ge0$, and the translated polynomial of the second chart only $i\le-w$. As $w>0$, these supports are disjoint. Consequently the kernel is zero. The coefficient map on $b^{-1},\ldots,b^{-(w-1)}$ is onto, and its kernel is exactly the image of the difference. The converse uses both tails of a finite Laurent polynomial to reconstruct the two regular polynomials, with the sign of the second tail set by the difference map.

Taking all transverse rows, Lean checks the full kernel and cokernel calculation and a linear equivalence with the finite array of omitted coefficients. The dimension is $n(n-1)/2$. At $n=1$ the row set is empty. At $n=2$ there is one row of weight $-2$ and the sole missing power is $b^{-1}$. With the convention $f(b)=b^k f'(b^{-1})$ for $\mathcal O(k)$, the paper interpretation of row $j$ on the exceptional projective line is $\mathcal O(j-n)$. The checked calculation concerns the displayed two-chart complex. The identification with derived sheaf cohomology remains at paper scope. [Exactness, quotient coordinates and finite rank](../../../lean/Incidence/ChartObstructionCech.lean)

This vanishing result concerns compatible polynomial **obstruction classes**. Lean also shows that polynomial representatives satisfying this compatibility condition admit transverse input lifts separately on the two charts. Gluing chosen input lifts with the full tangent transitions would require a further comparison of the lifts. For actual coefficient response directions of supplied shared programs, the resulting geometric classes are zero whenever their polynomial readouts satisfy this class compatibility. In particular, the previously checked local constant coefficient lift cannot furnish a compatible nonzero geometric obstruction class on both charts. [Local lift consequence](../../../lean/Incidence/ChartObstructionGluing.lean) · [Coefficient lift versus input lift](../../../lean/Incidence/ProductWitnessRamification.lean)

## Product tariff and extension questions

When $n=2^m$, the earlier exact supplier uses $m$ stored products for $(a^{2^m},b)$. The transverse derivative has order $2^m-1$ along the exceptional axis, and the two-chart quotient has dimension $2^m(2^m-1)/2$. These count different things. The dimension measures missing overlap coefficients for this powered chart and gives no running-time or general complexity lower bound. [Exact power supplier](../../../lean/Incidence/ProductWitnessRamification.lean) · [Powered dimension](../../../lean/Incidence/ChartObstructionCech.lean)

An analytic comparison would track differences of local logarithm lifts and test how continuation along a loop assembles them into an integer period. That would use the chosen witness and its overlaps, as in the maximal nonglobal branch results. The Laurent coefficient obstruction here involves algebraic polynomial sections and a different transition law. [Maximal logarithm branch comparisons](../eml/maximal-mel-domains.md)
