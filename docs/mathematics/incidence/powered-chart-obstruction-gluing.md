# Gluing the ramification obstruction on two weighted charts

Let $n>0$. On the overlap of the two source charts write $c=ab$ and $d=b^{-1}$. The target uses $C=A b^n$ and $D=b^{-1}$. The chart maps take $A=a^n$ and $C=c^n$. The direction is unchanged. This uses the same weight-one transition as the plane blow-up and the same weighted target transition as the earlier ordered chart projections. At $n=2$ the target is the sign-quotient chart. The overlap inverts only $b$, so the exceptional axis $a=0$ is included. [Commission](https://github.com/barriecooper/computational-representation-theory/issues/205) · [Blow-up and sign quotient](blowup-product-transport.md) · [Local ramification quotient](joint-replay-obstructions.md#ramification-in-the-weighted-chart)

## The overlap and its tangent maps

The first-chart overlap ring is $\mathbb C[b,b^{-1}][a]$, with Laurent coefficients implemented by the additive monoid algebra on the integers. In the opposite frame the inverse transition is $a=cd$, $b=d^{-1}$, and for the target it is $A=CD^n$, $b=D^{-1}$. Lean checks the actual chart equations over complex points and the commuting power square over a general commutative ring with the direction inverse supplied. The Laurent coefficient substitution $f(c,d)\mapsto f(ab,b^{-1})$ is itself involutive after exchanging frame names. [Chart equations and tangent square](../../../lean/CRT/Algebraic/Geometry/Results/PoweredChartTransition.lean) · [Laurent overlap substitution](../../../lean/CRT/Algebraic/Geometry/Results/ChartObstructionGluing.lean)

For a variation $(u,v)$ of $(a,b)$, the source transition has tangent components $bu+av$ and $-b^{-2}v$. For a variation $(g,h)$ at the powered image $(a^n,b)$, the target transition has components $b^n g+n a^n b^{n-1}h$ and $-b^{-2}h$. The powered chart map sends $(u,v)$ to $(n a^{n-1}u,v)$. Lean checks the polynomial parts against the input Jacobians, the reciprocal formula by multiplying the two dual numbers to obtain one, and the naturality square by equality of the two composites. These formulas remain valid at $a=0$. [Input jet and naturality statements](../../../lean/CRT/Algebraic/Geometry/Results/PoweredChartTransition.lean)

## The induced transition on obstruction classes

The local geometric quotient is $\mathbb C[a,b]/(a^{n-1})$ in the first transverse output component, with the second chart obtained by relabelling. The direction component lifts freely. The mixed term in the target transition is divisible by $a^n$ and vanishes in this quotient. Write the two classes as sums of transverse powers with coefficient rows $g_j(b)$ and $g'_j(d)$ for $0\le j<n-1$. The actual compatibility equation is

$$
b^j g'_j(b^{-1})=b^n g_j(b),\qquad
g_j(b)=b^{j-n}g'_j(b^{-1}).
$$

The implementation proves that equation from the Laurent pullback and the target differential. Over the overlap, writing $w=n-j$, the inverse-frame operation on the coefficient of $b^i$ reads the second row at exponent $-w-i$. Reflection about $-w/2$ is involutive, so this is an invertible linear transport of truncated Laurent jets. The earlier graded support models used scalar chart gluing $F(a,b)=G(ab^n,b^{-1})$, which gives the factor $b^{nj}$ in the first frame. Here the tangent output also changes frame with weight $n$ while the source transverse coordinate changes with weight one. That produces $b^{j-n}$ and reverses the sign of the relevant exponent bound. [Induced transport and comparison](../../../lean/CRT/Algebraic/Geometry/Results/ChartObstructionGluing.lean) · [Scalar chart compatibility](semantic-overlap-and-graded-support.md)

## Compatible sections and the Čech quotient

For row $j$, the two-chart difference is first minus second in the first frame. The first polynomial contributes only exponents $i\ge0$, and the translated polynomial of the second chart only $i\le-w$. As $w>0$, these supports are disjoint. Consequently the kernel is zero. The coefficient map on $b^{-1},\ldots,b^{-(w-1)}$ is onto, and its kernel is exactly the image of the difference. The converse uses both tails of a finite Laurent polynomial to reconstruct the two regular polynomials, with the sign of the second tail set by the difference map.

Taking all transverse rows, Lean checks the full kernel and cokernel calculation and a linear equivalence with the finite array of omitted coefficients. The dimension is $n(n-1)/2$. At $n=1$ the row set is empty. At $n=2$ there is one row of weight $-2$ and the sole missing power is $b^{-1}$. With the convention $f(b)=b^k f'(b^{-1})$ for $\mathcal O(k)$, the paper interpretation of row $j$ on the exceptional projective line is $\mathcal O(j-n)$. The checked calculation concerns the displayed two-chart complex. The identification with derived sheaf cohomology remains at paper scope. [Exactness, quotient coordinates and finite rank](../../../lean/CRT/Algebraic/Geometry/Results/ChartObstructionCech.lean)

This vanishing result concerns compatible polynomial **obstruction classes**. Lean also shows that polynomial representatives satisfying this compatibility condition admit transverse input lifts separately on the two charts. When the full targets agree on the overlap and the local lifts are supplied, the transported lifts agree by overlap injectivity, as proved below. Class compatibility alone only supplies the separate local conclusion. For actual coefficient response directions of supplied shared programs, the resulting geometric classes are zero whenever their polynomial readouts satisfy this class compatibility. In particular, the previously checked local constant coefficient lift cannot furnish a compatible nonzero geometric obstruction class on both charts. [Local lift consequence](../../../lean/CRT/Algebraic/Geometry/Results/ChartObstructionGluing.lean) · [Coefficient lift versus input lift](../../../lean/CRT/Algebraic/Deformation/Ramification.lean)

## Product tariff and extension questions

When $n=2^m$, the earlier exact supplier uses $m$ stored products for $(a^{2^m},b)$. The transverse derivative has order $2^m-1$ along the exceptional axis, and the two-chart quotient has dimension $2^m(2^m-1)/2$. These count different things. The dimension measures missing overlap coefficients for this powered chart and gives no running-time or general complexity lower bound. [Exact power supplier](../../../lean/CRT/Algebraic/Deformation/Ramification.lean) · [Powered dimension](../../../lean/CRT/Algebraic/Geometry/Results/ChartObstructionCech.lean)

An analytic comparison would track differences of local logarithm lifts and test how continuation along a loop assembles them into an integer period. That would use the chosen witness and its overlaps, as in the maximal nonglobal branch results. The Laurent coefficient obstruction here involves algebraic polynomial sections and a different transition law. [Maximal logarithm branch comparisons](../eml/maximal-mel-domains.md)

## Gluing actual linearized lifts

For two local state equations, restrict both sides to one overlap frame and require each restriction to commute with its state differential. Given compatible full targets and a local lift on each chart, the difference of their restricted states is in the overlap kernel. Changing either local lift adds the image of a pair of local kernel elements. The checked difference class belongs to the overlap kernel modulo that image. It is independent of the chosen lifts, and it vanishes exactly when kernel corrections make the two actual states agree. [Two-chart descent](../../../lean/CRT/Algebraic/Deformation/Lifting/Descent.lean)

On compatible, locally attainable targets, the difference class defines a linear connecting map. The image of the target map from matching state pairs is its kernel. In the Laurent control over a nontrivial commutative ring, the two local kernels are supported in exponents at least $0$ and at most $-2$. The left lift of the common target $1$ carries an extra $b^{-1}$ on the overlap. The coefficient at $-1$ detects the difference and vanishes on both local kernels, so no local corrections can make the states agree. These corrections act additively. In the complex slit example, the corrections act by multiplication by a constant sign. [Linear connecting map and Laurent control](../../../lean/CRT/Algebraic/Deformation/Lifting/Descent.lean)

For complex coefficients, the first and weight-two second polynomial rows map into the actual local state kernels. The overlap state kernel identifies with its Laurent row by projection. Under these maps the actual kernel difference is the weight-two row difference, and the quotient identifies with the coefficient of $b^{-1}$. In the actual connecting map a common constant target $c$ gives that coefficient equal to $c$. The comparison to the truncated target complex inserts the Laurent row into the sole row of the power-two truncation. It commutes with the polynomial row differences and descends to the quotient, where reading the truncated gap agrees with reading the actual gap. In particular, the comparison on the obstruction quotient is injective. This is a comparison from the Laurent control to a truncated target complex. The powered chart’s full state equations still use the injectivity statement below. [Laurent comparison](../../../lean/CRT/Algebraic/Geometry/Results/ActualChartDescent.lean)

On the powered charts the actual polynomial restriction and reciprocal Laurent substitution carry the transverse coordinate respectively to the overlap coordinate and its product with the direction unit. The existing full tangent-transition square gives the commuting equation for the two components. Multiplication by the positive integer power times the corresponding transverse power is injective in the overlap ring. Thus compatible full targets with supplied local lifts force equality of the transported states. On the exceptional numerical fibre at transverse coordinate zero and power at least two, the transverse state kernel is nonzero. The earlier Čech quotient describes obstruction classes in truncated target rows. Compatibility there is a weaker equation on the target and gives a different comparison. [Actual chart descent](../../../lean/CRT/Algebraic/Geometry/Results/ActualChartDescent.lean)

For the complex slit roots the overlap ambiguity is a sign. The lifts agree at the upper imaginary point and differ by sign at the lower one. Lean checks that no fixed nonzero rescaling on each chart can make the chosen roots agree on both overlaps, hence no constant sign corrections suffice. This is a concrete comparison of actual branches. [Slit sign descent](../../../lean/CRT/Analytic/Feedback/SignDescent.lean)


### Budgeted corrections on actual Laurent charts

Fix a compatible local pair $x$ and let $D$ be the actual kernel difference from left and right corrections to overlap states. For a correction submodule $A_k$, the marked budget class is the overlap difference of $x$ modulo $D(A_k)$. It vanishes exactly when subtracting an allowed correction yields an actual matching pair with the same targets. The quotient maps for increasing sublevels compose. Changing the mark by a kernel pair leaves the budget class unchanged exactly when its overlap difference is already in $D(A_k)$. If a correction costs at most $k$ and the mark change belongs to sublevel $l$, the new correction lies in sublevel $\max(k,l)$ for a nested additive filtration. [Budgeted actual descent](../../../lean/CRT/Algebraic/Deformation/Lifting/BudgetedDescent.lean)

The minimum correction budget takes values in the extended natural numbers. Finite sublevels describe actual corrections, and finite minima are attained. If the filtration exhausts the kernel corrections, an infinite budget is exactly a nonzero ordinary connecting class. These comparisons charge correction data relative to a specified mark. The minimum over possible marks and the stored cost of an eventual computational representation are separate quantities.

In the actual Laurent model of weight $w$ the local correction states are two polynomial rows. Their restrictions have exponents $i\geq 0$ and $i\leq -w$ respectively. The connecting map reads the missing row at $-1,\ldots,-(w-1)$. Inserting a gap vector in the left local restriction realizes every such class, and matching occurs exactly when the vector is zero. The degree budget $k$ permits corrections in the interval $[-w-k,k]$. The two ranges are disjoint, so cancellation cannot hide either polynomial's coefficients above $k$. With zero gap, the least correction budget is the larger of the two natural degrees, with the zero polynomial of natural degree zero. A nonzero gap is permanently obstructed. A monomial of degree $n$ at the zero target costs $n$ from that mark, while the zero mark on the same target costs zero. [Weighted chart calculations](../../../lean/CRT/Algebraic/Geometry/Results/BudgetedLaurent.lean)

At weight three, the checked projection keeps the coefficient at $-1$ and erases the coefficient at $-2$. It acts on actual chart states, targets and the full Laurent overlap, with commuting restriction equations. The polynomial correction rows are fixed, so the map acts on every budget quotient and cannot raise the correction cost. A nonzero obstruction at $-1$ survives, whereas a pure $-2$ obstruction with zero polynomial parts becomes correctable at zero budget. The construction concerns the Laurent chart complex. Its comparison with the full nonlinear powered charts, sign choices and analytic monodromy would require further maps.


## Stable weight-three projection

For the actual weight-three chart comparison, bound an overlap error by bounding the absolute value of every Laurent coefficient. This definition also applies when the error row has no prescribed finite box. The checked projection deletes the second gap coordinate and preserves every coefficient outside the gap. It is idempotent and propagates a coefficientwise error bound with factor one. The existing chart squares commute, actual correction differences are fixed, and the induced obstruction-coordinate map keeps the first gap and kills the second. Thus even a nonexpansive commuting comparison can lose the information required for reverse descent. The bounds refer to the supplied coefficient coordinates. [Stable projection](../../../lean/CRT/Algebraic/Geometry/Results/StableLaurent.lean) · [Actual chart and quotient maps](../../../lean/CRT/Algebraic/Geometry/Results/BudgetedLaurent.lean)

For comparison, in the scalar framed equation $a x=b$, the residual norm of two states is exactly $|a|$ times their state error. At $a_n=1/(n+1)$, the target readout is always one while reconstructing the state has sensitivity $n+1$. The identity chart realizes the same target with unit sensitivity, and at $a=0$ the original frame cannot realize it. The divergent factor is a property of this reconstruction map. Generic Lipschitz readout transport gives a multiplicative error bound plus an explicit diagram defect, while reversal needs a controlled reconstruction. [Framed residual and transport bounds](../../../lean/CRT/Algebraic/Geometry/Results/StableLaurent.lean) · [Bounded cochain projection motivation](https://arxiv.org/abs/0906.4325)


## Sharp residual budgets on actual overlaps

Fix a marked compatible local pair and a degree window $[-w-k,k]$. A correction can change a coefficient precisely when that exponent lies inside the window and outside the gap. Filtering the marked Laurent row to those exponents gives a finitely supported row with zero gap. The actual correction range theorem lifts it to a pair in the budget submodule. Subtracting this correction simultaneously minimizes each coefficient residual. In particular the exact threshold for tolerance $\varepsilon\ge0$ is that every untouched coefficient have modulus at most $\varepsilon$. Finite support provides a sufficiently large degree window as soon as the gap itself is within tolerance. A finite minimum is attained, and tolerance zero recovers the existing marked correction cost. [Sharp cutoff and thresholds](../../../lean/CRT/Algebraic/Geometry/Results/ApproximateLaurent.lean)

The actual weight-three projection preserves a supplied residual bound by fixing each correction row and contracting the error. The reverse comparison can fail because the projection kills one gap coordinate. A unit monomial gives an independent degree control with threshold $k\ge n$ or $\varepsilon\ge1$. Its change in escape reflects the marked repair tariff. [Projection and monomial control](../../../lean/CRT/Algebraic/Geometry/Results/ApproximateLaurent.lean) · [Repair escape](escape-loci.md#precision-and-marked-repair-escape)

For the scalar framed system, choose the original coefficient when its magnitude is at least $1/2$ and the identity coefficient otherwise. At every real parameter the selected system has an actual lift whose observed output equals the prescribed forcing. The norm of the state error is at most twice the residual in the selected equation. The two charts use different internal states while preserving the readout. The mathematical selector and lift carry no executable cost theorem over exact real inputs. [Actual scalar systems and uniform bound](../../../lean/CRT/Algebraic/Deformation/Lifting/StableScalarCharts.lean)

## Laurent projection on first cohomology

In the actual Laurent row complex the degree-zero differential is the difference of the two polynomial rows. Its range is the gap kernel. The existing projection gives a commuting cochain map with identity on corrections, and the induced first-cohomology map is first-gap retention under the explicit quotient equivalence. It fixes one nonzero marked gap class and kills the other. This calculation concerns the Laurent overlap complex and keeps its earlier coefficientwise bound. Comparisons with exceptional diamond homology and with derived base change require independent structure. [Laurent cochain comparison](../../../lean/CRT/Algebraic/Geometry/Results/LaurentOverlapMap.lean) · [Exceptional diamond homology](diamond-column-homology.md)

## Hermitian windows and powered chart conditioning

A finite set of Laurent exponents is given the standard complex Euclidean
norm. Extension by zero embeds this space into the actual Laurent rows.
The budgeted correction range in that ambient window consists exactly
of the supported rows on the repairable exponents. Orthogonal
decomposition leaves the coefficients outside that range. The original
Laurent cutoff realizes this least-squares residual by an actual
budgeted correction and minimizes the magnitude of every residual
coefficient. This agreement uses the coordinate nature of the
particular correction subspace.

The map to full Laurent cohomology keeps the gap coordinates and is
surjective when the window contains them all. A singleton window at
exponent one with budget zero gives a nonzero finite class that maps to
zero in the full quotient. The weight-three row projection erases just
the second gap coordinate. On a window containing both gaps it commutes
with the full quotient comparison. It acts nonexpansively on the
Hermitian harmonic representatives, preserving the first gap and
killing the second.

The evaluated powered chart has a strict complex Fréchet derivative
with diagonal entries \(n a^{n-1}\) and \(1\). The same map is obtained
from the actual polynomial input jet of the based residual. For \(n>1\)
the exceptional rank is one, whereas the nonzero transverse fibres have
rank two. The first coordinate direction solves the equation tangent
at ramification. The exact based fibre there fixes both coordinates, so
the direction cannot arise from an arc in that fibre. The estimate
\(\min(|n a^{n-1}|,1)\) bounds the correction below in norm. For a fixed
unit transverse forcing, exact minimum-norm corrections diverge along
the indexed nonzero bases, while the special chart leaves the entire
transverse datum as residual. The actual source and target tangent
transition maps intertwine the metric derivatives. On nonzero base
coordinates, they also transport the unique reconstruction with the
source transition's operator norm as a bound.

These comparisons concern the chosen finite coefficient metrics and
the supplied chart maps. They give independent rank and sensitivity
information and leave algorithmic charges to the existing observer
models. [Checked statements](../../../lean/statements/incidence.md#hermitian-deformation-and-boundary-relations)
