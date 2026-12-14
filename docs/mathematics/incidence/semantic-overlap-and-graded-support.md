# Semantic overlap and exact graded support costs

[Topic guide](README.md)

## Why semantic intersection does not give a cost discount

Let $A$ be the actual empty program span over $\mathbb C$ in three variables. Set

```math
U=A+\mathop{\mathrm{span}}(x^2+y^2,z^2),\qquad
V=A+\mathop{\mathrm{span}}(x^2+z^2,y^2),\qquad Q=x^2+y^2+z^2.
```

Lean checks that $U\cap V=A+\mathop{\mathrm{span}}(Q)$ and $U+V=A+\mathop{\mathrm{span}}(x^2,y^2,z^2)$. For the meet, project to degree two and compare square coefficients. Affine terms vanish, and the two decompositions force all three quadratic coefficients to agree. For the join, the two input spans contain $y^2,z^2$ and $x^2+y^2$, so the three squares are available.

The exact support costs of $U,V,U\cap V,U+V$ are $2,2,2,3$. Each summed pair of squares factors over $\mathbb C$, so the factored product and the remaining square use two actual stages. Two independent quadratic directions give the matching lower bound for each starting span. Three independent quadratic directions bound the join from below, attained by the three squares.

The lower bound for the intersection handles arbitrary affine operands and readouts. In a one-product program, the degree-two part of every output is a scalar times the product of the degree-one parts of the operands. As linear functionals on $\mathbb C^3$ those parts share a nonzero kernel vector $v$. Their product is unchanged under translation by $v$. If it were a scalar multiple giving $Q$, the equalities $Q(v)=0$ and $Q(v+e_i)=Q(e_i)$ would force $2v_i=0$ for each basis direction. This contradiction is the polarization obstruction.

Both starting spans have dimension six and are maximal at budget two. Thus submodularity fails, with $3+2>2+2$. The join does save one stage against the additive budget of four. Subtracting the exact intersection cost would predict two stages. Suffix replay can credit a specified prefix whose whole span is supported by the first witness. At budget two, a length-two prefix already occupies the entire second program, so using it to discount the join to two contradicts the checked lower bound. The cost of the semantic meet carries no prefix witness. [Exact support thresholds and obstruction](../../../lean/CRT/Algebraic/Programs/SemanticSupportOverlap.lean) · [Specified suffix replay](../../../lean/CRT/Algebraic/Programs/FilteredSpans.lean) · [Representation morphisms](../../research/representation-morphisms.md#resources)

## Compatible graded chart spaces

Use the weighted overlap $c=ab^n$ and $d=b^{-1}$ on $b\ne0$. For $F(a,b)=\sum_j a^j F_j(b)$, a polynomial on the opposite chart exists exactly when $\deg F_j\le nj$ for each nonzero coefficient. Lean checks the equivalent natural-degree statement, which also includes zero coefficients. The opposite row is the reflection of $F_j$ padded in the prescribed degree $nj$. A monomial $a^j b^i$ goes to $c^j d^{nj-i}$. The opposite polynomial is unique because the transition covers the locus with nonzero direction parameter, where polynomial equality determines the polynomial. This is the complex polynomial chart calculation underlying the projective-line graded section ring. [Checked compatibility and reversal](../../../lean/CRT/Algebraic/Geometry/GradedChartCompatibility.lean) · [Standard charts](https://stacks.math.columbia.edu/tag/01ND) · [Line bundles on Proj](https://stacks.math.columbia.edu/tag/01MM)

The compatible first-chart polynomials through transverse degree $D$ form $W(n,D)$ with independent monomial basis indexed by $0\le j\le D$ and $0\le i\le nj$. Their dimension is
```math
N=\sum_{j=0}^D(nj+1)=(D+1)+n\,D(D+1)/2.
```
Products of compatible polynomials through degrees $D$ and $E$ lie in the space through degree $D+E$. Each finite space has exact support cost $\max(N-2,0)$. A supporting program also provides the direction input $b$, which is independent of the whole basis. The dimension ceiling $3+t$ therefore gives the lower bound $N+1\le3+t$. For the upper bound, start with $a$ and form one successive transverse power per new row. Within each row multiply by $b$ successively. The constant row costs zero and the row beginning with $a$ uses its supplied input; the other rows have one product per entry. This builds a single shared block. [Exact graded support](../../../lean/CRT/Algebraic/Geometry/GradedChartSupport.lean)

## Power transport and unbounded chains

For $D\ge1$, pull back $a=s^{2^m}$ with $b$ fixed. The ramification exponent is independent of the chart weight $n$. The mapped span has exact cost $N-2+m$. The upper bound uses $m$ repeated squares followed by the chart program. For $m>0$, discard all degrees through $2^{m-1}$. The $N-1$ nonconstant lifted basis monomials survive and remain independent, while the first $m-1$ registers contribute nothing to that projection. The resulting rank bound is $N-1\le t-(m-1)$. At $m=0$ the map is the identity. This tests the resource effect of preserving a whole family of simultaneous readouts, using independence and the elementary degree bound together. [Exact lifted support](../../../lean/CRT/Algebraic/Geometry/GradedChartSupport.lean) · [Projected-prefix theorem](weighted-chart-product-cost.md#bounds-and-a-sharp-cubic-control)

The spaces $W(n,D)$ increase with $D$. Lean checks that their union has no finite support budget, even though each member does. This supplies a concrete contrast to fixed-budget stabilization. The argument concerns one polynomial ring and an explicit class of compatible charts. Analytic maximal-domain chains, varying presentations and the cyclic $\mathrm{SL}_2$ and McKay directions retain their separate questions. Exterior certification and the affine and Issue #151 investigations remain deferred. [Maximal solutions in filtrations](../../research/programme.md#maximal-solutions-in-filtrations)

[Issue #186](https://github.com/barriecooper/computational-representation-theory/issues/186) · [Filtered readout spans](filtered-product-spans.md)
