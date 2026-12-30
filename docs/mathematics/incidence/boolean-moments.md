# Signed extension on cyclic Boolean observations

Suppose we know the **whole solution set** of Boolean unary and binary constraints. Which unary and pair tables arise from one vector of field coefficients on those solutions? A cycle of observations creates no further linear obstruction once we perform the following tests.

1. Require zero entries on tuples having no global extension.
2. Require a common total, including across disconnected components.
3. Compare singleton marginals, removing constants and identifying equal or complementary variables on the solution set. Reverse the corresponding bit labels when needed.
4. Compare repeated observations of the same induced pair **jointly**, allowing a swap of positions and the same bit reversals. Only pairs realizing all four patterns can add independent data after the preceding tests.

This concerns signed linear combinations over any field. No positivity or normalization is imposed. For a nonempty solution set the dimension of the image is

```math
\mathbf 1_{\text{some observation}}+
\#\{\text{observed nonconstant literal classes up to complement}\}+
\#\{\text{distinct observed unordered full pairs of classes}\}.
```

[Lean statement map](../../../lean/statements/incidence.md#cyclic-boolean-moments) · [Evidence and sources](../../evidence/2026-12-17-moments.md) · [Earlier join-tree test](port-rows.md)

## Why closures count the rank

Let $S$ be a finite family of subsets of $V$ closed under binary intersection. The observed bags $B_i$ can overlap arbitrarily. Restriction sends $X$ to $X\cap B_i$. A local table $t_i$ has one entry per subset of $B_i$. For $U\subseteq B_i$ define

```math
m_i(U)=\sum_{U\subseteq Y\subseteq B_i}t_i(Y),
\qquad E_{i,U}=\{X\in S: U\subseteq X\}.
```

An extension $c$ gives $m_i(U)=\sum_{X\in E_{i,U}}c_X$. In particular an empty event requires zero and identical events require equal moments. The empty subset measures total mass.

**These conditions suffice.** For a nonempty event $E$, its finite nonempty intersection $x_E$ lies in $S$ and in $E$. For every other observed event $F$,

```math
x_E\in F\quad\Longleftrightarrow\quad E\subseteq F .
```

Indeed every solution in $E$ contains $x_E$. Consequently equality of events is equivalent to equality of their least solutions, the closures of their defining subsets. This is a partial closure convention. We never need the intersection of an empty family.

Choose one column $x_E$ for each distinct nonempty event. On those columns the event matrix is the inclusion zeta matrix. To prescribe values $y_F$ solve successively

```math
c_{x_F}=y_F-\sum_{E\subsetneq F}c_{x_E}
```

and set all other coefficients to zero. The diagonal is one. This uses addition and subtraction only, even at zero mass or in characteristic two. A second triangular inversion on each bag recovers its exact table from the upper sums. Equivalently, a nonzero table in the kernel would have a maximal nonzero entry whose upper sum could not vanish.

The checked version uses finite-support pushforwards. `Exposed` requires exactly the displayed witness property. `lower_inj` isolates a minimal support element and `lower_onto` uses finite-dimensionality. `marginal_kernel` identifies the kernel with that of sampling the distinct live events. Hence rank is their number, including duplicates only once. `closed_events` supplies witnesses for actual subset restrictions. Empty observations give rank zero. An empty bag contributes only mass. If there are no solutions all events are empty and the image consists solely of zero tables. None of these tests asserts nonzero coefficients on all solutions.

## Why binary constraints reduce the comparisons

Write an arbitrary unary constraint by repeating its variable in an ordered pair and constraining the diagonal. The same encoding handles unary observations by placing the two entries on the diagonal and zero off it. Let $S$ consist of **all** assignments satisfying the given relations, with observation pairs chosen independently. If $S$ is empty use the zero-image test. Otherwise choose $o\in S$ and replace every bit $s_v$ by its deviation $s_v\mathbin{\mathrm{xor}}o_v$. Apply the identical permutation to the local tables. The checked `Binary.criterion` and `Binary.rank` refer to the original tables.

Coordinatewise majority of any three allowed pairs equals one of them. Each of the two majority bits occurs at least twice, so some input realizes both. Majority therefore preserves every relation and the full solution set. It commutes with the flips. Taking majority with the zero deviation gives intersection closure. Discarding arbitrary solutions can break the argument.

Let $A_v$ be the event that the deviation at $v$ is one. Empty $A_v$ means constant. Equality $A_v=A_w$ is precisely equality or complementarity of the original coordinates on every solution, with the sign determined by $o$. Every moment event is the intersection of some of these sets. Keep the inclusion-minimal distinct factors, since a smaller event implies each larger one.

**Why this reduction is unique for live events.** If a realizable conjunction forces $A_w$, one of its factors already forces $A_w$. Otherwise choose for each factor a solution satisfying it and avoiding $A_w$. Combine two such witnesses by majority with a fixed solution of the conjunction. The result satisfies the union of the achieved conditions and still avoids $A_w$. Induct over the factors, starting at $o$ for no conditions. This contradicts the implication. If two reduced conjunctions define the same nonempty event, each factor on one side therefore contains a factor on the other side, which in turn contains one on the first side. Incomparability within each reduced family forces equality.

This argument works for arbitrary finite conjunctions in a majority-closed family. `Chart.image` requires that subcollections of factors can be read within the same observation. Support on extendable cells then makes dropping redundant factors legitimate even for signed tables. In particular an unrealizable event has zero moment without any cancellation argument. `Chart.rank` counts the distinct live reduced keys.

| Reduced key for a pair observation | Information kept |
| --- | --- |
| Empty | Common mass |
| One nonempty event | One deviation marginal for that class |
| Two distinct incomparable events meeting nontrivially | The joint deviation moment |

The last case is exactly four-pattern support. The base gives 00, incomparability gives 10 and 01, and the intersection gives 11. Conversely these witnesses force both strict noncontainments. For three patterns, if 11 is missing the joint moment vanishes. If 10 is missing it equals the first marginal, and if 01 is missing it equals the second. Fewer patterns collapse a coordinate or identify the two. For a full pair, given mass $m$, singleton moments $a,b$ and joint moment $c$, the cells in order 00, 01, 10, 11 are $m-a-b+c,b-c,a-c,c$. This proves the stated count and explains why comparison of just the remaining moments compares entire repeated pair tables. Lean counts the subtype of keys directly. The additive display groups those keys by size.

## An actual substitution image

Take an arbitrary list of directed edges $p:I\to V\times V$. The source vertices are leaves $V$ and binary consumers $I$, with ports in the order specified by $p$. Fix **one** relation $`R\subseteq\{0,1\}^2`$. The target vertices are the two nullary bits and one binary consumer per tuple in $R$, reading precisely that tuple. Both output lists are empty. These are ordinary [ordered diagrams](probe-presentations.md), with every substitution allowed.

Arity forces leaves to bits and consumers to consumers. The two operand equations identify the target tuple with the chosen endpoint bits. Its membership in $R$ is exactly the hard constraint. Conversely each solution supplies the unique consumer choices. `assign_decode` and `decode_assign` give the inverse equations, including repeated endpoints, isolated leaves and repeated edges. A consumer may have four possible images. The Boolean variables here are the leaves. Different relations at different consumers would need an additional construction.

Read a leaf row as a diagonal pair table and a consumer row by its tuple. `Shaped` checks that encoding these tables back recovers the original rows. The arbitrary fallback value in `put` on forbidden tuples is never used on solution tables. `cyclic_image` characterizes membership in the span of actual substitution pullbacks by shape and the preceding tests. `row_rank` gives the same exact key count for the row map. In particular a triangle with full $R$ gives eight substitutions and rank seven, one mass, three singleton and three pair coordinates (paper specialization). Its three edge bags have no join tree. The underlying computation has only two layers, so this is a cover cycle without directed feedback.

## Where the obstruction lives

For rows supported on individually extendable choices, shape and transformed support follow. Equal-key moment differences kill every global row vector. The checked `contrast` descends them to [#336’s ambient row cokernel](port-rows.md#the-obstruction-after-recovery). `detects` says their common kernel on supported classes is zero. In particular this holds on the earlier defect, where mass and port equations already hold. This does **not** say that the earlier defect itself vanishes. An overlap comparison on the original vertices can miss a new overlap after identifying literals.

**Hidden pair (paper control).** Impose $x=x'$ and observe $(x,y)$ and $(x',y)$ over the rationals. Use weight one on each diagonal cell in the first table, and weight one on each off-diagonal cell in the second, with zeros elsewhere. Mass two and both singleton marginals agree. All four tuples extend on both edges. The original shared coordinate $y$ detects nothing. But subtracting the two 11 cells gives one, while the difference is zero on each solution column. This separates the class after identification. In the uniform-relation port construction, directed cycles of implications can likewise force equality between distinct leaves.

## What the semantic input buys

No join tree or nonzero total is required. Access to the solution set supplies extendability, a base, literal identifications and implications. No runtime guarantee for computing these data or execution interpretation of signed combinations follows. A signed solution may require negative coefficients. For instance the three uniform opposite-bit pairs around a triangle admit signed extension over the rationals on the unrestricted cube, although no assignment makes every pair opposite.

**Next boundary (paper deduction).** Relax binary hard relations to one ternary parity constraint with solutions 000, 011, 101, 110. All pairs are full, with no forced equalities or complements. The count based only on singleton and pair identifications would give seven coordinates from four columns. Even over the rationals, the two tables on the first two and last two bits cannot be chosen independently given their common singleton. Each pair determines the whole solution. [Affine table recovery](affine-tables.md) identifies the extra relations and explains why the coefficient field matters. It does not assert a classification for arbitrary cyclic supports. First syzygies, graded exactness, general residues and [second-order repair](repair-budget.md) remain open separately.
