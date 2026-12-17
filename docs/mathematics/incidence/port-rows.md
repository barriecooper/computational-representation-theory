# Which rows come from whole substitutions?

A consumer chooses its image and thereby chooses the images of all its ordered operands. If another consumer shares two operands, comparing the choices one operand at a time can miss a contradiction. On a join tree the exact test is to prune choices without partners, then compare the weights on **whole shared tuples**.

[Single substitutions and probe recovery](probe-presentations.md) · [Lean statement map](../../../lean/statements/incidence.md#signed-gluing-of-port-rows) · [Evidence and sources](../../evidence/2026-12-17-port-rows.md)

## Two ways to couple the same leaves

Take two binary consumers of the same ordered pair of distinct leaves. In the target allow two leaves, labeled 0 and 1, and a binary consumer for each ordered pair, repeats included. Each diagram also has an isolated nullary vertex as its sole output. Use complex weights.

| Source consumer | 00 | 01 | 10 | 11 |
| --- | --- | --- | --- | --- |
| First | 1/2 | 0 | 0 | 1/2 |
| Second | 0 | 1/2 | 1/2 | 0 |

Both leaf rows are uniform on the two target leaves. The output row is evaluation at the target output. **Every supported entry extends individually.** Given a pair, map the leaves accordingly, take that pair's consumer for both source consumers and fix the output. The first row uses half the sum of two such substitutions, the second half the sum of two others.

Every row has mass one and preserves arity. Both port marginals agree, including the zero operators at missing ports. Yet the weight on equal pairs is one for the first consumer and zero for the second. Every whole substitution gives identical ordered pairs at the two consumers. The difference of their diagonal weights thus vanishes on the entire linear span and takes value one here. This is precisely a functional on the joint restriction difference for the two consumer bags. The other bags are singletons. One can attach both leaves and the isolated output to the first consumer. Only the output is reachable.

## Linearizing the arrows

Let $P,Q$ be finite ordered rooted port diagrams on $V,W$. A substitution $f:P\to Q$ preserves arities, ordered operands, output count and each indexed output. It can identify vertices. Its pullback takes $x:W\to k$ to $x\circ f$ over a field $k$. For coefficients $c_f$ the row at $v$ is the pushforward by evaluation,

$$
R_v(w)=\sum_{f(v)=w} c_f,\qquad
(T_R x)(v)=\sum_w R_v(w)x(w).
$$

The Lean development uses finitely supported coefficients and rows. Every operator has unique rows for finite $W$. Membership in the image of the row map is equivalent to membership of $T_R$ in the span of pullbacks. No uniqueness of $c$ is assumed.

* Every row has the same mass $m=\sum_f c_f$, so $T_R1=m1$. Every nonzero entry occurs in some substitution.
* Write $D_n$ for the operator reading operand $n$ where present and returning zero elsewhere. Then $T_R D_n^Q=D_n^P T_R$ for every $n$.
* Each output row is $m$ times evaluation at the corresponding output. If there is at least one output, the intersection of the span with the fixed boundary equations is exactly the affine hull (coefficients of mass one). With zero outputs on both sides the boundary imposes no normalization. If counts differ there are no substitutions and the boundary fails. Whenever the substitution set is empty the span is just zero. The empty source vertex set has only the zero operator and is handled separately from the nonempty tree certificate.

## Test without listing substitutions

Form one bag $B_v$ consisting of $v$ and all its operands. A choice $w$ is locally allowed if a single assignment on this bag sends $v$ to $w$, respects arities and indexed outputs throughout the bag, and sends operand $i$ to operand $i$ of $w$. Thus parallel occurrences must agree, including a self-port. This is a support test before cancellation. A choice fixes its entire bag assignment, denoted $a_v(w)$. Lean uses a total function off the bag, but all comparisons restrict it to the bag.

Assume equal output counts. Start with one bag, then attach each new bag to an earlier parent. Every variable common to the new bag and **any** earlier bag must belong to the parent. Equivalently the bags containing any variable stay connected in this tree. A disjoint component can attach along the empty intersection. The checked certificate allows extra tested edges containing the selected tree.

1. Delete any choice without a partner in a neighboring bag agreeing on the whole intersection. Check both directions and repeat to stability. Use all locally allowed choices initially, including those of row weight zero.
2. Reject a row with a nonzero entry outside the surviving choices. The survivors are exactly the entries that extend individually to whole substitutions.
3. For each tree edge $ij$ push $R_i$ and $R_j$ to assignments on $B_i\cap B_j$ via the two restrictions of $a_i,a_j$. Test equality at **every joint assignment**.

These conditions are necessary and sufficient. A local certificate can instead exhibit any mutually available subfamily of allowed choices containing the proposed supports. The proof of termination uses strict descent on finite families. The Lean construction is noncomputable and gives no running-time estimate.

On empty intersections step 3 compares total masses. On singleton intersections it compares one vertex marginal. For a supported family commuting with every port operator the marginal at operand $u$ of $v$ equals row $R_u$, by testing the operator equation on each coordinate indicator. The consumer coordinate already has its own row. Consequently, when all tree intersections have size at most one, individual extendability, common mass and port commutation exactly characterize span membership. Impose the output condition separately when needed.

## Why signed gluing works

For choice sets $A,B$ with key maps $a,b$ into the same set, let $m,n$ be signed tables. A joint table supported on $a(x)=b(y)$ exists precisely when the pushforwards agree and every nonzero entry on either side has a partner on the other side. Equality of key totals alone permits cancellation over an empty partner fibre. Discard such fibres after checking the support condition.

Choose one right partner $u(x)$ per left choice and a reference left partner $v(t)$ for each occurring key. Start with the pushforward of $m$ along $x\mapsto(x,u(x))$. The remainder $d=n-u_*m$ has zero sum at each key. Add its pushforward along $y\mapsto(v(b(y)),y)$. This corrects the right marginal with zero change on the left. There is no division by a marginal, even when it vanishes on a fibre with nonzero entries.

Induct along the tree, maintaining both a joint table and the fact that each retained choice is realized by **some** partial assignment. For the next bag the key is its whole intersection with the parent. An old assignment has a matching new choice by availability. Each new choice has a matching old assignment by the second invariant. Apply the two-table construction, then overwrite the new bag. Running intersection ensures every older bag is preserved. This also proves the second invariant for the next step. At the end the arity, operand and output equations assemble into a substitution. Each original row is recovered by reading the consumer. The proof allows empty choice sets and does not demand a positive-weight witness.

## The obstruction after recovery

Let $L$ be the subspace passing individual extendability, common mass and all port equations, and $A$ the coefficient-to-row map. Write $\Delta$ for the family of joint restriction differences. Every difference kills $\mathop{\mathrm{im}}\nolimits A$. It descends to the row cokernel and on a join tree

$$
\mathop{\mathrm{im}}\nolimits A=L\cap\ker\Delta .
$$

Equivalently the descended differences detect the entire defect $L/\mathop{\mathrm{im}}\nolimits A$, represented in Lean by the image of $L$ in the ambient cokernel. The diagonal functional above detects a nonzero class. Compare [overlap cochains](../../../lean/CRT/Representations/Sections/OverlapCochains.lean) and [semantic descent](semantic-descent.md). The common idea is a difference on a shared interface. Here it compares pushforwards of weights on whole assignments. No identification with a derived functor or a higher cohomology group is needed.

For finite complex port actions the [full singleton probe](probe-presentations.md) recovers the intertwiner. The checked transfer compares its span membership with writing the probe family as a linear combination of observed substitutions using **one coefficient vector for all probe inputs**. This tests the recovered arrow itself. A single substitution still needs evaluation rows, and an execution claim would need an implementation and a cost model.

## Limits and next test

The running-intersection condition concerns shared variables among bags. A directed operand cycle concerns paths in a different graph. The proof never follows such paths. Neither necessity of a join tree nor sufficiency of joint differences for arbitrary covers follows. Even on a tree, signed extension permits cancellations forbidden by nonnegative measures.

**Proposed question.** For cyclic covers with two-valued variables and unary or binary hard relations, discard choices with no global extension. Identify variables forced equal or complementary on every solution, and compare repeated induced pairs jointly. Do consistent singleton marginals then suffice for a signed extension? Identifications can turn formerly different edges into another instance of the shared-pair test. [Signed Boolean moments](boolean-moments.md) answer this question using the full solution set and give an actual two-layer substitution comparison. Arbitrary hard supports remain outside that result.
