# When can we throw part of a wire away?

Imagine replacing every message in a calculation by a shorter one. Testing the final answer of that calculation is easy. The harder question is whether a later user could plug the calculation into a larger one, supply extra inputs and tell that anything changed.

**For a finite-dimensional wire over a field, the permitted pairings give an exact test.** Allow all state preparations, symmetric bilinear tests, optional linear readings and the tensor operations below. Discard every direction that the tests miss. Two diagrams agree in every scalar experiment precisely when their resulting linear maps agree on the compressed wires. This holds at every input and output size. Even the choice of a best possible kernel has an answer. This kernel contains every proper linear tensor ideal of the concrete calculus.

[Lean statements](../../../lean/statements/incidence.md#wire-quotients) · [Checked client](#try-the-theorem) · [Independent controls](../../evidence/README.md#wire-quotients)

## Which experiments count?

Write $W$ for the wire, $k$ for the field and $B_i$ for the pairings. A prepared vector $x$ is the map $k\to W$ sending $1$ to $x$. A pairing consumes two wires, returning a scalar. A unary reading $l_j$ consumes just one. We allow identities, permutations, changes of brackets, insertion and removal of the tensor unit, sequential and parallel composition and linear combinations of maps of the same type. No copying, feedback or choice based on an observed value is implicit.

A **term** records the operations and their labels. Its **concrete arrow** is the linear map it computes. A context has one hole of the appropriate type. Surround the hole with any of those operations and other terms, ending with no exposed wires. Apply the resulting map $k\to k$ to $1$. The scalar is the observation.

For example, prepare two inputs, run an arrow on one, then pair its output with the other. Or let an extra wire pass alongside the hole and join a larger computation later. A context may add a constant. Thus the precise invisibility test is $C[f]=C[0]$ for every closing context. In contexts linear in the hole this just says $C[f]=0$. Testing $f$ against $g$ amounts to testing their difference against zero.

## Why local checks suffice

Let $R$ consist of all $z$ satisfying

```math
B_i(z,w)=0\quad\text{for all }i,w,
\qquad l_j(z)=0\quad\text{for all }j.
```

With no unary effects this is the common radical. Symmetry gives the same vanishing in the other slot. For the quotient $q:W\to W/R$ put $\bar B_i(qx,qy)=B_i(x,y)$ and $\bar l_j(qx)=l_j(x)$. Changing either representative makes no difference. Every preparation becomes its image. Conversely any compatible wire map can kill only vectors of $R$. Thus a quotient by $H$ works exactly when $H\subseteq R$, in which case the map to $W/R$ factors uniquely through $W/H$ by the usual quotient property.

Use $q_a$ on boundary $a$ by applying $q$ to each wire and the identity to the unit. For every diagram $f:a\to b$ its new interpretation satisfies

```math
q_b\circ f=\bar f\circ q_a .
```

This square holds on generators and propagates through each operation. On parallel maps check it on pure tensors and extend by addition. The same argument shows that $q_a$ is onto, so the new arrow is unique. Different terms computing the same old map cannot disagree after compression. Since the empty boundary stays $k$, replacing an arrow by one with the same compressed map changes no closing experiment. This proves soundness even with ancillary wires.

**What about the converse?** It would fail for an arbitrary proposal for a compressed wire. Keep one unnecessary coordinate, for example, but remove every effect that sees it. The identity representation still distinguishes that state from zero. No scalar context does.

The common radical quotient avoids precisely this defect.

1. Prepare any compressed input. Pure tensors lift by choosing a representative of each factor, and their sums are legal.
2. A second state supplied to a pairing gives a linear test of the first wire. These tests and the unary readings have zero common kernel on the quotient. Their span is the whole dual by finite-dimensional annihilator duality.
3. On a tensor of two finite-dimensional spaces the products of linear tests span the dual. Repeat down the output boundary, using ordinary multiplication on the unit. Every dual vector is therefore an available closing diagram.
4. If two compressed arrows differ, pick an input with unequal outputs and a dual vector separating them. The preparation and closing diagram above already separate the original arrows. No larger apparatus is needed.

The Lean proof constructs these diagrams. It treats arbitrary parenthesised boundaries, including the unit itself. It uses Mathlib's actual tensor maps, associators, symmetries and left unitors with inverses. A right unitor can use a swap. The argument works directly with expressions. Identifying all bracketings by the standard symmetric monoidal coherence laws is a paper convention for the notation here. No coherence theorem for a new category is assumed in the proof.

## How large is the kernel?

A linear tensor ideal assigns a linear subspace to each space of generated arrows. Composing on either side or tensoring on either side with any legal neighbour must keep an arrow in the ideal. The arrows sent to zero have all these properties by the square and surjectivity. This ideal is proper. Even if the whole wire disappears, the identity on $k$ survives.

Suppose an ideal contained an arrow that survived compression. The separating experiment above would put a nonzero scalar in the ideal. Divide by it to get the unit identity. Tensor with any arrow and remove the unit to obtain that arrow. The ideal would contain everything. Thus the compression kernel is the **largest proper tensor ideal**. On state arrows it consists exactly of the states in $R$. We have neither classified the smaller ideals nor proved generation of the whole kernel by these states.

This last division needs the field hypothesis. Over the dual numbers $k[\varepsilon]/(\varepsilon^2)$ the multiples of $\varepsilon$ in each generated hom space form a proper tensor ideal by bilinearity, yet contain a visible nonzero scalar. The state test still works over commutative rings because it uses no division.

## What happens when a user brings another probe?

Restrict symmetric forms on $V$ to $W\subseteq V$. An internally invisible state $z\in R_W$ has an external response

```math
z\longmapsto \big([v]\longmapsto B_i(z,v)\big)_i
\quad\text{in}\quad \prod_i (V/W)^* .
```

Adding a vector of $W$ to $v$ changes nothing. The kernel is exactly $W\cap R_V$. Hence $R_W/(W\cap R_V)$ is the response image. There is no reason that image must fill the target.

We can leave the wire equal to $W$ and simply install $B_i(-,v)$ as a unary effect. Every installed row intersects the old radical with one more kernel. The old compression works for the enlarged language exactly when all the rows vanish on the old radical. A single detecting row disqualifies its state from every proper ideal over the field. Other states may remain invisible.

Changing coordinates while intertwining all labelled generators preserves every scalar answer. A genuinely new linear gate $F:a\to b$ needs its own check. It descends uniquely exactly when $F(\ker q_a)\subseteq\ker q_b$. Even if the old tests kill a state, the gate might carry it into view.

## What must be bought together?

Suppose a user supplies a state on the old radical or a chosen subspace of it. Install any subset of a finite menu at additive nonnegative integer prices. An installation gives unrestricted calls on that same supplied state. The transcript is the tuple of purchased readings. Calls and scalar linear decoding are free in this contract. There is no assertion that the diagrams can clone an unknown wire.

For one specified state, buy a cheapest row nonzero on it. If none exists the state cannot be exposed. For the full service, any two supplied states with equal transcripts must agree on the entire menu. By subtraction, exactly the same states must remain invisible as with every row installed. Indeed the difference of any two supplied states still lies in the old radical. The enlarged state test says that this difference is invisible in all contexts precisely when all installed rows vanish on it.

Restrict all rows to the supplied subspace. The purchased rows must span every menu row. Otherwise a vector annihilating the purchase but visible to the missing row refutes service. Conversely the coefficients of each row in the span give an executable decoder. Deleting dependent labels cannot increase the price. The minimum is therefore the price of a **cheapest basis chosen from the labelled rows**, including the empty basis if all rows vanish.

For example, on two copies of the coordinate plane take
$B((x,p),(y,q))=x\cdot q+y\cdot p$. The first plane alone is entirely invisible. Supply three external directions on the second plane.

| Reading | Installation cost | A state missed by this reading |
| --- | ---: | --- |
| $x_1$ | 2 | $(0,1)$ |
| $x_2$ | 3 | $(1,0)$ |
| $x_1+x_2$ | 4 | $(1,-1)$ |

A budget of four offers every row individually. No single purchase plan at four preserves all readings. At five the two coordinates recover the sum as well. The justified compression changes from throwing away the plane to retaining both coordinates. Joint availability costs more than individual availability. A budget cutoff need not be closed under tensoring. This calculation prices installations only.

## Does an invisible state survive a deformation?

Fix one labelling of the wire and tests. For $A(t)=A_0+tA_1$ modulo $t^2$ and $A_0 z=0$, let the state move to $z+tu$. Its first coefficient is $A_0u+A_1z$. A correction exists exactly when

```math
[A_1z]=0\quad\text{in}\quad \mathrm{coker}\,A_0 .
```

All corrections then differ by elements of $\ker A_0$. The fixed derivative alone can mislead. The test $x+ty$ sees the fixed state $(0,1)$ at first order but kills $(-t,1)$. An intertwining change of coordinates transports a correction by the base change plus the derivative of that change applied to $z$.

For pairings take the combined map $z\mapsto (B_i(z,-))_i$. Moving the second input by $tv$ adds $B_i(0)(z,v)$ to the coefficient, zero on the special radical. A single correction must solve all rows at once. The ring-level state theorem promotes this calculation to every scalar context when the generator formulas realise the stated jets and the coordinates cover every possible probe.

### The one-column cubic pair

Write the six pins as two triples $x,y$. Use $D_t=\mathrm{diag}(t,1,1)$ and $C(a,b,c)=(c,a+c,b)$. Take the second differences of the two tables $x^\mathsf{T}D_t y$ and $x^\mathsf{T}CD_t y$. At one over the binary field these are the polars of the [actual dot and twist](../../../lean/CRT/Boolean/Quadratic/CubicBank.lean) on the coordinate projections. They are alternating in characteristic two.

* At any nonzero parameter over a field the first pairing alone separates. Every proper ideal consists of zero concrete maps.
* At zero the first pairing misses the first pins on both sides. The second detects the first $x$ pin against the last $y$ pin. Exactly the first $y$ line remains hidden. Its nonzero state maps belong to the largest proper ideal.
* Pair the first $y$ pin with the first $x$ pin under the first test. This closed term returns $t$. At zero both pins lie in the first test's radical. Neither moving the state nor moving that probe can change the first coefficient. For a multiple $a$ of the hidden pin the response at $t=\varepsilon$ is $a\varepsilon$. Only the zero special state has an invisible lift.

The same terms can be read at zero and at $\varepsilon$ over one dual-number ring. Concrete equality and ideals belong to each interpretation separately. Values at zero and one over the binary field alone would also fit a response $t^2$, which has zero derivative. The proof evaluates the actual coefficient formulas.

## Which comparisons transfer?

Tensor products, annihilator duality, the isomorphism theorem and the cokernel test are standard. Here we verify separation for this generated calculus, identify the exact information lost on changing the experiments and connect the price and lifting decisions to the same state test.

The quantifier over closing experiments resembles observational equivalence in programming languages, as in Plotkin's *LCF considered as a programming language*. The observations here are scalars. In [Etingof and Ostrik, §2](https://arxiv.org/abs/1801.04409) negligible morphisms are tested by traces against return maps. Our preparations and pairings close arrows directly. We assume no dual objects, pivotal structure or trace. The [thesis comparison](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7454701902) motivates looking at exceptional parameters. It supplies no identification of categories or Koszul duality.

* The [categorical radical](../../../lean/CRT/Representations/Summands/ProbeRadical.lean) tests invertibility of identity minus a composite. A [path annihilator](diamond-quiver-invariants.md#annihilators-in-a-fixed-path-algebra) kills a representation of one path algebra. Neither definition tests our tensor contexts.
* A [conditional expectation](causal-refinement.md) can miss a mean-zero residual for one transcript. Multiplying by that residual may give a positive mean square. Orthogonality alone gives no ideal closure.
* A polar radical describes constant first differences on a [Boolean slice](../boolean-sat/quadratic-sharing.md#why-two-cubic-columns-need-nine-ands). The constants can be nonzero. A different invisible direction on every slice need not supply one common space compatible with a shared suffix. The [grid review](https://github.com/barriecooper/computational-representation-theory/pull/465#issuecomment-8194179803) makes that quantifier order essential. No new circuit lower bound follows.

A next test is to find the largest common subspace stable under the actual permitted gates across a family of slices. Which installations expose it at bounded cost? Even where a first correction exists, higher-order compatibility remains a separate question.

## Try the theorem

The following Lean client uses the general result, the one-wire test, the cubic obstruction and the price threshold. See the [verification commands](../../../lean/README.md#reproduce-the-verification).

```lean
import CRT.Representations.Diagrams.Specialization
import CRT.Representations.Diagrams.Enlargement
import CRT.Representations.Diagrams.TwoReadings
import CRT.Representations.Diagrams.Gate

open Incidence.Diagrams

variable {k W I : Type} [Field k] [AddCommGroup W] [Module k W]

example [FiniteDimensional k W] (B : I → W →ₗ[k] W →ₗ[k] k)
    (s : ∀ i x y, B i x y = B i y x) {a b : Port}
    (f g : Term k W I Empty a b) :
    Same (pairedModel B) f g ↔
      ((pairedModel B).invisible s).has (.add f (.scale (-1) g)) :=
  Model.contextual (M := pairedModel B) Function.surjective_id s f g

example (z : W) (B : I → W →ₗ[k] W →ₗ[k] k)
    (s : ∀ i x y, B i x y = B i y x) (e : ∀ i y, B i z y = 0) :
    Same (pairedModel B) (.put z) .zero :=
  (pairing_test B s z).mpr e

example (u v : Cubic.Pins k) :
    Cubic.forms DualNumber.eps false
      (Cubic.lift (Cubic.pin k 3) u) (Cubic.lift (Cubic.pin k 0) v) ≠ 0 :=
  Cubic.obstruction u v

open Installation TwoReadings

example : ¬ ∃ s, bill tariff s ≤ 4 ∧ Serves (row k) s :=
  (joint k 4).not.mpr (by decide)
```
