# Mathematics at a glance

A computation has an answer, a way of obtaining it and a cost. Sharing work changes the cost without changing the answer. Forgetting an intermediate value can change which computations are possible next. The examples below turn these two observations into tests.

## Can two computations share work?

In the [shared square](introduction.md), a single multiplication supplies two inputs to the next gate. If two pieces use the same intermediate value, their internal choices must agree where they meet. [Gluing assignments](incidence/presentations-and-gluing.md) makes that condition precise. Counting a shared operation once can give a much smaller cost than expanding it at every use.

## How many products does multiplication need?

Multiply two complex polynomials and keep the first $n$ coefficients, with $n\ge 1$. If affine combinations are free, the [exact answer](incidence/observable-geometry-and-resources.md#truncated-multiplication) takes $2n-1$ products. With just $n$ products we can approach that answer in any fixed coefficient box retaining all quadratic terms. The saving has a price. At fixed $n\ge 2$, the [best error](incidence/regular-pencils.md#sharp-full-coefficient-error) with integer coefficient cap $M$ is asymptotic to $(nM^3)^{-n/(n-1)}$.

## When do several outputs fit the same budget?

Each product can contribute to several outputs, but they must use the same stored products. Recording the coefficients that mix two groups of inputs gives one matrix per output. For [two matrices of even size with an invertible combination](incidence/regular-pencils.md), normalize that combination to the identity. The fewest products allowed by rank suffice exactly when the other matrix is diagonal in some basis with entries repeated in pairs. [Larger families](incidence/regular-pencils.md#the-generated-algebra) can pass every pairwise test and still fail together.

## Which pieces occur repeatedly?

A map into a computation can detect a subspace without exhibiting an independent piece. [Counting summands](incidence/summands.md) pairs maps in opposite directions to find copies of a four-register diagram and explains when repairs separate.

## Can a solution be extended or varied?

The square of an input extends through zero even when a [recipe requiring its reciprocal](transformations/specialization-certification.md) fails there. Two optimal programs for the same output can also [respond differently to small changes](incidence/witness-coefficient-tangents.md).

Relations between paths can change when a parameter is set to zero. [A four-register example](incidence/diamond-column-homology.md#scalar-extension-across-the-exceptional-quotient) uses homology to detect the resulting failure of exactness.

Lifting solutions through successive powers of a polynomial connects this question to product counts. [Kernel dimensions](incidence/regular-pencils.md#testing-all-centers) detect whether a regular pair of even-sized matrices attains the rank bound in the limit. For a [map of polynomial modules](incidence/diamond-specialization.md#reflection-detects-splitting) with finite-dimensional source, tracking **which** vectors lift detects whether the map has a module left inverse.

## Does a cheap local recipe work everywhere?

Local choices of logarithm let a ranked circuit compute $z^8$ in two gates near any nonzero complex input. One circuit on the whole punctured plane needs three. The [analytic circuit guide](eml/README.md) specifies the gate set and explains why changing the local recipe cannot close the gap.

A collection of recipes covering a domain is an **atlas**. Using it requires choosing a valid recipe for the input. [Rational equations](incidence/observable-geometry-and-resources.md#finite-rational-pivot-covers) separate the number of charts from the work of validating a choice and [controlling error](incidence/folding-and-sections.md#sequential-error-and-precision-sensitive-dispatch).

## How much disagreement is unavoidable?

On a cycle, a nonzero total discrepancy prevents exact matching. For total discrepancy $s$ and positive edge lengths summing to $L$, the [smallest possible maximum discrepancy per unit length](incidence/folding-and-sections.md#restricted-graph-sections-and-uniform-subdivision) is $|s|/L$. Refining a graph can preserve the obstruction while changing its measured size. [Energy and elimination](incidence/folding-and-sections.md#finite-dimensional-hodge-and-schur-comparisons) explain how stability depends on the metric and the constraints.

## What happens when an output feeds back?

A state fed back as input must reproduce itself. In [quadratic feedback](incidence/feedback.md#complex-branches-and-actual-descent), two local states have the same squared displacement. That value can be reported globally even when no continuous state can be chosen. This is the [square-root obstruction](introduction.md#from-one-input-to-a-whole-domain) again. Failure of one state choice still leaves open the cost of other recipes. That is why the logarithm example needs a classification of all cheaper circuits.

## What information must a solver or a machine keep?

[Boolean satisfiability](boolean-sat/README.md) illustrates how pieces of a formula can share just the assignments on their boundary. [Observed execution](execution/README.md) asks when a machine can skip generating event data without affecting a requested result. These bounds concern specific models and costs. They leave open whether efficient verification implies efficient solution (P versus NP) and the algebraic complexity question VP versus VNP.

## Read further

[Connections with existing mathematics](comparisons.md) compares the models and their limits. The [subject directory](README.md) leads to worked proofs and the [glossary](terminology.md) explains the vocabulary.
