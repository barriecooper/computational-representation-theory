# Mathematics at a glance

A computation has an answer, a way of obtaining it and a cost. Which of these does a proposed change preserve? Start with the [shared square](introduction.md) or choose a question below.

## Can two computations share work?

If two pieces use the same intermediate value, their internal choices must agree where they meet. [Gluing assignments](incidence/presentations-and-gluing.md) makes that condition precise. Counting a shared operation once can give a much smaller cost than expanding it at every use.

## How many products does multiplication need?

Multiply two polynomials and keep just the first $n$ coefficients. Over the complex numbers, with additions and multiplication by constants free, computing all those outputs exactly needs $2n-1$ products for positive $n$. With $n$ products we can approach them arbitrarily closely in a fixed coefficient box retaining quadratics. [Exact and border cost](milestone.md#truncated-products-and-the-price-of-approximation) explains the difference and the price in coefficient size.

## When do several outputs fit the same budget?

Each product can contribute to several outputs, but they must use the same stored products. Recording the coefficients that mix two groups of inputs gives one matrix per output. For [two matrices of even size with an invertible combination](incidence/regular-pencils.md), normalize that combination to the identity. The fewest products allowed by rank suffice exactly when the other matrix is diagonal in some basis with entries repeated in pairs. [Larger families](milestone.md#what-the-entire-tuple-remembers) can pass every pairwise test and still fail together.

## Can a solution be extended or varied?

The square of an input extends through zero even when a [recipe requiring its reciprocal](transformations/specialization-certification.md) fails there. Two optimal programs for the same output can also [respond differently to small changes](incidence/witness-coefficient-tangents.md).

Relations between paths can change when a parameter is set to zero. [A four-register example](incidence/diamond-column-homology.md#scalar-extension-across-the-exceptional-quotient) uses homology to detect the resulting failure of exactness. For [polynomial modules](milestone.md#when-lifting-in-the-target-detects-splitting), tests on which vectors lift detect when a map has a left inverse respecting the action.

## Does a cheap local recipe work everywhere?

Local choices of logarithm let a ranked circuit compute $z^8$ in two gates near any nonzero complex input. One circuit on the whole punctured plane needs three. The [analytic circuit guide](eml/README.md) specifies the gate set and explains why changing the local recipe cannot close the gap.

A collection of recipes covering a domain is an **atlas**. Using it requires choosing a valid recipe for the input. [Rational equations](incidence/observable-geometry-and-resources.md#finite-rational-pivot-covers) separate the number of charts from the work of validating a choice and [controlling error](incidence/folding-and-sections.md#sequential-error-and-precision-sensitive-dispatch).

## How much disagreement is unavoidable?

On a cycle, a nonzero total discrepancy prevents exact matching. The [least residual](incidence/folding-and-sections.md#restricted-graph-sections-and-uniform-subdivision) depends on the chosen lengths. Refining a graph can preserve the obstruction while changing its measured size. [Energy and elimination](incidence/folding-and-sections.md#finite-dimensional-hodge-and-schur-comparisons) explain how stability depends on the metric and the constraints.

## What happens when an output feeds back?

A state fed back as input must reproduce itself. A quadratic equation can give two local states with the same observed value, yet no continuous global choice. [Feedback and dynamics](incidence/feedback.md) separates equilibrium, time evolution and observation.

## What information must a solver or a machine keep?

[Boolean satisfiability](boolean-sat/README.md) illustrates how pieces of a formula can share just the assignments on their boundary. [Observed execution](execution/README.md) asks when a machine can skip generating event data without affecting a requested result. These bounds concern specific models and costs. They leave open whether efficient verification implies efficient solution (P versus NP) and the algebraic complexity question VP versus VNP.

## Read further

[What survives a change of computation?](milestone.md) develops the connections between the examples for readers familiar with linear algebra. The [topic directory](README.md) collects detailed notes and the [terminology index](terminology.md) explains the vocabulary.
