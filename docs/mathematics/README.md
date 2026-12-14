# Mathematical topic directory

[Mathematical milestone](milestone.md) · [Candidate notes and reproduction](../releases/v0.2.0.md)

Start with the [mathematical introduction](introduction.md) for a continuous reading route. Use this directory to find detailed mathematics by question, the [overview](overview.md) for a comparison of theory and results, and the [terminology index](terminology.md) for definitions and distinctions.

## Sharing, compatibility and extension

How do pieces of a computation fit together, and when can a chosen solution extend?

- [Shared squares and unfolding](incidence/README.md#sharing-and-gluing) compares stored gates with the exact unfolded count.
- [Presentations and gluing](incidence/presentations-and-gluing.md) develops ordered ports, compatible assignments and the cost formula with one injective interface map.
- [Sections and extension](incidence/folding-and-sections.md) studies choices of witnesses and maps preserving their readouts. [Checked statements](../../lean/statements/incidence.md#compositional-representation-and-charged-gluing)

## Local and global circuit cost

How does a domain or gate set change the least cost of a function?

- [Regular pencils and sharp approximation](incidence/regular-pencils.md) compares exact and border budgets, tests joint realizability on a separating chart and derives Fourier limits for asymptotically optimal programs.
- [Generated algebras](incidence/regular-pencils.md#the-generated-algebra) test simultaneous mixed costs. [Finite rational pivots](incidence/observable-geometry-and-resources.md#finite-rational-pivot-covers) compare the size and charges of a cover with a global expression.
- [The exact local and global power gap](eml/README.md#two-local-gates-and-three-global-gates-for-x8) gives the model and checked result.
- [Principal exp-minus-log disk powers](eml/principal-power-domains.md) explains the separate branch restriction and disk bounds.
- [Maximal admissible domains](eml/maximal-mel-domains.md) follows the domains of logarithmic power witnesses. [Exact MEL gap](../../lean/statements/incidence.md#connected-multiplication-exponential-logarithm-gap) · [Checked exp-minus-log (EML) statements](../../lean/statements/eml.md)

## Coordinates and specialization

Can the output survive a coordinate change or parameter value when its chosen witness fails?

- [Implicit differential lifting](transformations/regular-implicit-differential-presentations.md) works through a reciprocal coordinate and distinguishes the checked algebraic identities from the analytic argument.
- [Specialization and reciprocal witnesses](transformations/specialization-certification.md) identifies where the reciprocal requirement fails and the square readout extends.
- [Powered chart overlap](incidence/powered-chart-obstruction-gluing.md#compatible-sections-and-the-čech-quotient) computes the missing Laurent coefficients. [Checked transformation statements](../../lean/statements/transformations.md)

## Coefficient variation and homology

What changes can an individual computation absorb, and what survives a map that respects the internal structure?

- [Two minimal witnesses](incidence/witness-coefficient-tangents.md#two-minimal-programs-with-nonzero-outputs) derives the first-order obstruction and the two ranks.
- [Register transfer](incidence/register-quiver-transfer.md) distinguishes arrow propagation, direct coefficient changes and output readings.
- [Diamond columns and scalar extension](incidence/diamond-column-homology.md#scalar-extension-across-the-exceptional-quotient) computes homology after the quotient. [Checked incidence statements](../../lean/statements/incidence.md)
- [Lift reflection](incidence/diamond-specialization.md#reflection-detects-splitting) characterizes split maps using finitely many centers and depths.

## Boolean interfaces and SAT

How much information must pass between pieces of a Boolean formula?

- [Supplied decompositions](boolean-sat/bounded-interface-sat.md) gives the table join, its assumptions and work counts.
- [Equality at a fixed cut](boolean-sat/README.md#a-lower-bound-at-a-fixed-cut) explains the rectangle lower bound and its scope. [Checked Boolean statements](../../lean/statements/boolean-sat.md)

## Observations and bounded machines

Which execution data can be skipped while preserving a specified observation?

- [Matched countdown](execution/event-erasure.md#matched-occurrence-counter-control) compares exact source tariffs and measured runs.
- [Bounded Turing machine](execution/bounded-tm0.md#four-step-walk) gives the four-step walk, the classification at the fuel boundary and the checked costs.
- [Native Post construction](execution/native-post/README.md) explains the encoded request and word/record accounting model. [Checked execution statements](../../lean/statements/execution.md)
