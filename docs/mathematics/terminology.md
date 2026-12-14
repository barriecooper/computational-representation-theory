# Mathematical terminology index

Use this alphabetical index to look up a term or distinguish its meanings across models. The [mathematical introduction](introduction.md) explains concepts in context. The linked notes and Lean definitions give the exact hypotheses and scope.

### Affine

See [affine expression](#affine-expression).

### Affine expression

A constant plus a linear combination of named quantities. Product programs permit inputs and earlier registers in operands, and inputs and all registers in readouts. Affine row constraints over the two-element field are a separate use of “affine.” [Product-program example](introduction.md#when-an-output-can-move-but-a-witness-cannot) · [Affine rows](boolean-sat/affine-row-calibration.md)

### Assignment

For a presentation in a fixed model, values on the wires and relation data at occurrences, respecting the ordered ports. It can serve as a [witness](#witness) of solvability. [Lean `Assignment`](../../lean/CRT/Foundations/Presentations/Syntax.lean#L65) · [Introduction](introduction.md#what-must-agree-when-computations-meet)

### Border cost

The least budget for which an output lies in a specified closure of the exact witness image. The coefficient space, field, closure and cost model are part of the definition. A marked lifting obstruction concerns a specified parameter value and may occur even for a family with exact realizations at the same budget. [Coefficient geometry](incidence/coefficient-geometry.md#the-coefficient-map-and-three-lifting-questions)

### Boundary representation

A state space with an input map and a readout map. In Lean this is a `BoundarySpan`. It may come from a presentation and model, or be specified directly. [Lean definition](../../lean/CRT/Representations/Sections/Core.lean#L9) · [Transport](incidence/folding-and-sections.md#sections-observables-and-transport) · [Introduction](introduction.md#what-must-agree-when-computations-meet)

### Circuit

A computation arranged as operations connected by wires carrying values. A ranked circuit orders dependencies so each operand is available before its use. Gate sets, reachability and costs are model-specific. [Ordered dependency syntax](../../lean/CRT/Foundations/DAG/Syntax.lean) · [Ranked Boolean circuits](../../lean/CRT/Boolean/Circuits/Core.lean)

### CNF

Conjunctive normal form. A Boolean formula expressed as clauses that must all hold, where each clause lists alternative literals. Tseitin encoding introduces variables for internal circuit wires. [Boolean circuit encoding](boolean-sat/boolean-circuits.md)

### Coefficient differential

The linear map taking variations of fixed coefficient slots to first-order output variations at a marked program. Its image lists attainable directions, its kernel lists invisible changes, and its cokernel identifies output directions that differ by an attainable one. [Exact rank and obstruction calculations](incidence/witness-coefficient-tangents.md#exact-ranks-and-the-two-term-complexes)

### Cokernel

The quotient of the target of a linear map by its image. For a feedback residual, the class of a forcing vector vanishes exactly when an equilibrium exists. This use concerns internal states and their forcing vectors. [Singular equilibrium and framed response](incidence/feedback.md#singular-equilibrium-and-framed-response)

### Complex

A sequence of maps in which consecutive maps compose to zero. See [homology](#homology) and the [Diamond example](introduction.md#what-an-invariant-is-allowed-to-see).

### Computational representation

Informal umbrella term for a chosen realization of a computation or observable. See [presentation](#presentation) for the syntax, [boundary representation](#boundary-representation) for states with input and readout, and [quiver representation](#quiver-representation) for spaces with arrow maps. [Motivation](introduction.md)

### Cost

A specified counting rule. Stored gates, unfolded occurrences, declared source charges, elapsed time and bit-level work measure different things. A proof in one model supplies a bound in another only with a suitable comparison. [Stored cost](#stored-cost) · [Observer accounting and measurements](execution/event-erasure.md#cost-model)

### DAG

Directed acyclic graph. Its arrows admit an ordering that places dependencies before their use. Gluing two such graphs can create a cycle. [Counterexample](incidence/presentations-and-gluing.md#presentations-and-maps) · [Ordered dependency syntax](../../lean/CRT/Foundations/DAG/Syntax.lean)

### Declared charge

A count specified by the execution model, sometimes called a tariff. Charges can count producers, selections and observer updates without measuring runtime or bit operations. [Lean erasure cost](../../lean/CRT/Execution/Observers/EventErasureCost.lean#L11)

### Delayed feedback

A specified state update that uses the previous bank and supplies the next bank one tick later. It has an initial state and an input sequence. Simultaneous feedback instead requires agreement of two interface assignments at once. [Feedback and finite dynamics](incidence/feedback.md)

### EML

Exp-minus-log. A single combined gate evaluates $E(x,y)=\exp(x)-\mathrm{Log}(y)$ in the principal model, using the fixed logarithm branch off the nonpositive real axis. The only scalar leaf in that model is $1$. See [MEL](#mel) for the separate-gate model. [Principal EML](eml/README.md#principal-eml-disk-bounds)

### Equation tangent

Directions at a coefficient point whose first jet vanishes on every polynomial equation of the specified output locus. The checked marked differential lands in this set. [First jets and strict inclusion](incidence/coefficient-geometry.md#output-tangents-and-restricted-tensor-cost)

### Equivalence

A comparison with a specified notion of inverse or sameness. An isomorphism of boundary representations uses inverse maps that respect input and readout. Equality of observable functions can hold without such maps or preservation of stored cost. [Witnessed presentation equivalence](transformations/witnessed-presentation-equivalence.md) · [Introduction](introduction.md#what-must-agree-when-computations-meet)

### Extension

For a specified section, enlargement of its domain while retaining the old choices. A function can have a larger domain by using a different witness. A maximal extension admits no allowed enlargement, while a greatest extension would include all others. [Maximal witness domains](eml/maximal-mel-domains.md)

### Finite jet

Reduction of a polynomial modulo a power of the ideal of a point. A length-one jet retains the value. Higher lengths can detect vanishing multiplicity. [Specialization over jets](incidence/diamond-specialization.md#finite-jets-and-multiplicity)

### Formal resolvent

The series with coefficient $A^k$ in degree $k$, inverse on both sides to $I-tA$ for central formal variable $t$. The formal identity does not require analytic convergence. [Formal resolvent and complex cancellation](incidence/feedback.md#formal-resolvent-and-complex-cancellation)

### Gate

One operation occurrence in a circuit. A gate uses operands at designated positions. Reusing a wire at two ordered input ports keeps both positions. [Ordered operands](../../lean/CRT/Foundations/DAG/Syntax.lean)

### Generated algebra

The smallest unital algebra containing specified operators. Its regular action multiplies elements of the algebra on the left. [Joint mixed costs](incidence/regular-pencils.md#the-generated-algebra)

### Gluing

Identifying the images of a common interface in two presentations. The pushout is the joined presentation characterized by maps out of it. To assign values on it, the two assignments must agree on the interface, including required occurrence data. [Detailed construction](incidence/presentations-and-gluing.md) · [Lean gluing](../../lean/CRT/Foundations/Presentations/Pushout.lean#L64) · [Introduction](introduction.md#what-must-agree-when-computations-meet)

### Homology

At a term of a sequence with consecutive composites zero, the kernel of the outgoing map modulo the image of the incoming map. In the marked Diamond the checked quotient calculation uses the transported column maps. [Diamond homology](incidence/diamond-column-homology.md#scalar-extension-across-the-exceptional-quotient)

### Idempotent

An element $e$ with $e^2=e$. See [idempotent column](#idempotent-column) and the [matrix projection example](introduction.md#what-an-invariant-is-allowed-to-see).

### Idempotent column

For a ring $A$ and $e^2=e$, the left module $Ae$ is the image of the projection $x\mapsto xe$. Its inclusion splits, making it projective. [Lean `regularColumn`](../../lean/CRT/Homological/ProjectiveColumns.lean#L11)

### Interface

Data along which pieces are compared or joined. A presentation interface maps its wires and occurrences into both sides. A Boolean interface carries assignments to shared variables. An observer interface can carry selected transition data. [Gluing](#gluing) · [Boolean decompositions](boolean-sat/bounded-interface-sat.md) · [Event erasure](execution/event-erasure.md)

### Intrinsic cost

For a fixed witness class, domain and function, the extended-natural infimum of admissible witness costs. The empty class has cost infinity. With natural-number witness costs a nonempty class attains its minimum. [Lean `WitnessClass.intrinsic`](../../lean/CRT/Representations/Sections/IntrinsicCost.lean#L30)

### Invariant

A property preserved under a specified notion of equivalence. A coefficient differential's rank is preserved by isomorphisms commuting with that differential. Equal readouts alone do not imply that comparison. [Coefficient ranks](incidence/witness-coefficient-tangents.md#exact-ranks-and-the-two-term-complexes)

### Lift

Extra data mapping to data already supplied. An analytic section lifts inputs to states. A coefficient lift realizes a proposed output variation at fixed baseline coefficients. A reciprocal lift adds a coordinate satisfying an inverse equation. [Sections](#section) · [Coefficient paths](incidence/witness-coefficient-tangents.md#two-minimal-programs-with-nonzero-outputs) · [Reciprocal lifting](transformations/regular-implicit-differential-presentations.md)

### Lift reflection

A map reflects lifts at a specified depth if liftability of the image of each first-order cycle implies liftability of the cycle itself. [Finite tests for splitting](incidence/diamond-specialization.md#reflection-detects-splitting)

### Local cost

The supremum of the [point costs](#point-cost) on a domain. Local circuits may vary with the point. This differs from one witness on the whole domain. [Lean `WitnessClass.localCost`](../../lean/CRT/Representations/Sections/IntrinsicCost.lean#L73)

### Marked witness

A specific witness kept fixed as the starting point of a comparison. In coefficient deformation the marking supplies the baseline scalar slots at parameter zero. [Square and mixed programs](incidence/witness-coefficient-tangents.md#two-minimal-programs-with-nonzero-outputs)

### Measured runtime

Elapsed time for a particular implementation and setup. See [declared charge](#declared-charge) for a proof-level count and [native trials](execution/event-erasure.md#native-comparison) for the measurement scope.

### MEL

Multiplication–exponential–logarithm. The ranked model uses three gate types, arbitrary complex scalar leaves, free nonzero scaling and relational logarithms. Its tariff counts all stored operation gates, while holomorphic gate validity concerns the wires feeding the output. [Exact power gap and model](eml/README.md#two-local-gates-and-three-global-gates-for-x8) · [Introduction](introduction.md#a-cheap-computation-that-exists-only-locally)

### Mixed observation

Keep only coefficients of terms with one variable from each input block, such as $x_i y_j$. Pure terms like $x_i x_j$ disappear. [Effect on product counts](milestone.md#truncated-products-and-the-price-of-approximation)

### Morphism

A map that respects specified structure. Presentation maps respect typed incidence and ordered ports. Boundary maps preserve both input and readout. Quiver representation maps commute with the arrow actions. [Presentation maps](../../lean/CRT/Foundations/Presentations/Syntax.lean) · [Boundary maps](../../lean/CRT/Representations/Sections/Core.lean)

### Observable

The reported result or function of inputs obtained from a given choice of internal states. Different sections or presentations can yield the same function. [Readout](#readout) · [Sections and observables](incidence/folding-and-sections.md#sections-observables-and-transport)

### Observer

An event observer specifies a state type, an initial state and an update for each event. The final state can serve as the recorded result, or a separate function can read information from it. [Lean `EventObserver`](../../lean/CRT/Execution/Observers/EventObserver.lean#L12) · [Introduction](introduction.md#from-shared-variables-to-shared-observations)

### Obstruction

An incompatibility ruling out a lift or construction under specified rules. A missing first-order direction can obstruct a polynomial path at a marked witness, while logarithm winding obstructs a global logarithm. Neither statement automatically rules out other representations of the same output. [Worked cases](introduction.md#when-an-output-can-move-but-a-witness-cannot)

### Path algebra

Linear combinations of directed paths, including one length-zero path per vertex. Multiplication concatenates composable paths and is zero for incompatible endpoints. A representation acts through the compositions of the arrow maps. [Register quivers and path actions](incidence/register-quiver-transfer.md)

### Pencil

A linear family of matrices. A two-slice pencil is regular here when some combination is invertible. [Normalization and mixed cost](incidence/regular-pencils.md#when-the-rank-bound-is-attained)

### Point cost

The infimum of costs on open neighbourhoods of the point within the specified domain. [Lean `WitnessClass.pointCost`](../../lean/CRT/Representations/Sections/IntrinsicCost.lean#L70)

### Port

An ordered position in a constraint or operation, incident to a wire of the required type. Distinct positions may refer to the same wire. [Lean presentation syntax](../../lean/CRT/Foundations/Presentations/Syntax.lean)

### Presentation

In the incidence model, a finite typed diagram of wires and constraint occurrences with ordered ports. It specifies the constraints to solve. A model and assignment give their interpretation and a solution. [Lean `Presentation`](../../lean/CRT/Foundations/Presentations/Syntax.lean#L25)

### Program

In the shared-product model, an ordered list of multiplication steps with affine operands in inputs and earlier registers, followed by affine readouts. The product tariff counts stored multiplication steps. “Program” is also used more broadly for execution rules elsewhere. [Shared product model](incidence/witness-coefficient-tangents.md) · [Introduction](introduction.md#when-an-output-can-move-but-a-witness-cannot)

### Projective column

See [idempotent column](#idempotent-column) for the split left module generated by a vertex idempotent.

### Projective resolution

An exact sequence of projective modules ending in the module being resolved. The Diamond example uses columns for these modules and tests the transported sequence after a quotient. [Checked source resolution](incidence/diamond-column-homology.md#projective-columns-and-resolutions)

### Pushout

See [gluing](#gluing) for the construction and its characterization by compatible maps.

### Quiver representation

A space at each vertex of a directed graph and a linear map for each arrow. A graph indicates permitted dependencies. The assigned maps determine how values propagate and may include zero maps. [Checked register transfer](../../lean/CRT/Algebraic/Deformation/Quivers/Transfer.lean)

### Ramification

In quadratic feedback, a state displacement of order $k$ at the marked critical state gives an input displacement of order $2k$. The state is locally a square-root choice over the input, with two distinct branches away from the critical value. [Actual ramified lifts](incidence/feedback.md#actual-ramified-lifts-and-the-state-obstruction)

### Readout

A map from an internal state to the reported output. In a shared product program it may be an affine expression using the registers. The observable function results from applying the readout to the chosen states. [Lean boundary span](../../lean/CRT/Representations/Sections/Core.lean#L9)

### Register

A saved intermediate value that later operations can reuse. A product register differs from an operand position, since several positions can refer to one register. [Register propagation](incidence/register-quiver-transfer.md#actual-registers-and-the-transfer-equation)

### Representation

See [computational representation](#computational-representation), [boundary representation](#boundary-representation) and [quiver representation](#quiver-representation).

### SAT

Boolean satisfiability. The problem asks whether truth values can make all clauses hold at once. The checked bounded-interface solver assumes a supplied valid decomposition. [Solver model and hypotheses](boolean-sat/bounded-interface-sat.md)

### Saturation

Attainment of a bound. For [joint actions](milestone.md#what-the-entire-tuple-remembers) the generated algebra reaches dimension $t$ at budget $t$. For [pencil jets](incidence/regular-pencils.md#testing-all-centers) a kernel reaches the full dimension of its primary space.

### Secant tangent cone

The zero-scale fibre of the closure of the nonzero-scale secants, with both scale and slope recorded. Regular polynomial arcs through the base point supply directions in this cone. [Definition and scope](incidence/coefficient-geometry.md#output-tangents-and-restricted-tensor-cost)

### Section

A choice of internal state for each prescribed input that reports that input. A holomorphic section adds complex differentiability on the domain. Agreement of sections on overlaps is stronger than agreement of readouts. [Lean boundary sections](../../lean/CRT/Representations/Sections/Core.lean) · [Holomorphic sections](../../lean/CRT/Analytic/Sections.lean)

### Selective erasure

Skipping unused event production while preserving the result and the observation. This requires the observer update to depend only on retained data and to leave its state unchanged on omitted events. [Checked erasure](execution/event-erasure.md#interface-and-theorem-map)

### Separated bilinear program

A shared-product program whose operands are homogeneous linear forms on separate input blocks and whose outputs are linear combinations of the product registers. The checked restricted tensor cost uses the explicit slot compiler. [Bilinear correspondence and the W example](incidence/coefficient-geometry.md#output-tangents-and-restricted-tensor-cost)

### Stored cost

Cost assigned to the stored presentation, with a per-wire and per-occurrence weight in the incidence model. A shared gate appears once in storage, even if its unfolded expression uses it more than once. [Lean `storedCost`](../../lean/CRT/Foundations/Presentations/Cost.lean#L20)

### Summary

Data about an interface retained for a specified family of queries. For example, a Boolean boundary table records the assignments that can be extended to a solution on one side. [Checked bounded-interface tables](boolean-sat/bounded-interface-sat.md)

### Tariff

See [declared charge](#declared-charge).

### Tor

Derived functors of the tensor product. The diamond comparison resolves the first module and tensors with the reduction module. [Derived specialization](incidence/diamond-specialization.md#derived-specialization)

### Trace

An ordered record of transitions or events. A legal bounded-machine trace follows the transition table and has length within the fuel limit. An observer can request only selected fields. [Machine traces](../../lean/CRT/Machines/TM0/Trace.lean) · [Observer laws](execution/event-observer-laws.md)

### Transformation

A change to a presentation, witness or execution, with a stated rule identifying what it preserves. Some preserve a readout, others transport internal structure or preserve declared costs under additional hypotheses. [Quantitative transformations](transformations/README.md)

### Unfolded cost

The operation count after recursively copying shared dependencies into an output expression tree. It measures that unfolding, not the smallest equivalent solution. [Checked repeated squaring](../../lean/CRT/Examples/Representations/Unfolding/OperandDAGExamples.lean#L104)

### Witness

Data realizing or certifying a claim in the chosen model. An assignment witnesses satisfiability of one presentation. A section supplies a family of states. An intrinsic-cost witness belongs to a prescribed class and realizes a function on a specified domain. [Lean `WitnessClass`](../../lean/CRT/Representations/Sections/IntrinsicCost.lean#L15)
