# A worked guide to the mathematics

[Mathematical introduction](introduction.md) · [Mathematics at a glance](overview.md) · [Exact Lean statement index](../../lean/statements/README.md) · [Research programme](../research/programme.md)

Start with the shared square, then follow the question that interests you. The algebraic and analytic examples both track what survives a change of presentation or domain. The Boolean and machine examples use the same distinction between internal data and observable results.

## Sharing, compatibility and extension

**General theory.** In a typed presentation, ports are ordered even when two ports refer to the same wire. An assignment carries both wire values and witnesses for the occurrence constraints. At a pushout, the two assignments must agree on the shared values and witnesses. A section makes a choice of witness for each input.

**Worked example.** At input $2$, the assignment to $u=x\cdot x$ forces $u=4$. Join it to the assignment to $v=u\cdot u$ at $u=4$ to obtain $v=16$. The right-hand assignment at $u=5$ instead gives $25$ and fails compatibility. With unit multiplication weights and zero wire weights the joined presentation costs two. The general charge is the sum of the two presentation costs less the interface cost when the right leg is injective on vertices and occurrences. Repeating the shared squaring $n$ times stores $n$ gates. Unfolding the ranked circuit duplicates the prior tree twice at each step, giving $2^n-1$ occurrences. [Checked gluing and charge](../../lean/statements/incidence.md#compositional-representation-and-charged-gluing) · [Checked unfolding](../../lean/CRT/Examples/Representations/Unfolding/OperandDAGExamples.lean#L104)

**Why it matters.** The same question recurs for functions. Local holomorphic lifts glue if they agree on overlaps. Local logarithms on the punctured plane read out the identity after exponentiation, but a global logarithm would have derivative $1/z$ and its integral around the unit circle could not vanish. The identity wire supplies a different global witness. This motivates studying maximal domains of an individual witness alongside domains of its observable. General sheaf and categorical constructions remain programme questions. [Local and maximal extensions](incidence/README.md#gluing-folding-and-maximal-extensions) · [Generic holomorphic section source](../../lean/CRT/Analytic/Sections.lean)

## Local and global circuit cost

**General theory.** Intrinsic cost minimizes over the witnesses available on the entire specified domain. In the ranked multiplication–exponential–logarithm (MEL) class, leaves are the input or complex scalars, gates are multiplication, exponential and relational logarithm, and nonzero scaling at ports and at the output is free. Cost counts all stored operation gates.

**Worked example.** Near any nonzero $z$, take a holomorphic logarithm $L$ and compute $\exp(8L(z))=z^8$. The logarithm and exponential use two gates. On the whole punctured plane, three shared squarings give $z^2,z^4,z^8$. The checked one- and two-gate exclusions give exact local and global costs, respectively. The global exclusion uses the low-budget classification, so the absence of a global logarithm alone would be insufficient. [Exact gap theorem](../../lean/CRT/Analytic/MEL/Results/PowerEight.lean#L68) · [Model and witnesses](eml/README.md#two-local-gates-and-three-global-gates-for-x8)

**Why it matters.** The open set affects the admissible representations even for an elementary polynomial. The general global degree and arithmetic extraction bounds take an explicit exponential independence premise. Principal exp-minus-log (EML) uses a single combined gate and a fixed branch restriction. Its checked sharp disk radius and its open radius-one optimal growth problem belong to that model. [Maximal domains](eml/maximal-mel-domains.md) · [Principal EML bounds](eml/README.md#principal-eml-disk-bounds)

## Coordinates and specialization

**General theory.** A regular implicit equation can be enlarged with a reciprocal determinant coordinate, giving polynomial ambient equations with a checked defect identity. The correspondence with analytic germs has the paper scope stated in the notes.

**Worked example.** Differentiate $y=x+y^2$ to get $(1-2y)y'=1$. Where $1-2y$ is invertible, take $R=1/(1-2y)$. Then $y'=R$ and differentiating the reciprocal gives $R'=2R^3$. The observable $y$ is unchanged. In the separate specialization control, the template requires $t r=1$ and becomes infeasible at $t=0$ over a nontrivial ring. Its square readout $x^2$ still has a one-product witness in the class without that requirement. [Implicit differential example](transformations/regular-implicit-differential-presentations.md) · [Specialization and scope](transformations/specialization-certification.md)

**A chart obstruction.** For the powered chart $A=a^2$ with direction $b$ unchanged, the transverse derivative is $2a$. The constant transverse variation survives modulo $a$ at the exceptional axis. On the overlap the second chart contributes powers of $b$ at most $-2$ and the first contributes nonnegative powers. The missing coefficient of $b^{-1}$ gives the one-dimensional quotient for this two-chart complex. The interpretation in derived sheaf cohomology has paper scope. [Worked chart comparison and checked quotient](incidence/powered-chart-obstruction-gluing.md#compatible-sections-and-the-čech-quotient)

**Why it matters.** An observable can extend across a parameter value where a chosen witness stops working. The reciprocal and chart examples give two different mechanisms for that failure. The chart computation also identifies the exact overlap coefficient that cannot come from either regular chart.

## Coefficient variation and homology

**General theory.** For an idempotent $e$ in a ring $A$, right multiplication by $e$ projects the regular left module onto its column $Ae$. For $x$ in this column, $xe=x$, so inclusion followed by the projection is the identity on the column. This is the checked projectivity argument over an arbitrary ring. Comparison after a ring map has its own semilinear hypotheses. [Column projection and comparison](../../lean/CRT/Homological/ProjectiveColumns.lean)

**Worked example.** The two minimum-cost programs store the products $R=(x^2,xy)$ and $S=(x(x+y),xy)$. Read the two registers of $R$ directly and read $S$ as $(S_1-S_2,S_2)$. Both give $(x^2,xy)$. At the square point, the variation of the first product is divisible by $x$, and varying the first readout adds only a linear combination of $1,x,y,x^2,xy$. Neither contributes a $y^2$ term. At the mixed point, replace the first left operand $x$ by $x+\tau y$ and read out the first register minus $(1+\tau)S_2$. Expanding gives exactly $x^2+\tau y^2$ in the first coordinate and leaves the second at $xy$. Thus the first-order direction $(y^2,0)$ is available only at the mixed point. The full 24-slot coefficient differentials have ranks 13 and 14 and kernel dimensions 11 and 10, respectively. [Full calculation and minimality](incidence/witness-coefficient-tangents.md#two-minimal-programs-with-nonzero-outputs)

**Diamond comparison.** Scalar extension to the exceptional quotient kills the relation map in the marked source resolution. Its degree-two source is the sink column and there is no incoming degree-three boundary, so that column remains in degree-two homology. [Diamond scalar extension](incidence/diamond-column-homology.md#scalar-extension-across-the-exceptional-quotient)

**Why it matters.** Observable equality permits much coarser comparisons than equivalence of coefficient complexes. The named computations show what a proposed transport must preserve. They give concrete targets for a future general homological framework. [What the Diamond invariants distinguish](incidence/diamond-quiver-invariants.md)

## Boolean interfaces and SAT

**General theory.** Ranked Boolean circuit equations determine a unique assignment at fixed inputs. Tseitin clauses express the gate constraints and required output. For a supplied valid decomposition, the bounded-interface solver joins rows on shared variables and checks the local clauses. [Circuit semantics and solver correctness](../../lean/statements/boolean-sat.md)

**Worked example.** Split $(a\lor b)\land(\neg b\lor c)$ into two clauses sharing $b$. At $a=c=\mathrm{false}$, the left allows only $b=\mathrm{true}$ and the right only $b=\mathrm{false}$, so the join is empty for those boundary values. For equality of $k$-bit blocks, if an accepting rectangle contained distinct diagonal pairs $(x,x)$ and $(y,y)$ it would also contain $(x,y)$. Hence covering the equality relation with accepting rectangles takes at least $2^k$ rectangles, even though the checked equality CNF uses only $2k$ binary clauses. [Join and exact cut bound](boolean-sat/README.md#checked-join-and-work-counts) · [Compiled summary and rectangle results](../../lean/CRT/SAT/Bounded/Summaries.lean)

**Why it matters.** Size of a formula and the information required at a specified cut are different resources. The lower bound concerns accepting rectangles across that cut and the solver assumes the supplied decomposition. General complexity-class questions remain open.

## Observations and bounded machines

**General theory.** A staged execution exposes typed events. If the observer update factors through the retained fields and omitted events leave its state unchanged, the compiled runner preserves the result and observation while skipping the unnecessary producers. [Observer laws and checked erasure](execution/README.md#matched-observations-and-producer-cost)

**Worked example.** A countdown starting at $n$ takes $n$ transitions to reach zero. With incoming count $7$, both runners return count $n+7$. The full runner constructs a scalar and a width-$n$ snapshot at every transition, for a checked emission-and-dispatch lower bound of $n(n+6)$ in the declared tariff. The compiled occurrence-only run skips both producers and costs exactly $10n$ in its declared tariff. The bounded TM0 walk similarly exhausts fuel at three steps and accepts at four. The strict endpoint probe determines that status, while the charged successful transitions equal the legal trace length. [Matched countdown](execution/event-erasure.md#matched-occurrence-counter-control) · [Four-step machine control](../../lean/CRT/Controls/Machines/TM0.lean#L28)

**Why it matters.** The computation, the observation and the accounting model must be specified separately. The native Post result bounds charged word and record operations for the supplied encoded request. Sequential bit-machine realization and symbolic scheduling remain open. [Bounded execution and Native Post scope](execution/README.md#bounded-machine-certificate)

For reusable interfaces and source paths, use the [architecture](../../ARCHITECTURE.md). For individual hypotheses, named results, worked examples and regression controls, use the [statement index](../../lean/statements/README.md) and [live module roles](../research/issue-210/live-module-map.csv). The [documentation guide](../README.md) links the revision-specific evidence and open research.
