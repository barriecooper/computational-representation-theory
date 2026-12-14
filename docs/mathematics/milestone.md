# What survives a change of computation?

[Proposed v0.2.0](../releases/v0.2.0.md) · [Comparison with earlier work](comparisons.md) · [Verification evidence](../evidence/README.md)

A limit of cheap computations can lose its gates. What evidence of the budget
survives? Sometimes a closed rank condition suffices. Sometimes the limit has
to remember how an entire algebra acts. Even when a limit exists, the sizes
of the coefficients can make it expensive to approach.

The [v0.1.0 tree](https://github.com/barriecooper/computational-representation-theory/tree/v0.1.0)
already distinguished a function from the witnesses computing it. It had
assignment gluing, the logarithmic local–global gap, chart and Diamond
examples, Boolean interfaces and observed execution. The paths below trace
the post-tag developments through [#292](https://github.com/barriecooper/computational-representation-theory/pull/292).
Results described as checked refer to Lean. Each statement link gives the
source modules under `CRT`. The four algebra paths use
`Incidence.BilinearTensor` in `CRT.Algebraic.Deformation.Lifting`.

## Truncated products and the price of approximation

Multiply two length-$n$ vectors as polynomials over $\mathbb C$, keeping
degrees below $n$. Count product registers, allowing affine operands on
inputs and earlier registers and a shared affine output. Full observation
sees every polynomial coefficient, including unwanted ones. Mixed observation
keeps only $x_i y_j$. For positive $n$ the checked minima are

| Observation | Exact | Euclidean border |
| --- | --- | --- |
| Full output | $2n-1$ for polynomial equality | $n$ in any fixed coefficient box retaining quadratics |
| Mixed | $n-1+\lceil n/2\rceil$ | $n$ |

The box size matters differently in the two columns. For a competitor with
$t$ products, the degree can reach $2^t$. To deduce the exact lower bound
from agreement in a box, `truncated_box_exact_lower` assumes that the box
retains quadratics and contains the entire possible support
($2^t\le 2^{\mathrm{ambient}}$). Agreement on quadratics alone can hide
higher terms. For the border minimum, $2\le 2^{\mathrm{ambient}}$ suffices
because the lower bound uses only a quadratic minor and the approximating
programs have purely quadratic outputs.

Eliminate $n-1$ readout directions while retaining the last output pivot.
The remaining contraction has invertible anti-triangular mixed matrix.
Its polarization has rank $2n$, but the mixed matrix alone has rank $n$.
Each gate contributes at most two to either rank after extracting quadratic
parts. Ordinary interpolation attains the full bound. For the mixed bound,
combine the evaluations at $a$ and $1-a$ into one shared direction. A
[reflected root count](incidence/observable-geometry-and-resources.md#reflected-evaluations-and-sequential-height)
shows these readings determine the low coefficients. Pure terms can survive.
In closure the $x_0y_j$ minor still forces $n$ gates. Evaluation on a
shrinking regular polygon attains it.

[Full and mixed statements](../../lean/statements/incidence.md#truncated-multiplication)
include `TruncatedMultiplication` (`truncated_exact_minimum`,
`truncated_border_minimum`) and `truncated_mixed_border_minimum`.
[ReflectedPairs](../../lean/statements/incidence.md#mixed-coefficient-cost)
gives `truncated_mixed_minimum`. At length two this reads full W in reversed
output order. The exact distinction is already visible there.

For fixed $n\ge2$, use exactly $n$ gates and bound each raw complex slot
in modulus by the integer $M$. The infimum full coefficient sup error
in **each** of the unrestricted sequential and parallel models satisfies

$$
E_n(M)\sim (nM^3)^{-n/(n-1)}.
$$

The two input scales and the output scale supply three powers of $M$.
At radius $\rho=(nM^3)^{-1/(n-1)}$ the largest inverse Fourier weight
after scaling both inputs by $M$ just reaches $M$. Aliasing from degree
$k+n$ into $k$ costs $\rho^n$ per coefficient.

Why can't feedback through earlier registers beat this? Constants propagate
old quadratic terms. Discarding them changes the effective readout, and
small quadratic error alone need not control products of linear and quadratic
terms. Inverting the mixed pivot exposes each gate. Full error controls the
[third differences](incidence/observable-geometry-and-resources.md#recovering-feedback)
that bound this feedback. Under the finite smallness hypotheses with
measurement error $\delta$, `ControlledReadout`, `controlled_quadratic`
(module and declaration) recovers the homogeneous quadratic output in
parallel at cap $M+1024n^2\delta M^4$. This need not round to $M$.

The corrected rows obey approximate Hankel recurrences. Pure coefficients
control the two wedges in a mixed minor, giving a quadratic error estimate.
The terminal minor and last inverse identity force
$1\le(n+o(1))M^3 E_n(M)^{(n-1)/n}+o(1)$ at the optimum.
[FourierLimit](../../lean/statements/incidence.md#full-coefficients-and-conditional-moment-rigidity)
proves `full_error_limit` and `parallel_error_limit`.

There is also a shape theorem. For any asymptotically optimal sequence
let $r$ be the $n$th root of actual error, $A$ the corrected rows,
$c_j=A_{j0}$ and $U$ the raw readout. The normalized nodes
$A_{j1}/(rc_j)$ and weights $U_{n-1,j}c_j/M^3$ admit convergent extractions.
In every such limit their moduli are at most one and weighted moments
through degree $n-1$ are $0,\ldots,0,n$. Equality forces a rotated regular
polygon, weights $z_j^{1-n}$ and inverse Fourier readout after row and
column scaling. See [normalizations](incidence/regular-pencils.md#limits-of-optimal-programs)
and [OptimalFourier, `asymptotic_fourier`](../../lean/statements/incidence.md#subsequential-fourier-rigidity).
Ordering, phase and syntax can vary. Neither a uniform-in-$n$ estimate
nor a bit algorithm follows.

## Two slices and the length of a jet

A mixed gate contributes two outer products with a shared output direction.
Conversely multiply the two crossed sums of input forms to realize those
terms, ignoring pure terms. In size $2t$ an invertible slice combination
forces at least $t$ gates. Change output basis and left-normalize to $(I,B)$.
At equality the $2t$ columns must be a basis and the rows dual.
Exact attainment is equivalent to diagonal $B$ in such a basis with entries
equal in pairs. For border attainment the test is

$$
\chi_B=h^2,\qquad h(B)=0,\qquad h\text{ monic of degree }t.
$$

A surviving common adjugate factor gives annihilation by polynomial
remainder. Conversely one can remove a factor $X-a$ so the remaining
polynomial evaluated at $B$ has image of dimension at most two. Take an
eigenplane containing that image and induct on the quotient. A nearby scalar
outside the quotient spectrum permits a shear inserting the missing corner.
The shear can diverge while the matrices converge. The mixed compiler then
gives actual programs. [Construction and attribution](incidence/regular-pencils.md#when-the-rank-bound-is-attained)
· [PencilTransport, `regular_exact_pencil` and `regular_border_pencil_iff`](../../lean/statements/incidence.md#regular-pencils-and-sharp-approximation).
[Dot's initial size-four observation](https://github.com/barriecooper/computational-representation-theory/issues/285#issuecomment-7674809639)
includes the square-zero case. The [subsequent arguments and formal work](incidence/regular-pencils.md#sources)
extend beyond that case.

Here is the bridge to intrinsic data. The cokernel of $XI-B$ carries $X$
acting by $B$. For an injective presentation $P$ over a domain with
torsion-free ambient target, reduction modulo $a\ne0$ sends a cycle
$Pv=aw$ to the cokernel class of $w$ killed by $a$. This is an isomorphism,
also computing first Tor for projective terms. Taking $a=(X-z)^m$ reads
$\ker(B-zI)^m$ directly. With the square characteristic condition, write
$s_z$ for the multiplicity in $h$. Border attainment asks that the kernel
reach dimension $2s_z$ at length $s_z$ at every center. Exact attainment
asks for the same dimension at length one. Bézout isolates each primary
space and the spaces span. [Cycle comparison](incidence/diamond-specialization.md#intrinsic-cycles-and-liftability)
· [PrimaryJets, `regular_jet_minimum` and ExactJets, `regular_exact_jets`](../../lean/statements/incidence.md#all-centers-and-joint-slices).
A singular pencil lacks the chosen normalization.

## When lifting in the target detects splitting

A path relation can give a presentation whose kernel changes after base
change. Keep the presentation square and the maps between successive
reductions. Just knowing kernel dimensions loses which vectors lift.
For a complex polynomial module map $f:V\to W$ with actions $T,S$ and
finite-dimensional source, test each source eigenvalue $z$ and
$0\le m\le\dim V$. For $v\in\ker(T-zI)$ require

$$
f(v)\in(S-zI)^m W\quad\Longrightarrow\quad v\in(T-zI)^m V.
$$

These are the terminal vectors of chains lifting first-order classes to
length $m+1$. Reflection is equivalent to a module retraction. Injectivity
follows and $W$ may be infinite-dimensional. Choose an intertwiner $g$
maximizing the fixed space of $gf$. A nonzero error image contains an
eigenvector of maximal available chain depth for that vector. Reflection
keeps its image visible modulo the next target power. A separating functional
there gives a chain correction $a$ fixing that vector after $f$.
Then $g+a(I-fg)$ enlarges the fixed space, a contradiction.

For compatible injective presentations with torsion-free ambient targets
and finite source cokernel this tests actual tensor-kernel lifts. In a short
exact sequence it detects an equivariant quotient section. The construction
uses choices and gives no effective solver. [Proof and example](incidence/diamond-specialization.md#reflection-detects-splitting)
· [ModuleReflection, `module_reflection` and `square_reflection`, and LayerReflection, `extension_section_iff`](../../lean/statements/incidence.md#retractions-and-extensions).

## What the entire tuple remembers

On the same regular chart with several slices, retain the unital algebra
$A$ generated by the normalized tuple **inside** the endomorphisms of $V$.
At border budget $t$, $\dim A\le t$. Independent evaluated words stay
independent nearby by a nonzero minor, while paired diagonal algebras have
dimension $t$. At saturation a basis of words persists and its coordinate
decoder transports multiplication. Passing from paired diagonal matrices
to the limit gives, for every $a\in A$,

$$
\operatorname{tr}_V(a)=2\operatorname{tr}_A(L_a),\qquad
\chi_V(a)=\chi_A(L_a)^2,\qquad \dim eV=2\dim eA\quad(e^2=e).
$$

Here $L_a$ multiplies on $A$. Trace reads the rank of a projection.
At dimension $t$, budget $t$ is equivalent to an ordered basis of the
embedded algebra lying in the closure of frames spanning conjugates of
the paired diagonal algebra. Conversely hold the slice coordinates fixed
in the moving frames, undo normalization and compile. Abstract smoothability
alone omits the action. [BorderAction, `border_joint_bound` and `border_regular_action`,
JointIdempotents, `border_idempotent` and PairedFrames, `border_iff_frame_limit`](../../lean/statements/incidence.md#normalized-tuples-and-the-regular-action).

[Size six](incidence/regular-pencils.md#why-pairwise-tests-miss-a-joint-obstruction)
detects failure of commutation invisible on pairs.
[Size eight](../../lean/statements/incidence.md#eight-dimensional-commuting-example)
passes commutation but has the wrong idempotent trace. A general intrinsic
joint test and the singular case remain open.

## Overlaps, energy and stability

[Descent](incidence/folding-and-sections.md#higher-overlap-descent-and-cycle-repair)
starts with actual local choices. Differences on overlaps obey a triple
condition. Allowed changes of lift add boundaries, so the connecting class
tests repair in the specified correction space. For loop-free graph patches
with prescribed offsets the ordered discrepancies recover edge marks modulo
vertex potentials. Allowing arbitrary pointwise changes would change this test.

For a finite-dimensional real inner-product complex, orthogonal projection
identifies first cohomology with harmonic representatives. On cocycles
the coexact part vanishes and the harmonic part uniquely minimizes squared
norm. On a cycle of total length $L$ with positive lengths and reciprocal
conductances, a discrepancy of total $s$ leaves $s l_i/L$ on edge $i$,
energy $s^2/L$ and optimal length-weighted sup residual $|s|/L$.
Cohomology survives subdivision, but summing $m+1$ pieces has ordinary
sup norm $m+1$. Equal-length balanced loop subdivision gives bound one in
both directions in the weighted norm. [Transport](incidence/folding-and-sections.md#restricted-graph-sections-and-uniform-subdivision)
· [Hodge statements](../../lean/statements/incidence.md#hodge-elimination-and-penalty-relations).
This quotient and the pencil Tor calculation both retain obstructions.
No identification between them has been established.

## Singular constraints and forces

[Graph penalties](incidence/folding-and-sections.md#singular-schur-composition-and-simultaneous-constraints)
illustrate why a boundary value alone can be too small an interface.
Increasing a symmetric penalty confines limiting states to its kernel.
Forces retain the unpenalized response plus reactions in the perpendicular
directions. Graph projections converge in operator norm even when operators
diverge. On a positively weighted graph, penalizing selected edges enforces
endpoint equalities. Testing against pulled-back quotient states removes
reactions and recovers the contracted Laplacian with induced masses.

In symmetric nonnegative block systems solve on the internal range.
Compatible lifts differ by kernel vectors. The range inverse selects the
minimum-norm one. Compose by matching shared states and balancing their
forces, keeping compatibility constraints when eliminating. An unrestricted
inverse at a singular pivot would discard this information.
[Boundary statements](../../lean/statements/incidence.md#hermitian-deformation-and-boundary-relations)

## Feedback, branches and charged charts

[Closing a typed interface](incidence/feedback.md#what-is-checked) imposes
agreement on complete assignments. A deterministic block still needs a
fixed state. Finite temporal composition matches successive endpoint states
and keeps the occurrence witnesses across the seam. Neither a unique
equilibrium nor convergence of iteration is automatic.

For $z=x+az^2$ with $a\ne0$, centered displacements obey
$x-x_*=-a(z-z_*)^2$. The input displacement $-at^2$ lifts to state
displacement $t$, whereas $t^3$ passes first order and fails by parity.
Over the punctured discriminant plane slit charts have roots but continuation
around zero exchanges them. Squared displacement descends globally.
[Branch proofs](incidence/feedback.md#complex-branches-and-actual-descent)
· [Temporal statements](../../lean/statements/incidence.md#feedback-and-finite-dynamics)

This loss of state parallels the earlier [MEL example](eml/README.md#two-local-gates-and-three-global-gates-for-x8).
Local logarithms permit two ranked gates for $z^8$ around each nonzero
point, while the punctured plane needs three. The MEL lower bound must
exclude every cheaper witness. Failure to glue one chosen branch alone
would be insufficient.

An [atlas](incidence/folding-and-sections.md#computational-atlases-and-charged-dispatch)
retains the domain, legal charts and common observation. An executor must
also validate and select. In [rational shifted equations](incidence/observable-geometry-and-resources.md#finite-rational-pivot-covers),
prepare $y_i=c_i-a_i s_i$, check $a_i y_j=a_j y_i$ and choose a nonzero
$a_i$ to output $y_i/a_i$. Unique solvability needs such a pivot.
The $n$-chart minimum for fixed linear pivots disappears with a
reading-dependent denominator. Count shared preparation, validation and
dispatch separately. Approximate execution also needs error propagation
and [precision guarantees](../../lean/statements/incidence.md#precision-sensitive-execution-and-residual-budgets).
An exact cover number supplies neither.

## Boolean interfaces and observed machines

The older [SAT joins](boolean-sat/README.md) retain boundary assignments
for valid decompositions. A fixed-cut rectangle obstruction concerns the
specified summary model. [Selective erasure](execution/README.md#matched-observations-and-producer-cost)
removes payloads when the update factors through retained data and skipped
events act trivially. The [bounded machine](execution/README.md#bounded-machine-certificate)
counts successful transitions against a legal trace. These are controls
for the choice of continuation and observation. A different observer may
need erased data. Graph energy, slot height, charged source operations,
precision, sequential bit work and measured runtime require separate
comparisons. No P versus NP or VP versus VNP conclusion follows.

## Predictions to test next

The proposed common structure is transport of **admissible extensions**
over an observation, with separate bounds on the maps. It remains a
research proposal. These tests follow the [researcher's priorities](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7682570263).

1. **Decompose the action first.** For a regular normalized tuple and
   orthogonal algebra idempotents summing to one, predict minimum border
   $t$ iff each summand has even dimension and attains half its dimension
   on restriction. Try correcting approximating idempotents and transporting
   their images to fixed spaces, then recombine block programs. This includes
   unsaturated algebras. The [local argument](https://github.com/barriecooper/computational-representation-theory/pull/292#issuecomment-7682267655)
   and [size-ten stable low-rank-locus obstruction](https://github.com/barriecooper/computational-representation-theory/pull/292#issuecomment-7682252976)
   from the #292 discussion are paper evidence only. The latter tests a
   local square-zero radical where idempotents alone have no leverage.
2. **Quantify repair.** For finite overlap complexes with cochain maps
   bounded by $K$ and positive singular values of the target vertex
   differential at least $\sigma$, predict that the transported exact
   component of a source cocycle of norm one can be removed by a potential
   of norm at most $K/\sigma$. Test uniformity on repeated subdivision
   with the actual weighted patch norms. Losing the gap may destroy uniformity.
3. **Test computational equivalence.** For finite deterministic labelled
   runners predict that equality of result, observer and cumulative charge
   for every legal finite continuation, including equality of legal words,
   yields a common quotient by residual behaviour preserving each step
   charge under additive cancellative tariffs. Test on erasure with a
   payload-sensitive observer and on two feedback branches with equal
   square readout. A separating continuation refutes equivalence of those
   states even if their present answers match.
4. **Price the pivot.** Predict linear many rational checks suffice by
   validating only against the first nonzero pivot, rejecting the all-zero
   case. Compare to the all-pairs validator on inconsistent readings too.
   Then test quantitative chart transport with a pivot margin bounded
   away from zero. A bit bound would require operand-size analysis.

Prioritize an example when it reveals a different failure mechanism,
produces a reusable theorem or changes the framework.
