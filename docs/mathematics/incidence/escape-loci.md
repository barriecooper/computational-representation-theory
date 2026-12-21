# Complexity filtrations and escape loci

A rank assigns a natural number to each object in a chosen domain. The domain can consist of computational witnesses, or it can consist of observables charged by the least cost of representing each one. An observation map sends those objects to a topological space. The rank, the domain and the topology must all be specified to interpret an escape locus. [Issue #231 commission](https://github.com/barriecooper/computational-representation-theory/issues/231#issuecomment-7614513297)

## Single presentations, atlases and dispatch

On a family of open domains, a single within-budget witness gives a finite atlas, and a finite within-budget atlas gives a uniform local budget. Complementation reverses the inclusions, and images and closures preserve the resulting tail inclusions. The escape locus for the local filtration is therefore contained in the finite-atlas locus, which is contained in the single-presentation locus. The comparison uses the same observation map and also applies when a budget never becomes available. [General comparison](../../../lean/CRT/Representations/Sections/Atlas.lean)

For the discrete pulse on $`\{0,\ldots,n\}`$, view the actual tasks by their index in the one-point compactification of the naturals. The single-polynomial degree sublevels give escape exactly at infinity. The finite chart-degree filtration and the supplied executable dispatch filtration each have a uniform budget and empty escape. Padding the same dispatchers with $n$ rejected tests gives worst cost $n+3$ and restores escape at infinity in that chosen implementation. This observation topology is on the task index. Coefficient-space comparison, charge transport across different models and effective uniform constructions require additional results. [Checked family and all four filtrations](../../../lean/CRT/Examples/Complexity/AtlasDispatch.lean) · [Atlas and dispatch models](folding-and-sections.md#computational-atlases-and-charged-dispatch)

### Fixed accuracy and fixed-budget closure

A nonnegative tolerance schedule sends each exact sublevel into the approximate sublevel at the same budget. The corresponding approximate tails lie inside the exact tails. To get nested sublevels from increasing budgets and changing tolerance, a nondecreasing tolerance schedule is sufficient. A tightening schedule requires a separate nestedness argument. On the pulse family, tolerance $1/2$ gives a uniform single-polynomial degree budget of zero and hence empty escape for the same index observation where exact single degree escapes. [Filtration comparison](../../../lean/CRT/Representations/Sections/Approximation.lean) · [Pulse threshold](../../../lean/CRT/Examples/Complexity/ApproximateAtlases.lean)

On a finite domain the product metric on observables is the uniform metric. At a fixed budget, availability of actual witnesses for every positive tolerance is equivalent to membership in the closure of exact observables at that budget. This is the fixed-budget border construction in this observation topology. The witnesses can vary with tolerance. A positive-constant template class approaches zero at budget zero but has no exact zero witness. Coefficient topology, effective production of approximants and any passage from a bounded-domain metric to varying domains require their own comparisons. [Closure theorem](../../../lean/CRT/Representations/Sections/Approximation.lean) · [Nonattainment control](../../../lean/CRT/Examples/Complexity/ApproximateAtlases.lean) · [Border complexity and coefficient geometry](coefficient-geometry.md)

### Precision and marked repair escape

For the fixed input $1/3$, any $p$-bit dyadic floor output has error at least $1/(3\cdot 2^p)$ because the integer remainder is nonzero. For the task indexed by $n$, tolerance $1/(3\cdot 2^n)$ therefore requires at least $n$ payload bits. The executable schedule $p=n+2$ meets it. The tolerance tightens across tasks, and each task retains a fixed tolerance as its available precision budget increases. These sublevels are nested and exhaust the tasks. The one-point compactification observes their index, and the precision escape locus is exactly infinity. The lower bound concerns the supplied dyadic protocol with a fixed input and one chart. [Dyadic schedule and escape](../../../lean/CRT/Examples/Complexity/PrecisionAtlases.lean)

The marked Laurent family with one unit coefficient at exponent $n$ escapes at infinity for every nonnegative residual tolerance below one. At tolerance one the repair budget zero suffices. This filtration charges repair degree for the supplied marks, and the obstruction coordinates of these marks are zero. A separate criterion detects permanent nonattainment when an obstruction coordinate exceeds the tolerance. [Laurent threshold](../../../lean/CRT/Algebraic/Geometry/Results/ApproximateLaurent.lean) · [Marked escape](../../../lean/CRT/Examples/Complexity/PrecisionAtlases.lean)

The finite-domain border comparison extends to bounded continuous observables on a fixed, possibly noncompact domain. Continuity of the realized outputs on that domain is a premise. The uniform error and a bounded target give boundedness of every chosen approximant, so the fixed-budget image lives in Mathlib's uniform metric. Positive constants on the whole real line give a noncompact control approaching the zero target without exact attainment in the class. The result concerns uniform observable closure. Effective witness selection, coefficient topology and limits across varying domains require separate comparisons. [Bounded uniform closure](../../../lean/CRT/Representations/Sections/BoundedApproximation.lean) · [Noncompact control](../../../lean/CRT/Examples/Complexity/PrecisionAtlases.lean)

## Local bounds and compactness

For a map $i:X\to F$ and rank $r:X\to\mathbb N$, take the closure $B_k$ of the images of objects with rank greater than $k$. The $B_k$ are closed and decrease with $k$. Their intersection is the escape locus. A point lies in it exactly when every open neighbourhood receives objects above every finite rank threshold. The complement of $B_k$ is the largest open region whose preimage has rank at most $k$. Consequently an empty escape locus is equivalent to a finite local bound around every point, with the bound allowed to depend on the point. These conclusions only use the topology of $F$.

When $F$ is compact, a nonempty escape locus is equivalent to unbounded rank. Compactness of the first closed tail or of the closure of the image also suffices. The proof uses the intersection theorem for decreasing nonempty closed sets in a compact set. The opposite implication follows from the neighbourhood characterization in any space. Thus in a compact space a bound on some neighbourhood of each point implies a global bound. Empty domains are covered, including maps into an empty space. [Checked general theorems](../../../lean/CRT/Complexity/Escape.lean)

For a monotone family of budget sublevels, take the closed image of each sublevel's complement. Every object outside all budgets has its image in the escape locus. If the sublevels exhaust the domain, the filtration is recovered from the least budget of each object, using the monotonicity and the existence of a finite least budget. In a compact target the filtration has empty escape locus exactly when one sublevel is the whole domain. This statement includes nonexhaustive filtrations directly. [Filtration and least-budget bridge](../../../lean/CRT/Complexity/Escape.lean)

## Transport and information loss

Suppose a map of objects and a continuous map of observations commute with the two observation maps. If for each target budget a sufficiently high source rank forces a target rank above it, the observation map takes source escape points to target escape points. This condition reflects boundedness pulled back from the target. The threshold functions compose, and the identity comparison uses the same threshold. Boundedness in the forward direction needs its own rank control.

For the reverse inclusion, the checked comparison asks each source tail to cover the images of a sufficiently late target tail after observation. Compactness of the first source tail and the Hausdorff property of the target ensure that the images of the closed source tails are closed. The decreasing compact intersections with a target point's fibre provide one source point in every tail. Surjectivity on objects and converse rank control supply the stated coverage. Together with forward control, this gives equality of the transported escape loci. [Checked transport and equality](../../../lean/CRT/Complexity/Escape.lean)

The identity rank on the natural numbers has empty escape locus in discrete natural-number space and a singleton escape locus at infinity in its one-point compactification. The latter uses the Mathlib embedding, with the finite points ruled out by their singleton neighbourhoods. Collapsing this compactification to a point still preserves escape when the witness ranks are retained. Charging every observed object zero gives empty target escape and breaks that inclusion. A singleton escape records unboundedness while suppressing the growth rate. [Discrete, faithful and collapsing controls](../../../lean/CRT/Examples/Complexity/Escape.lean)

## Actual product witnesses

Pad the zero-output tuple program repeatedly with the existing unused product construction. The indexed witnesses retain every stored register and have the same zero polynomial output, by the checked padding identity. Every natural number occurs as a stored product count in this fibre. Sending all witnesses to the singleton observable gives a singleton escape locus for stored cost. The zero-budget witness already realizes the output in the existing exact-output filtration, so the intrinsic minimum is zero. Charging that minimum everywhere gives empty escape. This separates the stored cost of witnesses from the least cost of their common observable in the same model. [Actual padding and minimum control](../../../lean/CRT/Examples/Complexity/Escape.lean) · [Exact output filtration](../../../lean/CRT/Algebraic/Deformation/Lifting/ExactImage.lean)

## Quantitative local profiles

Threshold control is equivalent to bounded source rank on the preimage of every target sublevel. The least source bound on each such preimage gives a monotone majorant. The majorant for a composite is at most the composite of the two least majorants. These least bounds use classical decisions about whole sublevels. Explicit polynomial bounds of the form $C(k+1)^d$ also compose, with degree the product of the supplied degrees. Cofinal reindexing preserves the escape locus of a monotone budget filtration, and sublevel inclusions transport escape even when a filtration has objects outside every budget. [Quantitative comparison](../../../lean/CRT/Complexity/QuantitativeEscape.lean)

The local profile at an observation is the least uniform rank bound on an open neighbourhood, with value infinity on the escape locus. Its finite sublevel at $k$ is the complement of $B_k$, so the profile is upper semicontinuous. Restricting the allowed neighbourhoods to a smaller region can only raise this infimum. An open restriction preserves the profile at each retained point because any neighbourhood can be intersected with the smaller open domain. The supremum of the local profiles equals the supremum of the original ranks in every ambient space. Compactness is what turns finiteness at each point into a finite supremum. A forward threshold comparison reflects a target local bound through the least majorant. A reverse comparison can use a bound over the entire observation fibre, compactness of the relevant source tail and cofinal coverage at the target threshold. Closed embeddings preserve local profiles at the compared points. [Local profile and comparison theorems](../../../lean/CRT/Complexity/QuantitativeEscape.lean)

## Transformations and exact-output minima

Fixed padding adds its exact length to the stored product count. Shared-prefix replay adds the supplied prefix count once. For either offset $c$, the two least majorants are truncated subtraction $k-c$ and addition $k+c$. Every source count occurs, which supplies sharpness. Affine substitution and readout mixing preserve the stored count. The observation equalities are those of the existing program maps. In particular, padding leaves the output itself unchanged and translates each closed-tail threshold by its length in any common observation space. [Indexed program transformations](../../../lean/CRT/Complexity/ProductBudgets.lean)

On attainable outputs, exact-output inclusions give inequalities for the least budget. Affine substitution and readout mixing can only lower this minimum. Shared-prefix replay increases it by at most the prefix budget. A budget-preserving reconstruction gives equality, including when a left inverse matrix reconstructs the original readout. The affine involution $x\mapsto 1-x$ has such a reconstruction on every polynomial in one input. Projecting $(x,x^2)$ to $x$ lowers the intrinsic minimum from one to zero even though the transformed witness retains its square register. For every attainable output of minimum $m$, the stored counts in its witness fibre are exactly the integers at least $m$. Thus the observation into attainable outputs fails to reflect stored rank at every nonempty fibre. [Intrinsic budget transport](../../../lean/CRT/Complexity/ProductBudgets.lean) · [Readout and affine controls](../../../lean/CRT/Examples/Complexity/ProductControls.lean)

The existing countdown compiler supplies an operational comparison with a matched occurrence observer. At width and horizon $n$, the full tariff is $n(n+6)$ and the occurrence tariff is $10n$. Each admits a polynomial bound in the other, but an affine bound on the full tariff in terms of the occurrence tariff fails. If the horizon is fixed at one while width grows, the final state and counter are fixed, the occurrence tariff is ten, and the full tariff grows without bound. These are charges in the specified source model. [Observer controls](../../../lean/CRT/Examples/Complexity/ObservedBudgets.lean) · [Operational compiler evidence](../../../lean/CRT/Examples/Execution/EventErasureExamples.lean)

## Growth in a common coefficient space

On the one-point compactification of the natural numbers, the ranks $n$, $n^2$ and $2^n$ have the same escape point. Their closed tails differ at finite points, and the local profile at each finite point equals its rank. They admit threshold control in both directions. Exponential rank admits no polynomial majorant in the linear or square rank, using the pinned comparison of polynomial and exponential growth. The full family of thresholds therefore detects differences that cofinality and the bare escape set forget. [Growth controls](../../../lean/CRT/Examples/Complexity/Growth.lean)

For actual diagonal quadratics on $2n$ inputs, the certified intrinsic minimum is $n$. The arity recovers the index and gives an embedding into the one-point compactification. There is also a concrete common coefficient observation. Place the coefficients of the diagonal squares in a countable complex array and pad with zeros beyond the input arity. The coefficient formula shows all other coefficients vanish for this family. The resulting arrays converge coordinatewise to the all-ones array, and the induced map from the one-point compactification is a closed embedding. The intrinsic local profile at each finite array equals the original minimum, and the unique intrinsic escape point is the all-ones array. It is a point of the product topology on arrays, where no finite arity is asserted for that limit. [Actual diagonal family and coefficient comparison](../../../lean/CRT/Examples/Complexity/Growth.lean)

## Local budgets on section domains

An admissible witness class gives an open region where each point has a neighbourhood with a witness within the specified budget. Open-domain restriction intersects these regions with the smaller domain using the original witness restriction map. The pointwise minimum at retained points is unchanged. A compact subset of a budget region has a finite cover by actual witness domains at that budget. The members may use different witnesses and the cover does not supply transition maps for gluing. In the MEL example, the two-gate region for the eighth power is the punctured plane and the one-gate region is empty. Every compact subset has a finite cover by two-gate domains, while the whole punctured plane still has no two-gate witness. [Section budget regions](../../../lean/CRT/Complexity/SectionProfiles.lean) · [MEL control](../../../lean/CRT/Examples/Complexity/SectionControls.lean)

## Connections and remaining questions

Fixed-budget coefficient geometry closes an image of **attainable** outputs. Escape closes images of **above-budget** objects and takes the intersection over all budgets in one ambient space. The diagonal array comparison supplies one common target for a specified family. Extending it to general varying-dimension output families requires topology and support choices that preserve the relevant rank thresholds. GCT orbit closures provide related geometric questions with their own representations and filtrations. [Coefficient geometry and GCT](coefficient-geometry.md)

For general affine substitution and readout mixing, escape comparisons still require a chosen ambient topology and the relevant direction of rank control. For section extension, the existing compatible-chain union results have a fixed representation and require compatible sections. A cost-controlled comparison through varying representations would need compatible transport, a budget on the resulting witness, and a topology on the chosen extension data. Natural limits of finite dependency graphs, including cyclic or dynamical limits, need separate definitions and evidence that their maps detect filtration tails. The budgeted gluing comparison starts from restriction maps on selected internal sections. It requires compatibility beyond the finite budget covers considered here. The two-chart Laurent comparison separately gives a degree filtration of marked corrections. To compare obstructions it would need a specified coefficient object and compatible maps on overlaps, as in the existing powered-chart complexes. The finite-cover theorem supplies domains and witnesses for that step, while the MEL control shows why compatibility needs separate evidence. Finer invariants of the closed tails would have to retain information beyond their intersection. The spectral and complexity-theoretic controls recorded in the issue remain separate research leads. [Actual section gluing](folding-and-sections.md#budgeted-gluing-of-actual-sections) · [Budgeted Laurent corrections](powered-chart-obstruction-gluing.md#budgeted-corrections-on-actual-laurent-charts) · [Issue context](https://github.com/barriecooper/computational-representation-theory/issues/231)

## Cycle accumulation

On the cycle with $n+1$ edges, constant unit edge data have invariant cycle sum $n+1$. Observing the indices in the one-point compactification gives escape exactly at infinity for the sum budget $k+1$. In the normalized family the sum is one while the optimal uniform residual is $1/(n+1)$. Small residual can therefore coexist with a persistent nonzero obstruction along a growing family. Both comparisons concern the specified edge coordinates and index topology. [Checked accumulation and normalization](../../../lean/CRT/Examples/Foundations/Presentations/OverlapControls.lean)

## Refinement constants and common class observation

Repeated collapse of a loop subdivision has closing-coordinate value $m+1$ on unit edge data. Thus its integer comparison-bound sublevels at threshold $k+1$ are exactly $m\le k$. The one-point index escape is infinity. This family concerns the growth of a checked comparison constant in an unweighted coordinate bound. In a distinct common observation, the cycle-total isomorphism sends the normalized classes to the single real number one. The weighted quotient norm there is one and the unweighted optimum is $1/(n+1)$. No convergence across the changing coordinate domains is needed. [Subdivision escape and class calibration](../../../lean/CRT/Examples/Foundations/Presentations/CycleComparison.lean)

## Escape of scalar graph projections

For the framed scalar state equation $t x=f$, the finite-slope relation
is the set of pairs $(x,f)$ realized by actual lifts. Their readout is
$f$. This relation is also the relative-coordinate graph of the
unit-mass two-vertex Laplacian with conductance $t/2$. The constant
coordinate of that Laplacian always has zero force.

In the common real space of symmetric two-by-two projection coefficients,
the orthogonal projection onto the graph of slope $t$ has coefficients
$(1,t,t^2)/(1+t^2)$. The graph equals its orthogonal space for the
alternating pairing $x f'-f x'$. At zero slope the projection tends
to the horizontal projection. As the slope tends to positive infinity,
including along slopes $n+1$, the projections tend to the vertical projection, whose range also equals its orthogonal space
for the alternating pairing. The vertical relation has domain $`\{0\}`$
and permits every force there. The closed-tail escape locus for integer
index $n$ in the common coefficient space is exactly the singleton
vertical projection. This filtration measures the slope index. It gives
no bound on repair or computational costs. The full matrix-topology
generalization to arbitrary graph families remains open.
[Checked statements](../../../lean/statements/incidence.md#quadratic-overlap-energy-and-relation-limits)

## Penalty graph limits and reaction forces

For a real finite-dimensional inner-product space the graph projection
of a linear map $A$ is obtained by solving the positive normal equation
with operator $I+A^*A$. The graph of a symmetric map equals its
alternating annihilator. For a symmetric background $B$ and an
orthogonal penalty $tP_{K^\perp}$ the projections converge in operator
norm at reciprocal rate to the relation
$x\in K, f-Bx\in K^\perp$. The proof allows coupling between the two
blocks of $B$. A framed system realizes this relation with internal
reaction force in $K^\perp$ and admits exactly the parameters in $K$.

For the actual graph Laplacian the penalty coefficient is the edge
weight times the sum of the two reciprocal endpoint masses. The
equal-endpoint state factors through the endpoint merge. Testing its
limiting force on that subspace gives the contracted Laplacian with
summed masses. At zero edge weight the operators converge in the fixed
mass metric. On compact feasible sets with a constrained minimizer
the minimum penalty energies converge. On the three-vertex path
the fast eigenvalue diverges and the slow eigenvalue converges to
$3/2$ with a corresponding eigenvector limit. Unit masses on the
contracted graph instead give eigenvalue $2$.

The integer-index closed-tail locus in the space of projections with
the pointwise topology is the singleton limiting projection. Forces
on a fixed nonzero penalized direction diverge even as those projections
converge. The filtration measures the penalty index. Computational
cost and full min-max spectral convergence remain separate questions.
[Checked statements](../../../lean/statements/incidence.md#hodge-elimination-and-penalty-relations)

## Comparing families across budgets

The [filtration problem](https://github.com/barriecooper/computational-representation-theory/issues/231#issuecomment-7617504196) asks for compatible ambient maps as dimensions vary. Padding diagonal arrays gives one intrinsic escape test. For general families, which embeddings preserve the observed limits and reflect attainable budgets with effective bounds in both directions? Can two filtrations agree on local profiles yet differ in how their tails fit together, including limits of cyclic executions? Specify a common observation and distinguish horizon, stored size and intrinsic minimum.

A finite subcover at bounded local cost supplies no matching witnesses on overlaps. [Charged gluing](folding-and-sections.md#what-a-local-price-buys) starts with compatible families. A uniform selection or a priced repair theorem is still needed to pass from one to the other. The [fixed-domain closure result](#precision-and-marked-repair-escape) does not choose effective tightening schedules or compare changing domains.
