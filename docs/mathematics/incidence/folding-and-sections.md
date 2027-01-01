# Coherent folding, sections and extension

[Topic overview](README.md) · [Sections and extension](../../research/programme.md#sections-and-extension)

Unfolding a shared calculation gives each use its own copy. When can we fold the copies back together? For [finite incidence presentations](presentations-and-gluing.md), an assignment must agree on every pair of copies of the same item. For sections over a domain, we also have to see how the choices fit together as the input varies.

Lean checks the concrete finite fold and assignment descent, boundary restriction and transport, and compatible holomorphic gluing. The [checked section statements](../../../lean/statements/incidence.md#sections-and-intrinsic-localglobal-cost) use the domains and admissible cost classes specified below. General sheafification and the category of extensions remain in prose.

## Folding and finite unfolding

Let $q:T\to G$ be a componentwise surjective map of presentations, and let $K=T\times_G T$ with projections $d_0,d_1$. Limits of the finite-set diagrams are computed componentwise, since the component universal properties induce the incidence maps and remain within finite sets. In every component the fibres of $q$ are exactly the equivalence classes defined by $K$. A map out of $T$ equalising $d_0,d_1$ therefore factors uniquely componentwise through $G$. The factors preserve ports, as can be checked after precomposition with the surjection on each occurrence set. Thus $q$ is the coequaliser of its kernel pair.

The [finite-colimit comparison](presentations-and-gluing.md#representation-and-finite-colimits) now makes

```math
\mathrm{Rep}(G)\longrightarrow\mathrm{Rep}(T)
\rightrightarrows\mathrm{Rep}(K)
```

an equaliser, in particular with a monic first arrow. For any test object, a lifted assignment on $T$ descends precisely when all copies of each source vertex carry equal values and all copies of each source occurrence carry equal witnesses. Witness equality follows from vertex coherence for monic relations. For an object of witnesses with several points over the same tuple it is an independent condition. Since every component of $G$ has at most as many elements as its counterpart in $T$, the fixed nonnegative weighted stored cost satisfies $c(G)\le c(T)$.

For an explicit finite unfolding, take a DAG with designated output vertices (an indexed list may repeat them). Each non-leaf vertex is produced by one gate occurrence with one designated output port and an ordered list of operand ports. Leaves are inputs or named scalar vertices. The construction assumes gate constraints and one point condition per named scalar (or the corresponding scalar boundary specialisation). Other constraints would require their own lifting rule. Keep the predecessor cones of all designated outputs, including each gate producing a vertex in those cones, and retain isolated interface inputs if the same full input boundary is required. Starting separately at each output index, give each visited gate result a copy indexed by the output index and the word of operand positions followed from it. Give its gate occurrence the same copy index, with output attached to that copy and each operand attached to the next copy in its own position. Every word has bounded length by acyclicity, and branching is finite. Repeated operand positions remain distinct paths even if they name the same source. Use one leaf vertex per source input or scalar, with the original input boundary selecting those shared vertices. Give each reachable named scalar its original point condition, or fix its scalar boundary by the same base change. Outputs select their respective root copies, including a leaf root if applicable. If a literal forest duplicates input leaves, take their joint values and pull back along the map that repeats the corresponding input coordinates. Keep the full input object in this pullback even for input coordinates unused by the forest. This gives the common input projection without requiring an incompatible literal boundary cospan.

Sending each occurrence and vertex to its source preserves all ordered incidences and boundary maps and is surjective onto the retained presentation. Unused stored gates are outside the image. The coherent assignments are exactly the equaliser above. The unrestricted unfolding permits independent witnesses and internal values away from the shared leaves. For a deterministic arithmetic DAG with graph relations of total operations, fixed scalar values and no extra constraints, both input projections are isomorphisms by topological evaluation. The fold comparison lies over the common inputs and hence is an isomorphism, respecting the outputs because evaluation agrees at each source and its copies. This comparison is with the retained DAG. Arbitrary presentation quotients can change semantics by imposing equalities and can introduce cycles. For example, identifying the endpoints of a single directed edge makes it a loop.

For a multivalued example use a nonzero complex input $x$ and a gate $\exp(z)=x$ whose output $z$ is used twice in a subtraction gate. The shared output $z-z$ is zero for every lift. In the unfolding the two log gates can choose lifts differing by $2\pi i n$, giving these additional outputs, including as holomorphic functions on a small simply connected domain. Coherence forces the two lifts to agree and recovers zero. The [evidence index](../../evidence/README.md#folding-and-term-graphs) records the precise relation to certified EML unfolding and a separate term-graph reference.

[The transport continuation](replay-and-fold-transport.md) checks the shared-square directions and the integral branch difference for two holomorphic logarithm sections on a connected open.

## Sections, observables and transport

Fix input and output objects $A,B$. In any category with products, a span is an object $Y$ with maps $p:Y\to A$ and $b:Y\to B$, equivalently an object over $A\times B$. For a domain map $j_U:U\to A$, write $`S_Y(U)=\{s:U\to Y\mid p s=j_U\}`$ and $`F_Y(U)=\{b s\mid s\in S_Y(U)\}\subseteq \mathrm{Hom}(U,B)`$. Composition with a domain map over $A$ restricts sections and observables. For a map $h:Y\to Z$ over $A\times B$, postcomposition transports sections and leaves the observable unchanged. For $i:U\to V$ over $A$, the equality $h(t i)=(ht)i$ gives restriction naturality. A boundary-preserving syntax map $G\to H$ acts in the reverse direction $\mathrm{Rep}(H)\to\mathrm{Rep}(G)$ over the input and output objects.

Enlarging the domain extends an internal section if its restriction agrees with the original section. Extending syntax by adding constraints generally restricts which old assignments lift, and may supply additional witness data. Observable extension only asks for the same observable on the old domain, and can use another presentation whose witnesses do not restrict to the old witnesses.

For the rest of the note take $A$ a complex manifold, $B,Y$ complex analytic spaces, the maps holomorphic, and domains the open subsets of $A$ with inclusions. This gives a concrete setting for the sheaf arguments. The category-of-elements construction below uses presheaf restriction alone.

For fixed $Y$, the category of elements of $S_Y$ has objects $(U,s)$ and an arrow to $(V,t)$ over $U\subseteq V$ precisely if $`t|_U=s`$. Its projection to opens is a discrete fibration: $`(U,t|_U)`$ gives the unique arrow over that inclusion with codomain $(V,t)$. More generally choose any subcategory of spans over $A\times B$ as the allowed representations and maps (the full category is one option). The mixed category has objects $(Y,U,s)$ and arrows to $(Z,V,t)$ given by $(h,U\subseteq V)$ with $`h s=t|_U`$. Identity maps qualify, and for a second arrow $(k,V\subseteq W)$ with section $u$, one has $`kh s=k(t|_U)=(kt)|_U=u|_U`$. The projection to opens has cartesian lifts $(\mathrm{id}_Z,U\subseteq V)$ from $`(Z,U,t|_U)`$. Any arrow over $W\subseteq V$ with $W\subseteq U$ factors through that lift with the same semantic map, since restriction through $U$ gives the same equation. The semantic-map component and the base inclusion determine the factor uniquely. Thus the mixed projection is a fibration, with maps covariant in the span and restrictions contravariant in the domain.

The projection to the chosen representation category is also an opfibration when all sections are retained. For $h:Y\to Z$, the arrow $(h,\mathrm{id}_U)$ sends $(Y,U,s)$ to $(Z,U,hs)$. If an arrow to $(W,V,t)$ lies over a map factoring as $kh$, its section equation is $`k(hs)=t|_U`$. Thus it factors uniquely through $(h,\mathrm{id}_U)$ by $(k,U\subseteq V)$. Restriction commutes with this transport by $`(hs)|_{U'}=h(s|_{U'})`$.

An observable-only preorder has objects $(U,f)$ with $f\in F_Y(U)$ for some allowed $Y$, and order $(U,f)\le(V,g)$ when $U\subseteq V$ and $`g|_U=f`$. Sending $(Y,U,s)$ to $(U,b s)$ is a functor since semantic maps preserve the output. A preorder comparison can exist without a semantic map transporting the chosen section.

### Fixed frames and shared activations

Armenta and Jodoin's [quiver representation approach to neural networks](https://arxiv.org/abs/2007.12213)
and Armenta, Brüstle, Hassoun and Reineke's [double-framed quiver moduli](https://arxiv.org/abs/2109.14589)
motivate these comparisons. The following are direct deductions in the
specified models, not applications of a theorem about stable quivers.

For linear maps $P \xrightarrow{f} V \xrightarrow{h} I$, take states
$(p,v)$ satisfying $v=f(p)$, input $p$ and output $h(v)$. A map $g$
with $gf=f'$ and $h'g=h$ acts by $(p,v)\mapsto(p,gv)$ and transports
the unique section over each input map. The graph construction forgets
the action on unreachable states. For example, with $f(p)=(p,0)$ and
$h(x,y)=x$, both the identity and projection onto the first coordinate
induce the same graph map. A general [boundary span](../../../lean/CRT/Representations/Sections/Core.lean)
instead has an input map **out of** its state space and can have many
sections. Even for linear frames the sum of two compatible maps sends
$f$ to $2f'$, so fixed-frame morphisms need not admit addition.

Restrict $h$ to the reachable subspace. Its kernel is
$\mathrm{im}f\cap\ker h$ and its image is $\mathrm{im}(hf)$.
The first isomorphism theorem thus gives a minimal vector space for
factoring the composite. Every factorization has intermediate dimension
at least its rank. This quotient need not support a later readout.
With $f$ the identity on pairs and $h$ first projection, second projection
cannot descend. For quiver maps these image and kernel constructions
work vertexwise because the arrows intertwine. No stability or moduli
classification follows from this calculation.

For an expression built from linear labels, addition, composition and
fixed nonlinear activations, evaluation into functions preserves these
operations with their given order. In general $a\circ(b+c)$ need not
equal $a\circ b+a\circ c$ for nonlinear $a$. Duplicating shared nodes
preserves deterministic evaluation by induction on the DAG, provided
each copy uses the same parameters. With squaring as activation, one
square feeding both ports of a product gives $x^4$ in two charged gates.
Its unfolded tree uses three. Allowing independent parameters on the
two copies also changes the permitted variations. Recovering the shared
model requires the occurrence map and equality constraints on copied
slots. A comparison of differentials would additionally require a map
from the proposed calculus to the actual slot variations compatible
with evaluation. Equality of observables supplies none of that data.

[Checked frames and sections](../../../lean/CRT/Representations/Sections/Marked.lean)
include the graph map and the linear quotient. A separate test fixes the
internal equation $za=\sigma(z)$. At nonzero inputs this forces
$a=\sigma(z)/z$. A section over the real line with multiplier continuous
at zero and value $c$ exists exactly when $\sigma(0)=0$ and the derivative
there is $c$. This follows by filling in the difference quotient at zero.
For ReLU the observable is continuous and the multiplier can be chosen
piecewise, zero on the nonpositive half-line and one on the positive
half-line. The two limits disagree. The obstruction requires both sides
to accumulate at zero. It concerns this witness equation, even if a
downstream observation discards the gate. No dispatch tariff is assumed.

The [repeated-squaring DAG](../../../lean/CRT/Examples/Representations/Unfolding/OperandDAGExamples.lean)
has checked stored and unfolded counts $n$ and $2^n-1$. The evaluation
argument above is on paper. The [chronological quiver](../../../lean/CRT/Algebraic/Deformation/Quivers/Transfer.lean)
propagates polynomial register variations with operand-dependent weights.
Specializing at an input gives a linear propagation rule for variations.
It need not reconstruct the operand forms or the cost of their evaluation.

A useful comparison is the [path calculation in Lau’s separate learning-dynamics project](https://github.com/lau-bu/quiver-learning-dynamics/blob/6e55efae9033fa96662cef54ed391a16c6ee9fda/lean/Divergence/Paths.lean).
Its path columns transport external basis vectors. Surjectivity at each
vertex gives a right inverse, so a change of internal basis fixing every
column is trivial. In contrast, a fixed observable alone need not see
unreachable directions. That source was inspected, not compiled here.
The [source review](https://github.com/barriecooper/computational-representation-theory/issues/300)
records the limits on comparison with the [Jeffreys–Lau manuscript](https://arxiv.org/abs/2201.05900v2),
which reports Lean verification. The companion formalization for that
particular paper has not been independently located or audited.

## Gluing and obstructions

Lean checks the concrete complex-coordinate restriction, transport, compatible gluing, and logarithm obstruction. The categorical statements about sheafification and fibrations remain prose. [Declaration index](../../../lean/README.md#sections-and-intrinsic-localglobal-cost)

For fixed $Y$, compatible sections on an open cover glue uniquely: analytic morphisms glue over open covers of their sources, and the equation over $A$ can be checked on that cover. In particular, a directed family ordered by section extension agrees on overlaps and has a section on the union as its least upper bound. For any seed section, consider all extensions inside a fixed open $W$ containing its domain, with all intermediate open domains allowed. The poset is a set of maps on open subsets and is nonempty. Each nonempty chain has a union extension and the seed bounds the empty chain, so Zorn's lemma gives a maximal extension. Greatest need not exist. A log germ near $1$ extends to slit planes with two distinct ray cuts avoiding the seed, by choosing the matching log on each. Their union is $`\mathbb C^*`$, over which there is no holomorphic logarithm. A common upper bound in this extension poset would give one there. For two sections of the same representation, the meet in the section poset is their common restriction to the interior of their pointwise agreement set in the intersection of their domains. The domains are open subsets of a complex manifold and hence reduced. On such sources holomorphic maps into an analytic space are determined by their point values, as can be checked by local coordinate functions. Thus this is the largest open where the two morphisms agree. Gluing on the union requires agreement on the entire overlap.

Suppose $Y_1\to I\leftarrow Y_2$ has a pullback and the input maps to $A$ induce the same map on the pullback. For instance this holds for maps over $A$ to an interface $I$ over $A$. A section on $U$ of that pullback is exactly a pair of sections of $Y_1,Y_2$ over $U$ whose maps to $I$ coincide. The pullback universal property gives the map from the pair, and the shared input equation makes it a section. Equality of observables does not imply interface equality. Two different logarithms on a small open have the same exponential output and distinct maps to an interface that records their logarithm.

For a folded representation with compatible boundaries, sections of $\mathrm{Rep}(G)$ over $U$ correspond to sections of $\mathrm{Rep}(T)$ whose two composites to $\mathrm{Rep}(K)$ agree. This follows from the equaliser tested on $U$ and the input equation. An extended section of the unfolding descends only if it still satisfies coherence. For example, start with equal log lifts on a small disk and enlarge the domain by adjoining a disjoint disk. On that new disk an unfolded extension can use two lifts differing by $2\pi i$, so this extension does not descend. If agreeing log lifts extend to a connected open containing the seed, the identity theorem forces them to keep agreeing there. On $`A=\mathbb C^*`$, coherent extensions on slit domains still cannot form a compatible family covering all of $A$, since such a family would give a global logarithm.

Let $Y=\mathbb C$ with $p=b=\exp$ and $`A=B=\mathbb C^*`$. On sufficiently small opens the identity is in $F_Y$ using logarithms. The local observables agree, but the global identity is absent from $F_Y(A)$ because a global logarithm would have derivative $1/x$ and nonzero derivative integral around the unit circle. The identity span represents it globally. More generally the ambient presheaf of holomorphic maps into $B$ is a sheaf. The subsheaf whose sections are maps locally in $F_Y$ is its sheafification: any such map has a cover by $F_Y$ sections, and maps out of $F_Y$ to any sheaf extend uniquely by gluing their images. Overlaps agree already in $F_Y$ because it is a subpresheaf of the ambient sheaf. Thus local observable representability for one span can persist even when the internal lifts do not glue.

For the log-exp witness of $z^m$ with $m>4$, the specified-extension order with a connected seed is also the order of connected seed-containing domains in the full two-gate MEL class. The proof uses an exact gate-budget classification to turn existence of any witness into a log section, then fixes the branch at the seed. This gives compatible chain unions for that observable-only order and explicit incomparable maximal elements. [Maximal MEL domains](../eml/maximal-mel-domains.md#maximal-specified-extensions-and-maximal-two-gate-domains)

### Budgeted gluing of actual sections

Here a global witness computes the specified total function on its chosen input domain $D$. The domain may be a slit, the punctured plane, or a finite set in a discrete presentation model. The representation class determines the required definedness and regularity of the intermediate states on $D$. Extension beyond $D$ is a separate question. An observable cover does not itself implement the selection of a patch. A piecewise representation would need a supported selection rule, coverage, a well-defined output and an accounting of the tests, dispatch and data it uses. [Domain clarification](https://github.com/barriecooper/computational-representation-theory/issues/248#issuecomment-7618122285)

A witness class specifies templates, their domain-independent stored costs, and an observable realization predicate with restriction and congruence. That predicate can forget the actual section and its restriction data. For a fixed boundary span, the section equivalence uses selected internal states on each domain and equality of those states on every overlap. Restriction and assembly are inverse on the actual domains, including empty covers. Assembly commutes with refinement along a specified patch map. In the complex coordinate case, the existing holomorphic gluing theorem supplies regularity of the assembled section. [Boundary-span comparison](../../../lean/CRT/Representations/Sections/Cover.lean) · [Holomorphic comparison](../../../lean/CRT/Analytic/Sections/BudgetedCover.lean)

For a fixed composed template, a global realization at budget $k$ is equivalent to selected compatible sections with the prescribed observations on every patch and a single template charge at most $k$. The intrinsic cost in that fixed class equals the charge when such a family exists and is infinite otherwise. The heterogeneous construction first assembles each side across the spatial cover and then uses the actual incidence interface to combine the two sections. Its cost is at most the sum of the two stored costs. When the specified interface inclusion is injective on both wires and occurrences, the shared cost is subtracted once. In the checked example a two-occurrence chain and a three-occurrence chain share one occurrence across two overlapping spatial patches. The composed template costs four. A repeated-patch control keeps the readout identical while changing a shared occurrence tag, ruling out gluing those sections. [Charged cover comparison](../../../lean/CRT/Representations/Sections/Cover.lean) · [Arithmetic controls](../../../lean/CRT/Examples/Foundations/Presentations/CoverBudget.lean)

For the MEL eighth power, two rotated cuts cover the punctured plane with actual two-gate log/exp assignments. The logarithm wires agree on the right seed and disagree at $-1$ on their overlap. Any compatible logarithm-wire family covering the punctured plane would give an impossible global holomorphic logarithm. The classification independently excludes a global two-gate witness even with a change of template. Three sequential squarings give a global assignment whose full wire values restrict compatibly to every patch, with exact global cost three. The local cost is two. The quadratic state branches and sign examples likewise concern actual lifts. An additive correction quotient requires separate linear structure. [MEL cover and wire comparison](../../../lean/CRT/Analytic/Sections/BudgetedCover.lean) · [Quadratic branches](feedback.md)

## Computational atlases and charged dispatch

An atlas for a task $(D,f)$ selects a template from a specified witness class on each patch. Every patch lies in $D$ and the patches cover $D$. For a fixed boundary span one can also select the internal sections themselves. Agreement of their readouts on overlaps gives a unique total readout on the union. The existing section cover equivalence assembles the internal states when those states agree. Restricting and refining the patches preserves the inherited witnesses and readouts. Pairwise intersections provide a common refinement with either choice of parent templates. [Atlas and observable assembly](../../../lean/CRT/Representations/Sections/Atlas.lean)

The unrestricted open-atlas optimum is the uniform local cost. The finite open-atlas optimum is at least that local cost and agrees with it on a compact domain under the same ambient-open convention. A compact subset of an ambient budget region instead yields patches relatively open in that subset, by restricting the ambient witnesses. An empty atlas has maximum chart charge zero, every finite optimum is attained, and an infinite optimum means that no finite budget is admissible. A class with finite-support templates on the discrete naturals gives local cost zero and no finite atlas at any budget. Chart count, maximum chart charge and the sum of stored template charges are separate quantities. [Atlas thresholds](../../../lean/CRT/Representations/Sections/Atlas.lean) · [Finite-support control](../../../lean/CRT/Examples/Complexity/AtlasDispatch.lean)

The executable model takes an ordered finite list of Boolean tests and evaluators. It scans through the first successful test and runs that chart's evaluator. Coverage, soundness and correctness are proved against the same specified task. A miss returns no value. The trace includes each tested chart, including rejects and the successful selection, and the selected evaluation event. The observer sums the tested-prefix charge and selected evaluator charge. Order and certified refinement preserve the output and may change the trace. Per-chart test and evaluator storage, selector storage and shared data are separate entries. The dispatcher also defines a single presentation in the enriched class of lists, with a worst source-charge bound. These tariffs account for supplied operations and descriptions, with native runtime and bit complexity requiring a further simulation. [Execution and charges](../../../lean/CRT/Execution/Atlases/Dispatch.lean)

### Two model-specific separations

On the punctured plane the two actual MEL slit assignments for $z^8$ agree on their readout and disagree on wire one at $-1$. The assembled observable is $z^8$. The finite open-atlas and single-presentation minima are exactly two and three gates, respectively. Storing the same two-gate template at both indices costs four gate descriptions. Keeping a single copy counts two gate descriptions, with branch data and test costs still to be accounted for. The mathematical selector tests membership in the upper cut and uses the lower cut on failure. Its exact complex predicate uses classical decidability. The two realized gates are per-chart source charges. [Checked calibration](../../../lean/CRT/Analytic/Sections/AtlasCalibration.lean)

On the discrete task $`D_n=\{0,\ldots,n\}`$, output is zero below $n$ and one at $n$. A nonzero single rational polynomial must vanish at the $n$ distinct lower inputs, so its degree is at least $n$. The normalized root product attains this bound. Two constant polynomials give maximum chart degree zero, and the tests $x<n$ and $x=n$ execute those constants with worst charge exactly three under the unit test and unit evaluation tariffs. The only shared input parameter is $n$. Its one-entry storage tariff is separate from the costs of encoding and comparing a natural number. Rejected prefix padding raises the charge at $n$ and the number of stored descriptions, even though the accepted evaluations and output are preserved. [Discrete family and executable controls](../../../lean/CRT/Examples/Complexity/AtlasDispatch.lean) · [Escape comparison](escape-loci.md#single-presentations-atlases-and-dispatch)

### Composition, shared descriptions and accuracy

The intersection refinement retains each left template once per right chart. Its index count is the product of the chart counts, its duplicated storage is the left storage times the right chart count, and its maximum inherited chart charge is bounded by the original left maximum. Restricting a domain keeps its chart indices. Pruning empty patches changes the index type through an actual refinement. [Atlas refinement](../../../lean/CRT/Representations/Sections/Atlas.lean)

Two sequential scans compose on the original domain when the first readout lands in the second domain. After a first hit the charges add, including all tests on a second-stage miss. A flattened scan tests pairs of charts, applying the second test to the first evaluator's output. Its declared tariff pays for both tests and that first evaluation, then pays to evaluate the accepted pair. The evaluator may recompute the intermediate result. In the checked endpoint example, the nested scan costs eight and the flattened scan carries charge thirteen. [Composition](../../../lean/CRT/Execution/Atlases/Composition.lean) · [Executable examples](../../../lean/CRT/Examples/Complexity/ApproximateAtlases.lean)

The indexed dispatcher takes arrays of comparison instructions and literal-return instructions and a list of pairs of bounded references. Its actual lookup scan yields the same output and trace as its expansion. The tariff counts a lookup and an instruction per test or evaluation. Storage counts instruction tags, literal or parameter words, and two reference words per pair. Four references to one test and one evaluator cost twelve words including references, versus sixteen instruction words in the expanded list. The tariffs treat an index, natural parameter or rational literal as a word. Bit encoding and arithmetic costs need a separate simulation. [Indexed dispatch](../../../lean/CRT/Execution/Atlases/Composition.lean) · [Sharing control](../../../lean/CRT/Examples/Complexity/ApproximateAtlases.lean)

At tolerance $\varepsilon$, an approximate witness uses a template from the original class to realize an actual output whose pointwise distance from the target is at most $\varepsilon$ everywhere in the task domain. The error bound is uniform on that domain. Original template cost and tolerated error are ordered separately. In a metric space zero error recovers exact realization. In a pseudometric space zero distance is the checked conclusion. The compact subcover and relative compact atlas results apply to the approximate class, and a finite optimum is attained. Overlapping selected readouts differ by at most twice their common tolerance. An executable scan inherits a supplied error bound on every accepted evaluation. For mathematical blending, nonnegative weights summing to one bound the norm error by the weighted sum of chart errors. The blend uses charts active at the input, with membership supplied for each value. An implementation would also pay for weights, evaluation and aggregation. [Approximation calculus](../../../lean/CRT/Representations/Sections/Approximation.lean) · [Dispatch error](../../../lean/CRT/Execution/Atlases/Composition.lean)

On an identity grid with $n$ blocks of width $m>0$, each chart returns its left endpoint. Division and remainder certify error bounded by $m$, with $n$ constant-polynomial charts. The identity already has a single degree-one witness. On the unbounded natural-number grid, a degree-zero single witness cannot approximate the identity uniformly at any fixed finite tolerance. On the finite pulse of positive index, the best single degree-zero uniform error is exactly $1/2$, attained by the literal $1/2$. The half-value table shares that evaluator across both domain tests and returns no result outside the domain. [Grid, pulse and uniformity controls](../../../lean/CRT/Examples/Complexity/ApproximateAtlases.lean)

### Sequential error and precision-sensitive dispatch

A stage with gain $L$ and local output error $\delta$ sends an incoming error bound $e$ to $Le+\delta$. The composite gain is the product of the stage gains. Each local defect is multiplied by the gains of the later stages. The affine envelope has an identity and associative composition, in the same order as the executable scan. The runner theorem requires exact and accepted approximate values alike to stay inside the certified domain. It also bounds the actual trace charge by the sum of the stage bounds. [Error envelope and runner](../../../lean/CRT/Execution/Atlases/ErrorPropagation.lean)

The concrete first stage accepts nonnegative integer pairs $(a,b)$ whose words fit and satisfy $a<b$. Precision $p$ gives the $p$-bit payload for $\lfloor a2^p/b\rfloor$. Its rational readout lies below $a/b$ by less than $2^{-p}$, with an exact remainder formula. Zero precision emits the empty payload and reads out zero. A ratio equal to one and a zero denominator both miss the half-open domain. The request reuses the existing gamma headers and fixed-width binary words. Its size counts both headers and two input words. Binary long division produces the payload directly from its emitted-bit events and agrees with the quotient implementation. The event observer charges width $w+1$ for doubled-remainder arithmetic and one unit for emission, and there are at most four records per bit. These are source records with width charges. Encoding bit length and native running time require separate analysis. [Dyadic interpreter](../../../lean/CRT/Execution/Atlases/Dyadic.lean) · [Reused binary codec](../../../lean/CRT/Machines/NativePost/Bits.lean)

The compiled second stage accepts decoded values in $[1/4,1)$ and approximates doubling with a signed bias of magnitude $1/16$. A margin of $2^{-p}$ above the lower boundary certifies accepted approximate inputs, giving final error at most $2\cdot2^{-p}+1/16$ and the sum of both trace charges. The exact value $1/3$ is admissible, but its precision-one approximation is zero and produces a second-stage miss. At precision two both biased branches accept. Their mean cancels the opposite biases and retains the first-stage approximation error. The actual fork shares the first evaluation and costs 32 source units, while unfolding the same prefix into both branches costs 56. The mean cancellation is a readout identity, with aggregation cost separate. [Compiled pipeline, miss and fork](../../../lean/CRT/Examples/Complexity/PrecisionAtlases.lean)

### Numerical analysis connections

Adaptive piecewise approximation and $hp$ refinement motivate independent cost and accuracy axes, including the cost of test predicates, stored coefficients and precision. A numerical atlas would need explicit approximation, roundoff and residual guarantees, and a charge for overlap blending when it is used. Existing adaptive methods supply comparison targets. The peaked Chebfun example also has a cheap rational formula, so a lower bound for one syntax needs a separate transfer argument to any other syntax. [Issue discussion](https://github.com/barriecooper/computational-representation-theory/issues/250#issuecomment-7622824548) · [Chebfun guide](https://www.chebfun.org/docs/guide/guide08.html) · [Adaptive partition-of-unity interpolation](https://doi.org/10.1137/17M112052X)

Spatial domain decomposition additionally involves unknown interface values, iteration, communication and coarse solves. A comparison with CRT framed or filtered complexes would need an actual commuting comparison and stability bounds, as in the role of bounded cochain projections in finite element exterior calculus. Condition-dependent homotopy tracking and rigorous enclosures offer further tests of the distinction between intrinsic conditioning, algorithmic stability and rank escape. Passing from approximate agreement to exact witness descent would require its own hypotheses and proof. [Domain decomposition survey](https://www.cambridge.org/core/journals/acta-numerica/article/abs/domain-decomposition-algorithms/8A7CB0017AE3BB60E53C9A9763EBC544) · [Finite element exterior calculus](https://arxiv.org/abs/0906.4325) · [Certified homotopy tracking](https://doi.org/10.1080/10586458.2011.606184) · [Arb](https://arxiv.org/abs/1606.06977)

The checked finite-grid comparison gives a small model of subdivision versus degree, and the active-chart inequality gives the mathematical part of a partition-of-unity blend. Parameter-sensitive special-function evaluation and information-based complexity suggest additional resources for deciding the chart and gathering information. Validated numerics supplies a model for enclosures and directed error accounting. A comparison with those methods would need actual precision schedules, residual bounds and a charge for information acquisition. [Special-function computation](https://dlmf.nist.gov/14.32) · [Information-based complexity](https://arxiv.org/abs/math/9201269) · [Numerical leads and scope](https://github.com/barriecooper/computational-representation-theory/issues/250#issuecomment-7622824548)

## A bounded-cost example

Fix an admissible class of spans with common $A,B$, open domains as above, and a domain-independent cost $c$ in the nonnegative integers for each presentation. Define $\kappa(U,f)$ as the minimum cost of an admissible presentation with a section observing $f$ on $U$, or $\infty$ if there is none. A finite minimum exists by well-ordering. Restricting a witness gives $`\kappa(V,f|_V)\le\kappa(U,f)`$ for $V\subseteq U$. Taking the infimum over neighbourhoods of each point in $U$ and then the supremum over points gives local cost at most global cost.

For an explicit class, take $`A=B=\mathbb C^*`$ and exactly two admissible templates. The first is a logarithm gate followed by an exponential gate, with representation span $p=b=\exp$ and cost two. The second is a chain of three identity gates on $`\mathbb C^*`$ with cost three, counting stored gate occurrences in both cases. The two templates are the full admissible class, including when used on smaller domains. The identity function has local cost two everywhere and global cost three. Thus the compatible local observables under the bound two need not glue under the same bound, even when a more costly global representation exists. Moreover a bound-two seed logarithm section near $1$ has no bound-two extension to all of $A$. The result depends on the admissible class. Admitting the direct identity wire or allowing arbitrary simplification of the templates removes the gap. A fixed-graph obstruction alone supplies no lower bound on the minimum over a larger class.

The union argument for fixed $Y$ concerns actual compatible sections. With varying representations, a chain of bounded-cost objects would require an admissible upper bound with compatible transport and a section at that cost. Here no general existence of such upper bounds is claimed. Existence of witnesses, their effective construction, complexity and verification require separate analyses. Canonical maximal sharing, term-graph rewriting and bisimulation, universal or cyclic unfolding, size blowup, cost filtrations and cohomological obstructions are follow-up questions.

## Higher-overlap descent and cycle repair

The cochains on a specified cover carry actual functions on patches, pair intersections and triple intersections. The first difference uses the orientation $i-j$. The triple expression is $e_{ij}+e_{jk}-e_{ik}$ on the common input. The restrictions compose by subtype restriction, and the two differences compose to zero. For compatible local targets, a selected lift therefore gives a cocycle of internal mismatches in the overlap kernel. Changing lifts of the same targets adds a boundary. The connecting class is independent of those lifts and vanishes exactly when the targets have internally matching lifts. The section comparison then uses the existing `CoverFamily` assembly. A restricted correction budget can retain dependence on the selected mark. [Higher descent](../../../lean/CRT/Algebraic/Deformation/Lifting/HigherDescent.lean) · [Actual section restrictions and assembly](../../../lean/CRT/Representations/Sections/OverlapCochains.lean)

The two-chart comparison identifies the kernel spaces and the quotient, and carries the old connecting class to the corresponding higher-overlap class. In the graph cover, each input is an edge and each patch consists of edges incident to a vertex. Adding a vertex potential shifts all states in that patch while the observed edge stays fixed. The oriented residual on an edge is the marked offset minus the incidence difference. The unfilled triangle gives a nonzero obstruction and no matching internal family. In the filled singleton example the three oriented edge values satisfy the actual triple condition exactly when their sum is zero, in which case a patch potential generates them. This is an ordinary calculation for these covers. [Two-chart comparison](../../../lean/CRT/Algebraic/Deformation/Lifting/TwoChartComparison.lean) · [Cycle cover controls](../../../lean/CRT/Examples/Foundations/Presentations/OverlapGraph.lean)

For a cycle with $n+1$ edges the least possible uniform edge residual equals the absolute cycle sum divided by $n+1$. The sum is invariant under all potential corrections. Integrating the adjusted differences along the path constructs a correction that leaves the mean residual on every edge. The estimate measures a finite interface solve on coupled values. On a general normed edge complex the budget construction instead records admissible residuals and an attained least discrete budget when one exists. Its stable transport requires both a bound on the edge map and a verified map between correction budgets. These results use the Laurent cutoff as a complementary two-chart example, where repairable coefficients can be removed independently. [Cycle repair](../../../lean/CRT/Algebraic/Affine/CycleCorrection.lean) · [Quantitative cochains](../../../lean/CRT/Algebraic/Deformation/Lifting/QuantitativeOverlap.lean) · [Laurent calibration](powered-chart-obstruction-gluing.md#sharp-residual-budgets-on-actual-overlaps)

Subdividing the closing edge gives commuting maps in degrees zero, one and two. Collapse adds the two split edge values. The section copies the anchor vertex value to the new vertex and puts zero on the last edge. A homotopy supported at the new vertex identifies the other composite with the identity on first cohomology. In the real edge supremum bound, collapse has bound two and section has bound one. Anchored support budgets are preserved in both directions. Bounded commuting projections in finite element exterior calculus motivate these comparisons. A comparison to a numerical discretization would also need its own spaces, differential and stability estimates. [Subdivision and homotopy](../../../lean/CRT/Algebraic/Affine/CycleSubdivision.lean) · [FEEC](https://arxiv.org/abs/0906.4325)

## Restricted graph sections and uniform subdivision

A graph patch is the set of incident edges. Its restricted state uses a vertex potential and a prescribed offset at each outgoing edge. Evaluation gives the existing marked sections. An isolated vertex has an empty patch and its potential remains a redundant parameter. Parallel edges keep separate marks and share their endpoint potentials. The offset is the target of the linearized lifting problem, while the computational readout is the edge label. [Graph patches](../../../lean/CRT/Algebraic/Affine/GraphPatch.lean) · [Restricted graph sections](../../../lean/CRT/Algebraic/Affine/RestrictedMatching.lean)

For a loop-free graph, the source-minus-target difference on an actual overlapping input is the offset minus the ordinary graph incidence difference. Reversing the pair negates it and repeating a patch gives zero. The ordered expansion lies in the triple kernel and recovers each edge coefficient. Kernel corrections are exactly vertex potentials, with the negative sign in the boundary comparison. Their quotient identifies the actual restricted connecting class with the graph class of the marks. Vanishing recovers matching sections and assembly. In the unrestricted function space the same signed rows can be obtained by differences of pointwise functions. Its correction space differs from the uniform shift on an affine patch. [Connecting equivalence](../../../lean/CRT/Algebraic/Affine/RestrictedMatching.lean) · [Parallel-edge control](../../../lean/CRT/Examples/Foundations/Presentations/RestrictedOverlap.lean)

Repeated subdivision has commuting maps in degrees zero through two. The homotopy is the last new-vertex correction plus the earlier homotopy transported through the last subdivision. The resulting identities in degrees zero and one preserve first cohomology. After $m$ subdivisions the closing edge combines $m+1$ pieces. Its ordinary sup bound is exactly $m+1$, attained by unit fine data. The case $m=0$ is the identity. For a loop split into equally weighted pieces, the balanced section divides the integrated value by $m+1$. The length-weighted bound is one in both directions, and the vertex homotopy has a uniform bound of two. [Repeated maps and homotopy](../../../lean/CRT/Algebraic/Affine/RepeatedSubdivision.lean) · [Balanced normalized comparison](../../../lean/CRT/Algebraic/Affine/BalancedSubdivision.lean)

On a cycle the total map identifies ordinary first cohomology with the coefficient ring. For real edge data and positive lengths, integrating adjusted edge data constructs a minimizing correction. The infimum of feasible weighted residual bounds is the absolute total divided by total length. This defines the class norm in these coordinates. Normalizing total length to one keeps the class with total one at unit norm, even when the unweighted optimal residual tends to zero. The rational interface evaluator computes the same mean and path correction with an exact residual certificate. Parsing, arithmetic and trace costs remain open. [Weighted infimum](../../../lean/CRT/Algebraic/Affine/WeightedRepair.lean) · [Class comparison](../../../lean/CRT/Algebraic/Affine/CycleMatching.lean) · [Import example](../../../lean/statements/incidence.md#importing-weighted-repair) · [Rational interface solver](../../../lean/CRT/Examples/Foundations/Presentations/CycleComparison.lean) · [Refinement escape](escape-loci.md#refinement-constants-and-common-class-observation)

### Spectral and geometric research leads

A next comparison could equip the actual local and overlap spaces with inner products and compare harmonic representatives and least-squares repair through $d_0 d_0^*+d_1^*d_1$. A positive singular-value bound would control reconstruction on the complement of the kernel. An operator estimate would need a separate bridge to execution cost. The cellular-sheaf literature supplies a framework for studying such restriction spaces. Identifying it with the restricted graph system requires explicit comparison maps. [Hansen and Ghrist](https://arxiv.org/abs/1808.01513) · [Researcher discussion](https://github.com/barriecooper/computational-representation-theory/issues/258#issuecomment-7635311001)

Colin de Verdière’s graph deformations suggest testing fixed-nullity strata, Grassmannian limits and edge contraction against the existing framed and coefficient models. A contraction limit would have to carry the induced vertex mass and compare the resulting energy on the equal-value subspace. Eliminating internal states by minimizing energy is a separate Schur-complement question. Positive Hodge Laplacians and generalized Schrödinger matrices with one negative eigenvalue have different hypotheses. [Spectres de graphes](https://smf.emath.fr/node/43207) · [Lagrangian Grassmannian and minors](https://www-fourier.univ-grenoble-alpes.fr/~ycolver/All-Articles/98b.pdf)

## Quadratic energy on overlaps and graph deformations

For an actual oriented graph, the vertex differential takes the target value
minus the source value on each edge occurrence. Positive vertex masses and
positive edge conductances give diagonal coordinate pairings. The adjoint
accumulates signed, conductance-weighted edge coordinates at the endpoints
and divides by the vertex mass. Testing the resulting vertex Laplacian
against the original state gives the graph energy. Its kernel consists of
states with equal values across each edge, hence constant along every path.
The unit-mass single edge has eigenvalue $2w$ on the sum-zero line for
conductance $w>0$, and the constants lie in its kernel. A separate
square-root estimate turns a squared coercivity bound into a norm
bound for the state error in terms of the residual and the gap.

On a cycle take conductance $1/l_i$ for each positive length $l_i$.
The harmonic representative of total $s$ is $s l_i/\sum_j l_j$.
Its energy is $s^2/\sum_j l_j$, and the remaining energy is the squared
length of the zero-total residual. The existing potential attains this
minimum and the earlier weighted uniform repair infimum with the same
representative. The restricted connecting class selects it through
`classTotal`. With a unit-mass face the checked face adjoint sends $s$
to $l_i s$ in the filled complex and vanishes in the unfilled one.
The degree-one Laplacian kernel is the intersection of the face kernel
and the incidence-adjoint kernel. In the unfilled cycle each class has
exactly one harmonic representative, and the filled cycle has zero
degree-one harmonic space.

Under normalized balanced subdivision, the fine lengths sum to the coarse
unit length. The existing balanced section preserves energy and is adjoint
to path summation. Collapse decreases energy, with an exact squared
residual term in its fibre. These identities concern the chosen coordinate
metrics. Support budgets and costs for constructing or executing a repair
are separate, and the earlier growing unweighted collapse bound still
applies in its own metric.

Varying a single conductance gives pointwise energy convergence to the
actual deleted-edge graph at zero. In the opposite limit, any eventually
bounded-energy family has endpoint discrepancy tending to zero when the
other conductances are nonnegative. Pulling back along a surjective
vertex identification preserves the corresponding energy. Vertex masses
add over fibres, and the contracted Laplacian satisfies the induced
mass-pairing compression identity. Edges retain their occurrences,
including parallel edges and loops. On the actual two-edge path, eliminating
the middle state yields conductance $ab/(a+b)$ and the exact squared
error about the weighted mean, for $a+b>0$, in particular for positive
conductances.

The two-vertex spectral calculation is complemented by the [relative Hodge comparison](relative-hodge.md) for arbitrary vertex partitions. General contraction
spectral convergence,
unequal-length refinement with vertex interpolation, cellular sheaf
restriction comparisons, and charged interface solvers remain open.
[Checked statements](../../../lean/statements/incidence.md#quadratic-overlap-energy-and-relation-limits)

## Finite-dimensional Hodge and Schur comparisons

For the existing real `OverlapComplex` on finite-dimensional inner-product
spaces, the degree-one Laplacian has energy
$`\|d_0^*e\|^2+\|d_1e\|^2`$. Its kernel is the intersection of the two
kernels. A cochain decomposes orthogonally into an exact part, a harmonic
part, and a coexact part. On cocycles the coexact part vanishes. The
existing quotient by boundaries is linearly equivalent to the harmonic
subspace, with inverse given by the quotient map. Orthogonal projection
gives the unique minimum-energy representative, and a chain map acts
by applying its cochain map and projecting. The induced maps compose
and inherit an upper bound from the degree-one map.

Positive diagonal masses and conductances are transported to Euclidean
coordinates by their square roots. The transport preserves the pairing
and intertwines graph incidence and its weighted adjoint. On weighted
cycles it also intertwines the face adjoint and degree-one Laplacian
for both face conventions. For two parallel oriented overlap
occurrences the actual restricted connecting class has the
antisymmetric cochain as its harmonic representative. Copying the first
mark into both occurrences preserves boundaries and kills the contrast
class, which is nonzero for distinct marks.

Least-squares reconstruction projects onto the actual range and inverts
on the orthogonal complement of the kernel. It gives the minimum-norm
state in the fibre of the projected datum and a residual bound using a
positive lower bound on that complement. A marked correction subspace
has its own attained squared-residual threshold. Enlarging the allowed
subspace decreases that threshold.

A closing edge can be split into two positive pieces of arbitrary lengths.
The metric section splits the integrated coordinate proportionally and
interpolates the inserted vertex. It is a chain map for both face
conventions, is adjoint to collapse, and preserves energy and the harmonic
representative. The retraction has a homotopy supported at the inserted
vertex. A nonzero closing mark can acquire support on both new
occurrences. The checked split is binary and can be applied repeatedly.

For an actual framed block system the internal equation is $Cv=-B^*p$.
With an invertible symmetric internal block the lifted state realizes
the effective boundary force $Ap-BC^{-1}B^*p$, and the block energy
splits as the effective energy plus an internal displacement term.
Positive definiteness makes the stationary internal state the unique
minimizer. For a nonnegative block form with symmetric singular internal
block, the coupling kills the internal kernel and every boundary
parameter still attains a unique force. The actual two-edge path
recovers the effective conductance from its endpoint forces. The
three-edge path has checked completed squares for both elimination
orders. For an arbitrary nonempty path with positive edge lengths,
the existing path integral gives the attaining state and the minimum
energy is the squared endpoint difference divided by the total length.

General cellular sheaf comparisons, arbitrary higher-dimensional
refinement bounds, and charged interface solvers remain research
directions. [Checked statements](../../../lean/statements/incidence.md#hodge-elimination-and-penalty-relations)

## Singular Schur composition and simultaneous constraints

The reconstructed range inverse is linear in the forcing. For a
symmetric internal block and a nonnegative full block form, it gives
the minimum-norm lift. All compatible lifts differ from it by an element
of the internal kernel. The attained boundary force is represented by
a linear symmetric nonnegative effective map when the boundary block
is symmetric. For two assembled block systems the shared state satisfies
the sum of the internal forces equal to zero, both external forces are
retained, and the assembled energy is the sum of the two energies.
Staged elimination agrees with the simultaneous framed lift relation.
For both orders, a supplied coordinate swap intertwining the assembled
force laws gives equality of the effective maps. Equality of the
selected internal states can fail. In the checked two-state example,
the joint minimum-norm lift uses equal internal coordinates while the
staged minimum-norm lifts put the full sum in one coordinate. Both
routes attest the same zero boundary force.

The checked three-port star with an isolated internal vertex realizes
this calculation on actual graph forces. Its ports see the difference
between their own value and the mean of the three values. The isolated
coordinate remains free in the internal lift.

A symmetric penalty uses the inverse of its range restriction to
approximate the constrained graph and its perpendicular directions.
This yields reciprocal projection convergence in operator norm. On the
actual graph Laplacian a nonnegative penalty on several edges imposes
all supported endpoint equalities. The quotient identifies the
equivalence generated by these equalities, and testing the limiting
force on pulled-back states gives the contracted Laplacian with induced
masses. Deletion at zero conductance agrees with the operator on the
actual deleted-edge graph. The single-edge squared mass distance to the
constraint is the squared discrepancy divided by the sum of the
reciprocal endpoint masses.

The general rank-block formula separates pivot rank from the rank of
the Schur remainder. In a differentiable chart with differentiable
inverse pivot and zero off-diagonal blocks at the base, local constant
rank forces the complementary derivative to vanish. A fixed-pivot
quadratic arc realizes the allowed off-diagonal directions. Extending
these statements to admissible-pattern transversality and a general
Strong Arnold comparison remains a separate problem.
[Checked statements](../../../lean/statements/incidence.md#hermitian-deformation-and-boundary-relations)

[Related mathematics and references](../comparisons.md#stability-and-elimination)

## What a local price buys

For [spatial gluing](https://github.com/barriecooper/computational-representation-theory/issues/248#issuecomment-7622642278), compatible families already carry matching interface data. Can independently chosen heterogeneous templates be refined and corrected to actual matching assignments with a bound on stored operations? Laurent degree prices a marked correction. The [staged repair identity](interface-defect.md#what-does-repair-cost) prices a squared norm with an injective cost map. Neither constructs a program at that price. The two-cut wire mismatch explains why agreement of observable values on the specified domain is insufficient.

[Dispatch](https://github.com/barriecooper/computational-representation-theory/issues/250#issuecomment-7623362550) needs only that agreement. [Shared tables and flattened scans](https://github.com/barriecooper/computational-representation-theory/issues/252#issuecomment-7628008383) charge particular implementations. Can one generate tests, evaluators, shared descriptions and blend weights uniformly from the instance and tolerance, and prove a separation against every single presentation under the same tariff? [Finite rational covers](observable-geometry-and-resources.md#finite-rational-pivot-covers) answer a restricted selection question. Input-dependent denominators change the comparison. A classical slit choice still needs an executable test.

For [precision-sensitive runs](https://github.com/barriecooper/computational-representation-theory/issues/254#issuecomment-7629100363), bound the cost of choosing a stable chart and tightening tolerances, including quotient growth, encoding, traces and bit operations. The dyadic lower bound depends on the protocol. Extend the finite-horizon affine and fork estimates to shared nonlinear runs with correlated errors and to cycles under explicit stability hypotheses. Local cancellation alone gives no uniform bound. Compare [fixed and varying observations](escape-loci.md#comparing-families-across-budgets) before passing to limits.

## Which repairs survive subdivision

The [pair and triple complex](https://github.com/barriecooper/computational-representation-theory/issues/256#issuecomment-7635137636) allows pointwise sections. The [restricted graph comparison](https://github.com/barriecooper/computational-representation-theory/issues/258#issuecomment-7637064729) instead evaluates admissible affine parameters and identifies the signed connecting class. The [same representative](#quadratic-energy-on-overlaps-and-graph-deformations) attains the weighted cycle infimum and minimizes quadratic energy for reciprocal-length conductances. The algebraic loop is distinct from a loop-free patch cover. For general restricted sections, construct restriction maps preserving admissibility through higher intersections and compare the resulting connecting classes. [Common sections](common-sections.md) illustrate the extra joint condition when gains are tied.

For positive lengths, [binary subdivision](#finite-dimensional-hodge-and-schur-comparisons) supplies weighted comparison maps. Do iterated unequal subdivisions admit uniformly bounded cochain inverses up to homotopy and preserve anchored support budgets? Energy control alone cannot bound support. Beyond the explicit cycle formula and finite-dimensional least squares, identify when the residual defines a quotient norm with attaining lifts. A stable numerical comparison needs uniform conditioning and an executable solver with charged arithmetic and precision. [Restriction with fixed observations](relative-hodge.md) need not cover changing stalks, outgoing maps or metrics. Comparison with cellular sheaves, actual Jacobian complexes and derived base change requires explicit maps in each case.

## Spectral limits and boundary reconstruction

The [coordinate calculations](https://github.com/barriecooper/computational-representation-theory/issues/260#issuecomment-7637786253) extend to [finite-dimensional Hodge representatives](https://github.com/barriecooper/computational-representation-theory/issues/262#issuecomment-7645530293) and [simultaneous constraints](https://github.com/barriecooper/computational-representation-theory/issues/264#issuecomment-7649406326). Deleting an edge changes the operator. Penalising differences gives a limiting relation with normal reactions. [Contraction](relative-hodge.md#two-transfers) copies states isometrically using summed masses and retains internal edges as zero rows. The mixed-component count there is a paper consequence. [Weak-edge repair](repair-budget.md#weak-edges-on-a-strong-graph) controls distance to a response ball. Repeated gain labels can preserve directions while changing prices. None of these comparisons determines all low eigenvalues with multiplicity or gives resolvent estimates for general penalties. The [orthonormal-frame prediction](relative-hodge.md#source-comparison-and-next-test) concerns emerging singular values. Positive incidence energies also lack the negative direction required by the graph invariant. Strong Arnold transversality remains separate.

Singular Schur elimination can give a unique boundary force while leaving several internal lifts. [Constrained reconstruction](observable-geometry-and-resources.md#constrained-elimination) carries the feasible domain and objective through stages. For overlapping networks, when do actual syntax maps induce the composed relation and a bounded lift in both directions? Specify when the effective operator extends to the whole boundary and charge the solver. Arbitrary local least-norm choices can lose the joint optimum. The [subdivision questions](#which-repairs-survive-subdivision) also apply to these networks.
