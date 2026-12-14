# Comparing the models behind the milestone

Read alongside the [mathematical synthesis](milestone.md). This is a bounded
claims audit for the proposed v0.2.0. A checked implication within CRT
establishes a connection for the stated definitions. Priority remains
unassessed. The linked source snapshots below were inspected. Other
bibliographic leads are comparisons from classical context, without
full-text verification here. Attempts to fetch arXiv PDFs returned HTTP 403.

## Multiplication and conditioning

Alder and Strassen, [*On the algorithmic complexity of associative algebras*](https://doi.org/10.1016/0304-3975%2881%2990070-0),
Theoretical Computer Science 15 (1981), 201–211, give the classical
$2\dim A-t(A)$ lower bound for nonscalar multiplications and divisions,
where $t(A)$ counts maximal two-sided ideals. Their model goes beyond
separated bilinear algorithms. CRT proves its bound directly for affine
product programs without division.
The truncated local algebra has one such ideal. Interpolation supplies the
matching bilinear algorithm. Compare Olli Niemitalo's
[companion algebra discussion and lower bound](https://github.com/OlliNiemitalo/kernel-rank-lean/blob/439b6a4eebaff21af25325666564820602cea814/paper/main.tex#L344-L380)
and [complex synthesis](https://github.com/OlliNiemitalo/kernel-rank-lean/blob/439b6a4eebaff21af25325666564820602cea814/KernelRankLean/MultiComplexRank.lean#L371-L389).
There the tensor factors separate arguments. An unrestricted CRT gate can
multiply two forms each mixing both arguments. The full result recovers a
classical number by a direct program lower bound. Projecting away pure
terms changes the answer. The reflected-pair optimum needs its own proof.

The classical border construction splits a multiple point into distinct
evaluations. The identity minor gives the matching flattening bound.
Compare Bürgisser, Clausen and Shokrollahi, *Algebraic Complexity Theory*,
Grundlehren 315 (1997). Keep track of the field, topology and observation
when comparing border rank. De Silva and Lim, *Tensor rank and the
ill-posedness of the best low-rank approximation problem*, SIAM J. Matrix
Anal. Appl. 30 (2008), 1084–1127, discuss nonattainment for real tensors.
Nonattainment alone gives no leading constant for complex slot budgets.

The pinned [Mathlib cyclic transform](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/ZMod.lean)
expresses inverse DFT by reversal and division by the order (`invDFT_apply'`).
This explains the interpolation weights after radial rescaling. Fast
evaluation counts and the conditioning of a chosen Vandermonde matrix
both leave open a lower bound over all programs. CRT's [sharp error and
rigidity](milestone.md#truncated-products-and-the-price-of-approximation)
compare raw slots even with affine feedback. Look for the same normalization
and universal subsequence conclusion in bounded-factor approximation work.

## Pencils and embedded algebras

Weierstrass elementary divisors for regular pencils explain the primary
kernel increments. See Gantmacher, *The Theory of Matrices*, vol. II,
chapter XII, on matrix pencils. CRT uses these classical invariants via
annihilators and primary decomposition. Its additional comparison is with
the closure of repeated **pairs** of eigenvalues at an actual mixed budget.
Classifying a single orbit under strict equivalence does not establish
the quotient and shear construction with moving spectrum.

Gerstenhaber, *On dominance and varieties of commuting matrices*, Annals of
Mathematics 73 (1961), 324–348, gives the commuting-pair benchmark.
Compare also Landsberg and Michałek, [*Abelian tensors*](https://doi.org/10.1016/j.matpur.2016.11.004), J. Math. Pures
Appl. 108 (2017), 333–371, for commuting spaces and tensor border rank.
Density results for commuting pairs do not enforce simultaneous scalar
planes with multiplicity two. Abstract smoothing asks for a degeneration
from a product of fields. [CRT's frame condition](milestone.md#what-the-entire-tuple-remembers)
keeps a specific representation on twice the algebra dimension. Compare
embedded reductions with prescribed multiplicities before inferring any
converse from smoothability.

## Purity and finite tests

The Stacks Project, [Algebra, lemma
universally-exact-split](https://github.com/stacks/stacks-project/blob/cc65210074bb683131f64e0961288688f7791920/algebra.tex#L19967-L19982),
splits a universally exact sequence with finitely presented **quotient**.
Purity tests injectivity after tensoring. For a principal quotient this
compares divisibility in a submodule and the ambient module. CRT instead
starts with an arbitrary map and finite complex **source**. It tests only
eigenvectors for bounded powers at source centers. [Terminal correction](milestone.md#when-lifting-in-the-target-detects-splitting)
gives a retraction, hence purity. The broader classical comparison to
check is pure-injectivity of finite-length modules and height criteria
for bounded primary groups, especially the reduction to the socle.
The two-term Tor computation itself is standard homological algebra.

## Stability and elimination

Arnold, Falk and Winther, *Finite element exterior calculus: from Hodge
theory to numerical stability*, Bull. AMS 47 (2010), 281–354,
[arXiv:0906.4325](https://arxiv.org/abs/0906.4325), relate stable
discretization to bounded cochain projections. Orthogonal decomposition
and least energy are classical. CRT connects actual restricted sections
to the finite complex and tracks specific subdivision norms. A finite
isomorphism on cohomology implies no mesh-independent stability constant.

Dörfler and Bullo, *Kron Reduction of Graphs with Applications to Electrical
Networks*, IEEE Trans. Circuits Syst. I 60 (2013), 150–163,
[arXiv:1102.2950](https://arxiv.org/abs/1102.2950), provide the network
Schur benchmark. The pinned [Mathlib block factorization](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/SchurComplement.lean)
`fromBlocks_eq_of_invertible₁₁` uses an invertible pivot.
[CRT's constrained comparison](milestone.md#singular-constraints-and-forces)
retains a relation, kernel ambiguity and reactions. Compare generalized
Schur complements and convergence of linear relations before assigning
any originality to the singular construction.

[Provenance](../contributing/source-provenance.md) and the
[research notebook](../research/notebook/README.md) preserve the distinction
between sources, AI-assisted development, informal reasoning and checked
declarations. The [predictions](milestone.md#predictions-to-test-next)
remain open.
