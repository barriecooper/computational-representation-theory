# Evidence index

To check a result, match the mathematical claim to a declaration, the declaration to a revision and the revision to its verification. A replay can test a proposed witness without ruling out a cheaper one.

For example, **can two gates compute the eighth power?** The [joint statement](../../lean/CRT/Analytic/MEL/Results/PowerEight.lean#L68) distinguishes local from global computation. The [verification record](#connected-intrinsic-circuit-gap) identifies the circuit class, the checked commit and how to reproduce it. For a calculation with two different kinds of evidence, compare the [Boolean circuit replay and minimality theorem](#boolean-costs).

[Find the evidence](#find-the-evidence) · [Which revision?](#which-revision-was-checked) · [Reproduce a sensor decision](#reproduce-the-sensor-decisions) · [Verification commands](../../lean/README.md#reproduce-the-verification) · [Moved pages](../README.md#documentation-path-migration)

## Claim dependencies

Certified theorems are recorded at their reviewed Lean scope and exact-head verification. Certified implications retain their named external premises. Those premises need independent justification. Paper arguments and partial formalisation are research evidence, with outstanding certification obligations recorded explicitly. [Researcher decision](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7438104768)

The [thematic statement references](../../lean/README.md) are the current declaration map. The sections below retain reviews, sources and the scope of individual investigations. The [earlier claim table](https://github.com/barriecooper/computational-representation-theory/blob/1bf2363a34ed8c1101c9b4eb9e980af6cf5ccfff/docs/evidence.md#claim-dependencies) preserves the original detailed dependency comparisons, including upstream pointed lifts, arithmetic fragments and prose status at that checkpoint.

## Find the evidence

- **Observation and controls** — [wire quotients](#wire-quotients), [grounded recovery](#grounded-recovery), [heat schedules](#heat-schedules), [moving dependencies](#moving-dependencies), [sensor decisions](#reproduce-the-sensor-decisions), [Boolean costs](#boolean-costs), [replay commands](#further-checks-on-working-results) and [recovery from arbitrary nodes](#arbitrary-node-recovery).
- **Product programs and modules** — [sequential weights](#sequential-weights-and-derived-specialization), [sharp height](#sharp-sequential-height-and-finite-jets), [regular pencils](#regular-pencils-and-sharp-approximation), [intrinsic jets](#intrinsic-jets-and-optimal-programs) and [generated algebras and reflection](#generated-algebras-and-lift-reflection).
- **Local solutions** — [analytic cost](#connected-intrinsic-circuit-gap), [overlap](#higher-overlap-descent-and-cycle-repair), [penalties](#hodge-elimination-and-penalty-relations), [feedback](#feedback-and-finite-dynamics) and [dispatch](#computational-atlases-and-charged-dispatch).
- **Execution** — [Boolean interfaces](#bounded-interface-sat-and-semantic-summaries), [observer erasure](#observer-directed-erasure) and [machine foundations](#machine-foundation-assessment).
- **Scope and history** — [claim dependencies](#claim-dependencies), [conditional results](#conditional-and-exploratory-material), [source provenance](../contributing/source-provenance.md) and [moved pages](../README.md#documentation-path-migration).
- **Transformations** — [implicit presentations](#regular-implicit-differential-presentations), [ordered lifts](#ordered-block-polynomial-lifts), [reciprocal reconstruction](#reciprocal-partition-scope) and [specialisation](#polynomial-specialization-controls).

### Evidence for individual comparisons

- [Signed rows of ordered substitutions](2026-12-17-port-rows.md) records the tree criterion, shared-pair separation and recovered probe comparison.
- [Counting summands](2026-12-17-summands.md) traces the composition rank, actual diamond comparison and ordered repair theorem.
- [#386](https://github.com/barriecooper/computational-representation-theory/issues/386) checks the [tied scalar](../mathematics/incidence/common-sections.md#the-tied-scalar) and [diagonal comparison](../mathematics/boolean-sat/quadratic-sharing.md#which-discrepancies-occur-on-the-diagonal) in Lean. The shear, inconsistent triple and independent axes delimit the quantifiers.
- [Common sections](../mathematics/incidence/common-sections.md) compares the [prediction](https://github.com/barriecooper/computational-representation-theory/issues/320#issuecomment-7785998939) with [checked results](../../lean/statements/incidence.md#common-sections) on free and tied gains before and after elimination. The presented-algebra classification is a paper argument.
- [Interface defects and analytic transfer](2026-12-16-interface-defect.md) traces exactness, symmetry and weighted repair to the checked comparisons.
- [Forest jets and replay](2026-12-16-forest-jets.md) records the two-product classification, simulation certificates and measured shortest-plan search.
- [Semantic descent and replay](2026-12-16-semantic-descent.md) records the checked comparisons and their scope.
- [Operand incidence](../mathematics/incidence/operand-incidence.md) covers checked renaming, forest descent, schedule optimization, graph compression and residual tangents. [Schedule measurements](operand-schedules.md) give a reproducible interpreter probe.
- [Chronological defect](../mathematics/boolean-sat/chronological-defect.md) separates the Lean budget and feedback theorems, paper cubic and quartic reductions, and targeted controls including a [chronological obstruction to a common anchor](../mathematics/boolean-sat/chronological-defect.md#a-chronological-obstruction-to-the-local-criterion).
- [Observer documentation pilot](2026-12-14-observer-docs.md) compares generated reference with manually maintained statements.

## Which revision was checked?

Match the tag in [GitHub Releases](https://github.com/barriecooper/computational-representation-theory/releases) to the source you used. The preparation notes for [v0.2.0](2026-12-14-release-preparation.md#review-history) and [v0.3.0](2026-12-17-release-preparation.md) describe candidate checks. The links below identify the published revisions and their verification.

- [v0.3.0](https://github.com/barriecooper/computational-representation-theory/releases/tag/v0.3.0) · [Source `207d45cd973f179e93af8b7d27f4ea62c80fa0f1`](https://github.com/barriecooper/computational-representation-theory/tree/207d45cd973f179e93af8b7d27f4ea62c80fa0f1) · [Qualification](https://github.com/barriecooper/computational-representation-theory/issues/343#issuecomment-7825217295) · [Publication and verification](https://github.com/barriecooper/computational-representation-theory/issues/343#issuecomment-7825229331)
- [v0.2.0](https://github.com/barriecooper/computational-representation-theory/releases/tag/v0.2.0) · [Source `db9f8f21bd62a3942136aaa361e4d5748a0ae25b`](https://github.com/barriecooper/computational-representation-theory/tree/db9f8f21bd62a3942136aaa361e4d5748a0ae25b) · [Version notes](../releases/v0.2.0.md) · [Verification](https://github.com/barriecooper/computational-representation-theory/issues/293#issuecomment-7703114825)
- [v0.1.0](https://github.com/barriecooper/computational-representation-theory/releases/tag/v0.1.0) · [Source `d3b6a809ead184fd9f94f0b5578d6c726d546cdc`](https://github.com/barriecooper/computational-representation-theory/tree/d3b6a809ead184fd9f94f0b5578d6c726d546cdc) · [Verification on the identical reviewed tree](https://github.com/barriecooper/computational-representation-theory/actions/runs/48372284388) (merge run timed out)

### Later commits

Each assessment applies only to the linked revision.

- [`0265a17`](https://github.com/barriecooper/computational-representation-theory/tree/0265a17267cf6c2e5e7ffa4a178d64dfe41e5b04) · [Build, audit and discovery](https://github.com/barriecooper/computational-representation-theory/issues/497#issuecomment-8264620489) · [Independent review](https://github.com/barriecooper/computational-representation-theory/issues/497#issuecomment-8264777432). Desktop Preview covered seven pages. The live reference served a different revision during that review.
- [`8c09ca4`](https://github.com/barriecooper/computational-representation-theory/tree/8c09ca4a3c49880783de422fb28cbf0f9a7c8e25) · [Verification and reader tests](https://github.com/barriecooper/computational-representation-theory/issues/494#issuecomment-8255514916) · [Independent review](https://github.com/barriecooper/computational-representation-theory/issues/494#issuecomment-8255754698). The hosted checks and deployment passed. Desktop GitHub Preview rendered the 4,800 expressions in the ten files reviewed. This does not establish phone layout or reader comprehension.
- [`fe44e2b`](https://github.com/barriecooper/computational-representation-theory/tree/fe44e2b94efa65e8e2291a2010d3eba9ed34f4fc) · [Assessment](https://github.com/barriecooper/computational-representation-theory/issues/491#issuecomment-8249183630) · [Review](https://github.com/barriecooper/computational-representation-theory/issues/491#issuecomment-8249285959). The build passed but [desktop Preview lost mathematics](https://github.com/barriecooper/computational-representation-theory/issues/244#issuecomment-8248918489). The later [guide split and search repairs](https://github.com/barriecooper/computational-representation-theory/pull/493#issuecomment-8255103220) address this revision’s reading problems.
- [`1c846a0`](https://github.com/barriecooper/computational-representation-theory/tree/1c846a08371e38146ad7cac9d15c0948d1138b40) · [Discovery and notation corrections](https://github.com/barriecooper/computational-representation-theory/issues/472#issuecomment-8215674820) after both sensor decisions · [Qualification](https://github.com/barriecooper/computational-representation-theory/issues/474#issuecomment-8216846547) · [acceptance](https://github.com/barriecooper/computational-representation-theory/issues/474#issuecomment-8216929618). Local checks passed. Hosted reference and deployment succeeded, but the merge Lean run was cancelled before the audit. The successful PR run was on another commit.
- [`9d8bd10`](https://github.com/barriecooper/computational-representation-theory/tree/9d8bd10535f5c427f92a885141c81e8efe1e5175) · Before either sensor decision · [Release assessment at the #465 merge](2026-12-29-release-assessment.md) · [Reader tests](2026-12-29-release-discovery.md) · [Verification and consumer replay](2026-12-29-release-verification.md)

## Integrated verification baseline

The [accepted PR #204 head](https://github.com/barriecooper/computational-representation-theory/commit/df983d80929cb4a3db198569dc82307da8c86933), integrated in [main revision d4983caa](https://github.com/barriecooper/computational-representation-theory/commit/d4983caa537846819ef8a4218e498a5d65a1324e), includes the five mathematical topics indexed here. Its [Lean verification run](https://github.com/barriecooper/computational-representation-theory/actions/runs/48007990558) is a receipt for that exact PR head. Use the topical records for individual claims and the [Lean guide](../../lean/README.md#use-a-module-from-another-lean-project) for same-pin downstream use.

## Mesh access

[Guide and client](../mathematics/incidence/mesh-access.md) · [Statements](../../lean/statements/incidence.md#access-and-recovery) · [Predictions](https://github.com/barriecooper/computational-representation-theory/issues/509#issuecomment-8284753015) · [Verification record](https://github.com/barriecooper/computational-representation-theory/issues/509)

Run `python3 -B docs/mathematics/incidence/mesh-check.py`. The [independent replay](../mathematics/incidence/mesh-check.py) builds adjacency and uses breadth-first distances. At level four the two extreme columns are seven steps apart. Check a parent estimate with fractions, the single-layer seam and radial depth ten. At request (8,3) the four bits 1101 in transmission order open (6,3), the sample at (7,3) incurs error one and work is 33. At (10,3) the final port needs sixteen scan comparisons. Dropping the high bit opens (3,3), beyond the combined radius.

These cases test mechanisms. The Lean bounds quantify over placements and deterministic readers. The packet cost concerns a specified program. Smooth lengths, physical embedding and the hardware model are separate arguments.

## Moving dependencies

[Which frame?](../mathematics/incidence/moving-frame.md) · [Statements and client](../../lean/statements/incidence.md#moving-dependencies) · [Exact replay](../mathematics/incidence/frame-check.py)

Run `python3 -B docs/mathematics/incidence/frame-check.py` from the root. At sides one and four form every nonempty product of subsets of the two axes in either frame up to capacity, including gaps. Decode to actual sites. Its local cost is one plus the number of destinations with no predecessor inside. That number is independent of the other owners. Every partition has exactly one next fibre covering the first uncovered site. Removing it gives the same subproblem on the remainder. Memoise by remaining mask, retaining the least price and a witness for **each exact volume**. Renaming labels is immaterial and dropping idle ones only lowers price.

At side four there are 280 oriented candidates and 5,640 visited masks. At caps 0–7 the minimum is 16, at 8–10 it is 15, at 11–13 it is 14 and at 14, 15 and 16 it is 13, 12 and 11 respectively. At side one both orientations cost 2. Replay the winning histories with distinct boundary inputs and varying tags. A periodic read at the seam fails.

The remaining tests sweep 44 slabs and 8,780 caps for k from 1 to 8. They compare two incremental scans to direct addresses, the exact entry count to a forward execution, both paid decisions and the dyadic ratio using rational arithmetic. Only the two small sides use exhaustive optimisation. Lean proves the general inequalities, complete transfer, first-hit charges, modular steps, row tally comparison and neighbour cutoff. The exact slab count, streaming implementation costs, physical interpretation and small search are separate arguments or controls.

## Grounded recovery

[Placement and two shared vertices](../mathematics/incidence/grounded-recovery.md) · [Statements](../../lean/statements/incidence.md#where-to-install-a-sensor) · [Predictions](https://github.com/barriecooper/computational-representation-theory/issues/501#issuecomment-8276001762) · [Proof and verification record](https://github.com/barriecooper/computational-representation-theory/issues/501)

Run `python3 -B docs/mathematics/incidence/pin-check.py` from the root. The [rational solver](../mathematics/incidence/pin-check.py) injects unit current on the unreduced graph. It checks current balance, energy, actual first-hit traces on a sample field, the twelve prices, 30 transported query comparisons, changed tariffs, both separator choices and an ambient probe. For paths of one to five edges of lengths 1 or 3, all 516 combinations of ordered lengths, read limits and installation counts compare an optimal reconstructed placement with exhaustive search.

Lean proves the all-reader bounds, path recurrence, trace under subdivision and joint-interface decision. The electrical interpretation, bottleneck algorithm analysis, restricted total-work comparison and changing the ambient probe or address prices are paper arguments with finite controls. The solver enumerates fixed read sets. The zero-execution proof justifies that reduction. These guarantees concern worst-case fields, independently of the probability model below.

## Route comparisons

[Transport and repair](../mathematics/incidence/transport.md) · [Statements](../../lean/statements/incidence.md#path-independent-messages) · [Verification record](https://github.com/barriecooper/computational-representation-theory/issues/507)

Run `python3 -B docs/mathematics/incidence/transport-check.py` from the root. The [independent control](../mathematics/incidence/transport-check.py) executes both branches over the two-element field. Check the first trace at 16 for input (1,0), then replace both reads and comparison by a joint test to reach 11. A separate two-block calculation compares three visible channels with six full-state channels across three independently charged copies. Cheap parallel arrows exhibit the limit of pricing just the fundamental loops.

The [Lean client](../../lean/CRT/Examples/Feedback/TransportSquare.lean) builds actual walks. Its threshold holds over every field. The universal exclusion of cheaper experiments uses the priced kernel theorem. The joint-test alternative and two-block example are separate deductions.

## Heat schedules

[Why elimination can fail](../mathematics/incidence/heat-atlas.md) · [Statements](../../lean/statements/incidence.md#heat-on-variable-meshes) · [Checked sources](https://github.com/barriecooper/computational-representation-theory/tree/cb9202c7ef2b67e41e21616997b8496b1f3e2bb0/lean/CRT/Algebraic/Observation) · [Verification record](https://github.com/barriecooper/computational-representation-theory/issues/503)

Run `python3 -B docs/mathematics/incidence/heat-check.py` from the root. The [rational replay](../mathematics/incidence/heat-check.py) assembles edge fluxes independently of the two-mode stencil. It tests equality and failure of the order bound, hidden pulses, a harmonic input, a reflected mesh, changed masses and six perturbed updates. On four symmetric meshes the measured worst errors on the nine mode samples agree with the sharp formula. The common and best split invoices are 154 and 158, 220 and 220, then 187 and 171.

The uniform result uses Lean proofs over real initial data and a specified four-step reference. The chart tariff prices the selected evaluation and setup. The operation log checks the interpretation on examples. It supplies no bound on machine arithmetic or continuum error.

## Wire quotients

[General argument and checked client](../mathematics/incidence/wire-quotients.md) · [Lean statements](../../lean/statements/incidence.md#wire-quotients) · [Commission and verification](https://github.com/barriecooper/computational-representation-theory/issues/515)

Run `python3 -B docs/mathematics/incidence/wire-check.py` from the root. The [independent binary replay](../mathematics/incidence/wire-check.py) evaluates the two quadratic tables on 64 states and forms polar values by differences. The first radical has sizes one at parameter one and four at zero. Intersecting with the twist leaves two states at zero. Using coefficient pairs modulo the square of the parameter, the same first x probe detects all 64 corrections to the first y state. A separate linear test admits two repairs. The infinitesimal has no inverse.

In the split plane, the replay checks all eight installation plans against actual transcripts. The three nonzero binary states cost 2, 3 and 2 individually to expose. The minimum joint cost is 5. Dropping the second coordinate from the cheapest basis hides the second pin. These controls test the interpretation. The general bounds and diagram closure are proved in Lean.

## Causal refinement

[Guide and client](../mathematics/incidence/causal-refinement.md) · [Statements](../../lean/statements/incidence.md#causal-refinement) · [Initial predictions](https://github.com/barriecooper/computational-representation-theory/issues/513#issuecomment-8306761323) · [Verification record](https://github.com/barriecooper/computational-representation-theory/issues/513)

Run `python3 -B docs/mathematics/incidence/flag-check.py`. The [rational replay](../mathematics/incidence/flag-check.py) normalises the odds on each flag history, executes selected readers over signs and two-bit tapes, charges only visited instructions and compares ordered logs after removing the extra flag. At odds one to three the direct score is 115/32 and the calibrated blind score 467/128. The unpriced split is 9/256 plus 12/256. At fair flips the asymmetric score is 961/256 and the lazy lottery costs 963/256. The replay checks the endpoints of the sufficient interval too.

The rare-cell control uses masses 2⁻⁴, 2⁻⁴⁰ and 2⁻¹²⁰. Conditioning on a particular fair draw halves the mass of each event. In every case the posterior changes by one while total variation is half the original rare mass. These are controls on chosen paths and laws. The all-reader bounds, sharp blind prices at the two laws and interval comparison use the Lean proofs.

## Paid randomness

[Why the start matters](../mathematics/incidence/fair-bits.md) · [Lean statements](../../lean/statements/incidence.md#paid-randomness) · [Verification record](https://github.com/barriecooper/computational-representation-theory/issues/511)

Run `python3 -B docs/mathematics/incidence/fair-bits-check.py`. The [exact replay](../mathematics/incidence/fair-bits-check.py) keeps the error query. An unread target sign splits the mass equally. After querying the error, its branch factor scales every future bill and gain. Before completion zero is the best code, afterwards a full sign is exact. Remove known addresses, retain nondominated pairs at every cell and combine two copies at each extra bit. Discarding a more expensive pair with no higher gain is safe under addition. The eight-tape upper spending limit is safe throughout because all charges are nonnegative.

| Disagreement odds | Noisy gain | No bits | One bit | Two bits | Three bits |
| --- | --- | --- | --- | --- | --- |
| 5/11 | 1/8 | 0 | 15/256 | 1/8 | 143/1024 |
| 7/17 | 1/6 | 0 | 49/768 | 1/8 | 433/3072 |

These are rational program results. Lean proves the finite threshold test and purchase decisions. The simple three-bit witness gives 17/128, strictly below both three-bit entries. Separate trace checks execute that gate and truncate the lazy sampler at 0, 3, 8 and 12. At 12 the acceptance probability is 341/2048 and mean draw count 4095/2048. The extension from finite limits to arbitrary almost surely terminating controllers is a paper argument.

## Reproduce the sensor decisions

Run these independent exact controls from the repository root. Follow each statement link for a Lean example at the project pins. Both compare purchases made before observing six fair independent signs, with squared loss and a five-unit budget. The coarse product sign is supplied upstream. Metered estimates are restricted to 0, ±½ and ±1. The parameter q gives the odds of a sign error.

- **Worst path.** [Quarter-error comparison](../mathematics/incidence/conditional-risk.md) · [Statements and reader](../../lean/statements/incidence.md#conditional-risk-and-sensor-choice) · [#468 review](https://github.com/barriecooper/computational-representation-theory/pull/468#issuecomment-8203273940) · [Acceptance](https://github.com/barriecooper/computational-representation-theory/issues/467#issuecomment-8203385500). Use `import CRT.Algebraic.Observation.SensorRecoding` and run `python3 -B docs/mathematics/incidence/sensor-check.py`. Check `Incidence.Transcript.Parity.reversal` with free decoding and then with a unit charge for emission and another for every query on the longest path.
- **Expected reads.** [Changing the law](../mathematics/incidence/stopped-risk.md) · [Statements and reader](../../lean/statements/incidence.md#stopped-innovations-and-expected-reads) · [#471 review](https://github.com/barriecooper/computational-representation-theory/pull/471#issuecomment-8204042846) · [Acceptance](https://github.com/barriecooper/computational-representation-theory/issues/469#issuecomment-8204717629). Use `import CRT.Algebraic.Observation.TiltDecision` and run `python3 -B docs/mathematics/incidence/stopping-check.py`. Compare `Incidence.Transcript.Parity.Tilt.switch` at relative disagreement weight 7/17 (both single purchases optimal with a free independent lottery) with `Tilt.withoutSeed` at 5/11 (only noisy wins with a fixed tree). Lean checks the finite stopping and risk results. The entropy minimisation argument is prose.

## Boolean costs

**Two six-input examples.** [Yuki Obuchi’s earlier result](../mathematics/boolean-sat/quadratic-sharing.md#do-quadratic-outputs-always-admit-an-optimal-one-layer-circuit) and CRT’s distinct map have five quadratic Boolean outputs. With free XOR the minimum is six shared binary ANDs unrestricted and seven in one layer.

* **Replay.** Run `python3 -B docs/mathematics/boolean-sat/circuit-check.py` at the repository root. The [script](../mathematics/boolean-sat/circuit-check.py) checks the two CRT listings on all 64 assignments. Among 31 nonzero polar combinations, ranks 2, 4 and 6 occur 3, 20 and 8 times for CRT and 3, 16 and 12 times for the [transcribed supports](https://github.com/barriecooper/computational-representation-theory/issues/423#issuecomment-8121026317). The [affine obstruction](../mathematics/boolean-sat/quadratic-sharing.md#comparing-the-two-examples) is a paper deduction.
* **Optimality.** At [the reviewed revision](https://github.com/barriecooper/computational-representation-theory/tree/f5c84c84d70927559955c16bbe663086fabb1d8a), use the [pinned verification procedure](https://github.com/barriecooper/computational-representation-theory/blob/f5c84c84d70927559955c16bbe663086fabb1d8a/lean/README.md#reproduce-the-verification), import `CRT.Boolean.Quadratic.CircuitGap` and check [`Incidence.BooleanQuadratic.XAG.circuit_gap`](../../lean/CRT/Boolean/Quadratic/CircuitGap.lean#L17). The [two least counts](https://github.com/barriecooper/computational-representation-theory/blob/f5c84c84d70927559955c16bbe663086fabb1d8a/lean/CRT/Boolean/Quadratic/CircuitGap.lean#L17-L19) include attainment and universal lower bounds for CRT’s map. [Verification and acceptance](https://github.com/barriecooper/computational-representation-theory/issues/423#issuecomment-8121652897). This theorem does not certify the external development, the rank comparison or equality for pairs.

[Cubic pencils](../mathematics/boolean-sat/quadratic-sharing.md#how-much-does-a-cubic-pencil-cost) · [Lean proof map](../../lean/statements/boolean-sat.md#cubic-pencils-on-binary-pins) · Run `python3 -B docs/mathematics/boolean-sat/cubic-check.py` for [block and geometry checks](../mathematics/boolean-sat/cubic-check.py). Test all 64 single and 4,096 paired inputs, then classify the common isotropic spaces among 2,825 subspaces. Geometric equality is attainable. [Simultaneous restrictions](../mathematics/boolean-sat/quadratic-sharing.md#why-two-cubic-columns-need-nine-ands) prove the exact ordered minimum nine on twelve pins in Lean. The replay compares 64 indexed extension cases and both radical calculations on all 81 slices of a counterexample grid. The exact unrestricted 24-pin cost remains between 16 and 18.

[Three ANDs per column](../mathematics/boolean-sat/quadratic-sharing.md#can-nonlinear-sharing-beat-three-ands-per-column) · [Lean proof map](../../lean/statements/boolean-sat.md#the-exact-column-price) · Run `python3 -B docs/mathematics/boolean-sat/pencil-check.py` for [binary controls](../mathematics/boolean-sat/pencil-check.py). Replay 4,096 and 65,536 rows of the three- and four-column witnesses, 20,160 dependent row lists and all 67 subspaces on four bits. Lean gives the lower bound for every ordered realization.

[Pair controls](../mathematics/boolean-sat/quadratic-sharing.md#when-can-a-pair-save-a-product) check block sums, complements, a strict perimeter bound and the [hyperplane obstruction](../mathematics/boolean-sat/pair-check.py).

## Further checks on working results

[Fixed-pin guard](../mathematics/incidence/near-silent-directions.md#can-redesign-replace-tighter-calibration) · [Lean results and reader](../../lean/statements/incidence.md#pricing-the-entire-cone) · Run `python3 -B docs/mathematics/incidence/guard-check.py` with SymPy for the five intervals, opposite phases, boundary controls and rational damage enclosure. Add `--search` with NumPy and SciPy for five local rival searches and the sensor prediction check.

[Near-silent directions](../mathematics/incidence/near-silent-directions.md#which-near-silent-directions-are-safe) · [Proof map and reader](../../lean/statements/incidence.md#near-silent-directions) · Run `python3 -B docs/mathematics/incidence/quiet-check.py` with SymPy and NumPy. Exact controls check the sharp field error, low band, reduced dimension and nonnormal return. Seed 454 tests 72 complex banks and two noisy 397-reading surveys numerically.

[Variational prices](../mathematics/incidence/monitor-coupling.md#when-does-an-optimal-coupling-buy-a-program) · [Proof boundaries and examples](../../lean/statements/incidence.md#variational-prices) · Run `python3 -B docs/mathematics/incidence/variational-check.py` with SymPy and NumPy. Exact controls cover 1,074 indexed partial matchings, 24 tied graphs, transpose and averaging failures, monitor energies and six fixed-wire upgrades. The 48 seeded complex banks use numerical singular values.

[Independent response caps](../mathematics/incidence/monitor-coupling.md#where-does-instability-go-when-we-save-products) · [Proof boundaries](../../lean/statements/incidence.md#independent-response-caps) · Run `python3 -B docs/mathematics/incidence/redistribution.py`. Compare 138,864 matchings, nine identity prices and 42 signed prefix witnesses. The finite experiment reuses nine reference readings and checks 71 readings per candidate, with noise, clipping and aliasing controls. The ranking checks use fractions and the phase checks use floating point.

[Stable sharing](../mathematics/incidence/observer-sharing.md#how-much-leakage-can-sharing-tolerate) · Run `python3 -B docs/mathematics/incidence/stable-sharing.py` for [512 gluing checks and 315 scaled tables](../mathematics/incidence/stable-sharing.py). See the [proof map](../../lean/statements/incidence.md#stable-sharing) for formal scope.

[Overlap budgets](../mathematics/incidence/observer-sharing.md#what-must-cross-an-overlap) · Run `python3 docs/mathematics/incidence/overlap.py` for the [exact rank and cycle checks](../mathematics/incidence/overlap.py). The [proof map](../../lean/statements/incidence.md#overlap-budgets) links fixed transport to the subsequent checked synthesis.

[Filtered changes](../mathematics/incidence/observer-sharing.md#which-local-observers-can-share-one-program) · Run `python3 docs/mathematics/incidence/observer-sharing.py` for the [rank and parity controls](../mathematics/incidence/observer-sharing.py). [Proof boundaries](../../lean/statements/incidence.md#filtered-observer-changes) distinguish the Lean budget tests from the orthogonality certificate and its paper extension.

[Observer changes](../mathematics/incidence/observer-sharing.md#what-does-changing-the-observer-cost) · Run `python3 docs/mathematics/incidence/observer-check.py`. The [exact controls](../mathematics/incidence/observer-check.py) check 125 symmetric normal differences on a two-dimensional source and four power chains, including tangent noise and collisions. The [proof map](../../lean/statements/incidence.md#changing-the-observer) separates finite controls from all-program and all-estimator bounds.

### Further incidence controls

[Arbitrary node recovery](#arbitrary-node-recovery) checks both tails, opposite products, adaptive replay and an asymmetric improvement.

[Noisy Fourier design](#noisy-fourier-design) compares the slot floor, stationary point and crossing.

[Equivariant experiments](../mathematics/incidence/probe-recovery.md#can-symmetry-replace-a-reverse-step) · Run `python3 docs/mathematics/incidence/phase-check.py` for [exact cubic-root arithmetic](../mathematics/incidence/phase-check.py), shared adverse hypotheses and placement controls. [Lean coverage](../../lean/statements/incidence.md#equivariant-jet-experiments) includes arbitrary decoders and the uniform odd-budget gap.

[Robust observation prices](../mathematics/incidence/probe-recovery.md#what-does-robust-recovery-cost) · [Lean checks and executable example](../../lean/statements/incidence.md#robust-observation-prices) · Run `python3 docs/mathematics/incidence/robust-check.py` with Python 3.10+ for exact marked spectra, price and noise controls.

[Planning payoff](../mathematics/incidence/feedback.md#when-does-tree-selection-pay-for-itself) · Run `python3 docs/mathematics/incidence/payoff-check.py docs/mathematics/incidence/payoff.csv` for the retained native measurements. The guide includes quick and full reproduction commands.

[Optimal tree budgets](../mathematics/incidence/feedback.md#which-sufficient-tree-has-the-cheapest-pair-budget) · Build ScanGap and Replan, then run `python3 docs/mathematics/incidence/plan-check.py` from the repository root with Python 3.10+ for exhaustive tree and purchase comparisons.

[Ear recognition and purchases](../mathematics/incidence/feedback.md#can-the-base-runner-find-its-own-tree) · Build PathPurchase and RingRefusal then run `python3 docs/mathematics/incidence/ear-check.py` with Python 3.10+ for exhaustive four-label tree comparisons and concrete price checks.

[Fibre cuts and shared-stop width](../mathematics/incidence/feedback.md#which-overlap-tests-can-we-drop) · After building StopWidth run `python docs/mathematics/incidence/support-check.py` to check the graph prediction and 256 purchases.

[Ring purchases](../mathematics/incidence/feedback.md#what-if-the-roots-overlap-in-a-cycle) · Build RingParity then run `python3 docs/mathematics/incidence/ring-check.py` with Python 3.10+ for 992 comparisons and local loop checks.

[Join solver](../mathematics/incidence/feedback.md#how-do-we-buy-one-coherent-section) · After building JoinControls and Separator run `python docs/mathematics/incidence/join-check.py` to compare both Lean traversals with enumeration.

[Curvature price](../mathematics/incidence/witness-coefficient-tangents.md#what-does-unknown-curvature-cost) · Run `node docs/mathematics/incidence/curvature.js` for the [rational checks](../mathematics/incidence/curvature.js). [Lean](../../lean/statements/incidence.md#finite-network-design) covers the exact endpoint prices and sufficient cap intervals. The intermediate rule uses a paper argument with a rational switch bracket.

[Integer design](../mathematics/incidence/witness-coefficient-tangents.md#when-should-the-sample-locations-move) · Run `node docs/mathematics/incidence/integer-step.js`. The [rational controls](../mathematics/incidence/integer-step.js) test all seven old counts, the moved row, two threshold envelopes, divisibility, non-nearest winners, clipping and zero noise. [Lean](../../lean/statements/incidence.md#finite-network-design) independently proves strict gain and the six-query global optimum. General envelope transfer and rounding rates are paper arguments.

[Bounded slot controls](../mathematics/incidence/witness-coefficient-tangents.md#what-if-the-moving-slots-are-bounded) · Run `node docs/mathematics/incidence/bounded-step.js`. The [exact replay](../mathematics/incidence/bounded-step.js) measures coefficients in units of the joint radius divided by the square root of the reading count at unit horizon. Former and threshold cases give 2, fixed affine slots 1/4, binding linear drift 8/9 and binding intercept 200/121. With the same joint displacement ceiling the last two protocols give 1/4 signed and 3/8 forward. The replay uses a common tuple per hypothesis, tests compensation away from the observation line and compares squared decoder noise support with the remaining error allowance. The rational controls do not prove the continuum optimization or verify Lean.

[Eight-reading decision](../mathematics/incidence/witness-coefficient-tangents.md#how-far-should-the-network-move) · Run `python docs/mathematics/incidence/finite-step.py` with SymPy 1.14.

[Conditioning and noise](../mathematics/incidence/probe-recovery.md#which-full-rank-measurement-survives-noise) · Run `python docs/mathematics/incidence/conditioning-check.py` to replay all twelve rows and both stencil distances.

[Whole-orbit tariffs](../mathematics/incidence/probe-recovery.md#buying-whole-orbits) · Run `python3 docs/mathematics/incidence/tariff-check.py` for exact rank, duplicate, tie and shared-price controls.

[Repeated standard copies](../mathematics/incidence/probe-recovery.md#when-two-free-orbits-see-the-same-directions) · Run `python3 docs/mathematics/incidence/plane-check.py` for exact rational ranks of thirteen designs including a complex isotropic seed.

[Six-point observation comparison](../mathematics/incidence/probe-recovery.md#choosing-six-measurements-by-character) · Run `python docs/mathematics/incidence/cubic-check.py` for independent integer minors. [Issue #393](https://github.com/barriecooper/computational-representation-theory/issues/393) records the corrected prediction and verification checkpoints.

[Relative Hodge comparison](2026-12-17-relative-hodge.md) records the restriction, deformation and transfer checkpoints for #322.

## Arbitrary node recovery

[Mathematical guide](../mathematics/incidence/regular-pencils.md#can-other-nodes-beat-the-fourier-grid) · [Proof map and reproduction](../../lean/statements/incidence.md#arbitrary-node-recovery)

Run `python3 docs/mathematics/incidence/node-check.py` without optimisation (tested with Python 3, SymPy 1.14 and mpmath 1.3). The [script](../mathematics/incidence/node-check.py) builds Lagrange polynomials directly. It checks exact low reproduction, independent phase witnesses per row and a nonzero product readout. Both signs give zero transcripts under a rule that switches to the origin after any nonzero prefix. A separate 85-digit root split evaluates two factors at every scheduled point and checks cancellation within 1e-65. Numerical residuals are observations, not interval certificates. Exact arithmetic drives the branching decision.

- At unit tail and sample cap 1/100, nodes 1 and 9999/10000 give slope loss 201.9999. Exact repetition hides arbitrarily scaled linear polynomials. The near collision illustrates inverse amplification.
- The corrected 1,i slope at quarter noise is 5√2/4. At 3/5 and −2/5 the box row prices at noise 1/100 are 1/4 and 11/50, against 13/50 and 1/50 at the symmetric floor. Lean certifies the strict budget comparison.
- At 1, i and (3+4i)/5 both slope tails contribute, with moduli √145/5 and 24/5. The slope noise term changes from 3/50 to √2/40 when the same numeric cap is a total Euclidean radius. The square at total radius 1/50 agrees with its box at 1/100. The mixed list 0, 1/2, −i checks a zero node and unequal radii.

## Noisy Fourier design

[Mathematical argument](../mathematics/incidence/regular-pencils.md#which-fourier-radius-survives-noise) · [Lean statements and reproduction](../../lean/statements/incidence.md#noisy-fourier-design)

Run `python3 docs/mathematics/incidence/radius-check.py` from the root without optimisation. With tail bound one, 200 rational bisections per polynomial put each optimal loss in an interval of width less than 4e-60. Values below are rounded.

| n | Height | Unscaled error | Radius | Loss | Deciding test |
|---|---|---|---|---|---|
| 2 | 1000 | 1e-12 | 0.00009999666667 | 1.0000333344e-8 | crossing |
| 2 | 1000 | 1e-18 | 0.00000099999967 | 1.0000003333e-12 | crossing after register compensation |
| 3 | 1 | 2 | 0.9036020036 | 2.951151786 | stationary point |
| 2 | 1 | 0.01 | 0.5 | 0.26 | height |

In the first row the floor 5e-10 gives 0.002. The second row misses a 1e-12 target despite the gain from scaling. The third row has a certified gap below the crossing loss. The fourth fails a 0.25 target.

Independent 85-digit decimal Horner products and dense inverse sums agree within 1e-70 on the two scaled injections into the square of 1+X at the first radius and on an erased three-node product. These are sampled checks. The separate binary64 subtraction for the slope of that square gave absolute errors about 1.65e-7 at the floor and 7.75e-13 at 0.0001 on this host. Cancellation depends on the arithmetic and evaluation order. Neither value certifies a register noise budget.

The initial two-node prediction omitted the hidden slope and incorrectly tied all distinct pairs at zero noise. [Review counterexample](https://github.com/barriecooper/computational-representation-theory/pull/420#issuecomment-8117520247) · [Corrected argument](../mathematics/incidence/regular-pencils.md#changing-the-uncertainty-or-placement)

With unit radius and tail cap the script factors each witness numerically, evaluates both signed products, interpolates and checks analytic erasure within 1e-13 in binary64. For nodes 1 and i the slope costs 1.414214 without noise and 1.767767 at noise 0.25, exceeding the old predictions 1 and 1.353553. With second node −0.8+0.6i the noiseless slope costs 0.632456 and the constant 1, a non-antipodal tie. At −1 with noise 0.25 the losses are 1.25 and 0.25. These rounded checks supplement the exact Lean proof.

## Earlier multiplication and specialization checks

Issue #275 checks actual complex truncated multiplication in Lean. The full
and mixed border certificates use the Euclidean coefficient topology,
and the full projected-box exact lower bound requires support for the
competitor's degree bound. The height certificate uses raw slot magnitudes.
[Mathematical scope](../mathematics/incidence/observable-geometry-and-resources.md#truncated-multiplication) · [Statements](../../lean/statements/incidence.md#truncated-multiplication) · [Issue #275](https://github.com/barriecooper/computational-representation-theory/issues/275)

Issue #277 checks two sharp height laws in the full coefficient norm and
a necessary compact direction test in the mixed coefficient topology.
The W result ranges over actual unrestricted two-product witnesses.
The general truncated height result ranges over actual parallel programs
at the border product budget. The mixed obstruction has three output
slices and passes the six-product separated comparison. The priced-boundary
certificate verifies additive infimum composition, and finite price agrees
with actual Schur attainment.
[Mathematical scope](../mathematics/incidence/observable-geometry-and-resources.md#sharp-height-bounds-and-paired-border-directions) · [Statements](../../lean/statements/incidence.md#sharp-height-and-paired-border-directions) · [Issue #277](https://github.com/barriecooper/computational-representation-theory/issues/277)

Issue #279 verifies compatible contraction flags, affine metric
transport with actual force balance, and the interacting diamond.
The diagonal control distinguishes a common flag from independent
rank tests. The shared terminal calculation distinguishes the
polynomial relation kernel from its numerical counterpart.
[Flags and metrics](../mathematics/incidence/observable-geometry-and-resources.md#compatible-contraction-flags) · [Diamond specialization](../mathematics/incidence/diamond-specialization.md#interacting-terminal-branches) · [Issue #279](https://github.com/barriecooper/computational-representation-theory/issues/279)

[Issue #281](https://github.com/barriecooper/computational-representation-theory/issues/281) adds a [free-resolution computation](../mathematics/incidence/diamond-specialization.md#specializing-the-resolution), [intrinsic flags](../mathematics/incidence/observable-geometry-and-resources.md#intrinsic-flags-and-output-changes) and [constrained elimination](../mathematics/incidence/observable-geometry-and-resources.md#constrained-elimination). The [statement index](../../lean/statements/incidence.md#specialization-intrinsic-flags-and-constrained-elimination) separates concrete action results from conditional reconstruction.

## Lifting and coefficient geometry

The table records Issue #229’s integrated checkpoints, including later progress beyond the five-checkpoint retrospective baseline. The PRs retain head-specific verification receipts and review findings. For current statements and scope, use the [coefficient geometry note](../mathematics/incidence/coefficient-geometry.md), [framed lifting and deformation note](../mathematics/incidence/witness-coefficient-tangents.md), [chart descent note](../mathematics/incidence/powered-chart-obstruction-gluing.md) and [Lean statement index](../../lean/statements/incidence.md#framed-lifting-and-coefficient-geometry).

| Checkpoint | What it established at that revision |
| --- | --- |
| [1 · PR #230](https://github.com/barriecooper/computational-representation-theory/pull/230) | Framed and ranked response, powered-chart lifts, and fixed-budget polynomial rank obstruction. |
| [2 · PR #236](https://github.com/barriecooper/computational-representation-theory/pull/236) | Natural quotient response, actual two-chart exactness and the nonzero Laurent obstruction. |
| [3 · PR #237](https://github.com/barriecooper/computational-representation-theory/pull/237) | Series composition and fibre reflection, sequential quadratic rank bound, optimal diagonal family and the Laurent comparison with the weight-two truncated target. |
| [4 · PR #238](https://github.com/barriecooper/computational-representation-theory/pull/238) | General complex quadratic exact and border minimum, fixed-box closure equalities, framed reassociation and ranked elimination. |
| [5 · PR #240](https://github.com/barriecooper/computational-representation-theory/pull/240) | Marked tangent strictness and the secant comparison for arcs, separated W cost gap and joint replay register-lift assembly. |
| [6 · PR #242](https://github.com/barriecooper/computational-representation-theory/pull/242) | Later progress includes jointly continuous divided differences, strictness at the zero quadratic locus, a whole replay frame over joint parameters and full polynomial recovery for separated programs. [Commission](https://github.com/barriecooper/computational-representation-theory/issues/229#issuecomment-7599759900) |

### Semantic review of three checked results

These are retrospective applications of the [review guidance](../contributing/README.md#semantic-and-hypothesis-review). They use the checked declarations and existing controls on the accepted fifth-checkpoint merge `257d1181e5865284308cc4519b8b649b59045383`.

| Claim and checked bridge | Hypotheses, reverse direction and controls | Limit of the evidence |
| --- | --- | --- |
| Quadratic product cost. `quadratic_exact_iff_rank` constructs actual sequential programs and proves the reverse rank bound on their quadratic components. `quadratic_minimum_border_budget` compares costs in one fixed box. [Source](../../lean/CRT/Algebraic/Deformation/Lifting/QuadraticRank.lean) | The target is scalar and has degree at most two. Affine operations and complex constants are available outside the product count. Orthogonal diagonalization and square-root pairing justify the sufficient direction independently of sequential propagation. Zero budget and zero inputs are allowed. The odd-rank three-square control exercises the ceiling, and a separate witness computes cancelling fourth powers. [Controls](../../lean/CRT/Examples/Lifting/CoefficientControls.lean) | Full recovery of unrestricted outputs uses the ambient bound for their support. With only the degree-two box hypothesis the unrestricted image is projected. The minimum counts product slots, with no bit-cost or uniform algorithm bound. |
| W tensor gap. `mem_costImage_iff_restricted` bridges decompositions and compiled separated witnesses, and `W_exact_minimum` and `W_border_minimum` quantify over budgets. [Source](../../lean/CRT/Algebraic/Deformation/Lifting/BilinearTensor.lean) | Each operand is homogeneous linear in its own input block and readout uses the shared product registers. The forward compiler and reverse mixed-coefficient comparison use actual slots. Zero tensors and padding are covered. The pencil argument excludes every two-term expression, including degenerate weights, while explicit nonzero-parameter witnesses and a flattening minor prove the two border bounds. | The restricted syntax is compiler-defined. The sixth checkpoint proves full polynomial recovery from mixed coefficients and the intrinsic slot-by-slot characterization, and transports the gap to full finite coefficient coordinates. This row describes the separated-model result at the earlier revision. Issue #266 checks controlled mixed extraction and independently proves the full-output unrestricted gap. [Issue #266 comparison](../mathematics/incidence/observable-geometry-and-resources.md#shared-products-mixed-coefficients-and-border-escape) |
| Marked tangent strictness. `marked_equationTangent` specializes actual coefficient arcs, and `zero_marked_tangent_strict` checks a failed converse. [Source](../../lean/CRT/Algebraic/Deformation/Lifting/EquationTangent.lean) | The box must retain the quadratic direction for the strictness claim. At the zero-zero witness the differential gives the space of affine polynomials in two inputs, of dimension three. The same zero output admits an actual arc of velocity $xy$ using the alternate mark. The nonzero minimal pair supplies a separate same-observable, same-budget control, and the order-two lift illustrates why the first jet alone does not decide actual lifting. [Marked witnesses](../mathematics/incidence/witness-coefficient-tangents.md#two-minimal-programs-with-nonzero-outputs) | The inclusion concerns equation tangents at fixed budget. Regular polynomial arcs also give secant directions. The sixth checkpoint proves general secant inclusion by continuity and strictness at the zero quadratic locus for positive budget and input dimension above twice the budget. Comparisons at nonzero singular strata and any inferred lift of a specified mark require further work. |

## Complexity filtrations and escape loci

| Checked bridge | Hypotheses and controls |
| --- | --- |
| Neighbourhood characterization and compact intersection | Observation maps are arbitrary. Compactness of the first closed tail is sufficient for unboundedness to imply escape. Empty domain and bounded rank are covered. Unbounded rank on discrete natural numbers with empty escape tests the need for compactness. [General theory](../../lean/CRT/Complexity/Escape.lean) |
| Image transport and lifting | Commuting continuous observations and eventual high-rank control give the forward inclusion. Reverse transport uses cofinal coverage, compact source tails and a Hausdorff target. Collapsing the one-point compactification preserves escape with rank retained and fails with zero target rank. [Controls](../../lean/CRT/Examples/Complexity/Escape.lean) |
| Stored versus least cost | The same actual zero polynomial output has padded witnesses at every stored product count and a witness of budget zero in the exact-output filtration. Exhaustion is required to use a natural-valued least budget on every object. The general filtration keeps nonattainment visible. [Thematic note](../mathematics/incidence/escape-loci.md) |

### Quantitative continuation

| Checked bridge | Semantic and hypothesis review |
| --- | --- |
| Threshold majorants and local profiles | Inverse target sublevels characterize the control direction. Least majorants require classical decisions, while explicit polynomial bounds compose. Finite local sublevels are open, and the infinite profile is exactly escape. Reverse profile transport assumes a bound on the whole fibre and compactness of the relevant tail. [Quantitative theory](../../lean/CRT/Complexity/QuantitativeEscape.lean) |
| Actual program and observer budgets | The indexed program transformations have checked stored counts and output equations. The exact-output minimum is defined on attainable outputs. The nonconstant readout projection lowers the minimum, the affine involution preserves it, and every attainable witness fibre is unbounded in stored count. The actual countdown tariffs separate polynomial control from affine control and lose rank reflection at fixed horizon. [Product budgets](../../lean/CRT/Complexity/ProductBudgets.lean) · [Product controls](../../lean/CRT/Examples/Complexity/ProductControls.lean) · [Observer controls](../../lean/CRT/Examples/Complexity/ObservedBudgets.lean) |
| Growth, coefficient arrays and section budgets | Natural, square and exponential rank share escape while their finite profiles differ. The diagonal family uses the checked minimum theorem and a closed embedding built from actual padded coefficients. Section regions use the existing restriction map. The MEL finite-cover conclusion uses witnesses on the patches, with a certified global two-gate obstruction. [Growth and arrays](../../lean/CRT/Examples/Complexity/Growth.lean) · [Section control](../../lean/CRT/Examples/Complexity/SectionControls.lean) |

[Activated continuation](https://github.com/barriecooper/computational-representation-theory/issues/231#issuecomment-7615099246)

## Budgeted gluing and matching

The domain is fixed before the comparison. A global witness is total there with the internal semantics of its chosen class. The cover results compare selected witnesses and supply no effective dispatch procedure. [Domain clarification](https://github.com/barriecooper/computational-representation-theory/issues/248#issuecomment-7618122285)

| Checked comparison | Hypotheses and controls |
| --- | --- |
| Actual section covers and fixed template charge | The cover carries equality of selected internal states. Holomorphic regularity uses open patches. Fixed-template cost is charged once. The heterogeneous example uses an actual injective interface and costs four in its composed class. A repeated-patch tag mismatch certifies failure despite equal readout. [Actual cover controls](../../lean/CRT/Examples/Foundations/Presentations/CoverBudget.lean) |
| Corrected matching and minimum budget | Sublevels are additive submodules of actual local kernel corrections. The budget class is marked, with an equality criterion for changes of mark. Exhaustion connects finite cost to ordinary matching. [Budgeted descent](../../lean/CRT/Algebraic/Deformation/Lifting/BudgetedDescent.lean) |
| Weighted Laurent comparison | Actual restriction squares give the missing coefficients and separate degree bounds by disjoint supports. The weight-three projection keeps one nonzero obstruction and kills another while fixing the correction rows. [Laurent model](../../lean/CRT/Algebraic/Geometry/Results/BudgetedLaurent.lean) |
| MEL finite cover and exact global gap | Two actual open patches support two gates and their logarithm wires disagree. An all-template classification excludes global budget two. Three squarings supply compatible full-wire restrictions and attain the global minimum. [MEL controls](../../lean/CRT/Analytic/Sections/BudgetedCover.lean) |

[Issue #248](https://github.com/barriecooper/computational-representation-theory/issues/248)

## Restricted overlap and weighted subdivision

The affine patch potentials and outgoing offsets evaluate to the earlier marked sections. The actual oriented overlaps recover the restricted connecting class as a graph cohomology class. Parallel edges retain separate marks, and the unfilled triangle still obstructs. Weighted repair has an attained real infimum, repeated unweighted collapse attains its growing bound, and normalized balanced transport has uniform bounds. The Laurent projection has a separate checked action on its first cohomology. [Statements](../../lean/statements/incidence.md#restricted-overlap-and-weighted-subdivision) · [Commission](https://github.com/barriecooper/computational-representation-theory/issues/258)

## Interface checks after the audits

[Issue #431](https://github.com/barriecooper/computational-representation-theory/issues/431) records the dependency and reader checks against the accepted [#430 baseline](https://github.com/barriecooper/computational-representation-theory/commit/c17bc970f645c5f8fa844b94a89c9b3385b44cb7). The audits were proposals made at earlier revisions. The following distinguishes intervening work from this consolidation.

| Earlier question | Evidence and remaining limit |
| --- | --- |
| [#385](https://github.com/barriecooper/computational-representation-theory/issues/385) on common lifts and time | [#388](https://github.com/barriecooper/computational-representation-theory/pull/388) compares common corrections and binary diagonal lifts. [#390](https://github.com/barriecooper/computational-representation-theory/pull/390) uses [finite branching](../../lean/CRT/Representations/Feedback/HistoryBudget.lean) for histories. [#392](https://github.com/barriecooper/computational-representation-theory/pull/392) shows why erased commitments can change safety. These address specific hypotheses, leaving a general equivariant splitting comparison separate. |
| [#387](https://github.com/barriecooper/computational-representation-theory/issues/387) on Mathlib and experimental design | [SingularOrder](../../lean/CRT/Algebraic/Observation/SingularOrder.lean) supplies frame-free levels. [SimpleColumns](../../lean/CRT/Algebraic/Observation/SimpleColumns.lean) uses Maschke for simple columns. The [probe guide](../mathematics/incidence/probe-recovery.md) covers rank, whole orbits, Gram levels and robust prices. [Network design](../mathematics/incidence/witness-coefficient-tangents.md#how-far-should-the-network-move) goes beyond tangent rank to finite steps. No general snake lemma replacement follows. |
| Earlier proposals for a search or transfer | The [solver route](../mathematics/incidence/feedback.md#which-section-solver-fits) supersedes the question of whether state-wise trees suffice. The [XOR–AND comparison](../mathematics/boolean-sat/quadratic-sharing.md#do-quadratic-outputs-always-admit-an-optimal-one-layer-circuit) already transfers the separation internally. A CSlib bridge still needs cost preservation and reflection with a demonstrated consumer. No new dependency or priority claim. |
| Repeated proofs and import paths in #385 | This change separates [repair](../../lean/statements/incidence.md#importing-weighted-repair) and [binary tests](../../lean/statements/boolean-sat.md) and shares [correction estimates](../../lean/CRT/Algebraic/Deformation/Lifting/PenaltyRelation.lean). The MEL rank-prefix proofs remain candidates if their different coefficient targets can share an induction. Fork padding, OrbitSignals and the large resource split still lack a measured benefit here. |

**Import experiment.** Count distinct transitive CRT source modules excluding the entry, following public and meta imports. Numbers in parentheses are direct CRT import lines. Ignore Mathlib in this table. For a new entry compare the earlier route to the same theorem.

| Reader or client | Before | After |
| --- | ---: | ---: |
| OverlapGraph to GraphPatch | 26 (2) | 26 (2) |
| RestrictedOverlap to RestrictedMatching | 28 (2) | 28 (2) |
| WeightedCycle to WeightedRepair | 30 (2) | 13 (1) |
| GraphEnergy / BalancedSubdivision | 31 (1) / 32 (2) | 14 (1) / 15 (2) |
| CycleHarmonic / ParallelHodge | 34 (2) / 34 (2) | 35 (3) / 34 (3) |
| CycleComparison example | 77 (2) | 79 (3) |
| QuadraticTests to QuadraticCore | 19 (1) | 2 (1) |
| RowGap / Separation | 20 (1) / 20 (1) | 3 (1) / 21 (1) |
| FiveGap / CircuitGap | 22 (2) / 24 (2) | 23 (2) / 25 (2) |
| PairBlocks / XAG | 25 (1) / 7 (1) | 25 (1) / 7 (1) |
| PenaltyRelation / KernelPenalty | 50 (3) / 55 (2) | 50 (3) / 55 (2) |
| TM0 control | 8 (10) | 8 (8) |

CycleMatching needs both theories. GraphPatch retains CycleCorrection because it defines the gradient. QuadraticCore imports Cells and the pinned Mathlib quadratic form basics. The penalty proofs reuse Mathlib projection contraction and the CRT estimate `projection_error`. The harmonic and parallel clients avoid worked examples even where counts increase. The original WeightedCycle and QuadraticTests umbrellas still expose the examples and PrefixCover respectively, at 34 (2) and 20 (2). Import them explicitly if previously relying on incidental exports through the narrower clients. The binary identity `twice` now lives in Cells. The shared projection argument assumes a correction into a symmetric graph, with continuity and linearity needed for the uniform estimate. It preserves the factor three and the original reciprocal scale in [both applications](../../lean/CRT/Algebraic/Deformation/Lifting/KernelPenalty.lean).

**Independent checks.** In single warm runs of `lean` inside the pinned Lake environment, elaborating GraphEnergy then RowGap with dependencies built took 2.977 and 2.043 seconds before, 1.666 and 1.780 seconds after. These are noisy individual observations, with no clean-build speed claim. The [solver example](../mathematics/incidence/feedback.md#which-section-solver-fits) returns six and four scans under each tariff. For the [one-parameter path](../mathematics/incidence/regular-pencils.md#a-coupled-chart), a separate SymPy calculation formed the eight-by-eight factors on all eight symbolic loads, checked their product against identity and cancelled the entrywise target error before substituting zero. All entries vanished. This supplements the paper calculation. Lean proves the successive-limit result.

## Quadratic overlap energy and relation limits

The cycle minimum and weighted repair infimum have a common attained
representative selected by the actual connecting class. Exact energy
identities certify weighted refinement, induced-mass contraction, and
two-edge path elimination. The scalar graph projection has a singleton
closed-tail escape locus in its common real coefficient space, with
explicit comparisons to actual framed lifts and the relative direction
of the single-edge Laplacian.
[Statements](../../lean/statements/incidence.md#quadratic-overlap-energy-and-relation-limits) · [Commission](https://github.com/barriecooper/computational-representation-theory/issues/260)

## Hermitian deformation and boundary relations

Complex Hodge representatives are checked for finite Laurent budget windows and the actual diamond columns. The supplied powered chart has a checked strict derivative and an inverse sensitivity separation. The diamond action has a distinct limiting generic image projection and actual special projection. Singular Schur elimination agrees with the assembled force relation, and simultaneous graph penalties converge to a framed reaction relation with induced-mass quotient compression. [Statements](../../lean/statements/incidence.md#hermitian-deformation-and-boundary-relations) · [Commission](https://github.com/barriecooper/computational-representation-theory/issues/264)

## Hodge, elimination and penalty relations

The actual overlap quotient has an orthogonal harmonic model with projected functorial maps. The weighted cycle and distinct parallel marks calibrate the construction. Checked path models give effective framed forces, exact energy reduction and an induced-mass contraction eigenvalue. For a symmetric background with an orthogonal penalty, the limit of graph projections is the attained reaction relation, with operator-norm convergence and a checked common-space escape locus. [Statements](../../lean/statements/incidence.md#hodge-elimination-and-penalty-relations) · [Commission](https://github.com/barriecooper/computational-representation-theory/issues/262)

## Higher-overlap descent and cycle repair

The actual triple restrictions compose and their alternating sum kills patch differences. The two-chart equivalence compares classes and connecting maps. The loop-free graph cover identifies internal matching with a vertex-potential solve while preserving readout. The unfilled triangle has a nonzero class, and the filled triple rejects any edge data with nonzero oriented sum from the cocycles. The sharp residual construction and subdivision homotopy directly use these incidence maps. Norm and correction support bounds are checked separately from cohomology. The affine fork difference cancels the shared input perturbation algebraically, without a charged subtraction claim. [Sections and controls](../../lean/CRT/Examples/Foundations/Presentations/OverlapGraph.lean) · [Subdivision](../../lean/CRT/Algebraic/Affine/CycleSubdivision.lean) · [Accumulation and fork](../../lean/CRT/Examples/Foundations/Presentations/OverlapControls.lean) · [Commission](https://github.com/barriecooper/computational-representation-theory/issues/256)

## Precision-sensitive execution and residual budgets

| Checked bridge | Hypotheses and controls |
| --- | --- |
| Error recursion and actual traces | The domain invariant covers perturbed and exact values. The finite fold computes the affine gain and weighted sum. The shared fork and unfolded scans agree on results after a prefix hit, with a duplicate prefix charge in the unfolded trace. The precision-one second miss and repeated contractive and expansive affine updates are checked. [Propagation](../../lean/CRT/Execution/Atlases/ErrorPropagation.lean) · [Controls](../../lean/CRT/Examples/Complexity/PrecisionAtlases.lean) |
| Encoded dyadic precision | The input words fit the declared width and the ratio lies between zero inclusive and one exclusive. Integer remainder gives an exact floor-error formula. The long divider's emitted events reconstruct the exact quotient payload. Width guarantees and an observer bound supply a source tariff. At fixed ratio $1/3$ the positive remainder yields an independent payload lower bound for the chosen accuracy schedule. [Interpreter](../../lean/CRT/Execution/Atlases/Dyadic.lean) |
| Sharp Laurent budgets and stable scalar charts | The correction range and window determine the movable coefficients. The filtered row has an actual correction preimage and minimizes each residual. A gap above tolerance forces permanent nonattainment. The selected scalar system retains the forcing readout and gains a uniform residual-to-state guarantee under its explicit scale test. [Laurent](../../lean/CRT/Algebraic/Geometry/Results/ApproximateLaurent.lean) · [Scalar charts](../../lean/CRT/Algebraic/Deformation/Lifting/StableScalarCharts.lean) |
| Escape and bounded uniform closure | The precision and monomial examples observe the same index space under different admissible sublevels. Bounded closure uses continuity of the actual budgeted outputs and boundedness propagated from the target. Positive constants on the real line exercise closure without attainment. [Controls](../../lean/CRT/Examples/Complexity/PrecisionAtlases.lean) · [Closure](../../lean/CRT/Representations/Sections/BoundedApproximation.lean) |

[Issue #254](https://github.com/barriecooper/computational-representation-theory/issues/254) · [Statements](../../lean/statements/incidence.md#precision-sensitive-execution-and-residual-budgets)

## Compositional atlases and cost–accuracy

| Checked bridge | Hypotheses and controls |
| --- | --- |
| Refined and shared atlas storage | Intersection indices pair both chart indices. Storage uses the inherited parent exactly once per partner, and pruning discards only empty patches. The lookup interpreter array indices are bounded. Its traces equal expansion, and the four-reference example checks storage after paying for references. [Atlas](../../lean/CRT/Representations/Sections/Atlas.lean) · [Dispatch](../../lean/CRT/Execution/Atlases/Composition.lean) |
| Actual accuracy and selected outputs | Each tolerance certificate includes an original-class realization on the specified domain. Zero tolerance gives equality under metric separation. The active chart index carries membership for blending. The grid error follows from division with remainder, and the pulse threshold uses the endpoint distance to bound any constant witness. [Accuracy](../../lean/CRT/Representations/Sections/Approximation.lean) · [Controls](../../lean/CRT/Examples/Complexity/ApproximateAtlases.lean) |
| Stable projection and singular frame | Outside the gap the actual Laurent projection fixes each coefficient. In the gap it is the checked first-coordinate projection. The chart maps commute and fix correction differences. The scalar example has explicit inverse sensitivity, constant readout, and a singular unattainable limit. [Stable projection and residual](../../lean/CRT/Algebraic/Geometry/Results/StableLaurent.lean) |
| Escape and limits | Finite-domain product distance is uniform. Witnesses can vary with tolerance inside one budget. Positive constants exercise unattained zero error, and the actual pulse exhibits different exact and approximate index escape. [Accuracy](../../lean/CRT/Representations/Sections/Approximation.lean) · [Escape](../mathematics/incidence/escape-loci.md#fixed-accuracy-and-fixed-budget-closure) |

[Issue #252](https://github.com/barriecooper/computational-representation-theory/issues/252) · [Statements](../../lean/statements/incidence.md#compositional-atlases-accuracy-and-stable-comparison)

## Computational atlases and charged dispatch

| Checked comparison | Hypotheses and controls |
| --- | --- |
| Observable and internal descent | The output graph uses the existing section assembly, and an equality on the cover gives uniqueness on the union. The two actual MEL assignments provide equal output and a conflicting wire at the same point. Finite minimum two uses the original uniform local lower bound, and minimum three uses the independent global MEL result. [Calibration](../../lean/CRT/Analytic/Sections/AtlasCalibration.lean) |
| Compactness and nonattainment | Finite open covers follow from the existing compact budget-region theorem. Relative compact patches explicitly intersect the compact subset. The infinite discrete finite-support model has actual singleton charts and no finite cover at any budget. [Atlas](../../lean/CRT/Representations/Sections/Atlas.lean) · [Control](../../lean/CRT/Examples/Complexity/AtlasDispatch.lean) |
| Executable dispatch and tariffs | The scan recurses on rejected tails. Coverage supplies a hit and accepted tests certify the domain and evaluation. Concrete hit, rejection and miss traces exercise the implementation. The test/evaluator event fold and source bounds are checked. Reversing the supplied order changes the endpoint charge, and rejected padding increases both charge and storage. [Dispatch](../../lean/CRT/Execution/Atlases/Dispatch.lean) · [Controls](../../lean/CRT/Examples/Complexity/AtlasDispatch.lean) |
| Independent lower bound and comparative escape | The root count rules out every lower-degree single polynomial on the finite domain. A normalized product attains the bound at all indices. Chart tests and evaluations are linked to the actual atlas. The one-point compactification observes indices, and the padding example measures a chosen implementation. [Discrete family](../../lean/CRT/Examples/Complexity/AtlasDispatch.lean) |

[Commission and research leads](https://github.com/barriecooper/computational-representation-theory/issues/250) · [Thematic account](../mathematics/incidence/folding-and-sections.md#computational-atlases-and-charged-dispatch) · [Statements](../../lean/statements/incidence.md#computational-atlases-and-charged-dispatch)

## Feedback and finite dynamics

Issue #225 uses the actual quotient and expanded presentations for the Boolean controls, the shared event observer for each delayed tick, and the existing ranked path weighting for comparison. The topical record gives the checked statements, hypotheses, and paper arguments. The second checkpoint adds an end-to-end expanded toggle, singular and periodic integer matrix controls, and a complex cancellation control. The third checkpoint checks a tagged varying-input expansion, the slit transition of actual quadratic branches, and the contrast between regularity and attraction. The checkpoint PRs carry the revision-specific verification commands and timings. [Feedback evidence](../mathematics/incidence/feedback.md) · [Commission](https://github.com/barriecooper/computational-representation-theory/issues/225)

### Finite safety games

[#391](https://github.com/barriecooper/computational-representation-theory/issues/391) checks [selected responses and first failure ranks](../mathematics/incidence/feedback.md#computing-a-safe-response) and [tagged policy feasibility](../mathematics/incidence/feedback.md#compiling-the-two-stream-promises). The Lean evaluations and independent `python3 docs/mathematics/incidence/safety-check.py` replay give 8, 6, 5, 4, 4 survivors before projection and 6, 5, 5 after projection. The Python calculation covers the reduced game only. Lean checks actual frames, a reachable failed lift, a repaired quotient and the difference between pointwise and shared legality.

### Infinite temporal witnesses

[#389](https://github.com/barriecooper/computational-representation-theory/issues/389) checks [complete prefix reconstruction, safe levels and causal policies](../mathematics/incidence/feedback.md#beyond-one-window) in Lean. The countdown loses finite branching at the first choice. Two tagged streams separate individual feasibility from one policy at depth three. The sharp fixed-default regret proof covers every horizon. Running `python3 docs/mathematics/incidence/preview-check.py` checks only the reduced game, exhaustively for 66 length pairs through ten ticks.

### Compositional witness continuation

| Checked comparison | Semantic and hypothesis review | Controls and remaining scope |
| --- | --- | --- |
| `splitFramed_delayed` and `splitFramedEquiv` | Prescribed ordered inputs and outputs and outer banks fix the fibres. The split supplies the middle bank from the actual assignment. The faithful frame list recovers the dependent tick indices through the actual bank and readout equalities. Inverse gluing requires agreement only at the shared bank. | The tagged two-tick example preserves distinct occurrence choices with the same deterministic observation. Empty pieces are checked on both sides and incompatible banks cannot glue. Forward and supplied reverse tick maps preserve splitting. A canonical syntax pushout comparison remains open. [Controls](../../lean/CRT/Examples/Feedback/CompositionControls.lean) |
| `instructionRankedReplay_eq` and `instructionRankedReplay_lift_iff` | The independent row definitions consume actual affine target instructions, baseline substitution and joint coefficient directions. Prefix forcing depends only on source stage directions. The equality checks all four fields and the split isomorphism uses the original register join. The downstream lift equation includes coupling from the shared prefix register variation. | The actual dual-register lift remains valid and the two-square control exercises both prefix and target readout variations. Factoring the seam through input variations and noninvertible chart comparisons remain open. [Assembly](../../lean/CRT/Algebraic/Deformation/Lifting/Ranked.lean) · [Two-square control](../../lean/CRT/Algebraic/Deformation/Results/JointSquare.lean) |

[Activated continuation](https://github.com/barriecooper/computational-representation-theory/issues/225#issuecomment-7600595187)

## Witness coefficient tangents

Issue #188 checks dual-number evaluation of actual indexed product blocks, the coefficient differential and quotient lift criterion, exact one-product images, polynomial parameter lifts, and the two-product minimum-cost distinction. It also checks the commuting square and residual transport for selection or repetition of readouts. The linked note records the paper and checked scope and provides literature calibration. [Mathematical evidence](../mathematics/incidence/witness-coefficient-tangents.md) · [Statement index](../../lean/statements/incidence.md#witness-coefficient-tangents) · [Commission](https://github.com/barriecooper/computational-representation-theory/issues/188)

Issue #190 checks exact regular and ramified paths at the minimal pair, tangent and kernel ranks, the finite-degree target and cokernel ranks, and actual transport by readout matrices and fixed affine coordinates. It includes a specialization that kills a nonzero class. [Continuation commission](https://github.com/barriecooper/computational-representation-theory/issues/190) · [Mathematical evidence](../mathematics/incidence/witness-coefficient-tangents.md#exact-parameter-paths-at-the-minimal-witnesses)

## Register quivers and coefficient response

Issue #192 checks the actual chronological arrow maps and coefficient injections, the nilpotent path transfer that computes the output differential, and the effect of numerical evaluation on the two minimal witnesses. An actual repeated-register product checks a parameter-specialized path relation and separates propagation from direct coefficient injection. [Mathematical evidence](../mathematics/incidence/register-quiver-transfer.md) · [Lean statements](../../lean/statements/incidence.md#register-quivers-and-coefficient-response) · [Commission](https://github.com/barriecooper/computational-representation-theory/issues/192)

Issue #194 checks the diamond parameter family, complete active labeled ratio, concrete decomposition and Hom calculations, and path-algebra annihilators. The mathematical note distinguishes checked invariants from the literature interpretation of the Hom cokernel and paper comparison of abstract quotients. [Evidence](../mathematics/incidence/diamond-quiver-invariants.md) · [Commission](https://github.com/barriecooper/computational-representation-theory/issues/194)

Issue #196 certifies the polynomial diamond action kernel, free rank-nine image, evaluation quotient, and the exact terminal-arrow loss in the actual zero image. It checks matrix support and the exact source-column sequences with multiplication compatibility. Tor, Ext, radical identification and the quadratic dual interpretation are paper calculations. [Evidence](../mathematics/incidence/diamond-specialization.md) · [Statement index](../../lean/statements/incidence.md#polynomial-diamond-and-base-change) · [Commission](https://github.com/barriecooper/computational-representation-theory/issues/196)

Issue #198 checks projective regular columns, simple resolutions, the scalar-extension universal property at the exceptional quotient, and the exact induced complex with sink homology in degree two. It also checks the diagonal Hom maps, reversed-path pairing and polynomial Hilbert matrices. Tor and Ext use the paper interpretation of the actual complexes, and the ordinary Koszul conclusion uses the paper linear-resolution criterion. [Evidence](../mathematics/incidence/diamond-column-homology.md) · [Statements](../../lean/statements/incidence.md#diamond-projective-columns-and-quotient-homology) · [Commission](https://github.com/barriecooper/computational-representation-theory/issues/198)

Issue #200 checks actual polynomial prefix replay on all target coefficient slots, its dual-number square and induced obstruction map, and a shared-square fold compatible with propagation, coefficient injection and readout. It checks the coherent and anti-diagonal state split and a constant branch-difference theorem for the existing holomorphic log sections. [Evidence](../mathematics/incidence/replay-and-fold-transport.md) · [Statements](../../lean/statements/incidence.md#polynomial-replay-and-coherent-copy-transport) · [Commission](https://github.com/barriecooper/computational-representation-theory/issues/200)

Issue #202 checks simultaneous coefficient directions for the actual constituent programs, the dual-number and formal-partial-derivative formula, relative quotient comparison, exact square response spaces and the powered transverse chart lift criterion. The transverse obstruction quotient is a truncated tuple with coefficients in the chart direction. [Evidence](../mathematics/incidence/joint-replay-obstructions.md) · [Statements](../../lean/statements/incidence.md#joint-replay-and-relative-obstructions) · [Commission](https://github.com/barriecooper/computational-representation-theory/issues/202)

## Semantic overlap and graded support costs

Lean checks exact support costs of two for each of two maximal spans and their positive-cost intersection, and three for their join. It checks the weighted reciprocal compatibility criterion, padded coefficient reversal, exact support through transverse degree `D`, and the exact overhead for power-of-two transverse transport. The increasing graded spaces have no common finite support. [Evidence and scope](../mathematics/incidence/semantic-overlap-and-graded-support.md) · [Statements](../../lean/statements/incidence.md#semantic-overlap-and-graded-support)

## Filtered readout spans and bounded extension

Lean checks that a nonempty directed family of attainable readout spans at fixed arity and product budget has a greatest member equal to its union. It checks maximal extension above a seed, separate stabilization of actual prefixes, exact one-product maximal square spans with two-product join, and budgeted replay of a common-prefix suffix. The power-of-two chart lift has exact cost and preserves the exceptional coefficient spaces at scaled exponents. Issue #186 checks the later compatible graded spaces and positive-cost semantic overlap. [Evidence and scope](../mathematics/incidence/filtered-product-spans.md) · [Statements](../../lean/statements/incidence.md#filtered-readout-spans-and-bounded-extension)

## Powered chart obstruction gluing

The checked power square, tangent transition and Laurent coefficient transport yield a zero kernel and a Čech quotient of dimension $n(n-1)/2$ for $n$-th power charts. The note gives the exact polynomial compatibility and lift scope, the sign-quotient control and the resource comparison. [Statements and source](../mathematics/incidence/powered-chart-obstruction-gluing.md) · [Issue #205](https://github.com/barriecooper/computational-representation-theory/issues/205)

## Weighted charts and exceptional order

Lean checks the exact `n`-product cost of each weighted chart tuple from supplied parameters. It checks a prefix-sensitive rank lower bound for arbitrary shared programs, an exact six-product binary cubic control and a linear upper bound for all original Veronese tuples. The transverse substitution scales order and preserves coefficient directions. Across chart overlaps the coefficients transform by their weight; their independence gives a shared product lower bound after transport. The cyclic subgroup of `SL₂` and McKay comparison remain paper calculations. [Evidence and scope](../mathematics/incidence/weighted-chart-product-cost.md) · [Statements](../../lean/statements/incidence.md#weighted-charts-and-exceptional-order)

## Polynomial transport and concrete blow-up charts

Lean checks a shared composition budget of `k+t` for a supplied coordinate block of `k` products and a target block of `t` products. For the plane blow-up it checks the actual direction quotient, both charts, the exceptional fibre, the chartwise polynomial closure and the continuous extension obstruction on the original plane. Each projection costs one product, with a zero-product direction readout when the chart inputs are supplied. The sign quotient comparison checks its complex-point fibres and both incidence charts, with costs two per chart projection and three for the ordinary invariant tuple. Bundle and differential interpretations remain paper arguments. [Evidence and scope](../mathematics/incidence/blowup-product-transport.md) · [Statements](../../lean/statements/incidence.md#polynomial-transport-and-blow-up-charts)

## Projective product cancellation

The joint product program gives exact costs of `r` for `(H Xᵢ)` with nonzero homogeneous linear `H` and zero for `(Xᵢ)`. The checked cancellation theorem constructs a division-free shared program of at most `(t+d+q) * ((d+1)*(d+2)/2)` products from a joint divisor and numerator program and quotients of degree at most `d`. The sharper homogeneous count, chart transition comparison and residual base point on the projective plane are paper arguments. [Evidence and scope](../mathematics/incidence/projective-product-cancellation.md) · [Statements](../../lean/statements/incidence.md#projective-product-programs)

## Observable geometry and realization resources

| Checked bridge | Hypotheses and distinguishing controls |
| --- | --- |
| Actual program jet and rank-one locus | Polynomial slot paths, evaluated Jacobian, and a constant invertible pivot in the one-product square path. The same first jet on the affine output line leaves the rank-one locus. All marked directions miss the complementary kernel restriction, which is seen by the positive diagonal pattern. [Source](../../lean/CRT/Algebraic/Deformation/Lifting/ProgramRankArc.lean) |
| Mixed extraction, budget and border | The unrestricted chronological syntax can have higher-degree registers. The fixed coefficient box contains degree two for the minor test. The projected $W$ witness has a pure-block term and its lower bound uses an actual mixed minor. Closed slot boxes use the full fixed-budget coefficient coordinates, and height escape is asserted for nonattained border points. [Source](../../lean/CRT/Algebraic/Deformation/Lifting/JointQuadraticResources.lean) |
| Full unrestricted $W$ | Two independent quadratic outputs would span both actual generators at budget two. A rank-three minor excludes every pencil direction off the rank-two line from being an individual generator. Separated witnesses supply the upper bounds. The degree-four box retains every output of an unrestricted two-product witness. [Source](../../lean/CRT/Algebraic/Deformation/Lifting/FullWResources.lean) |
| Charged rational atlas | Exact rational tests on the stated domain, an overlap, a singular boundary and a miss. Both selected regimes have bounded inverse, and a stable singleton is cheaper in the declared tariff. [Source](../../lean/CRT/Examples/Complexity/ConditionedAtlas.lean) |
| Signed relation composition | Real inner products, finite-dimensional interface for the dual argument, submodule relations admitting self-annihilation. The shared Schur comparison checks actual force signs. Incompatible inputs and free reaction forces are present in the singular control. [Source](../../lean/CRT/Algebraic/Deformation/Lifting/BoundaryComposition.lean) |
| Parallel diagrams | Componentwise actual path action, multiplicative image comparison and polynomial terminal divisibility. The two terminal coordinates disappear at distinct specializations. [Source](../../lean/CRT/Homological/Quivers/Results/Diamond/ParallelSpecialization.lean) |

[Commission](https://github.com/barriecooper/computational-representation-theory/issues/266) · [Mathematical scope and obligations](../mathematics/incidence/observable-geometry-and-resources.md)

### Bounded height and square slice obstruction

Issue #270 extends the actual program results in
[observable geometry](../mathematics/incidence/observable-geometry-and-resources.md#bounded-slot-error-and-shared-generators).
The [statement index](../../lean/statements/incidence.md#bounded-height-shared-quadratic-forms-and-slice-equations)
records the checked entry points. The centered full-W approximation
checks the whole output box and all operand and readout slots. The square
slice obstruction uses the actual mixed compiler and continuity in the
finite coefficient box. The affine fibre result uses the existing
orthogonal reconstruction and carries range compatibility as a premise.

### Quantitative W and paired mixed geometry

Issue #272 certifies the universal inverse-power lower estimate for the full
two-product W error with the actual chronological weights. The shared
quadratic and mixed rank-two criteria use actual program compilation in
both directions. The diagonal examples check strict sharing in the full
quadratic model and a paired-weight border obstruction in the mixed model.
See the [mathematical account](../mathematics/incidence/observable-geometry-and-resources.md#quantitative-w-and-paired-mixed-generators)
and [statement index](../../lean/statements/incidence.md#quantitative-w-and-paired-mixed-geometry).

### Sequential weights and derived specialization

[Issue #283](https://github.com/barriecooper/computational-representation-theory/issues/283)
separates the [exact mixed count and full sequential estimate](../mathematics/incidence/observable-geometry-and-resources.md#reflected-evaluations-and-sequential-height)
from the [derived action comparison](../mathematics/incidence/diamond-specialization.md#derived-specialization)
and [attained seam price](../mathematics/incidence/observable-geometry-and-resources.md#projection-and-seam-cost).
The [statement index](../../lean/statements/incidence.md#sequential-weights-and-derived-specialization)
links the proofs. The sequential estimate gives no sharpness certificate.

### Sharp sequential height and finite jets

[Issue #285](https://github.com/barriecooper/computational-representation-theory/issues/285)
checks the [unrestricted full error law](../mathematics/incidence/observable-geometry-and-resources.md#sharp-sequential-height-from-cubic-residuals),
[common mixed divisors and controls](../mathematics/incidence/observable-geometry-and-resources.md#common-factors-in-compressed-pencils),
[finite jet comparison](../mathematics/incidence/diamond-specialization.md#finite-jets-and-multiplicity)
and [shifted rational dispatch](../mathematics/incidence/observable-geometry-and-resources.md#dispatch-with-shifted-readings).
The [statement index](../../lean/statements/incidence.md#sharp-sequential-height-and-finite-jets)
lists the Lean certificates. The [regular pencil classification](https://github.com/barriecooper/computational-representation-theory/issues/285#issuecomment-7674809639)
was a paper observation at that revision.

### Regular pencils and sharp approximation

[Issue #287](https://github.com/barriecooper/computational-representation-theory/issues/287)
checks the [general two-slice criteria, joint counterexample and both full error limits](../mathematics/incidence/regular-pencils.md).
The [jet comparison](../mathematics/incidence/diamond-specialization.md#pencil-jets)
uses a specified cyclic splitting. Fourier rigidity assumes limiting moments.
The [statement index](../../lean/statements/incidence.md#regular-pencils-and-sharp-approximation)
separates these implications from the unconditional cost results.

### Primary actions and graded minors

[Issue #429](https://github.com/barriecooper/computational-representation-theory/issues/429) adds the [matched path and disconnected cycle](../mathematics/incidence/regular-pencils.md#can-the-separate-edge-survive) suggested by Dot via the researcher. The same replay below gives 19, 25, 31 in degrees 3–5 for both full lists. Intersection degrees are 1,1,2,2,2,2 versus 0,2,2,2,2,2,2. It checks potential ranks and individual loads, deletion, leaf shear and simultaneous frame identities at eight and ten vertices. Outer samples are 1, −2 and the imaginary unit, inner samples 1 and the imaginary unit. Lean proves the limits and both minima at eight vertices.

[Issue #427](https://github.com/barriecooper/computational-representation-theory/issues/427) extends this to [branching actions](../mathematics/incidence/regular-pencils.md#from-marked-minors-to-minimum-cost). See the [Lean and paper split](../../lean/statements/incidence.md#from-lines-to-limits). Run `python docs/mathematics/incidence/branch-check.py` with SymPy 1.14 and assertions enabled. The [script](../mathematics/incidence/branch-check.py) collects signed terms of all doubled minors and eliminates their degree-three and degree-four multiples over the rationals. Repeated indices give zero and reordering changes only sign. It compares the recovered endpoint sets including leaves and isolates, integrates ones and basis data, and checks doubled diagonal conjugation and source identification at 1, −2 and the imaginary unit.

| Graph | Vertices | Full H3 | Full H4 |
| --- | --- | --- | --- |
| Singleton | 1 | 1 | 1 |
| Edge | 2 | 2 | 2 |
| Star | 5 | 20 | 35 |
| Path | 5 | 10 | 13 |
| Two branching centres | 6 | 19 | 29 |
| Square plus isolate | 5 | 16 | 25 |
| Hexagon plus isolate | 7 | 18 | 24 |

These controls can expose sign, scalar, cancellation and indexing errors. The cyclic unit data must fail integration before splitting and succeed afterwards. Finite checks do not prove convergence, arbitrary degree counts or optimality.

[Issue #399](https://github.com/barriecooper/computational-representation-theory/issues/399) records predictions, intermediate revisions and verification for the [primary test](../mathematics/incidence/regular-pencils.md#a-graded-test-for-one-primary-block). The [proof index](../../lean/statements/incidence.md#graded-primary-tests) covers arbitrary mixed limits, restriction through #296 and the uniform separation. Run `python docs/mathematics/incidence/graded-check.py` with SymPy for the independent [integer and polynomial replay](../mathematics/incidence/graded-check.py).

| Control | Expected result |
| --- | --- |
| Original ordered rows and columns | Eight signed minors and the additional positive mixed minor |
| Selected monomial divisors in degrees 8, 9, 10 | 6, 2, 1 survivors |
| Shear at 2 and −3, lengths 1, 2, 5, 6, 7 | Mutual inverses and the proposed perturbation on every basis vector |
| Distinct moment triples at lengths 5, 6, 7 | Coefficient ranks 10, 20, 35 |

The script works over exact coefficients. The all-size result and perturbation stability come from Lean. The new negative family and the original five-slice example have separate proofs.

### Intrinsic jets and optimal programs

[Issue #289](https://github.com/barriecooper/computational-representation-theory/issues/289)
uses [actual tensor cycles and lift maps](../mathematics/incidence/diamond-specialization.md#intrinsic-cycles-and-liftability)
for the [regular two-slice tests](../mathematics/incidence/regular-pencils.md#testing-all-centers).
The [joint result](../mathematics/incidence/regular-pencils.md#a-separating-slice)
requires a separating anchor. The commuting control passes every pair
test but violates the output rank bound. The [Fourier result](../mathematics/incidence/regular-pencils.md#limits-of-optimal-programs)
derives the moment hypotheses for arbitrary sequences saturating the sharp
constant and proves subsequential convergence for both scaled readouts.
The [statement index](../../lean/statements/incidence.md#intrinsic-jets-and-optimal-programs)
links the proofs, scope conditions and controls.

### Generated algebras and lift reflection

[Issue #291](https://github.com/barriecooper/computational-representation-theory/issues/291)
checks the [generated dimension and regular action tests](../mathematics/incidence/regular-pencils.md#the-generated-algebra),
the embedded basis closure equivalence at equality and the commuting
size-eight example with exact six and border five. The example passes
the flattening and two-direction tests. The [reflection theorem](../mathematics/incidence/diamond-specialization.md#reflection-detects-splitting)
uses finite source dimension and gives a retraction, including for
compatible maps on presentations under the stated hypotheses.
[Finite rational pivots](../mathematics/incidence/observable-geometry-and-resources.md#finite-rational-pivot-covers)
have a sharp cover count within the fixed linear class.
[Proof index](../../lean/statements/incidence.md#generated-algebras-and-lift-reflection)

## Section extension and local–global cost

Issue #100 adds checked evidence for boundary transport, coherent assignment descent, holomorphic gluing and the punctured-plane logarithm obstruction. It checks intrinsic cost in fixed witness classes, including disconnected polynomial examples and the connected two-template gap. At the PR #101 baseline, the larger connected circuit example and general sheafification were reviewed prose. PR #111 subsequently certified the full-class connected $x^8$ gap. General sheafification remains prose. [Later certification](#connected-intrinsic-circuit-gap) · [Declaration index](../../lean/README.md#sections-and-intrinsic-localglobal-cost) · [PR #101 reviewed head `a5faf163b01ea1e3f11e03833776c59713ad94d8`](https://github.com/barriecooper/computational-representation-theory/commit/a5faf163b01ea1e3f11e03833776c59713ad94d8) · [Exact-head CI](https://github.com/barriecooper/computational-representation-theory/actions/runs/46949067913) · [Researcher acceptance](https://github.com/barriecooper/computational-representation-theory/issues/100#issuecomment-7356473264)

## Compositional representation and charged gluing

Issue #108 starts from the accepted PR #107 merge `ee72c6f784f2c0d3db20f4ae70dc0b2ec98bb3d8`. The submitted comparison uses a shared input and paired outputs. Its arithmetic instance checks operand-indexed execution on both pushouts. Each schedule instruction corresponds bijectively to a charged occurrence and has the stated operand value, operation choice and tag. Sharing saves one multiplication, with the addition count unchanged. The focused execution and count revision responds to the [PR #109 review](https://github.com/barriecooper/computational-representation-theory/pull/109#issuecomment-7361663375). The domain theorem reuses a total polynomial circuit across a nonempty open overlap. The logarithm controls retain the fixed witness class and distinguish compatibility of internal states from agreement of observations. [Declaration and dependency map](../../lean/README.md#compositional-representation-and-charged-gluing) · [Issue #108](https://github.com/barriecooper/computational-representation-theory/issues/108) · [PR #107](https://github.com/barriecooper/computational-representation-theory/pull/107)

## Connected intrinsic circuit gap

The certificate uses all finite ranked DAGs in the approved multiplication, exponential and relational-logarithm model. For $x^8$ on the punctured plane, the point cost and [local cost](../../lean/CRT/Analytic/MEL/Results/PowerEight.lean#L61) are both two. The [global cost](../../lean/CRT/Analytic/MEL/Results/PowerEight.lean#L39) is three. The direct identity and total polynomial controls are checked separately. The [joint declaration](https://github.com/barriecooper/computational-representation-theory/blob/863bcaab5adcc7a7f749e12d08913f0b072d91af/lean/Incidence/MulExpLog.lean#L550-L554) is unconditional. For the wider family distinguish the [independence premise](#global-mel-degree-filtration).

The [successful verification](https://github.com/barriecooper/computational-representation-theory/actions/runs/46996286797) is for [PR #111 at `863bcaa`](https://github.com/barriecooper/computational-representation-theory/tree/863bcaab5adcc7a7f749e12d08913f0b072d91af). To repeat it use that checkout and its [verification instructions](https://github.com/barriecooper/computational-representation-theory/blob/863bcaab5adcc7a7f749e12d08913f0b072d91af/lean/README.md#L185-L191). For the current imports and declarations see the [theorem map](../../lean/statements/incidence.md#connected-multiplication-exponential-logarithm-gap). [Issue #110](https://github.com/barriecooper/computational-representation-theory/issues/110)

## Maximal MEL power domains

Issue #173 checks the following unconditional results for the full stored-gate class. For powers of degree greater than four, exact two-gate cost on a connected punctured open is equivalent to a coordinate log. The principal slit is maximal at this budget. Lean also checks two explicit incomparable rotated slits, agreement of the actual fixed circuit assignments on the right half-plane, disagreement of the internal log wire at $-1$, and directed unions with the same connected seed and normalized branches. A centered circle obstructs a coordinate log, giving exact cost three for $z^8$ on connected punctured opens that contain one. The paper note treats the stronger gate-shape claim, general cut and covering-space descriptions, shifted annulus obstruction and transfer from domains with arbitrarily large circles. The checked annulus control has an actual three-gate assignment with a log wire that cannot extend to the whole plane. The exterior extension and cost equality remain paper arguments without an independence premise. Its general arithmetic and iterated-squaring conclusions use the existing explicit independence premise. [Research note](../mathematics/eml/maximal-mel-domains.md) · [Lean statement index](../../lean/statements/incidence.md#maximal-mel-power-domains)

The three-gate continuation checks unconditional same-circuit extension for polynomial readouts on every connected punctured open without a coordinate log. It certifies the degree-eight bound and arithmetic extraction there under the original univariate independence premise. The associated cost of $z^{16}$ is either two on log domains or four on log-free domains under that premise. A checked four-gate polynomial-readout assignment on a connected annulus fails same-circuit extension. [Rigidity and sharpness](../mathematics/eml/maximal-mel-domains.md#three-gate-rigidity-and-a-four-gate-obstruction)

For the shifted powers $(z-a)^m$ with $a=2\pi i$, Lean checks the four-gate annulus family with zero reachable multiplications and an unconditional failure of same-assignment extension and zero-product arithmetic extraction for nonlinear readouts. Under the existing premise, annulus cost is exactly four above degree eight. At $m=2^n$ the punctured-plane cost lies between $n$ and $n+2$, yielding an unbounded additive gap. The finite upper construction is unconditional. [Shifted-power evidence](../mathematics/eml/maximal-mel-domains.md#shifted-powers-give-an-unbounded-annulus-to-global-cost-gap)

## Multivariate MEL arithmetic extraction

Issue #170 checks the existence of a shared multivariate affine-form product program under the explicit univariate independence premise. Lean also checks the multivariate implication, unconditional extension of the given reachable torus assignment, the degree transfer and the dense program tariff formulas. The ordinary binary expansion and homogeneous consequences are paper results. [Theorem and exact cost model](../mathematics/eml/multivariate-mel-arithmetic.md) · [Lean statements](../../lean/statements/incidence.md#multivariate-mel-independence-and-extension)

## Global MEL arithmetic extraction

Issue #168 uses the classical normalized coefficient augmentation to extract a shared product-of-affine-forms program from an actual polynomial MEL witness. Lean checks the instruction bound under the explicit independence premise and separates the ordinary arithmetic allowance from nonuniform coefficient choice. [Proof and evidence](../mathematics/eml/global-mel-arithmetic-extraction.md)

## Global MEL degree filtration

Issue #165 applies polynomial-coefficient exponential independence to the span of earlier entire wire values in the actual ranked MEL class. The follow-up Lean proof checks the degree bound and global iterated-squaring minima with independence as an explicit premise. It checks branch extension and local costs unconditionally. PR #111 remains the unconditional finite global case. The external input is the one-variable polynomial-coefficient form stated by Eremenko and Rubel on p. 2402. Henson, Rubel and Singer, Theorem 1.1, give its normalized finite-sum normal form. [Proof and premise ledger](../mathematics/eml/global-mel-degree-filtration.md) · [Independence statement](https://www.math.purdue.edu/~eremenko/dvi/rubel.pdf#page=2) · [Normal form](https://singer.math.ncsu.edu/papers/Henson_Rubel_Singer.pdf#page=3)

## Effective multiplicity sources

- Gabrielov, *Multiplicity of a Zero of an Analytic Function on a Trajectory of a Vector Field*, Theorem 3 and equation (7), bounds the finite order of a polynomial restricted to a trajectory through a nonsingular point of a polynomial vector field over the complex numbers. The degree parameter for the polynomial is at least the ambient dimension minus one. [Author preprint](https://arxiv.org/pdf/math/9702229)
- Binyamini, *Multiplicity Estimates: A Morse-theoretic Approach*, §1.2.2 and Corollary 1, equations (3)–(4), places Gabrielov's estimate alongside the refined degree-based bound for finite multiplicity at a nonsingular point. The [effective multiplicity note](../mathematics/eml/effective-multiplicity-and-eml.md#explicit-bounds) instantiates both estimates with the circuit-derived coordinate counts, using the refined estimate for its table. These bounds do not require an effective encoding of the complex initial point. [Author preprint, v2](https://arxiv.org/pdf/1406.1858v2)
- The pinned EML arithmetic compiler checks its output germ, definedness at all stored vertices and exact gate count. The local power construction in this repository uses its one-multiplication case at specified input germs. The surrounding log construction, substitution, passage to a common open neighbourhood and new global bounds are unformalised project arguments. [Pinned compiler source](https://github.com/barriecooper/eml-theory/blob/ef17fcf2b2177ddc542d16a4a453faa1a0a774bc/lean/Formalisation/PointedArithmeticCompiler.lean)

## Global EML sources

- Brownawell, *The Algebraic Independence of Certain Exponential Functions*, Theorem 1 and the discussion on pp. 968–969, give the finite-order coefficient version of exponential independence. At order zero this includes polynomial coefficients and implies the one-variable statement for entire exponents distinct modulo constants. The introduction attributes the polynomial-coefficient form to Narasimhan. The circuit proof uses that form, including the constant exponent zero. [Primary source](https://doi.org/10.4153/CJM-1976-094-9)
- Liao and Ye, *On Solutions to Nonhomogeneous Algebraic Differential Equations and Their Application*, Lemma 2.2, state the corresponding Borel lemma with entire coefficients and a degree threshold for exponent differences. At threshold zero it gives the same comparison of polynomial coefficients in the proof. [Published article](https://doi.org/10.1017/S1446788714000305)
- The pinned EML notes record the cost-one period family and the pointed constant elimination procedure. The subtraction source supplies a 16-gate pointed difference gadget. In the project construction it operates on closed constant inputs, so its reachable pointed values give a global constant witness. The exact integer and global polynomial arguments are project proofs. [Pinned scalar notes](https://github.com/barriecooper/eml-theory/blob/ef17fcf2b2177ddc542d16a4a453faa1a0a774bc/docs/pointed-germs.md#eliminating-scalar-labels) · [Pinned subtraction source](https://github.com/barriecooper/eml-theory/blob/ef17fcf2b2177ddc542d16a4a453faa1a0a774bc/lean/Formalisation/PointedSubtraction.lean)

## Recursion and branch sources

- Brownawell's primary paper, pp. 968–969 and Theorem 1 at order zero, states exponential independence over polynomial coefficients for exponents distinct modulo constants, including in several variables. The [global recursion note](../mathematics/eml/global-eml-recursion-and-branch-cost.md) also gives an affine-line reduction to the one-variable case and checks entire extension independently of the theorem. [Primary source](https://doi.org/10.4153/CJM-1976-094-9)
- The pinned scalar notes identify the intrinsic constant-one field, record the lift choice for the cost-one period family and distinguish scalar construction from encoding. The pinned subtraction proof specifies the reachable lift values used to check the index payload of the closed integer gadget. The classification, the principal integer family and the finite-alphabet count in this repository are unformalised. [Pinned scalar notes](https://github.com/barriecooper/eml-theory/blob/ef17fcf2b2177ddc542d16a4a453faa1a0a774bc/docs/pointed-germs.md#intrinsic-constant-one-scalars) · [Pinned subtraction source](https://github.com/barriecooper/eml-theory/blob/ef17fcf2b2177ddc542d16a4a453faa1a0a774bc/lean/Formalisation/PointedSubtraction.lean)

## Principal power sources

- The pinned EML multiplication implementation selects which input to shift using its base value, and stores all three subtraction corrections. The subtraction source tests the minuend for zero and uses an exceptional shift before its chosen log. These definitions locate the right-operand zero for the pinned circuit. The new uniform-disk construction has a separate unformalised proof. [Pinned multiplication](https://github.com/barriecooper/eml-theory/blob/ef17fcf2b2177ddc542d16a4a453faa1a0a774bc/lean/Formalisation/PointedMultiplication.lean) · [Pinned arithmetic gadgets](https://github.com/barriecooper/eml-theory/blob/ef17fcf2b2177ddc542d16a4a453faa1a0a774bc/lean/Formalisation/PointedArithmeticGadgets.lean)
- The finite global comparison uses Binyamini’s nonsingular complex trajectory bound with finite multiplicity, as instantiated in the [effective multiplicity note](../mathematics/eml/effective-multiplicity-and-eml.md#explicit-bounds). The infinite direct EML comparison uses Brownawell’s exponential independence with polynomial coefficients, as applied in the [global obstruction](../mathematics/eml/global-eml-and-integer-exponents.md#global-polynomial-obstruction). Neither result is a bit-complexity bound for evaluation.

## Bounded strip and local multiplicity sources

- Binyamini’s *Multiplicity Estimates: A Morse-theoretic Approach*, Corollary 1, bounds finite order on a nonsingular complex polynomial trajectory, with polynomial degree parameter at least the ambient dimension minus one. The [bounded-strip note](../mathematics/eml/bounded-strip-polynomials.md#local-multiplicity-bound-at-zero) uses the same degree and dimension bounds as the global multiplicity calculation, but applies them to a trajectory germ at zero. Each reciprocal coordinate is defined locally by nonvanishing of the right operand. [Primary preprint, v2](https://arxiv.org/pdf/1406.1858v2)

## Logarithmic principal EML disk-power bounds

The [upper theorem](../../lean/CRT/Analytic/EML/Results/LogDiskPower.lean) provides a
uniform circuit on each disk of radius below one, with universal logarithmic
coefficient 44 in the stored count. The
[lower theorems](../../lean/CRT/Analytic/EML/LogBound.lean) give the
reachable and stored lower bounds near zero conditional on
`PolynomialMultiplicityEstimate`. These results are locally checked on the
pinned Lean and Mathlib setup and were accepted independently at head
`87f68256dd853349d995d75aa1d35d81deab51ba`, merged as
`1e2e4e516e2c6ffd736a385232c5a297dacdc1fe`. The lower bound retains the
external multiplicity estimate. [PR #77 acceptance](https://github.com/barriecooper/computational-representation-theory/issues/76#issuecomment-7339562277)
[Issue #76](https://github.com/barriecooper/computational-representation-theory/issues/76)

## Radius-one boundary

The accepted exploratory results give a uniform logarithmic upper bound for
inverse powers, a pure-final-exponential obstruction for positive powers above
two, a cancellation bound, and exhaustion and most-index counting results.
The optimal positive-power count remains open. PR #79 was accepted at head
`6da15416e11944beb26b632020c783e61cf187ee` and merged as
`bca34a9241997d4bd9ceb307c07c80d626940703`.
[Boundary argument](../mathematics/eml/principal-power-domains.md#the-radius-one-boundary) · [PR #79 acceptance](https://github.com/barriecooper/computational-representation-theory/issues/78#issuecomment-7339849858)

PR #95 checks the uniform logarithmic inverse-power upper bound for
`(z ^ (2 ^ n))⁻¹` on the full radius-one disk with scalar one.
[Theorem `exists_diskInversePower_log_upper`](../../lean/CRT/Analytic/EML/Results/LogDiskPower.lean#L183) ·
[PR #95](https://github.com/barriecooper/computational-representation-theory/pull/95) ·
[Passing CI](https://github.com/barriecooper/computational-representation-theory/actions/runs/46913756891) ·
[Researcher acceptance](https://github.com/barriecooper/computational-representation-theory/issues/94#issuecomment-7350549467)

PR #97 checks the two-sided boundary estimate, the lower bound for the
exponential of any reachable wire's real part, and the obstruction for
powers above two with a final right wire of value one. The inverse-square
control checks that exact inverse-quadratic growth is possible for a
principal-safe operand.
[Exact Lean declarations](../../lean/README.md#radius-one-boundary-growth) ·
[PR #97](https://github.com/barriecooper/computational-representation-theory/pull/97) ·
[Passing head CI](https://github.com/barriecooper/computational-representation-theory/actions/runs/46918162661) ·
[Researcher acceptance at merge cc1e02f](https://github.com/barriecooper/computational-representation-theory/issues/96#issuecomment-7351192542)

Issue #98 provides Lean evidence for the fixed stored-budget exhaustion
statement from PR #79. The table normalization and realization preserve
the partial principal evaluator, and finiteness yields a single witness at
the same budget. The GitHub run for PR #99 passed at head `1e5499ad7ed4a3187f62507e3d561e9d3c896645`. [Mathematical acceptance](https://github.com/barriecooper/computational-representation-theory/issues/98#issuecomment-7351739382) · [Exact-head CI](https://github.com/barriecooper/computational-representation-theory/actions/runs/46923231790) · [Exact Lean declarations](../../lean/README.md#finite-principal-eml-tables-and-concentric-exhaustion)

## Principal EML cancellation and finite counting on the radius-one disk

Issue #112 starts from the accepted PR #111 merge
`c797b8ba600b4f2b1dfa9984749b019042d65b16`. The checked evidence gives
real-radius final-gate bounds, convergence of the relative cancellation
ratio above degree two, a pure-exponential square witness and the
finite most-index inequality for the full stored-budget class. The
asymptotic consequence is derived in prose. The analytic counterexample
shows why the growth estimates alone cannot bound nonzero cancellation
order. A bound using the stored syntax remains open.
[Issue #112](https://github.com/barriecooper/computational-representation-theory/issues/112) ·
[Theorem map](../../lean/README.md#radius-one-boundary-growth) ·
[Investigation record](../research/notebook/2026-12-03.md)

## Regular implicit differential presentations

- The researcher accepted the exploratory prose on regular square polynomial systems in [PR #61](https://github.com/barriecooper/computational-representation-theory/pull/61), merged at [477f7f5](https://github.com/barriecooper/computational-representation-theory/commit/477f7f59eca036bcc6bbf9405c8cb5952e4a0cb1). The [accepted note](../mathematics/transformations/regular-implicit-differential-presentations.md) covers local germ correspondence, reciprocal and inverse lifts, and the regular serial gluing case.

- The [SCC block lift](../mathematics/transformations/block-differential-lifts.md) under [Issue #62](https://github.com/barriecooper/computational-representation-theory/issues/62) is reviewed prose covering regular lifts, degree bounds and examples for a specified pairing. [PR #63 exact reviewed head](https://github.com/barriecooper/computational-representation-theory/commit/6be27974544551cc705c1e6d519dbe23fcf5b386) · [Independent review](https://github.com/barriecooper/computational-representation-theory/pull/63#issuecomment-7328512171) · [Accepted merge](https://github.com/barriecooper/computational-representation-theory/commit/608cc566f65f6c0fb00e2c3de83a32cf80dd9ad3)
- The [admissible coarsening and resource-profile note](../mathematics/transformations/admissible-block-coarsenings.md) under [Issue #64](https://github.com/barriecooper/computational-representation-theory/issues/64) is accepted exploratory prose on acyclic SCC quotients, mixed lift bounds and dimension–degree trade-offs. [PR #65 accepted head](https://github.com/barriecooper/computational-representation-theory/commit/3cb31cdd46c1854fb1388d9c22f68253ed005ec5) · [Independent review](https://github.com/barriecooper/computational-representation-theory/pull/65#issuecomment-7328785009) · [Researcher acceptance](https://github.com/barriecooper/computational-representation-theory/issues/64#issuecomment-7328871472) · [Merge](https://github.com/barriecooper/computational-representation-theory/commit/f9ee8190d61c65ca377718117486f0203e893c46)
- The [regular deformation and specialization note](../research/regular-deformation-and-specialization.md) covers joint regular germs, raw field specialization and dimension–degree budgets for specified construction families. The researcher accepted the amended prose, with reported symbolic checks not independently rerun. [Issue #66](https://github.com/barriecooper/computational-representation-theory/issues/66) · [PR #67 accepted head](https://github.com/barriecooper/computational-representation-theory/commit/a596d5ac80178f4cd54ecbec3da3486c995e43b4) · [Review 7329221815](https://github.com/barriecooper/computational-representation-theory/pull/67#issuecomment-7329221815) · [Researcher acceptance](https://github.com/barriecooper/computational-representation-theory/issues/66#issuecomment-7329249947) · [Merge](https://github.com/barriecooper/computational-representation-theory/commit/d55915eb002074c4c982096aff9d6caad1bfc856)

- The [singular limits note](../research/singular-limits-and-observables.md) uses continuity of the residual and consistency identities, the classical removable singularity theorem and Cauchy formula, and the affine localization kernel calculation for scheme-theoretic closure. The researcher accepted the reviewed exploratory prose. [PR #69 accepted head](https://github.com/barriecooper/computational-representation-theory/commit/5a293d1a6a528a538cf1401d06aefb4de74babec) · [Independent review](https://github.com/barriecooper/computational-representation-theory/pull/69#issuecomment-7329371654) · [Researcher acceptance](https://github.com/barriecooper/computational-representation-theory/issues/68#issuecomment-7329449375) · [Merge](https://github.com/barriecooper/computational-representation-theory/commit/35714ea95f8ccfee0a98f7d0fdd3104c4d8546c5) [Issue #68](https://github.com/barriecooper/computational-representation-theory/issues/68)
- The [representation morphisms note](../research/representation-morphisms.md) establishes the exploratory comparison of regular maps on consistent loci and their compatibility with specialization under the relative-locus hypotheses. The researcher accepted the reviewed prose. [PR #71 accepted head](https://github.com/barriecooper/computational-representation-theory/commit/1d7bb8d93456218ee6e6fa573d887c134b563056) · [Independent review](https://github.com/barriecooper/computational-representation-theory/pull/71#issuecomment-7329568313) · [Researcher acceptance](https://github.com/barriecooper/computational-representation-theory/issues/70#issuecomment-7329649128) · [Merge](https://github.com/barriecooper/computational-representation-theory/commit/bd79c33c85c283df39a5b3924447d3f60c691335)

- The [bounded-cost and border complexity note](../research/bounded-cost-and-border-complexity.md) covers budgeted type images, closure controls, pointed constructible tests, rational jets and KE approximation with regularity and branch hypotheses. The Waring example concerns its specified algebraic presentation class. The researcher accepted the exploratory prose of [PR #73 at its reviewed head](https://github.com/barriecooper/computational-representation-theory/commit/c22839169475ee3f39d64c24dd12c91b8b675b46). The review independently retrieved the scalar documentation and left its Lean proofs and the reported checks unaudited. The scalar link now identifies the revision verified during Issue #74. The exact revision retrieved during the historical review is unrecorded. [Independent review](https://github.com/barriecooper/computational-representation-theory/pull/73#issuecomment-7329939443) · [Acceptance](https://github.com/barriecooper/computational-representation-theory/issues/72#issuecomment-7330002076) · [Merge](https://github.com/barriecooper/computational-representation-theory/commit/b51cdef8d3626a6f84df5fb55a46db61a322dcf4)

### Algebraic polynomial lift certification

The fixed square residual track checks the ambient derivation and both defect
identities, the evaluated inverse-locus consequence, both dimension and degree
profiles, and affine controls on the pinned toolchain. The researcher accepted
PR #81 at head `29f483f55220ece2bf9f2e1c93aa07c0a7b0e4a5`, merged as
`ab86c14326b2207b292598cf4588199a1e3308f0`. The analytic germ
correspondence remains a reviewed mathematical argument.
[Exact statements and scope](../../lean/README.md#algebraic-polynomial-lifts) · [PR #81 acceptance](https://github.com/barriecooper/computational-representation-theory/issues/80#issuecomment-7340209546)

### Ordered block polynomial lifts

Issue #82 checks the mixed block field for a supplied parent order and explicit
residual support. The Lean statements give its ambient defect identities,
evaluated consistency, coordinate count and raw degree recurrence. The
six-pair comparison uses the reviewed group degree formulas as labels.
The exact degree of the expanded reciprocal update is also checked in Lean.
The researcher accepted the revised head `915a17b73d008e1c88d5c9fc9ef2db69b9d47ef9`
as a partial certification of M4. The expression-to-field identification
and the exact inverse-group cubic lower bound remain reviewed prose.
Constant-pivot substitution and analytic germ correspondence remain outside
the checked scope. [Re-review](https://github.com/barriecooper/computational-representation-theory/pull/83#issuecomment-7340760882) · [Acceptance](https://github.com/barriecooper/computational-representation-theory/issues/82#issuecomment-7340947890) · [CI](https://github.com/barriecooper/computational-representation-theory/actions/runs/46849526434)
[Statement index](../../lean/README.md#ordered-block-polynomial-lifts) · [Issue #82](https://github.com/barriecooper/computational-representation-theory/issues/82)

## Reciprocal partition scope

PR #103 was accepted at reconstruction-only scope after review of head
`be8c609f350c3c44b5dba7177593047ebce492aa` and merged as
`98dbc5defbb0d5822a8ffa06c449e0ba07a1ca99`. Its $4n$ charge covers two
ordered reconstructions with supplied determinants and reciprocals.
The fibre comparison fixes a partition of independent pairs and requires
all active determinants to be units. The chain maps compare the differential complexes
evaluated at matching points on the two fibres.
Optimized counts, a unified execution ledger, uncorrected weighted derivatives
and coupled SCCs were deferred. [Certificates](../mathematics/transformations/reciprocal-partition-certification.md) ·
[Review](https://github.com/barriecooper/computational-representation-theory/pull/103#issuecomment-7358072474) ·
[Exact-head CI](https://github.com/barriecooper/computational-representation-theory/actions/runs/46964084018) ·
[Researcher acceptance](https://github.com/barriecooper/computational-representation-theory/issues/102#issuecomment-7358162559)

## Polynomial specialization controls

The [Issue #104 declaration index](../mathematics/transformations/specialization-certification.md) records
the checked entrywise base-change identities, the scaled and duplicated row
obstructions, the localization and observable comparison, and the
reciprocal-required and observable witness classes. The
[accepted PR #103 evidence](../mathematics/transformations/reciprocal-partition-certification.md) covers
the independent-pair reconstruction budget used as the preceding baseline.

PR #105 was accepted at reviewed head
`e4782c0aa3eaaabf49acd961278147ec7732d5c7` and merged as
`f5986ad0ed1f85243d005fa70a6f9c6534c745f2`. The pinned transitive audit
reported 3,240 declarations. The scope fixes presentations, evaluation data
and witness classes. Cyclic rescaling and row swap were deferred. [Review](https://github.com/barriecooper/computational-representation-theory/pull/105#issuecomment-7358612904) ·
[Exact-head CI 46967710687](https://github.com/barriecooper/computational-representation-theory/actions/runs/46967710687) ·
[Researcher acceptance](https://github.com/barriecooper/computational-representation-theory/issues/104#issuecomment-7358686104)

## Boolean circuits and Tseitin translation

Issue #114 uses baseline `dc7693f0a3e22c745f6b9a657ddd31859053f053`. The checked bridge covers all stored Boolean wires, ordered ports, incidence witnesses, exact charged gate execution, CNF satisfaction and equisatisfiability. The binary-length calculation is a prose consequence of the checked emitted-list sizes. The complexity of effective uniform families and machine-model translations remains a separate milestone. [Issue #114](https://github.com/barriecooper/computational-representation-theory/issues/114) · [Theorem map](../../lean/README.md#boolean-circuits-and-tseitin-cnf) · [Model and costs](../mathematics/boolean-sat/boolean-circuits.md)

## Bounded-interface SAT and semantic summaries

Issue #117 uses finite owned clauses on a supplied decomposition. The checked results cover the recurrence, executable bottom-up decision, loop capacities, observer agreement and universal bounds on actual observer counts, exact-summary bits and accepting rectangles for compact equality. The [theorem map](../../lean/README.md#bounded-interface-sat-and-semantic-summaries) links to the declarations. The [technical and empirical record](../mathematics/boolean-sat/bounded-interface-sat.md) gives the encoding assumptions, operation boundaries, controls and conditional transformation consequence. [Commission](https://github.com/barriecooper/computational-representation-theory/issues/117)
Issue #119 adds the shared execution kernel, exact counter equality and transported bounds. The [observer record](../mathematics/execution/certified-event-observers.md) documents both sources, the compatibility check, storage scope and native timings. [Commission](https://github.com/barriecooper/computational-representation-theory/issues/119)

## Compositional event observation

Issue #121 checks observer transport, product fusion and trace replay for the
fuelled runner and actual SAT kernel. The generic transition results include
segmentation, halt classification and event counts. Resource proofs give
checked releases and prefix peak bounds. Staged transition proofs certify
selective projection and erasure at a pure emission boundary.
[Theorem map and evidence](../mathematics/execution/event-observer-laws.md)

## Compact affine boundary summaries

Issue #163 checks dense affine elimination with lifting, quadratic summary bounds and a matched witness-fiber comparison. [Calibration, controls and literature](../mathematics/boolean-sat/affine-row-calibration.md)

Issue #161 checks least-slot canonicality, the exact relation count and fixed-length bit bounds, and the strict inclusion into affine relations. [Statements and controls](../mathematics/boolean-sat/affine-summary-classification.md)

Issue #159 checks executable construction, membership, witness reconstruction, projection and composition for the boundary restrictions of binary graph difference solutions. The compact root-and-offset bit format has a checked exact length and round trip. [Statements, counts and controls](../mathematics/boolean-sat/affine-boundary-summaries.md)

## Affine interface obstructions

Issue #157 identifies the actual affine polynomial Jacobian with the graph coboundary. The glued residual class is the negative of the interface connecting class. Two simultaneously scaled edge rows give a checked rank drop at zero and a parameter-torsion class over the base ring. [Statements, controls and specialization scope](../mathematics/transformations/affine-jacobian-comparison.md)

Issue #154 checks the affine graph constraint model, its vertices-only incidence pushout, and the choice-independent mismatch class. The interface quotient is linearly isomorphic to the global classes that restrict to zero on both pieces. The parallel-edge and path checks compute compatibility on the stated control shapes. [Theorems and controls](../mathematics/incidence/affine-interface.md)

## Observer-directed erasure

Issue #123 supplies a checked comparison between a shared staged execution and a runner derived from finite support. The costed interpreter recovers the compiled single and product results with source-level tariffs tied to the emission branches, including zero instrumentation for empty support. Native controls and extraction limits are recorded with the theorem map. [Issue #123 evidence](../mathematics/execution/event-erasure.md)

## Machine foundation assessment

The external comparison entries below describe the trials at their recorded pins. For the library in the standard build see [native Post](../mathematics/execution/native-post/README.md#what-is-checked) and the [encoded request](../mathematics/execution/native-post/README.md#encoded-request-continuation).

Issue #151 certifies the canonical input round trip, encoded reduction and actual output length bound. The observed reduction agrees with the accepted decoder and generator, and its total word/record charge is polynomial for every input stream. Native Post is included in the standard Lake build and coverage-checked axiom audit. Bit-machine simulation, symbolic uniformity and the observer proofs are deferred under the strategic pause. [Encoded reduction](../mathematics/execution/native-post/encoded-requests.md) · [Construction-cost evidence](../mathematics/execution/native-post/construction-cost.md)

Issue #154 checks an executable shared-prefix join, its vertex and occurrence pushout comparison, the assignment pullback and exact stored-cost discounts. [Shared-prefix evidence and controls](../mathematics/execution/native-post/shared-prefix.md)

Issue #149 checks a shared native Post layer against the existing interpreter and composes it to a legal-acceptance theorem for the actual fixed CNF and encoded bitstring. The experiment records matching controls, checked representation bounds and the remaining encoded-input and charged-construction goals. [Native construction and verification](../mathematics/execution/native-post/README.md)

Issue #147 compares a native bounded Post layer, selective Frontier reuse and continued development of the accepted executable Frontier representation. The assessment explains the choice of the native layer and the role of the earlier semantics and numbering results. [Architecture assessment](../research/machine-to-circuit-architecture.md)

The concrete generator now has a checked SAT theorem on its output bitstring. Arbitrary numbering preserves the named tableau features, including halted blocks, and the exact wire count. The proof validates the actual operand order and the emitted formula bounds. [Validation and reproduction](../research/machine-foundation-validation.md#numbering-invariance-and-concrete-generator)

The Issue #143 continuation checks the actual Frontier gate list and output through a parameterized executable enumerator at Frontier's numbering. A separate computable numbering has checked action lookup, completed attribute-fold invariance and a control showing why pointwise wire equality cannot be assumed. The encoded SAT interpretation now recovers the declared wire count from the bitstring. [Validation and reproduction](../research/machine-foundation-validation.md#explicit-numbering-checkpoint)

Issue #143 adds actual fixed-input clauses, certified decoding of the ordered clauses emitted by the bit writer, and polynomial per-length size bounds. Its executable gate-code conversion rejects malformed arities, references and output indices. A finite indexed table decodes to the same compiled transitions. At the PR #144 checkpoint the link from those transitions to effective tableau gate enumeration was open. [Validation and reproduction](../research/machine-foundation-validation.md#effective-representation-checkpoint)

Issue #141 composes the actual transported tableau with local Tseitin CNF. Fixed-input agreement gives existence and uniqueness on the declared wires exactly for bounded legal acceptance. The emitted formula alone characterizes acceptance of some input of the specified length. The audit also covers closed polynomial clause and literal bounds and the specified framing arithmetic. [Validation and reproduction](../research/machine-foundation-validation.md#local-tseitin-composition)

Issue #139 transports well-formed Frontier gate lists and the actual writable machine tableau to the local ordered Boolean circuit. The same wire numbering preserves all rows and ordered operand occurrences, and the checked correspondence identifies the selected local output with bounded legal acceptance. [Validation and reproduction](../research/machine-foundation-validation.md#ordered-tableau-circuit-transport)

The researcher accepted PR #138 for Issue #137, which checks writable bidirectional transport for all Boolean-coded bounded TM0 tables. The isolated experiment checks real input copying and rewinding, one action per legal Post microstep, the first halted horizon and the actual tableau acceptance wire. [Validation and reproduction](../research/machine-foundation-validation.md#writable-bidirectional-transport)

The researcher accepted PR #136 for Issue #135, which checks one external step per legal right-moving Post microstep and exact acceptance at the padded Frontier tableau horizon for arbitrary Boolean input and local fuel. The isolated audit covers the transport, the tableau root, finite acceptance and cutoff controls, and a live machine whose tableau output is true. [Validation and reproduction](../research/machine-foundation-validation.md#restricted-multitape-transport)

Issue #131 checks a concrete same-pin CSLib single-tape to local TM0 transport, including the exact and insufficient fuel boundaries and both terminal outcomes. Both legacy tableau satisfiability equivalences passed a same-pin axiom audit. In the follow-up, standard Lake cache restoration let the project-pin Frontier build reach a concrete CSLib probability prerequisite failure. The subsequent disposable one-lemma trial built Frontier’s `Tableau.Correct` and audited `evalOutput_gates` at the project pin with the three allowed axioms. Adjacent CNF roots and effective generation remain unaudited. [Validation and reproduction](../research/machine-foundation-validation.md) · [Issue #131](https://github.com/barriecooper/computational-representation-theory/issues/131)

Issue #127 adds a finite table over pinned Mathlib TM0, bounded legal acceptance, certified observer selection and absolute tape-window invariance. The operational tariff separates transition, probe and instrumentation work. [Pilot evidence](../mathematics/execution/bounded-tm0.md) · [Issue #127](https://github.com/barriecooper/computational-representation-theory/issues/127)

The initial study in #125 proposed a bounded observer adapter over pinned Mathlib TM0 and a review of CSLib/Frontier for later tableau transport. The pinned Mathlib executable smoke check passed. External Cook–Levin and uniform generation declarations have source evidence, with compatibility and transitive trust checks pending any adoption. [Assessment](../research/machine-foundation-assessment.md) · [Issue #125](https://github.com/barriecooper/computational-representation-theory/issues/125)

## Example scope

The Euclid consumer checks core imports. The matched countdown isolates synthetic producer costs. The four-step TM0 walk tests fuel and tape boundaries. None measures application performance. A selective SAT comparison would need matched observers and measured or justified producer cost. [Researcher clarification](https://github.com/barriecooper/computational-representation-theory/pull/130#issuecomment-7387440008)

## Cold-reader check for the mathematical introduction

For Issue #220, a fresh agent read the draft that became PR #221's initial head `582d379`. It received only the root README path and questions. It was told to follow reader-facing links and skip issue discussions, repository history, notebooks and prepared answers. The questions asked it to reconstruct the central problem, connect the examples, distinguish the circuit and cost models, separate established and open claims, find a reusable theorem and its evidence, and suggest a next question.

The reader wrote, “The central question is what gets lost when a computation is identified with its output.” It distinguished the winding obstruction for one logarithm witness from the checked exclusion of every two-gate circuit in the stated class. It reached `Pushout.assignmentEquiv` through the gluing example and found the exact-head receipt for the connected circuit gap through the topic page. It asked whether the path relations induced on an interface can characterize acyclic gluing and identified the existing two-arrow counterexample.

The reader found no broken links on the routes it tried. It flagged the unstated one-leg injectivity condition, the missing definition of permitted coefficient slots, the distinction between stored and output-reachable gates, the scope of the complex-analytic path argument and the abrupt use of “exceptional quotient” and “sink column.” The initial PR addressed those points and added a direct link to the gap evidence. Review then prompted a two-register transfer calculation, a diagram and a fuller explanation of the Diamond relation, and a clearer bridge from Boolean summaries to observer erasure.

The revised text was checked against the mathematical notes, links and formula renderer. The independent reader saw the earlier draft. That review did not test comprehension of the revision. [Introduction](../mathematics/introduction.md) · [PR discussion](https://github.com/barriecooper/computational-representation-theory/pull/221)

## Certified external results

The earlier EML repositories require separate access. The source notes below describe the external results used in the mathematical arguments and distinguish them from proofs in this library.

[EML theory PR #58](https://github.com/barriecooper/eml-theory/pull/58) consolidates previously certified results and reports a successful Lean build and transitive axiom audit. See the pinned [complexity bridge](https://github.com/barriecooper/eml-theory/blob/ef17fcf2b2177ddc542d16a4a453faa1a0a774bc/docs/complexity-bridges.md), [pointed germ results](https://github.com/barriecooper/eml-theory/blob/ef17fcf2b2177ddc542d16a4a453faa1a0a774bc/docs/pointed-germs.md) and [analytic jet results](https://github.com/barriecooper/eml-theory/blob/ef17fcf2b2177ddc542d16a4a453faa1a0a774bc/docs/analytic-jets.md) for scope and hypotheses. The evidence here is the upstream verification record.

## Conditional and exploratory material

- [EML theory #24](https://github.com/barriecooper/eml-theory/issues/24) tracks independent verification and adaptation of external arithmetic complexity results. The permanent lower-bound transfer has an external hypothesis whose verification remains blocked.
- [EML theory #39](https://github.com/barriecooper/eml-theory/issues/39) records exploratory representation and deformation directions. The quiver classification comparison is an analogy.
- The [original EML project](https://github.com/barriecooper/eml-project) is a source of earlier work on witness fibres, congruence certificates, syzygies and bounded rewrite searches. Check the specific result and hypotheses before using it.
- The [programme](../research/programme.md#complexity-bridges-and-literature) distinguishes transfer theorems from comparisons that still need a map or cost bound.

## Foundational literature audit

The following sources were read for the scope of the [foundational note](../mathematics/incidence/presentations-and-gluing.md).

- Brendan Fong, *Decorated Cospans*, arXiv v3, §3 and the graph example in §5. The construction puts a decoration on a cospan apex and composes by pushout with a lax monoidal rule for the decorations. Here the ordered incidence structure is already in the apex, and a fixed model evaluates the whole presentation. [Author preprint](https://arxiv.org/pdf/1502.00872v3)
- John C. Baez and Kenny Courser, *Structured Cospans*, arXiv v3, §2 and §5 (open graphs). Their diagrams have boundary objects inserted by a functor and compose by pushout. The discrete-vertex boundary embedding in this note is an instance of that setup. Applying the contravariant representation functor gives the corresponding pullback composition of spans. The occurrence-count identity is a separate componentwise calculation in the chosen syntax. [Author preprint](https://arxiv.org/pdf/1911.04630v3)
- Víctor Dalmau, Phokion G. Kolaitis and Moshe Y. Vardi, *Constraint Satisfaction, Bounded Treewidth, and Finite-Variable Logics* (CP 2002), §§1–3. They formulate CSP as existence of a relational homomorphism and study bounded treewidth through finite-variable logic and Datalog. The set-valued representation in this note recovers homomorphisms for ordinary relations, with separate occurrence records retained for cost. The note's bag recurrence is the direct bounded-primal-width comparison with a supplied decomposition. [Author-hosted paper](https://www.cs.rice.edu/~vardi/papers/cp02.pdf)
- *The Stacks Project*, Categories §4.14, gives the Hom characterisations of limits and colimits and their determination by Yoneda. The generalised-assignment proof uses these universal properties to establish the finite-colimit comparison, including the span pullback, for the incidence diagrams here. [Limits and colimits](https://stacks.math.columbia.edu/tag/002D)

## Folding and term graphs

The upstream binary, single-output
[`DAG.unfoldAt`, `DAG.fold_unfoldAt` and `DAG.occurrenceTags_unfoldAt`](https://github.com/barriecooper/eml-theory/blob/ef17fcf2b2177ddc542d16a4a453faa1a0a774bc/lean/Formalisation/Circuit.lean)
and [`DAG.evalPointed_unfold`](https://github.com/barriecooper/eml-theory/blob/ef17fcf2b2177ddc542d16a4a453faa1a0a774bc/lean/Formalisation/PointedEvaluation.lean)
provide tree and semantic comparisons. These pinned sources require access to the earlier EML repository.

- The upstream pointed EML result `DAG.evalPointed_unfold` compares optional output germs for a finite binary DAG at its designated output. The variable and constant germs share a base point, and each tree copy uses its source vertex's prescribed lift. `DAG.evalPointed_unfoldAt_of_compatibleGerms` gives the compatible state entry at each reachable vertex, and `DAG.pointedRegular_iff_unfold_defined` preserves definedness at the output. For a particular EML circuit, `sharingTree_attains_new_germ` certifies that independently lifted copies can attain an output germ excluded by shared lifts. These results concern pointed germ evaluation and the reachable cone. The equaliser of incidence representations and its section consequence are the unformalised proofs in this repository. [Pinned upstream proof summary](https://github.com/barriecooper/eml-theory/blob/ef17fcf2b2177ddc542d16a4a453faa1a0a774bc/docs/pointed-germs.md#pointed-eml)
- Grabmayer and Rochel, *Term Graph Representations for Cyclic Lambda-Terms*, §2, define rooted term graphs by labels and ordered successor lists, with homomorphisms preserving the root, labels and successors. The source map for a single-output unfolding has the corresponding successor-preservation property when gates are encoded as labelled vertices. Here the incidence syntax also keeps explicit boundaries and occurrence witnesses, and coherence is tested in a chosen semantic model. Canonical sharing and bisimulation collapse are outside the present argument. [Author preprint](https://arxiv.org/pdf/1308.1034v3)

## Quantitative sources

- Chen, Kayal and Wigderson, *Partial Derivatives in Arithmetic Complexity and Beyond*, §1.2 and Example 1.2, give the formal-degree rules and the repeated-squaring example in an edge-count model. The [quantitative note](../mathematics/incidence/quantitative-composition.md) gives the exact binary operation-count version and counts variable occurrences in formulas directly. [Author-hosted survey](https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/CKW11/CKW11.pdf)
- Brent, *The Parallel Evaluation of General Arithmetic Expressions*, §2, counts terminal parse-tree nodes, explicitly assigning distinct symbols to repeated occurrences for the count. His results concern parallel evaluation time and allow division in part of the paper. Here the lower bound is on formula size for division-free formal polynomial computation. [Author-hosted paper](https://maths-people.anu.edu.au/~brent/pd/rpb022.pdf)
- The Stacks Project, Sheaves §6.29, computes a colimit of sheaves by sheafifying the presheaf colimit and records that sheafification preserves colimits. The note applies this to nested observable subpresheaves and identifies their sections using local witnesses. [Limits and colimits of sheaves](https://stacks.math.columbia.edu/tag/009E)
- The polynomial examples use the polynomial identity principle and, on connected open subsets of the complex plane, the holomorphic identity theorem. The strict gaps in the note are for the stated disconnected domains and total polynomial gate class. [Identity theorem lecture notes](https://people.math.osu.edu/gautam.42/Previous-Teaching/CA/Notes/Lecture10.pdf)

## Deformation sources

- The Stacks Project describes conormal sheaves of immersions and the associated exact sequences of differentials. This is the algebro-geometric background for the linearisation. The equation-by-equation Jacobian calculation in the [deformation note](../mathematics/incidence/deformation-and-obstruction.md) concerns a chosen analytic or polynomial system and its first-order lifts. [Conormal sheaf](https://stacks.math.columbia.edu/tag/01R1) · [Exact sequences of differentials and conormal sheaves](https://stacks.math.columbia.edu/tag/06BB)
- Hatcher, *Algebraic Topology*, §1.3, Proposition 1.33, gives the covering-space lifting criterion for path-connected, locally path-connected domains. The subgroups for squaring and exponential give the winding criteria, and holomorphic local inverses give the analytic lifts. [Author's text](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=70)
- Chevalley's theorem gives constructibility for the images of the finite-type coefficient maps used here. The dimension estimate follows from the coordinate rings of the fixed-topology closures. [Chevalley's theorem](https://stacks.math.columbia.edu/tag/054K)
- The normalised EML calculation develops the candidate family recorded in [EML theory #39](https://github.com/barriecooper/eml-theory/issues/39). Its fixed-syntax specialisation and the connected-domain gate lower bound are unformalised arguments in this repository. The [pinned upstream notes](https://github.com/barriecooper/eml-theory/blob/ef17fcf2b2177ddc542d16a4a453faa1a0a774bc/docs/pointed-germs.md#pointed-eml) cover pointed evaluation with prescribed lifts and provide background for the regular EML comparison.

## Checkpoint sources

- The Hilbert basis theorem supplies stabilisation of the derivative ideals. Gabrielov, *Multiplicity of a Zero of an Analytic Function on a Trajectory of a Vector Field*, Theorems 2–3, studies multiplicity by iterated derivatives and gives quantitative estimates for polynomial fields. The checkpoint applies the elementary stabilisation argument to a circuit-derived vector field. It does not use Gabrielov's numerical estimate or make a novelty claim. [Hilbert basis theorem](https://stacks.math.columbia.edu/tag/00FN) · [Author preprint](https://arxiv.org/pdf/math/9702229)
- The normalised parameter jet computation uses the elementary exponential and logarithm series. The [source audit for formalisation](../research/formalisation-readiness.md#source-audit-and-dependency-direction) identifies the exact upstream declaration and library revisions checked and their scope. Broader analytic-algebraic complexity and effective multiplicity literature await review.

## Acknowledgements

This work was supported in part by a grant of access to OpenAI models through the ChatGPT for Academic Researchers program.

## Methodology and template provenance

The [AI-assisted formalisation study](https://github.com/barriecooper/ai-assisted-formalisation-study) is retained for methodology, including its [methodology notebook commission](https://github.com/barriecooper/ai-assisted-formalisation-study/issues/5), and for the migration history recorded in the [research notebook](../research/notebook/2026-12-01.md).

The project’s [initial commit](https://github.com/barriecooper/computational-representation-theory/commit/955b69a2d2f36465c24d5f50e2fa641c1581fada) and the [AI math formalisation template revision `32dedb79c7c9388ee28f90f188caa11dec7fe4a9`](https://github.com/barriecooper/ai-math-formalisation-template/tree/32dedb79c7c9388ee28f90f188caa11dec7fe4a9) share tree `532144299f9c52ee4af5b6d0b7748e00026fdc8f`. The [public upstream template](https://github.com/barriecooper/ai-math-formalisation-template) supplied the original methodology and workflow materials. The inherited generic guides were retired in Issue #129. The repository retains the adapted Issue and PR templates and records operative project policy in [AGENTS.md](../../AGENTS.md). The pinned tree contains no licence or notice file. Publication and licence selection require researcher approval.

<a name="documentation-path-migration"></a>
<a name="browse-from-the-repository-tree"></a>

[Find a moved file](../README.md#documentation-path-migration) · [Browse by topic](../README.md#find-a-result) · [Observer source provenance](../mathematics/execution/event-observer-laws.md#source-provenance) · [Exact source blobs](observer-sources.md) · [Earlier theorem map](../../lean/README.md#links-from-the-earlier-theorem-map)
