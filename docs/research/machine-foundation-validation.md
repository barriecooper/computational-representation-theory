# External machine foundation validation

Frontier is a historical independent reference. The archived tree includes the complete Lean sources, pinned replay procedures and proofs. Run the historical procedures from the indicated revision. [Accepted PR #146 archive](https://github.com/barriecooper/computational-representation-theory/tree/2988155fcf15f20ee6eac2009f7ceeaaa9e16b41/experiments/frontier-transport)

[Issue #131](https://github.com/barriecooper/computational-representation-theory/issues/131) · [Source assessment](machine-foundation-assessment.md) · [Local machine semantics](../mathematics/execution/bounded-tm0.md)

Lean 4.36.0 checks a finite two-input control from CSLib’s single-tape transition to the local bounded TM0 runner. The same project pin also checks the legacy V1 tableau satisfiability equivalences for its own nondeterministic model. Frontier’s deterministic tableau consumes a different, multitape machine. A one-lemma compatibility trial cleared a Mathlib API mismatch and checked `evalOutput_gates` in a disposable Lake workspace at the project pin. The restricted transport below extends that result to a precise local machine fragment. Production adoption remains a separate researcher decision.

## Restricted multitape transport

[Issue #135](https://github.com/barriecooper/computational-representation-theory/issues/135) uses the accepted [PR #134 merge](https://github.com/barriecooper/computational-representation-theory/commit/db2f9500c5a331112fffc7d8bcea246b789b9299) and the same one-line compatibility patch. The [isolated consumer](https://github.com/barriecooper/computational-representation-theory/blob/2988155fcf15f20ee6eac2009f7ceeaaa9e16b41/experiments/frontier-transport/README.md) proves the representation and exact Post-to-external step correspondence for finite tables whose only successful moves are to the right on a read-only Boolean-coded tape. Frontier's clamped input head denotes the same blank as the local unbounded head past the end of the word. The finite control tracks remaining local fuel. A completed legal trace of length `j` reaches the first external halt at `j + 1`.

For every word `x` and local fuel `f`, `tableau_acceptance` identifies Frontier's output wire at `f + 1 + x.length` with the local acceptance proposition. The first added step handles terminal inspection, including at zero fuel, and the added input length guarantees the tableau length hypothesis. The simulator emits true only as it halts on local acceptance. The separate live-output control obtains a true output wire from a machine that is still live at the tested horizon. Local reduction checks cover exact and insufficient fuel, early acceptance, rejection and stuckness. Tableau controls also cover empty input at zero fuel. [Proof and audit input](https://github.com/barriecooper/computational-representation-theory/blob/2988155fcf15f20ee6eac2009f7ceeaaa9e16b41/experiments/frontier-transport/Transport.lean)

The new session retained the Lean 4.36.0 toolchain, the producer artifacts and most cached Mathlib archives. The external build and package checkouts were absent. Reconstructing the isolated consumer reproduced the documented manifest hash. A full-history source clone was superseded by a shallow fetch of the exact Frontier commit. The targeted cache request restored 2,806 retained archives and fetched 254 missing archives in 13.18 seconds wall time including the cache command's Lake environment setup. A second cache request restored four retained archives for the Post import without downloads. These are acquisition and restoration costs. The cold external target build took 195.56 seconds wall time and produced 266 external object files. It used a 235,000 KiB monitored free-space floor and finished with 4,098,972 KiB available. The first build wrapper invocation stopped before Lake because `/usr/bin/time` was absent. Shell timing resolved it.

The final `lake env` source check ran in 2.64 seconds and kernel-verified the proofs. It reported only `propext`, `Classical.choice` and `Quot.sound` for all 17 audited roots, including the upstream `evalOutput_gates`. The first combined check exposed concrete-control rewrite failures where length literals hid the list length expression. Specializing the general theorem before validating the concrete output resolved them. The final check used the repository source with warnings treated as errors. This is the implementation check in a reconstructed consumer. Independent replay remains for review. The production Lean workflow's path filter excludes the experiment and documentation.

Supporting writes and left moves requires a writable-work-tape representation and an input copy protocol or another certified representation. Before production adoption, seek a supported compatible upstream revision or correction and reproduce a normal downstream Lake installation. The unmodified native audit, succinct CNF and emitter or serializer roots remain open. The checked legacy V1 CNF equivalences remain available as a fallback.

## Writable bidirectional transport

The researcher accepted [PR #136](https://github.com/barriecooper/computational-representation-theory/pull/136) for the right-moving read-only fragment, merged at `0e7a0fe32279835346a1a7e03e646a71b1a70bb1`. [Issue #137](https://github.com/barriecooper/computational-representation-theory/issues/137) checks the writable successor experiment from that merge. The [representation and reproduction instructions](https://github.com/barriecooper/computational-representation-theory/blob/2988155fcf15f20ee6eac2009f7ceeaaa9e16b41/experiments/frontier-transport/README.md#writable-bidirectional-transport) specify the bijective symbol mapping and two initialization phases. The development uses the existing local tape frame and legal relation, CSLib's action application and Frontier's run decomposition. It proves exact initialization time, one external action per legal local step, first halt after the completed legal prefix, and the actual tableau wire equivalence for every `Table q 2`. The budget-dependent control has exactly `(q + 1) * (fuel + 1) + 2` states.

The Cloud checkout initially had the producer artifacts, Lean 4.36.0 and the standard Mathlib archive cache. The external build was absent. The experiment fetched the accepted merge, acquired pinned source archives, and reconstructed the [disposable manifest](#reproduce-the-lake-trial) with SHA-256 `3e813378884078b471d5a3036d8032bc0ce779a46c3d363f90a1890a15b007f0`. Lake's first attempt to materialize CSLib collided with the unpacked files. Checking out the verified Git revision in that disposable package and reapplying the approved PMF line resolved it. The other package checkouts came from the producer at its committed revisions. The combined cache command used the documented roots plus `Mathlib.Computability.TuringMachine.PostTuringMachine`. It restored 2,810 retained archives and fetched 254 more in 21.89 seconds wall time including Lake setup.

```sh
time lake env "$PROJECT/lean/.lake/packages/mathlib/.lake/build/bin/cache" get \
  $(cat "$ROOTS") Mathlib.Computability.TuringMachine.PostTuringMachine
time setsid timeout -k 5 480 lake --no-cache --fail-fast build \
  CslibFrontier.Computability.Circuit.Boolean.Tableau.Correct
```

The cold external build took 205.30 seconds wall time. Free disk was 7,783,392 KiB at initial inspection, 4,070,004 KiB at a build checkpoint and 3,796,368 KiB after compilation. Disk was sampled during the build. Early source probes against the narrower deterministic-run import identified coercion and dependent-rewrite issues in the step, input prefix and rewind proofs. The full import exposed a concrete-wire rewrite issue at literal lengths. Specializing the generic theorem before applying each local control resolved it.

The final [standalone checks](https://github.com/barriecooper/computational-representation-theory/blob/2988155fcf15f20ee6eac2009f7ceeaaa9e16b41/experiments/frontier-transport/README.md#reproduce) use `lean -DwarningAsError=true`. The writable source check took 3.08 seconds and the read-only check took 2.89 seconds. The 16 audited writable roots, including `evalOutput_gates`, use only `propext`, `Classical.choice` and `Quot.sound`. The 17 read-only roots pass the same audit, including the negative live-output control. The cumulative targeted build and Lean probes took under five minutes. Relative Markdown links, the Git diff and package revisions were checked against the accepted baseline and disposable manifest. The isolated source and documentation fall outside the production Lean workflow's path filter. These are implementation checks in the reconstructed patched consumer. Independent replay and an unmodified native upstream audit remain open.

Production adoption requires a supported compatible revision or upstream correction and a standard downstream installation. The existing Legacy V1 CNF fallback remains available. Succinct CNF, effective encoded construction, bit-time and effective tableau generation require separate proofs and audits.

## Ordered tableau circuit transport

The researcher accepted [PR #138](https://github.com/barriecooper/computational-representation-theory/pull/138) at merge `0e3358be7756db7a9cac3dae36d8bf9358964765`, after review at `eaadcad75d6bfd2d3e12e77853939d34a5e4b299`. [Issue #139](https://github.com/barriecooper/computational-representation-theory/issues/139) composes that bounded acceptance result with the [ordered circuit and incidence adapter](https://github.com/barriecooper/computational-representation-theory/blob/2988155fcf15f20ee6eac2009f7ceeaaa9e16b41/experiments/frontier-transport/README.md#ordered-circuit-and-incidence-transport). The upstream roots are `Program.IsCodeFrom.getElem`, `getD_evalCode_of_lt`, `getD_evalCode`, `isCodeFrom_gates`, `outWire_lt` and `evalOutput_gates`. The narrow upstream import for raw Boolean evaluation is `Boolean.EvaluationTime`. The actual tableau application also uses `Tableau.Correct` through the writable experiment. The [pinned evaluator](https://github.com/cslib-community/cslib-frontier/blob/eb7faf65e4cc45c81ec0eedc8d0932e394342066/CslibFrontier/Computability/Circuit/Encoding/Evaluation.lean) appends one result per gate and keeps the input prefix.

The Lean count uses Frontier's actual block size and includes both initial constants. The checked closed form uses `S = (q + 1) * (f + 1) + 2`. Each one-work-tape block has `94 * (2 * T + 1)` scan and column entries, `18 * S + (S + 14) * (9 * S + 1)` global entries, and `16 * (S + 5)` global-feature entries. These terms come from Frontier's [layout](https://github.com/cslib-community/cslib-frontier/blob/eb7faf65e4cc45c81ec0eedc8d0932e394342066/CslibFrontier/Computability/Circuit/Boolean/Tableau/Layout.lean) and [situations](https://github.com/cslib-community/cslib-frontier/blob/eb7faf65e4cc45c81ec0eedc8d0932e394342066/CslibFrontier/Computability/Machines/Turing/MultiTape/Feature.lean). For the global entries, the situation count is `9 * S` and the attribute count is `S + 14`. These counts concern stored entries and operand occurrences. A serializer still needs index widths, framing and correctness and cost theorems.

The checkout retained Lean 4.36.0 and the producer objects. The disposable consumer was rebuilt at Frontier `eb7faf65e4cc45c81ec0eedc8d0932e394342066`, CSLib `5d861be63267a0680e6123f6a0e90a56b4c9fc22` and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, with the documented PMF substitution as the sole source patch. The manifest hash was again `3e813378884078b471d5a3036d8032bc0ce779a46c3d363f90a1890a15b007f0`. The cache command above restored 2,810 archives and fetched 254 in 41.591 seconds wall time, including Lake environment setup. The same bounded `Tableau.Correct` target above built 266 modules in 436 seconds wall time. Free space started at 7,783,392 KiB, stayed above the monitored 235,000 KiB floor and ended at 4,108,464 KiB after the final checks.

The [three-file replay](https://github.com/barriecooper/computational-representation-theory/blob/2988155fcf15f20ee6eac2009f7ceeaaa9e16b41/experiments/frontier-transport/README.md#reproduce-the-circuit-adapter) passed with `-DwarningAsError=true` in 3.367 seconds for the read-only experiment, 3.273 seconds for the writable module build and 3.136 seconds for the adapter. The 17, 16 and 30 transitive axiom reports, respectively, contain only `propext`, `Classical.choice` and `Quot.sound` where axioms are present. Intermediate probes exposed dependent index simplification, warning-as-error diagnostics and indentation for a tableau bound. Applying congruence to the finite index equality and correcting the syntax resolved these checks. Cumulative targeted compilation stayed within ten minutes. The diff, local Markdown links and exact pins were checked. The production Lean workflow path filter excludes this experiment and its documentation.

Independent replay, unmodified native verification and normal downstream installation remain open. The legacy V1 CNF fallback is available. Effective generation, succinct CNF comparison, serialized bit costs and encoded machine time remain separate obligations.

### Local Tseitin composition

[Issue #141](https://github.com/barriecooper/computational-representation-theory/issues/141) starts from the accepted [PR #140 merge](https://github.com/barriecooper/computational-representation-theory/commit/54ebe6fd8f3bcb540ffac3179e7d522a87bc10c6), reviewed at `1cc5f385f6f9fe8940e882c8b07c40c21ed63c34`. The [isolated source](https://github.com/barriecooper/computational-representation-theory/blob/2988155fcf15f20ee6eac2009f7ceeaaa9e16b41/experiments/frontier-transport/TableauCNF.lean) uses the existing circuit, incidence and bounded-acceptance correspondence. It instantiates the local fixed-input existence and uniqueness theorems, existential-input equisatisfiability and emitted-list bounds. In the pinned `Std.Sat.CNF`, satisfaction means formula evaluation returns true for a Boolean valuation on the declared type. The new type is `Fin V`. The input agreement predicate remains external to the emitted clauses. [Statements, bounds and reproduction](https://github.com/barriecooper/computational-representation-theory/blob/2988155fcf15f20ee6eac2009f7ceeaaa9e16b41/experiments/frontier-transport/README.md#local-tseitin-composition)

A bounded source check found the published [Frontier revision `4f395a7`](https://github.com/cslib-community/cslib-frontier/commit/4f395a73378a5ccaf83b5ad6b26875b4955f9080). Its toolchain is Lean 4.36.0 and its manifest matches the project's Mathlib pin and inherited dependency revisions. It pins CSLib [`22b3963`](https://github.com/leanprover/cslib/commit/22b39634cb3dc80d829683ad1f65c5680b722309), tagged `v4.36.0`, whose PMF proof uses `Finset.nonempty_iff_ne_empty.1 hs`. The older Frontier source contains `evalOutput_gates` and has layout changes relative to the accepted revision. Current Frontier head `e4e2ea62ff2477eac96171a0ebdb0a139dca0a19` still declares Lean 4.37.0-rc1, CSLib `5d861be` and Mathlib `31ce06e`. The older pair is a candidate for a separately commissioned compatibility check. A clean downstream install and replay of the experiment at that revision remain unverified. The check used Git history and immutable source and manifests, without an alternate build.

The disposable external build was absent at startup. Standard cache restoration unpacked 2,810 retained and 254 downloaded archives in 33.253 seconds. The bounded `lake --no-cache --fail-fast build CslibFrontier.Computability.Circuit.Boolean.Tableau.Correct` built 266 modules in 301.003 seconds. The final preflight verified Lean and Lake 4.36.0, Frontier and every package revision, the manifest SHA-256 `3e813378884078b471d5a3036d8032bc0ce779a46c3d363f90a1890a15b007f0`, all checkout changes and absence of unexpected source. CSLib had exactly the approved PMF substitution. The cache invocation began before the substitution was applied and emitted no warning. The dependency build used ordinary Lake policy and emitted the one approved dirty-CSLib diagnostic. Observed free space was 7,782,920 KiB initially and 3,848,756 KiB at final replay.

The [replay block](https://github.com/barriecooper/computational-representation-theory/blob/2988155fcf15f20ee6eac2009f7ceeaaa9e16b41/experiments/frontier-transport/README.md#reproduce-the-circuit-adapter) completed all four Lean checks with `-DwarningAsError=true` in 2.682, 2.733, 2.658 and 1.695 seconds wall time. It compiled `WritableTransport.olean` and `CircuitTransport.olean` into the isolated search path. The 83 transitive audit reports, including the previous 63, contain only `propext`, `Classical.choice` and `Quot.sound`. Both streams were retained with Bash pipefail. The sole final replay warning was Lake's `warning: cslib: repository has local changes:` with its package path. Two early attempts at the concrete controls were stopped after Lean began costly elaboration, and a prefix check exposed the missing `noncomputable` modifier on the wire count. Generic satisfiability predicates keep control proofs from expanding the concrete tableaux. The path-filtered Lean workflow does not cover the isolated source. Experiment setup, cold dependency build and incremental proof checks are recorded separately.

The experiment establishes the stored bounds in numeric fuel, input length and table state parameter. Input-fixing clauses, an effective encoded generator, native audit, clean downstream installation and Frontier's succinct CNF comparison remain open. Legacy V1 remains the fallback.

### Effective representation checkpoint

[Issue #143](https://github.com/barriecooper/computational-representation-theory/issues/143) continues the same thread from the accepted [PR #142 merge](https://github.com/barriecooper/computational-representation-theory/commit/b6cd126c6cc0242286e7182d85f4fe0879021998), reviewed at `cf0890413690b8dca4effa2ce25d2f69893e834a`. The previous patched dependency objects, package checkouts, toolchain and Mathlib archives survived. The tracked tree and the new branch baseline were clean. Preflight checked the executable Lean and Lake version, exact Frontier and package revisions, full tracked changes and unexpected untracked source. The patched manifest hash and sole CSLib PMF diff matched the accepted record. No environment refresh or patched dependency rebuild was needed. The clean trial was a separate setup cost. This is one observation of retention and scope, with no causal comparison of thread or commission sizes. [Commission and thread decision](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7395624929)

#### Clean pinned Frontier trial

The candidate was the unmodified Frontier checkout at `4f395a73378a5ccaf83b5ad6b26875b4955f9080` with its own manifest SHA-256 `ab8e6090d90bb1d4f2a02006e65da93fe7a641065d09d4ebc988bb08ae72d0bf`. Its CSLib pin was `22b39634cb3dc80d829683ad1f65c5680b722309` and used `Finset.nonempty_iff_ne_empty.1 hs` at PMF line 59. Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` matched the producer. The trial used clean checkouts at every revision in that manifest and the same standard Mathlib cache command and root list as the pinned replay. Git object sharing reused source objects only. The candidate had no patched Lean build objects. Cache restoration took 20.729 seconds wall time.

From the clean checkout, `lake --no-cache --fail-fast build CslibFrontier.Computability.Circuit.Boolean.Tableau.Correct` completed. During the first pass the disk guard triggered at 347,260 KiB. The timeout subprocess had its own process group and was explicitly stopped before continuation. The same target resumed from the candidate's own incremental objects for 31.040 seconds and completed. The combined external compilation span was under six minutes based on the build logs. The recorded free-space low during that build was 309,820 KiB, above the 235,000 KiB floor. No warnings appeared in the clean cache, build or source replay. Raw source diff showed changes in layout and writer proofs. Replaying the original sources verified the actual output, validity and exact wire-count results at the candidate pin without changing either proof baseline. The clean Lake build and experiment replay establish this path for the isolated code. Standard downstream Lake installation and adoption still require review.

The [seven-source replay](https://github.com/barriecooper/computational-representation-theory/blob/2988155fcf15f20ee6eac2009f7ceeaaa9e16b41/experiments/frontier-transport/README.md#reproduce-the-circuit-adapter) compiled actual module objects before their consumers. Both runs used `-DwarningAsError=true` with both streams retained under Bash pipefail. Each replay printed 133 transitive axiom reports containing only `propext`, `Classical.choice` and `Quot.sound`. The patched replay contained the one approved dirty-CSLib warning. The clean replay contained none. These are implementation checks. Independent replay remains open. The production workflow path filter excludes this experiment.

#### Explicit inputs, finite records and bit framing

[FixedTableauCNF.lean](https://github.com/barriecooper/computational-representation-theory/blob/2988155fcf15f20ee6eac2009f7ceeaaa9e16b41/experiments/frontier-transport/FixedTableauCNF.lean) proves exact prefix membership, semantic equivalence of the unit clauses and agreement, existence and uniqueness for the actual fixed formula, and exact appended counts. Its controls use the same length and fuel with an accepting and rejecting bit, plus insufficient fuel and empty input. [ExecutableCNF.lean](https://github.com/barriecooper/computational-representation-theory/blob/2988155fcf15f20ee6eac2009f7ceeaaa9e16b41/experiments/frontier-transport/ExecutableCNF.lean) validates explicit gate code and emits that very CNF and its bit encoding. The typed reader checks the gamma header, verifies index range, and recovers clause and literal order. The SAT interpretation of those bits is checked against the local legal acceptance theorem. The bit writer is executable from the explicit list and output index, and the size envelope holds for any polynomially bounded numeric fuel function. Malformed code and malformed framing have separate checked controls.

[ControlTable.lean](https://github.com/barriecooper/computational-representation-theory/blob/2988155fcf15f20ee6eac2009f7ceeaaa9e16b41/experiments/frontier-transport/ControlTable.lean) enumerates the action function as exactly `9*S` executable finite records using one transition computation per record in its indexed enumeration. Control coordinates are row-major state and remaining fuel followed by the two administrative codes. Input and work symbols use 0 for blank, 1 for false and 2 for true. The action records include signed movements, an optional write symbol, optional Boolean output and optional next control index. The decoder proves equality with the actual one-tape transition at every observation. This tariff counts transition invocations, without assigning bit costs to indexing, finite table access or output operations.

One precise input interface for a future bit-level constructor would use gamma-coded `q+1` and then `q+1` rows of the local table. Row tags `00`, `01` and `10` denote accept, reject and active. An active row has three entries in symbol order, with a presence bit on each. Present entries contain a destination in the least width with room for `q+1` states and a two-bit action tag for left, right or write. A write also carries the two-bit symbol code. Reserved tags and indices outside the declared range are rejected. A zero-terminated unary field for each of `n` and `f` would expose their numeric cost. A fixed-input SAT request would then carry exactly `n` raw bits. This grammar specifies a possible next boundary. The checked input to the transition enumerator is the existing typed local table and numeric fuel. No decoder for the proposed table grammar is used.

#### Upstream writer and the remaining seam

The [pinned CircuitValue writer](https://github.com/cslib-community/cslib-frontier/blob/eb7faf65e4cc45c81ec0eedc8d0932e394342066/CslibFrontier/Computability/Complexity/Problems/CircuitValue/Completeness.lean) states `computableInLogSpace_tableauInstance` for a fixed `MultiTapeTM` with finite decidable states and fixed `C,d`. It takes `encDelimited encBits` and outputs `encCircuitValue` for horizon `C*(n+1)^d+n+1`. The encoding theorem exposes a unary length prefix, doubly framed gate chunks and output index, followed by the input word. A length-only family needs a checked projection that removes that word, and the accepted horizon and budget-dependent machine need their own construction or checked padding and reindexing. The actual `gateCode` and `gates` definitions use noncomputable layout and action operations. The finite transition table does not identify its numbering with `sitOf`, finite layout enumeration or `actionOf`. The typed CNF writer starts just beyond that missing projection.

A direct `lake env lean -DwarningAsError=true` probe of `CircuitValue.Completeness` on the patched consumer failed at the absent `Completeness.olean`. A source traversal from that root found 86 reachable modules without retained objects, stopping at already compiled imports. That additional closure was outside the remaining guarded disk headroom after the clean trial. Its logspace theorem is source evidence here. The legacy `paddedDirectUnrollingCode_mem_FL` result operates on unary lengths under its own machine, padding and code format. It remains an independently identified fallback, as do the legacy nondeterministic tableau CNF equivalences. No new writer or legacy root was assumed in the checked composition.

A per-length polynomial bound and executable downstream layer do not supply an end-to-end generator. The remaining proof must connect effective state and action indexing to the same ordered gates or prove a semantics-preserving projection, build that construction under a precise length and fuel encoding, and charge the resulting gate/CNF writer. Parser fuel and output length above do not charge integer arithmetic or list and table access.
Early checks caught a finite-index elaboration error in the suffix proof, an append projection that needed an explicit array-level rewrite, and list-framing simp lemmas that needed the intended widths supplied. The final checked source uses a generic gate-constructor exclusion, explicit projections and fixed-width rewrites. These proof checks were incremental with diagnostics retained. No extra dependency rebuild was used to resolve them.


### Explicit numbering checkpoint

The [continuation decision](https://github.com/barriecooper/computational-representation-theory/issues/143#issuecomment-7396185072) accepts [PR #144](https://github.com/barriecooper/computational-representation-theory/pull/144) at merge `f4bfe04b98bd7bed2b1e3e4c6ec08d9ffeab0558` and prefers the verified clean isolated pin. This checkpoint continued in the same thread with the clean objects retained. Preflight checked the full tracked and untracked status, every checkout revision, Lean 4.36.0, and manifest SHA-256 `ab8e6090d90bb1d4f2a02006e65da93fe7a641065d09d4ebc988bb08ae72d0bf`. It recorded object digests for `Basic`, `Layout` and `Correct`. The retained `Correct.olean` digest was `f442f92c161e637f633442c25a55fc7ecce09c1012181d818db03d725e70beb7`. The exact `lake --no-build --no-cache --fail-fast build CslibFrontier.Computability.Circuit.Boolean.Tableau.Correct` check reported all 6,654 jobs up to date in 2.626 seconds wall time. No external dependencies were compiled, no cache was reacquired, and retained patched artifacts were left available. The prior clean build costs belong to the previous checkpoint.

[IndexedTableau.lean](https://github.com/barriecooper/computational-representation-theory/blob/2988155fcf15f20ee6eac2009f7ceeaaa9e16b41/experiments/frontier-transport/IndexedTableau.lean) isolates the uses of `Fintype.equivFin` in `sitOf`, `attrIdx` and `GFeat.idx`, including the inverse decoders. In this Mathlib revision `equivFin` takes `Trunc.out` of a list enumeration, so the library exposes a bijection without specifying a canonical permutation. The executable definitions take the three bijections as inputs and retain Frontier's offset arithmetic, feature terms and reference guards. At the Frontier bijections they reproduce `posOf`, offset and reference resolution, each gate and the complete ordered list. The output index reduces directly to the out-feature arithmetic. For the writable machine, decoding a finite record recovers `actionOf` via `MultiTapeTM.tr_ofTr`, so every attribute test has exactly the existing truth value.

The concrete situation index is the existing transition-record index. The attributes use the upstream proxy sum and executable indices for the optional state, movement, work write and output. The action lookup and each index are constructive. An order swap gives a checked difference at an initial constant. This demonstrates why an unproved equality of bijections would be substantive. The checked complete attribute fold is invariant under situation permutations and gives the attribute of the active situation under the one-hot hypothesis. The remaining proof must connect that fold to the actual gates at the completed attribute positions, then transport the scan and feature invariants through time for the executable order. The current SAT theorem instantiates the enumerator at Frontier's three bijections. It gives a conditional correctness interface for an executable supplier of those bijections, and no correctness theorem yet for the separate concrete numbering.

[CNFHeader.lean](https://github.com/barriecooper/computational-representation-theory/blob/2988155fcf15f20ee6eac2009f7ceeaaa9e16b41/experiments/frontier-transport/CNFHeader.lean) recovers the declared wire count from the gamma header, reuses the typed payload reader and proves SAT equivalence from the bits alone for the numbered writer at Frontier's order. An executable precheck rejects formulas containing zero-length clauses or clauses longer than three. Controls cover malformed headers, the invalid empty clause, the first block boundary, swapping initial state slots, and move, write and terminal action records. The gate generator uses precisely the existing horizon and stored gate count. Its explicit numeric tariff counts `9*S` table-entry queries and `V-n` gate queries. Gate terms depend on at most one numbered action query each. The supplied word enters at fixed-input clause construction. A charged encoding model for arithmetic and data access, a verified semantic bridge for the concrete order, and the input grammar decoder remain open. The writer closure and legacy fallback retain the scope documented at the [previous checkpoint](#effective-representation-checkpoint).

Early incremental checks resolved a blocked layout rewrite under let bindings, a range cast for the attribute proxy, a recursion limit on the block-boundary control, and simplification over the decoded header and clause-width check. The boundary controls query individual gates with a local recursion bound. The [nine-source replay](https://github.com/barriecooper/computational-representation-theory/blob/2988155fcf15f20ee6eac2009f7ceeaaa9e16b41/experiments/frontier-transport/README.md#reproduce-the-circuit-adapter) used the actual compiled modules, `-DwarningAsError=true` and both streams captured under Bash pipefail. Checks took 2.736, 2.676, 2.808, 1.822, 1.734, 2.775, 1.762, 2.522 and 1.596 seconds wall time. All 168 transitive axiom reports used only `propext`, `Classical.choice` and `Quot.sound`, and the clean run emitted no warnings. Free space was 299,876 KiB before work and 292,368 KiB at final verification, above the 235,000 KiB floor. No production sources, pins or workflows changed. The path-filtered production CI workflow excludes the isolated sources.

### Numbering invariance and concrete generator

This checkpoint resolves the gate-enumeration and semantic-refinement gaps recorded above. For the remaining encoded construction and cost obligations, see the [architecture comparison](machine-to-circuit-architecture.md).

The [continuation decision](https://github.com/barriecooper/computational-representation-theory/issues/143#issuecomment-7396548096) accepts [PR #145](https://github.com/barriecooper/computational-representation-theory/pull/145) at merge `59f4a90262bbfa3a25e893b02562f6647a984414` after review at `80fce68435b959a1bf4ed35e1dcf9f39265852e2`. The preferred clean build survived in the same thread. The experiment uses the same Frontier and CSLib revisions, Lean 4.36.0 and candidate manifest hash as the preceding [clean check](#explicit-numbering-checkpoint). Preflight verified clean tracked and untracked source, every package revision, the manifest digest and byte-identical retained `Basic.olean`, `Layout.olean` and `Correct.olean`. The `lake --no-build --no-cache --fail-fast build CslibFrontier.Computability.Circuit.Boolean.Tableau.Correct` check again found all 6,654 jobs up to date in 2.807 seconds wall time. No external compilation, cache acquisition, cleanup or pin change was required.

The [pinned layout](https://github.com/cslib-community/cslib-frontier/blob/4f395a73378a5ccaf83b5ad6b26875b4955f9080/CslibFrontier/Computability/Circuit/Boolean/Tableau/Layout.lean) provides ordering-independent arithmetic for scan and column positions. Its global decoding uses fixed finite equivalences. The [pinned gate guards](https://github.com/cslib-community/cslib-frontier/blob/4f395a73378a5ccaf83b5ad6b26875b4955f9080/CslibFrontier/Computability/Circuit/Boolean/Tableau/Basic.lean) classify references to previous blocks, earlier current regions and preceding gates in the same gadget. The numbered layout reuses those arithmetic lemmas and extends the guard proof to arbitrary bijections. A shared reference classification identifies the admissible previous and current named features. The generated list satisfies the actual ordered-program validity predicate, and each argument lookup in the trace equation returns an in-range earlier reference.

In [Frontier’s correctness proof](https://github.com/cslib-community/cslib-frontier/blob/4f395a73378a5ccaf83b5ad6b26875b4955f9080/CslibFrontier/Computability/Circuit/Boolean/Tableau/Correct.lean), the scan, attribute and feature gadget equations are private and tied to its chosen list and wire function. Its public feature meanings and machine invariant can be used after comparing ordered evaluators. The continuation proves the actual numbered situation conjunction and attribute-prefix OR equations, then transports completed features between arbitrary numberings. The comparison starts with the same initialization, uses a column induction for the scan, compares named situations after decoding and uses a permutation of the complete situation fold at each attribute. It compares the feature gadget terms using only the resulting completed attributes, current scans and previous named features. This avoids a second proof of the machine step laws. Frontier's public invariant supplies the reference configuration at each time. A halted state makes every numbered situation indicator and attribute prefix false. The public halted-step theorem yields persistence of the named state, output and tape features.

The [concrete generator](https://github.com/barriecooper/computational-representation-theory/blob/2988155fcf15f20ee6eac2009f7ceeaaa9e16b41/experiments/frontier-transport/ConcreteTableauSAT.lean) is a Lean function from the typed local table, numeric length and fuel, and fixed Boolean input to a bare CNF bitstring. It uses only the executable mixed-radix numbering. The accepted bounded legal trace theorem, the local Tseitin and input-unit theorems and the self-describing CNF semantics give an unconditional SAT equivalence at that order. The fixed formula also retains uniqueness of the satisfying assignment. The previous exact gate polynomial and the new exact declared variable count apply. The clause and literal bounds follow from the actual numbered circuit and appended units. The size-family theorem is for a fixed table and a polynomially bounded numeric fuel schedule. A source-level unit tariff counts the actual enumerated transition records, gate rows and operand positions, emitted clauses and literal occurrences, and written bits. The tariff has a checked polynomial bound in numeric parameters. It leaves indexing, arithmetic, the host representation and bit-machine execution costs open.

The [fourteen-source replay](https://github.com/barriecooper/computational-representation-theory/blob/2988155fcf15f20ee6eac2009f7ceeaaa9e16b41/experiments/frontier-transport/README.md#reproduce-the-circuit-adapter) uses warnings-as-errors, isolated compiled module objects and both streams captured under Bash pipefail. Early incremental checks resolved finite-index casts, guard simplifications and arithmetic normalization under let-bound ranges. Concrete acceptance controls specialize the theorem on write, move, reject, exhaustion and terminal empty-input cases. They do not expand large concrete tableaux in kernel proofs. The prior boundary and changed-order controls also replay. All fourteen sources passed and emitted 221 transitive reports with only `propext`, `Classical.choice` and `Quot.sound`. No warning appeared. The standalone `#eval` smoke check generated 429,875 bits for the empty, zero-fuel accepting table and recovered 5,266 declared variables, equal to the wire polynomial. The probe took 5.480 seconds wall time including startup and imports. Free space went from 292,172 KiB at startup to 278,268 KiB at final verification, above the 235,000 KiB floor. The production workflow path filter excludes this isolated experiment. The remaining construction scope is an encoded input grammar and a charged end-to-end machine construction in a specified model. Legacy V1 and the prior source-only writer assessment remain available.

### Warning inventory

The retained cold build log and final three-file replay log each contain one Lake warning. The focused review replay reproduced it once per command below.

```text
warning: cslib: repository has local changes:
  /workspace/scratch/issue139/.lake/packages/cslib
```

| Command | Observed diagnostics |
| --- | --- |
| `lake env "$PROJECT/lean/.lake/packages/mathlib/.lake/build/bin/cache" get Mathlib.Computability.TuringMachine.PostTuringMachine` | Lake reported the dirty checkout while loading the environment. The cache command reported `No files to download` and `Already decompressed 721 file(s)`. |
| `lake --no-cache --fail-fast build CslibFrontier.Computability.Circuit.Boolean.Tableau.Correct` | Lake reported the same warning in the retained cold build and the incremental review build. The dependency target used normal Lake warning policy. |
| [Three-file replay](https://github.com/barriecooper/computational-representation-theory/blob/2988155fcf15f20ee6eac2009f7ceeaaa9e16b41/experiments/frontier-transport/README.md#reproduce-the-circuit-adapter) | The outer `lake env` reported the same warning before invoking Lean. All three Lean invocations passed with `-DwarningAsError=true`, with zero Lean warnings and all 63 axiom reports. |

The package's only dirty file is `Cslib/Probability/PMF.lean:59`, where the approved substitution uses `Finset.nonempty_iff_ne_empty.mp hs` at the producer's Mathlib pin. Eliminating the warning requires an approved compatible upstream revision or upstream correction and a clean standard downstream installation. That decision remains open. The expected Lake warning stays visible in the replay log. The manifest hash and checkout revisions matched. The captured final build, cache probe and final source replay showed no additional manifest, cache, deprecation, linter, unused-variable or compiler warnings. The narrow cache probe reused the retained archives. The incremental build took 4.348 seconds. The read-only, writable and adapter checks took 7.033, 2.669 and 2.544 seconds during that replay.

Historical `lean -DwarningAsError=true` diagnostics were resolved before the final replay. In the scratch `CoreProbe.lean`, the first check reported `This simp argument is unused:` at 77:57 and 110:57, and `` `simp` already closes the goal `` at 106:49. The second check reported `This simp argument is unused:` at 56:29. The first full adapter check reported `` `dif_neg` has been deprecated: Use `dite_eq_right` instead `` at `CircuitTransport.lean:56:6` and `This simp argument is unused:` at 77:26. The final source uses `dite_eq_right` and removes the redundant tactic arguments. That same intermediate check reported a parser error at 183:88 and a downstream `` declaration uses `sorry` `` at 186:8 after the tableau bound failed to parse. Fixing the indentation removed both diagnostics. The final replay uses the existing linter and axiom policies.

## One-lemma Lake trial

The researcher accepted PR #133 at `4c789e1c487f82f0163358eb3ac4796e226b1547` and authorized a single disposable source change and targeted build. [Commission](https://github.com/barriecooper/computational-representation-theory/issues/131#issuecomment-7389335333)

The retained Lake workspace matched the Frontier, CSLib and Mathlib commits documented below. Its experimental manifest still hashed to `3e813378884078b471d5a3036d8032bc0ce779a46c3d363f90a1890a15b007f0`, and the build used the same Lean 4.36.0 executable at revision `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The workspace started with 69 external object files, a 184 MiB Mathlib archive cache and 824,836 KiB free. No downloads or cache restores were needed for this trial.

At CSLib `5d861be63267a0680e6123f6a0e90a56b4c9fc22`, apply only the following change in the disposable package. The older lemma runs from nonemptiness to inequality with the empty set, as required by `hs : s.Nonempty`. [Original source](https://github.com/leanprover/cslib/blob/5d861be63267a0680e6123f6a0e90a56b4c9fc22/Cslib/Probability/PMF.lean#L59)

```diff
--- a/Cslib/Probability/PMF.lean
+++ b/Cslib/Probability/PMF.lean
@@ -59 +59 @@
-        Finset.ne_empty_iff_nonempty.2 hs
+        Finset.nonempty_iff_ne_empty.mp hs
```

With the same writable cache directories as below, run `timeout -k 5 590 lake --no-cache --fail-fast build CslibFrontier.Computability.Circuit.Boolean.Tableau.Correct`. The wrapper checked free disk each second and terminated the build process group below 235,000 KiB. If compilation succeeds, run the same standalone `TableauAudit.lean` with `timeout 45 lake env lean TableauAudit.lean`.

### Checked result

Lake built the patched `Cslib.Probability.PMF` module in 7.1 seconds and completed the full targeted build in 248.32 seconds. It built 197 new modules and finished with 266 external object files. The disposable checkout occupied 3.5 GiB, plus the 184 MiB Mathlib archive cache and 15 MiB Lake cache. Free disk at closeout was 486,200 KiB. The large closure illustrates the cost of importing a deterministic tableau through general machine and probability infrastructure. Supported Mathlib cache acquisition enabled the result, while narrowing the dependency boundary remains a separate upstream investigation.

The exact audit exited 0 in 10.94 seconds and reported the following signature and allowed transitive axioms.

```text
@Cslib.Circuits.Boolean.Tableau.evalOutput_gates : ∀ {k : ℕ} {State : Type} [inst : Fintype State]
  [inst_1 : DecidableEq State] (tm : Turing.MultiTapeTM k Bool State) {T : ℕ} {x : List Bool},
  x.length < 2 * T →
    Cslib.Circuits.Boolean.evalOutput x (Cslib.Circuits.Boolean.Tableau.gates tm x.length T)
        (Cslib.Circuits.Boolean.Tableau.outWire k State x.length T) =
      decide (Turing.OutView.ofList (Turing.MultiTapeTM.runFrom (tm.initCfg x) T).output = Turing.OutView.one true)
'Cslib.Circuits.Boolean.Tableau.evalOutput_gates' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The theorem identifies the output wire with the singleton true output at horizon `T` when `x.length < 2 * T`. A live machine can already have that output. A separate adapter would need to prove the link to a halted accepting state, including initial encoding, tape and head correspondence, counted steps and terminal padding. This audit supplies evidence for the patched isolated import only. Unmodified native-pin verification, production dependency adoption, adjacent succinct CNF roots, and effective generation remain open.

The proposed foundation decision is to review this audited deterministic root as the target for a separately commissioned restricted transport proof. For an unmodified import, seek an upstream-supported compatibility correction or a compatible revision and re-audit the same root. Native-pin compute and cache access remain a separate route. Retain the accepted legacy V1 tableau correctness results for the nondeterministic CNF fallback.

## Follow-up tableau import checkpoint

PR #132 was accepted and merged at `1577d4643aeb755b75b8ad59cb68a49e0a9f90e0`. The follow-up targets only the module containing `evalOutput_gates`. [Researcher acceptance and commission](https://github.com/barriecooper/computational-representation-theory/issues/131#issuecomment-7388690869)

The same running Cloud instance and configuration version persisted from the previous trial. The workspace still held the original Lean 4.36.0 executable outside PATH, the prebuilt project Mathlib cache, and the previous disposable checkouts. There was no refreshed native Frontier toolchain. The current configuration version matched the published version. At the start, overlay space was 1.9 GiB and the CPU quota was two cores. The former temporary legacy toolchain was archived and verified locally to make 3.6 GiB available, without a new toolchain download.

| Route | Acquisition decision |
| --- | --- |
| Native Frontier, Lean 4.37.0-rc1 and its unchanged manifest | The archived native checkout retained 393 Mathlib object files in the estimated target closure, with 2,378 missing. Its two configured artifact-cache origins still failed at the proxy with `curl: (56) CONNECT tunnel failed, response 403`. The prior native toolchain had taken about 3.3 GiB unpacked. A 659,694,066-byte download and another partial native build had no new cache or resource basis. |
| Project Lean 4.36.0, disposable Lake manifest | The estimated target closure contained 2,769 Mathlib modules, of which 2,517 had object files in the project cache. The standard cache service returned HTTP 200 for the exact missing `PFunctor.Univariate.Basic` artifact, and the explicit root request downloaded all 3,060 archives in 25.9 seconds (184 MiB), including Mathlib dependency archives. Lake restored the archives in the isolated checkout. The extraction phase reported 15.3 seconds. |

Coverage counts come from walking imports transitively from `CslibFrontier.Computability.Circuit.Boolean.Tableau.Correct` in each pinned source tree, excluding block comments and counting existing `.olean` files at the matching pin. They are estimates of coverage. Lake determines actual compatibility and freshness. The cache was already configured for the project, but requesting the explicit Mathlib roots and narrowing the Frontier target changed the inputs to this trial.

### Result and next decision

The project-pin Lake build exited 1 after 67.9 seconds, with 69 external module artifacts present. The first required failure was:

```text
error: Cslib/Probability/PMF.lean:59:8: Unknown constant `Finset.ne_empty_iff_nonempty`
Some required targets logged failures:
- Cslib.Probability.PMF
error: build failed
```

The dependency path runs through `Tableau.Correct` → Boolean `EvaluationTime` → encoding `EvaluationTime` → multitape `Complexity.PolyTime.List` → `Internal.DegreeClosure` → `Internal.KernelAppend` → `Machine.Sequential` → Frontier `Probability.PMF.Bind` and `Probability.PMF` → CSLib `Probability.PMF`. Thus the deterministic tableau currently imports a probability prerequisite. [Failing CSLib source](https://github.com/leanprover/cslib/blob/5d861be63267a0680e6123f6a0e90a56b4c9fc22/Cslib/Probability/PMF.lean#L59)

A 2.63-second `lake env lean NameCheck.lean` diagnostic imported `Mathlib.Data.Finset.Empty` and checked both names. Lean printed `Finset.nonempty_iff_ne_empty : s.Nonempty ↔ s ≠ ∅`, then returned `unknownIdentifier` for `Finset.ne_empty_iff_nonempty`. The latter name exists in Frontier’s native Mathlib revision. In a future approved disposable compatibility test, the exact candidate replacement for `Finset.ne_empty_iff_nonempty.2 hs` is `Finset.nonempty_iff_ne_empty.mp hs`. The build identifies the first incompatibility of this source and manifest combination. Resolving it leaves later dependencies to check. [Project Mathlib lemma](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finset/Empty.lean#L144) · [Native Mathlib lemma](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Data/Finset/Empty.lean#L145)

The workspace occupied 3.2 GiB after the trial, plus the 184 MiB compressed Mathlib cache and 14 MiB Lake cache. About 806 MiB remained free. Based on the source walk, about 197 external modules in the target closure still lacked artifacts. At the observed build growth of about 75 MiB for the first 69 artifacts, proportional growth would be about 215 MiB more. This is a storage planning estimate. It excludes transient build space and differences in module size and compile time. The native alternative would need a larger workspace for the approximately 3.3 GiB toolchain and dependency artifacts, with access to an exact supported Frontier cache. A fresh workspace with at least 8 GiB free is a starting allocation to measure, subject to researcher approval.

The root did not build in this unmodified trial. The later patched audit is recorded above. The nearby succinct CNF roots remain open. The trial stopped at the first required failure without patching or retrying. Retain the accepted legacy V1 tableau evidence for bounded CNF correctness. If the researcher chooses to continue the Frontier route, the narrowest measured next option is a disposable one-lemma compatibility trial against the existing cache, followed by the same target and axiom check if it builds. A native audit with a supported cache remains a separate way to assess the published pins.

### Reproduce the Lake trial

Use the immutable Frontier and CSLib revisions in the native manifest below. At the accepted producer checkout, use its Lean 4.36.0 toolchain, put the actual toolchain binaries on PATH and set `PROBE_PRODUCER` to its `lean/` directory. In a disposable Frontier checkout at `eb7faf65e4cc45c81ec0eedc8d0932e394342066`, use the project toolchain file and construct the experimental manifest as follows.

```sh
cp "$PROBE_PRODUCER/lean-toolchain" lean-toolchain
jq --slurpfile producer "$PROBE_PRODUCER/lake-manifest.json" \
  '.packages = ([(.packages[] | select(.name == "cslib"))] +
    ($producer[0].packages | map(.inherited = true)))' \
  lake-manifest.json > same-manifest.json
mv same-manifest.json lake-manifest.json
sha256sum lake-manifest.json
```

The manifest SHA-256 was `3e813378884078b471d5a3036d8032bc0ce779a46c3d363f90a1890a15b007f0`. CSLib remains at `5d861be63267a0680e6123f6a0e90a56b4c9fc22`. Mathlib and every other dependency are taken from the producer’s committed manifest. Populate `.lake/packages` with writable checkouts at those exact revisions. The trial cloned the existing verified checkouts with `git clone --shared`, then set each clone’s `origin` to the URL in the experimental manifest. Only the disposable Frontier toolchain and manifest were edited.

Set `XDG_CACHE_HOME`, `LAKE_CACHE_DIR` and `MATHLIB_CACHE_DIR` to writable paths in the disposable workspace. The trial used the existing project-built Mathlib cache executable, `$PROBE_PRODUCER/.lake/packages/mathlib/.lake/build/bin/cache`. In the producer, `lake env <cache-executable> get- $(cat "$ROOTS")` downloaded archives only. In the disposable Frontier checkout, `lake env <cache-executable> get $(cat "$ROOTS")` restored them. Here `ROOTS` is the absolute path to the following module list.

<details>
<summary>Explicit Mathlib cache roots</summary>

```text
Mathlib.Algebra.BigOperators.Fin
Mathlib.Algebra.BigOperators.Group.Finset.Basic
Mathlib.Algebra.BigOperators.Group.Finset.Defs
Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
Mathlib.Algebra.BigOperators.Intervals
Mathlib.Algebra.BigOperators.Module
Mathlib.Algebra.BigOperators.Ring.Finset
Mathlib.Algebra.Module.Defs
Mathlib.Algebra.Order.Archimedean.Real.Basic
Mathlib.Algebra.Order.BigOperators.Group.Finset
Mathlib.Algebra.Order.Group.Abs
Mathlib.Algebra.Order.Group.Int
Mathlib.Algebra.Order.Group.Nat
Mathlib.Algebra.Order.Monoid.Unbundled.Pow
Mathlib.Algebra.Order.Ring.GeomSum
Mathlib.Algebra.Order.Ring.Nat
Mathlib.Algebra.Order.Ring.Pow
Mathlib.Algebra.Polynomial.Eval.Defs
Mathlib.Algebra.Ring.BooleanRing
Mathlib.Algebra.Ring.Int.Defs
Mathlib.Algebra.Ring.Nat
Mathlib.Analysis.Asymptotics.Lemmas
Mathlib.Basic.Finite.Prod
Mathlib.Basic.Finite.Sum
Mathlib.Basic.Real.Basic
Mathlib.Basic.Sign.Defs
Mathlib.Data.Fin.Basic
Mathlib.Data.Fin.Tuple.Basic
Mathlib.Data.Fin.Tuple.Embedding
Mathlib.Data.Fin.VecNotation
Mathlib.Data.Finset.Image
Mathlib.Data.Finset.Insert
Mathlib.Data.Finset.Piecewise
Mathlib.Data.Finset.SDiff
Mathlib.Data.Finset.Sort
Mathlib.Data.Finset.Union
Mathlib.Data.Fintype.Basic
Mathlib.Data.Fintype.BigOperators
Mathlib.Data.Fintype.Card
Mathlib.Data.Fintype.EquivFin
Mathlib.Data.Fintype.Inv
Mathlib.Data.Fintype.Option
Mathlib.Data.Fintype.Order
Mathlib.Data.Fintype.Pi
Mathlib.Data.Fintype.Powerset
Mathlib.Data.Fintype.Prod
Mathlib.Data.Fintype.Sum
Mathlib.Data.Int.Interval
Mathlib.Data.List.Basic
Mathlib.Data.List.DropRight
Mathlib.Data.List.Forall2
Mathlib.Data.List.GetD
Mathlib.Data.List.Induction
Mathlib.Data.List.Infix
Mathlib.Data.List.Lex
Mathlib.Data.List.MinMax
Mathlib.Data.List.OfFn
Mathlib.Data.List.TakeDrop
Mathlib.Data.Matrix.Mul
Mathlib.Data.Nat.Basic
Mathlib.Data.Nat.Bits
Mathlib.Data.Nat.Bitwise
Mathlib.Data.Nat.Choose.Basic
Mathlib.Data.Nat.Choose.Sum
Mathlib.Data.Nat.Factorial.Basic
Mathlib.Data.Nat.Log
Mathlib.Data.Nat.ModEq
Mathlib.Data.Nat.Pairing
Mathlib.Data.Nat.Size
Mathlib.Data.PFunctor.Univariate.Basic
Mathlib.Data.Set.Card
Mathlib.Data.Set.Function
Mathlib.Data.ZMod.Basic
Mathlib.InformationTheory.Hamming
Mathlib.Init
Mathlib.Logic.Embedding.Basic
Mathlib.Logic.Equiv.Fin.Basic
Mathlib.Logic.Function.DependsOn
Mathlib.Order.Interval.Finset.Fin
Mathlib.Order.Interval.Finset.Nat
Mathlib.Order.Lattice.Nat
Mathlib.Order.Nat
Mathlib.Order.PiLex
Mathlib.Order.RelSeries
Mathlib.Probability.ProbabilityMassFunction.Constructions
Mathlib.Probability.ProbabilityMassFunction.Monad
Mathlib.Tactic.Abel
Mathlib.Tactic.Common
Mathlib.Tactic.DeriveFintype
Mathlib.Tactic.FieldSimp
Mathlib.Tactic.FinCases
Mathlib.Tactic.FunProp
Mathlib.Tactic.GCongr
Mathlib.Tactic.Lemma
Mathlib.Tactic.Linarith
Mathlib.Tactic.NormNum
Mathlib.Tactic.Positivity
Mathlib.Tactic.Ring
Mathlib.Tactic.SplitIfs
Mathlib.Tactic.TypeStar
```

</details>

The bounded compilation command was `timeout -k 5 590 lake --no-cache --fail-fast build CslibFrontier.Computability.Circuit.Boolean.Tableau.Correct`. The build wrapper monitored free disk with `df -Pk /tmp` and set a 235,000 KiB floor.

Save this as `TableauAudit.lean` and run `timeout 45 lake env lean TableauAudit.lean` inside the experimental Lake workspace after the target build.

```lean
import CslibFrontier.Computability.Circuit.Boolean.Tableau.Correct

#check @Cslib.Circuits.Boolean.Tableau.evalOutput_gates
#print axioms Cslib.Circuits.Boolean.Tableau.evalOutput_gates
```

The target concerns the exact output list `[true]` at a finite horizon for `x.length < 2 * T`. Frontier’s halted configurations persist under later steps, and the output can already equal `[true]` in a live configuration. A later commission needs an explicit terminal-status invariant or a certified terminal-only output discipline, plus the initialization, work-tape and head mapping, padded-row correspondence and circuit wire interpretation described below. Legacy V1’s checked nondeterministic tableau equivalences remain the fallback at their existing scope.

## Provenance and probe setup

The checkout started detached at `1bf2363` with prebuilt modules and a local Lean executable outside PATH. The requested base `e8fdd7a729307827c24be768b6570039e5aef0fb` was fetched from `origin/main`. PR #130 and the older prebuilt snapshot have identical Lean sources and pins. The baseline uses Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Builds and package acquisition for external probes use disposable directories.

| Trial | Immutable source and its native manifest |
| --- | --- |
| Frontier | [cslib-community/cslib-frontier at eb7faf65](https://github.com/cslib-community/cslib-frontier/tree/eb7faf65e4cc45c81ec0eedc8d0932e394342066). The former `cslib-community/complexitylib` URL resolves here. Lean 4.37.0-rc1, CSLib `5d861be63267a0680e6123f6a0e90a56b4c9fc22`, Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. [Manifest](https://github.com/cslib-community/cslib-frontier/blob/eb7faf65e4cc45c81ec0eedc8d0932e394342066/lake-manifest.json) |
| Legacy V1 | [SamuelSchlesinger/complexitylib-v1 at 1d31cd76](https://github.com/SamuelSchlesinger/complexitylib-v1/tree/1d31cd7627ebca5290ae808c15ed74a49d227baa). The historical `SamuelSchlesinger/complexitylib` URL resolves here. Lean 4.35.0-rc3, CSLib `311d27ad8458b61e9b7461fc83a480e4be97aef2`, Mathlib `728a93eeff833da3173895bb0575752fdc24edb0`. [Manifest](https://github.com/SamuelSchlesinger/complexitylib-v1/blob/1d31cd7627ebca5290ae808c15ed74a49d227baa/lake-manifest.json) |

Fetch each revision into an empty Git repository with `git fetch --depth=1 <url> <sha>` and `git checkout --detach FETCH_HEAD`. Record `git rev-parse HEAD`, `cat lean-toolchain` and `jq -cr '.packages[]|[.name,.url,.rev]' lake-manifest.json`. Put each extracted official Linux toolchain on PATH only for its trial and verify `lean --version`. Use a writable disposable `XDG_CACHE_HOME` and `MATHLIB_CACHE_DIR`.

## Native build and audit commands

Run each block at the historical root with its native Lean selected. The cache request prepares the Mathlib dependencies. The named Lake targets restrict compilation to the imports of the declarations being investigated.

```sh
# Frontier
time timeout 200 lake exe cache get \
  CslibFrontier/Computability/Circuit/Boolean/Tableau/Succinct.lean \
  CslibFrontier/Computability/Complexity/CookLevin/Completeness.lean \
  CslibFrontier/Computability/Circuit/Boolean/UniformFanIn.lean
time timeout 360 lake build \
  CslibFrontier.Computability.Circuit.Boolean.Tableau.Succinct \
  CslibFrontier.Computability.Complexity.CookLevin.Completeness \
  CslibFrontier.Computability.Circuit.Boolean.UniformFanIn

# Legacy V1
time timeout 180 lake exe cache get \
  Complexitylib/SAT/CookLevin.lean Complexitylib/SAT/CookLevin/Assembly.lean \
  Complexitylib/Classes/PPoly/Uniform/Unrolling/Containment.lean
time timeout 250 lake build \
  Complexitylib.SAT.CookLevin Complexitylib.SAT.CookLevin.Assembly \
  Complexitylib.Classes.PPoly.Uniform.Unrolling.Containment
```

For Frontier's effective circuit writer, the additional build target is `CslibFrontier.Computability.Complexity.Problems.CircuitValue.Completeness`. Save each of the following audit inputs separately. After building its imports, use `time lake env lean <audit-file>` to expose the exact signatures and transitive axiom dependencies. Accept only roots whose elaborated hypotheses match the intended claim and whose axiom reports contain only `propext`, `Classical.choice` or `Quot.sound`, or report no axioms. An upstream release or a source search cannot replace this check.

<details>
<summary>FrontierAudit.lean</summary>

```lean
import CslibFrontier.Computability.Circuit.Boolean.Tableau.Succinct
import CslibFrontier.Computability.Circuit.Boolean.UniformFanIn
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Completeness
#check @Cslib.Circuits.Boolean.Tableau.evalOutput_gates
#print axioms Cslib.Circuits.Boolean.Tableau.evalOutput_gates
#check @Cslib.Circuits.Boolean.Tableau.satisfiable_succinctCNF_iff
#print axioms Cslib.Circuits.Boolean.Tableau.satisfiable_succinctCNF_iff
#check @Cslib.Circuits.Boolean.Tableau.length_of_mem_succinctCNF
#print axioms Cslib.Circuits.Boolean.Tableau.length_of_mem_succinctCNF
#check @Cslib.Circuits.Boolean.Tableau.length_succinctCNF
#print axioms Cslib.Circuits.Boolean.Tableau.length_succinctCNF
#check @Cslib.Circuits.Boolean.Tableau.lt_two_pow_labelBits_of_mem_vars
#print axioms Cslib.Circuits.Boolean.Tableau.lt_two_pow_labelBits_of_mem_vars
#check @Cslib.Circuits.Boolean.Unbounded.isLogspaceUniform_toFanInTwo
#print axioms Cslib.Circuits.Boolean.Unbounded.isLogspaceUniform_toFanInTwo
#check @Cslib.Complexity.CookLevin.reduce_mem_SAT_iff
#print axioms Cslib.Complexity.CookLevin.reduce_mem_SAT_iff
#check @Cslib.Complexity.CookLevin.computableInPolyTime_reduce
#print axioms Cslib.Complexity.CookLevin.computableInPolyTime_reduce
#check @Cslib.Complexity.CookLevin.SAT_npComplete
#print axioms Cslib.Complexity.CookLevin.SAT_npComplete
#check @Cslib.Complexity.CircuitValue.computableInLogSpace_tableauInstance
#print axioms Cslib.Complexity.CircuitValue.computableInLogSpace_tableauInstance
```

</details>

<details>
<summary>LegacyAudit.lean</summary>

```lean
import Complexitylib.SAT.CookLevin.Assembly
import Complexitylib.Classes.PPoly.Uniform.Unrolling.Containment
#check @Complexity.SAT.tableauCNF_satisfiable_iff
#print axioms Complexity.SAT.tableauCNF_satisfiable_iff
#check @Complexity.SAT.tableauCNFFlat_satisfiable_iff
#print axioms Complexity.SAT.tableauCNFFlat_satisfiable_iff
#check @Complexity.SAT.emitTime_polyBnd
#print axioms Complexity.SAT.emitTime_polyBnd
#check @Complexity.SAT.reductionFn_mem_FP
#print axioms Complexity.SAT.reductionFn_mem_FP
#check @Complexity.SAT.cookLevin_reduction
#print axioms Complexity.SAT.cookLevin_reduction
#check @Complexity.TM.DecidesInTime.directUnrollingCircuitFamily_decides
#print axioms Complexity.TM.DecidesInTime.directUnrollingCircuitFamily_decides
#check @Complexity.TM.DecidesInTime.mem_UniformPPoly
#print axioms Complexity.TM.DecidesInTime.mem_UniformPPoly
#check @Complexity.TM.directUnrollingCircuitFamily_size_bigO
#print axioms Complexity.TM.directUnrollingCircuitFamily_size_bigO
#check @Complexity.TM.paddedDirectUnrollingCode_mem_FL
#print axioms Complexity.TM.paddedDirectUnrollingCode_mem_FL
#check @Complexity.UniformPPoly_eq_P
#print axioms Complexity.UniformPPoly_eq_P
```

</details>

## Observed evidence

- **Checked at the project pin.** `Cslib.Turing.SingleTapeTM.step` elaborates as `(tm : SingleTapeTM Symbol) → tm.Cfg → Option tm.Cfg` for inhabited finite symbols. The pilot's `transport` theorem, `SingleTapeTM.step` and local `Incidence.BoundedTM0.accepts_iff` each report exactly `[propext, Classical.choice, Quot.sound]` on `#print axioms`. Ten evaluation guards passed. The warm `lean Transport.lean` run took 6.65 seconds while other builds were running. Re-extracting the probe from this document into a fresh artifact directory took 47.1 seconds to compile the CSLib closure against warm Mathlib, then 6.06 seconds to check the transport. The fresh closure used 3.5 MiB. Proof elaboration, axiom inspection and interpreter evaluation ran in this same invocation. Their individual times are unknown. Independent proof export and replay were outside this probe.
- **Native Frontier setup and cache.** Shallow source acquisition took 16.6 seconds and the 659,694,066-byte Lean release download and extraction took 12.5 seconds. Inside Frontier, the initial `timeout 180 lake exe cache get` failed after 25.3 seconds at the default `/home/agent/.cache/lake` with `failed to cache artifact: read-only file system (error code: 30)`. Using a writable `XDG_CACHE_HOME`, the file-based request above finished in 17.7 seconds including cache-tool construction. It restored 145 of 148 requested Mathlib artifacts. The exact-commit artifact mapping requests to the two Frontier cache origins failed at the network proxy with `CONNECT tunnel failed, response 403`.
- **Native Frontier targets.** The 360-second build stopped in the Mathlib dependencies, with the last logged success `Mathlib.Order.IsBotOne`. A further 90-second incremental `lake build Cslib.Computability.Machines.Turing.SingleTape.Deterministic` also stopped during Mathlib compilation. No requested root had built at the native pin. The checkout and local cache then occupied 1.5 GiB and 22 MiB respectively. The toolchain initially occupied 3.3 GiB. The transitive axiom sets for the Cook–Levin roots, tableau roots, fan-in transport and effective circuit writer remain unverified. Source-level hypotheses and intended audit declarations are recorded above and below.
- **Same-pin tableau route.** The first direct invocation used Frontier's `autoImplicit=false` for both packages and failed at CSLib's `Circuit.Signature`. Using each package's setting got past it and exposed a missing prebuilt Mathlib `Data.PFunctor.Univariate.Basic`. Compiling missing Mathlib sources directly exposed a split search-root failure for `Mathlib.Data.W.Basic`. A disposable overlay with links to the existing Mathlib module tree resolved that search-root issue. The 260-second retry of `python closure.py CslibFrontier.Computability.Circuit.Boolean.Tableau.Succinct` then stopped while elaborating the Mathlib closure at `Mathlib.Analysis.CStarAlgebra.Classes`, before reaching the requested root. The disposable artifact tree reported 178 MiB, including links to existing artifacts. This is a resource limit and leaves compatibility open.
- **Native legacy setup and cache.** The historic source fetch took 2.84 seconds. The 595,611,952-byte official Linux archive was accessible. A disk-saving extraction without `.olean.server` files took 39.3 seconds and produced `unknown namespace Lake` while reading Mathlib's lakefile on the cache command. A full extraction took 23.1 seconds and fixed that setup failure. Its cache command took 47.8 seconds including remaining dependency setup and cache-tool compilation, and restored zero of the three requested Mathlib artifacts. The 250-second native build then stopped in its dependency closure, with `Batteries.Data.Except` the final logged success and none of the named targets built. The native checkout occupied about 720 MiB plus the 3.0 GiB toolchain. Native external signatures and transitive dependencies remain pending.
- **Same-pin legacy model.** In a separate artifact tree, the historical `Complexitylib.Models.TuringMachine` compiled in 3.73 seconds against the project Mathlib. A 2.68-second Lean invocation elaborated and audited `Complexity.TM.step` and `Complexity.NTM.DecidesInTime`. Both depend on exactly `[propext, Classical.choice, Quot.sound]`. The wider source probe `timeout 180 python closure.py Complexitylib.SAT.CookLevin Complexitylib.Classes.PPoly.Uniform.Unrolling` reached and compiled `CookLevin` before stopping after 65.6 seconds in the circuit closure. A separate `lean TableauAudit.lean` took 7.09 seconds and elaborated both `(tableauCNF N steps x).Satisfiable ↔ N.AcceptsInTime x steps` and the flat formulation, for `N : NTM 1`. Both have the same three allowed axioms. This checks satisfiability and acceptance for the legacy encoding, including its read-only input, one work tape and output tape.
- **Same-pin legacy emitter.** `timeout 130 python closure.py Complexitylib.SAT.CookLevin.Assembly` stopped during its machine-subroutine closure at `Complexitylib.Models.TuringMachine.Subroutines.Internal`. The successful tableau audits above give no axiom evidence for `emitTime_polyBnd`, `reductionFn_mem_FP` or `cookLevin_reduction`.
- **Same-pin legacy circuit obstruction.** Unmodified `Complexitylib/Circuits/Basic.lean:56` failed to synthesize `InfSet (WithTop ℕ)`, with downstream order-instance and `sInf_le` failures. A disposable copy adding only `public import Mathlib.Order.ConditionallyCompleteLattice.WithTop` after the Nat lattice import compiled individually under the project pin in 2.96 seconds using `lean -o Complexitylib/Circuits/Basic.olean Complexitylib/Circuits/Basic.lean`. This localizes one import gap. The failed module’s recovery warnings about `sorry` arise during erroneous elaboration. That output was excluded from the audit. Reusing its artifacts in the disposable overlay, `timeout 100 python closure.py Complexitylib.Classes.PPoly.Uniform.Unrolling` got past the original import failure and stopped in the Mathlib closure at `Mathlib.NumberTheory.Real.Irrational`. The direct unrolling, padded serializer and class-equivalence roots remain unaudited.
- **Limits of source review.** The source walk identified a conditional alternative to the completed legacy padded generator. Its generator is a stated hypothesis in the unpadded seam. Decoder correctness and fan-in transport have different hypotheses from generator computation. No disallowed axiom was observed in the audited transport and legacy roots. The alternative routes and unelaborated roots still require a transitive traversal before adoption.

## Transport and cost obligations

The pilot writes the opposite of the initial bit at absolute cell zero and moves right onto blank cell one. CSLib uses `none` for blank and `some false` and `some true` for input symbols. The local encoding is 0, 1 and 2 respectively. Both inputs start with the head at zero. The split machine selects a private intermediate row on the write and enters an accept or reject row on the move. The external step enters the absent state on that very transition. The external machine halts on either input. The example interprets the bit in the cell just left of the head as an inverted outcome code for the local classification. External halt alone carries no accept/reject predicate. The theorem checks the external terminal flag, the two tape observations, the local status and absolute head and the insufficient local fuel boundary. Lean evaluation guards also check both initial configurations. The table handles these two starts. Its missing blank entry would be stuck, whereas the external transition is total on active states.

For a restricted single-tape adapter, prove the following next, with the machine and encoding explicit.

1. At a synchronized configuration, relative read at offset `i - h` agrees with absolute lookup at `i`, and input cells and blanks agree at initialization. Require a finite transition table and an injective symbol encoding with a distinguished blank.
2. A live external write-and-move transition lifts to exactly two successful local steps with a fresh intermediate state carrying the direction and destination. A write-only transition uses one step. Transport the resulting tape at all coordinates and the signed change of head. Terminal rows must reflect a specified output decoder, and missing transitions need an explicit domain invariant or stuck status.
3. Lift bounded runs across synchronized endpoints with fuel the sum of per-transition charges, at most twice the external count. At a strict partial transition only the required intermediate state is reachable. Match halt classification at exact fuel separately from transition count. Terminal repetition in tableau rows is semantic padding with zero further successful transitions.

This argument applies to the specified single-tape fragment. For Frontier's multitape tableau, start with a restricted machine whose work tape represents the local tape and give separate invariants for the read-only input markers, copy-in or initialization and append-only output. State startup and terminal-output overhead separately. Legacy counts synchronous steps of a read-only input, work tapes and output tape. Its NTM also ranges over a choice bit, requires all branches to halt for the decision interface and uses accepting-path existence. Connecting a deterministic local trace to that model requires a separate branch and witness specification.

Each local window contains `max(1,L)+2*T` cells with `T+1` potential rows. Relating it to Frontier's work window and input columns requires the applicable horizon inequality `n < 2*T`, valid initialized rows, uniqueness of control and heads, legal successors, frame conditions and terminal padding. The circuit correctness invariant pins the reachable features by deterministic evaluation. CNF auxiliary valuations need their own projection or extension argument. Fixed local update arity applies to specified constraints and gate schemas, and one-hot or global uniqueness may require multiple constraints or an explicit fan-in conversion. The existing observer transition charge counts successful Post operations, excluding probes and padding. It is a source tariff. Native elapsed time, encoded bit-time and machine-certified generator bounds each require their own evidence.

## Reuse decision

The later [researcher criteria](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7396916685) supersede the reuse preference below. See the [architectural reassessment](machine-to-circuit-architecture.md) for the current comparison.

- **Frontier Boolean tableau.** Its deterministic local update, width-three CNF, bit-label bounds and circuit-value writer fit the intended deterministic adapter. Its import cost is measured above. The patched root passed the axiom check, and package adoption requires a separate decision. Seek `evalOutput_gates`, `satisfiable_succinctCNF_iff`, the clause count, width and label bounds, and a halted-outcome specialization. The external output view `.one true` can occur before halt. Fix either a certified stable terminal output discipline or an explicit halted-accept flag. Frontier's width-three clauses and label width give a payload bound proportional to the clause count times label bit width under a specified literal encoding, plus sign and framing. The serializer requires a separate effective computation theorem. The separate Cook–Levin reduction has a verifier witness of a prescribed length and a halted-output hypothesis. The source of `SAT_npComplete` combines `SAT.mem_NP` with `SAT_npHard`, which calls both `computableInPolyTime_reduce` and `reduce_mem_SAT_iff`. The emitter composes parameter formation, tableau emission and relabeling. Keep that workflow distinct from deterministic acceptance. [Tableau](https://github.com/cslib-community/cslib-frontier/tree/eb7faf65e4cc45c81ec0eedc8d0932e394342066/CslibFrontier/Computability/Circuit/Boolean/Tableau) · [Cook–Levin](https://github.com/cslib-community/cslib-frontier/tree/eb7faf65e4cc45c81ec0eedc8d0932e394342066/CslibFrontier/Computability/Complexity/CookLevin)
- **Effective generation.** Frontier's `computableInLogSpace_tableauInstance` targets framed full input words and emits a circuit-value instance including the input bits. Its writer uses length and gate index for gate chunks, and length for the trailer. It gives a specific route to a length-only generator: feed a canonical word of unary-specified length and prove logspace extraction of the circuit component, or specialize the writer directly to length. Audit the writer theorem and its actual transitive dependencies before transport. The succinct decoder's `ofFn_eval_decoder` and `size_decoder_le` concern a circuit decoding clause indices. The noncomputable `decoderCode` definition and these statements leave effective generation of that decoder to be checked separately. `isLogspaceUniform_toFanInTwo` assumes an already uniform source. [Circuit-value writer](https://github.com/cslib-community/cslib-frontier/blob/eb7faf65e4cc45c81ec0eedc8d0932e394342066/CslibFrontier/Computability/Complexity/Problems/CircuitValue/Completeness.lean#L229) · [Decoder assembly](https://github.com/cslib-community/cslib-frontier/blob/eb7faf65e4cc45c81ec0eedc8d0932e394342066/CslibFrontier/Computability/Circuit/Boolean/Tableau/Decoder/Assembly.lean) · [Fan-in transport](https://github.com/cslib-community/cslib-frontier/blob/eb7faf65e4cc45c81ec0eedc8d0932e394342066/CslibFrontier/Computability/Circuit/Boolean/UniformFanIn.lean)
- **Legacy serializer as the fallback.** The direct unrolling correctness and size results give a family of small circuits for a bounded decider. The padded generator is an additional single logspace machine operating on unary lengths, including zero, with normalized polynomial horizon and advance knowledge of the gate count. Audit `paddedDirectUnrollingCode_mem_FL`, `TM.DecidesInTime.mem_UniformPPoly` and `UniformPPoly_eq_P` at the historical pin. Use the padded route when investigating uniformity. Legacy’s checked tableau equivalences already provide a reference for the reduction correctness, with a separate emission-cost and deterministic transport obligation. The conditional unpadded seam asks for a separate generator hypothesis. The CNF emitter's `reductionFn_mem_FP` and `emitTime_polyBnd` address the legacy model and coding. Descriptive complexity remains a same-pin relational lead. [Legacy unrolling](https://github.com/SamuelSchlesinger/complexitylib-v1/tree/1d31cd7627ebca5290ae808c15ed74a49d227baa/Complexitylib/Classes/PPoly/Uniform/Unrolling) · [Legacy emitter](https://github.com/SamuelSchlesinger/complexitylib-v1/blob/1d31cd7627ebca5290ae808c15ed74a49d227baa/Complexitylib/SAT/CookLevin/Assembly.lean)

Keep Issue #131 open at this partial outcome. The patched trial above completed the narrow import and audit of Frontier’s `evalOutput_gates`. Check the refreshed environment and standard Lake/cache acquisition route before allocating further build resources. The direct compiler overlay is an exploratory diagnostic. Agree a resource budget before retrying the wider closures. Legacy V1 already provides admissible same-pin evidence for the two CNF correctness statements in its nondeterministic model, with the generator and package-level interoperability still open. Frontier is the better semantic fit for a restricted deterministic transport experiment, subject to researcher acceptance of the patched evidence.

Only after an admissible import and root audit, commission a restricted adapter theorem converting output at the horizon to local deterministic acceptance under a stated initialization and stable output discipline. Use an explicit wire map preserving ordered operand slots, topological order, repeated input indices, the output selection and Boolean evaluation. Prove separate stored vertex and serialized bit bounds. The local Tseitin result is equisatisfiability with matching input values, and requires a valuation map if composed with Frontier's labeled CNF. A `P/poly` size family permits separate circuit choices at each length. A uniform claim needs one length generator and verified encoding, decoding and composition costs. [Local circuit and Tseitin interface](../mathematics/boolean-sat/boolean-circuits.md)

Prefer dependency reuse once trust, compatible closure and downstream reproducibility are established. Frontier and CSLib carry Apache-2.0 provenance, with a Frontier NOTICE. Legacy V1 carries Apache-2.0. Preserve notices and attribution if redistributing or porting. Consider an upstream narrow adapter if it belongs with the upstream machine models. An isolated port should target the first measured compatibility obstruction with an exact fresh consumer check. A project-local adapter should cover the semantics and code boundary only. Dependency, redistribution and license choices remain for researcher approval. [Frontier LICENSE](https://github.com/cslib-community/cslib-frontier/blob/eb7faf65e4cc45c81ec0eedc8d0932e394342066/LICENSE) · [Frontier NOTICE](https://github.com/cslib-community/cslib-frontier/blob/eb7faf65e4cc45c81ec0eedc8d0932e394342066/NOTICE) · [CSLib LICENSE](https://github.com/leanprover/cslib/blob/5d861be63267a0680e6123f6a0e90a56b4c9fc22/LICENSE) · [Legacy LICENSE](https://github.com/SamuelSchlesinger/complexitylib-v1/blob/1d31cd7627ebca5290ae808c15ed74a49d227baa/LICENSE)

## Reproduce the isolated Lean 4.36.0 transport

Use the producer at the baseline with its ordinary prebuilt modules or build it using its pinned instructions. In a disposable directory, fetch the above Frontier commit into `frontier/` and the above exact CSLib pin into `cslib-same/`. Set `PROBE_LEAN` to the absolute Lean 4.36.0 executable and `PROBE_PRODUCER` to the absolute producer's `lean/` directory. The following source-closure probe uses the producer's Mathlib artifacts by reference and writes newly compiled artifacts in the disposable directory. It tests source elaboration against the pinned producer's imports under the specified options. This probe checks elaboration and kernel acceptance in the assembled environment. Lake manifest resolution and independent certificate replay require separate checks.

For the wider tableau attempt, overlay the Mathlib module tree to keep missing-module builds and existing imports on the same search root. Do this in the disposable workspace before running the script.

```sh
mkdir -p same-oleans/Mathlib
cp -asn "$PROBE_PRODUCER/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib/." same-oleans/Mathlib/
```

Save the following as `closure.py`. Invoke it first with `Cslib.Computability.Machines.Turing.SingleTape.Deterministic`, then separately with `CslibFrontier.Computability.Circuit.Boolean.Tableau.Succinct` for the wider probe.

```python
import os
import re
import subprocess
import sys
from pathlib import Path

producer = Path(os.environ["PROBE_PRODUCER"])
lean = os.environ["PROBE_LEAN"]
output = Path("same-oleans").resolve()
mathlib = producer / ".lake/packages/mathlib"
sources = [Path("cslib-same"), Path("frontier"), mathlib]
search = [output, *producer.glob(".lake/packages/*/.lake/build/lib/lean")]
env = os.environ | {"LEAN_PATH": os.pathsep.join(map(str, search))}
imports = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+([\w.]+)", re.M)

def compile_module(name):
    relative = Path(*name.split("."))
    object_file = relative.with_suffix(".olean")
    if any((directory / object_file).is_file() for directory in search):
        return
    for root in sources:
        source = root / relative.with_suffix(".lean")
        if source.is_file():
            break
    else:
        if name.startswith(("Cslib.", "CslibFrontier.", "Mathlib.")):
            raise RuntimeError(f"Missing source for {name}")
        return
    for dependency in imports.findall(source.read_text()):
        compile_module(dependency)
    target = output / object_file
    target.parent.mkdir(parents=True, exist_ok=True)
    options = ["-DautoImplicit=false"] if root == Path("frontier") else []
    print(name, flush=True)
    subprocess.run(
        [lean, *options, "-o", str(target), str(source.relative_to(root))],
        cwd=root, env=env, check=True,
    )

for name in sys.argv[1:]:
    compile_module(name)
```

### Reproduce the checked legacy tableau roots

In a separate disposable directory, point `cslib-same` at legacy CSLib `311d27ad8458b61e9b7461fc83a480e4be97aef2` and `legacy-src` at legacy V1 `1d31cd7627ebca5290ae808c15ed74a49d227baa`. Use the same `PROBE_LEAN` and `PROBE_PRODUCER` as above. In `closure.py`, use:

```python
sources = [Path("cslib-same"), Path("legacy-src"), mathlib]
# In the missing-source check
if name.startswith(("Cslib.", "Complexitylib.", "Mathlib.")):
    raise RuntimeError(f"Missing source for {name}")
# In the compiler invocation
options = []
```

Create the Mathlib link overlay shown above in this legacy workspace. The model probe used a fresh external artifact tree against the existing pinned Mathlib cache. The combined invocation then reused the model artifact and compiled the previously unbuilt `CookLevin` root before failing in the unrolling closure. For a repeat limited to the checked tableau, omit the unrolling target from the second command.

```sh
time timeout 120 python closure.py Complexitylib.Models.TuringMachine
time timeout 180 python closure.py Complexitylib.SAT.CookLevin Complexitylib.Classes.PPoly.Uniform.Unrolling
export LEAN_PATH="$PWD/same-oleans:$PROBE_PRODUCER/.lake/build/lib/lean:$(find "$PROBE_PRODUCER/.lake/packages" -path '*/.lake/build/lib/lean' -type d | paste -sd:)"
time "$PROBE_LEAN" TableauAudit.lean
```

Save this independent audit input as `TableauAudit.lean`. It consumes the successfully built tableau artifact.

```lean
import Complexitylib.SAT.CookLevin
#check @Complexity.SAT.tableauCNF_satisfiable_iff
#print axioms Complexity.SAT.tableauCNF_satisfiable_iff
#check @Complexity.SAT.tableauCNFFlat_satisfiable_iff
#print axioms Complexity.SAT.tableauCNFFlat_satisfiable_iff
```

The successful invocation took 7.09 seconds. Its output was:

```text
Complexity.SAT.tableauCNF_satisfiable_iff : ∀ (N : Complexity.NTM 1) (steps : ℕ) (x : List Bool),
  (Complexity.SAT.tableauCNF N steps x).Satisfiable ↔ N.AcceptsInTime x steps
'Complexity.SAT.tableauCNF_satisfiable_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
Complexity.SAT.tableauCNFFlat_satisfiable_iff : ∀ (N : Complexity.NTM 1) (steps : ℕ) (x : List Bool),
  (Complexity.SAT.tableauCNFFlat N steps x).Satisfiable ↔ N.AcceptsInTime x steps
'Complexity.SAT.tableauCNFFlat_satisfiable_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The separate circuit prerequisite diagnostic used this complete source change in a disposable copy of `Complexitylib/Circuits/Basic.lean`:

```diff
 public import Mathlib.Order.Lattice.Nat
+public import Mathlib.Order.ConditionallyCompleteLattice.WithTop
 public import Complexitylib.Circuits.Basis.Defs
```

The tableau audit used the unmodified legacy source. The repaired module supplied only a circuit prerequisite for the later unrolling attempt.

### Reproduce the finite two-input control

Save the following as `Transport.lean`. Run it from the disposable directory.

```sh
export LEAN_PATH="$PWD/same-oleans:$PROBE_PRODUCER/.lake/build/lib/lean:$(find "$PROBE_PRODUCER/.lake/packages" -path '*/.lake/build/lib/lean' -type d | paste -sd:)"
time "$PROBE_LEAN" Transport.lean
```

```lean
import Cslib.Computability.Machines.Turing.SingleTape.Deterministic
import Incidence.BoundedTM0

open Incidence.BoundedTM0
open Cslib.Turing

def combined : SingleTapeTM Bool where
  State := Bool
  q₀ := false
  tr := fun _ symbol => (⟨some (symbol != some true), some .right⟩, none)

-- Local codes: 0 is blank, 1 is false, 2 is true.
def split : Table 4 2 :=
  #v[.active #v[none, some (1, .write 2), some (2, .write 1)],
     .active #v[none, none, some (3, .move .right)],
     .active #v[none, some (4, .move .right), none],
     .reject, .accept]

def externalView (b : Bool) (fuel : Nat) : Bool × Option Bool × Option Bool :=
  let s := combined.initCfg [b]
  let t := if fuel == 0 then s else (combined.step s).getD s
  (t.state.isNone, t.BiTape.head, t.BiTape.moveLeft.head)

def localView (b : Bool) (fuel : Nat) : Status × Int × Nat × Nat :=
  let s := initial [if b then 2 else 1]
  let t := run split fuel s
  (classify split fuel s, t.head, (read t 1).val, (read t 0).val)

#guard externalView true 0 == (false, some true, none)
#guard externalView false 0 == (false, some false, none)
#guard externalView true 1 == (true, none, some false)
#guard externalView false 1 == (true, none, some true)
#guard localView true 1 == (.exhausted, 0, 0, 1)
#guard localView false 1 == (.exhausted, 0, 0, 2)
#guard localView true 2 == (.accepted, 1, 0, 1)
#guard localView false 2 == (.rejected, 1, 0, 2)

#check @SingleTapeTM.step
#print axioms SingleTapeTM.step
#print axioms Incidence.BoundedTM0.accepts_iff

def decode (n : Nat) : Option Bool :=
  if n == 0 then none else some (n == 2)

theorem transport (b : Bool) :
    externalView b 1 =
      (true, decode (localView b 2).2.2.1, decode (localView b 2).2.2.2) ∧
    (localView b 2).1 = (if b then .accepted else .rejected) ∧
    (localView b 2).2.1 = 1 ∧
    (localView b 1).1 = .exhausted := by
  cases b <;> decide

#print axioms transport

#guard ((combined.step (combined.initCfg [true])).bind combined.step).isNone
#guard ((combined.step (combined.initCfg [false])).bind combined.step).isNone
```
