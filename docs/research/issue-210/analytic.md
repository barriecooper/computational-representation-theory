# Analytic topical layout and mixed-module splits

This batch starts from `2daa65bed735a38ba9af94c7d1f5e50b83e5a20c`, the accepted merge of PR #215. The [module path map](analytic-migration.csv), [split declaration map](analytic-split-declarations.csv) and [live module and role index](live-module-map.csv) record the current addresses. Existing mathematical names still use their established namespaces. [Researcher approval](https://github.com/barriecooper/computational-representation-theory/issues/210#issuecomment-7534768127)

| Reader's goal | Start with |
| --- | --- |
| Restrict, transport or glue a section | `CRT.Analytic.Sections` for holomorphic coordinate lifts, compatible open covers and directed gluing. |
| Use a logarithm or its obstruction | `CRT.Analytic.Sections.Log` for `HasLogSection`, local existence and differentiation. `CRT.Analytic.Sections.Results.PuncturedLog` gives the circle and full punctured-plane obstructions. `CRT.Analytic.Sections.Results.LogIdentity` gives the template cost comparison. |
| Work with principal EML | `CRT.Analytic.EML.Principal` and the separate arithmetic, scale, ODE and boundary leaves. The disk-power and logarithmic-power results have explicit imports in `CRT.Analytic.EML.Results`. |
| Work with MEL semantics and general powers | `CRT.Analytic.MEL` exports the circuit, general first-layer classification, chains and logarithmic power constructions. Import `CRT.Analytic.MEL.PowerLowerBounds` or `PuncturedClassification` for the appropriate lower bound or punctured-plane classification. |
| Read the connected gap or maximal-domain results | `CRT.Analytic.MEL.Results.PowerEight` proves the exact two-local, three-global comparison. `CRT.Analytic.MEL.Results.PowerEightUpper` supplies the explicit upper witnesses. Use `CRT.Analytic.MEL.MaximalDomains`, `MaximalExtensions` and `HolomorphicExtension` for the domain, extension and nonglobal witnesses. |
| Check worked examples or regression controls | Import the relevant leaf under `CRT.Examples.Analytic.EML` or `CRT.Controls.Analytic.MEL`. The explicit arithmetic and multivariate controls remain covered by the full audit. |

The [compiled baseline references](analytic-baseline-uses.csv) record direct cross-module references from types and available bodies, including proofs. They identify positive uses. Imported notation, instances and simp rules can affect compilation even when a proof does not directly reference a declaration in the split modules. The audit and downstream probes check the remaining elaboration context.

`CompositionCost` genuinely uses the log-identity costs and no-compatible-cover result. `MELMaximalDomains` needs the circle obstruction, generic first-layer classification, generic local lower bound and an actual three-gate upper witness for its local maximal-domain comparison. It imports the upper construction without the connected-gap result. `MELHolomorphicExtension` uses the circuit and punctured-log geometry. `MELExponentialFiltration` uses none of the handwritten declarations in the mixed predecessors. Its direct analytic import supplies the differentiability and exponential interfaces used by its proofs. The existing axiom-print command for the connected gap now runs next to the gap theorem. General power-cost proofs import their upper and lower bounds directly.

The maximal-domain files still combine general statements with the specific slit and nonglobal constructions they develop. This batch does not split those files by theorem. Algebraic product programs remain under `CRT.Algebraic.Programs`; analytic extraction and degree modules import them as needed. The polynomial identity and budget facts used by the lower bounds still come from the polynomial provider.

## Verification

Use the pinned [build and strict audit commands](../../../lean/README.md#reproduce-the-verification). Check both benchmark sources and the explicit analytic examples separately. The existing theorem names, binders and import visibility are checked from the compiled environments. The split declaration mapping accounts for generated ownership and private identifiers separately from source declarations. The full root audits both the reusable leaves and the named results.

```sh
comparison=$(mktemp --suffix=.lean)
cp ../docs/research/issue-210/compare-analytic.lean.in "$comparison"
lake env lean -DwarningAsError=true --run "$comparison" \
  /absolute/path/to/baseline/lean/.lake/build/lib/lean \
  ../docs/research/issue-210/analytic-migration.csv \
  ../docs/research/issue-210/analytic-split-declarations.csv \
  ../docs/research/issue-210/analytic-generated-mapping.csv
```

The compiler comparison passed in 15.521s for all 9,333 baseline public and 1,966 private declarations, including 3,870 definition bodies. It checked types, outer binder labels, declaration kinds, universe arities and root visibility. The [generated metadata map](analytic-generated-mapping.csv) records the numbered proof swaps, five generated owner changes and one additional matcher. The kernel confirmed that the original `ChainStep` definition body and its version using the generated matcher are definitionally equal. The 78 split source declaration blocks match the baseline exactly. The other 219 baseline files match after the import edits and relocation of the connected-gap axiom-print command.

### Dependency and timing evidence

Compiler-header closure counts include meta imports and exclude the entry point itself.

| Import | Before project / total | After project / total |
| --- | ---: | ---: |
| Holomorphic section theory | 1 / 4,626 | 0 / 3,773 |
| Generic MEL entry point | 5 / 4,630 | 7 / 4,621 |
| Exponential filtration | 6 / 4,631 | 0 / 4,614 |
| Holomorphic extension | 6 / 4,633 | 6 / 4,633 |
| Maximal domains | 6 / 4,631 | 12 / 4,637 |
| Full CRT | 217 / 4,918 | 227 / 4,928 |

The new generic sections and MEL imports can be used without the particular punctured-plane and connected-gap results. Filtration no longer imports any project module. Holomorphic extension retains the punctured-log geometry its proofs use. Maximal domains now has an explicit edge to the upper witness and an expanded set of smaller provider modules. Its closure grows by six modules, with the exact connected-gap result absent. The full root keeps the individually audited parts.

The local pinned build reused the retained Mathlib cache. The final incremental build took 13.010s after two earlier dependency-repair attempts. Its standalone strict audit, SAT benchmark and erasure benchmark source checks passed in 4.093s, 2.284s and 1.061s respectively. The audit checked 11,300 declarations across 228 library modules, including 1,966 private declarations. The baseline-to-successor declaration difference is a compiler-generated matcher. The same-pin independent sections, MEL and full probes passed in 2.221s, 2.246s and 2.191s. The probes exercised scoped notation, named arguments, gate-arity simp and availability of the individual result interfaces. The explicit disk-power examples and arithmetic and multivariate controls passed. Native erasure matched all 36 accepted non-timing records.

The [atlas](README.md#what-the-inventory-covers) keeps its historical producer pins. Current import and source links use the cumulative map. The [Markdown rendering guidance](../../contributing/README.md#markdown-mathematics) remains in force. Authenticated GitHub rendering and actual local VS Code InfoView are separate checks.

### Warm source-edit probes

Each trial started a fresh `lake env lean --server` over built same-pin dependencies on the same shared Linux host. I opened the actual source and used an in-memory edit to wrap `rw [Finset.smul_sum]` in exponential filtration or `rw [intervalIntegral.integral_const] at h` in holomorphic extension in a `first | …` branch. After the versioned diagnostic barrier I requested the goal inside the original tactic and the new branch. Every reported trial returned the same nonempty goal on both versions and no warnings or errors. The trials ran sequentially without a concurrent build. An earlier baseline series overlapped compilation and was discarded for this comparison.

| Source | Phase | Open to verified goal (s) | Edit to verified goal (s) | Sampled process-tree RSS (MiB) |
| --- | --- | ---: | ---: | ---: |
| MELExponentialFiltration | before | 4.260 (4.072–4.384) | 0.825 (0.790–0.948) | 1898 (1887–1900) |
| MELHolomorphicExtension | before | 5.461 (4.793–5.529) | 0.943 (0.938–0.977) | 1948 (1947–1968) |
| MELExponentialFiltration | after | 4.188 (3.804–4.324) | 0.869 (0.741–0.988) | 1871 (1867–1889) |
| MELHolomorphicExtension | after | 4.614 (4.479–4.719) | 0.842 (0.808–0.971) | 1928 (1928–1940) |

Each entry is the median and range of three runs. The diagnostic barrier contributes to the wall time. RSS samples a process tree and can double-count shared pages. The filtration first-goal and edit ranges overlap. Holomorphic extension has the same closure size across the split. These are Lean-server timings on this host. Operating-system cache residency and the VS Code webview are outside the measurement. [Raw trials](analytic-source-trials.csv)
