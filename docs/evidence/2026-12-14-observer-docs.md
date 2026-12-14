# Can generated reference replace the observer theorem list?

[Issue #295](https://github.com/barriecooper/computational-representation-theory/issues/295) · [Source sample](https://github.com/barriecooper/computational-representation-theory/tree/bb54880624783344686c0c2f18ed2b19c625d2c7/lean/CRT/Execution/Observers) · [Evidence index](README.md)

**Keep the generator optional and local.** It answers “what can I import and apply?” well once I know a name. It cannot tell a reader why dropping a counter's payload differs from dropping the occurrence. Keep that explanation beside the Lean interface and the worked argument in the [observer guide](../mathematics/execution/event-observer-laws.md).

## Reproduce the sample

Start with a built checkout and the [pinned environment](../contributing/development-environment.md), including Lake on PATH. Use the repository root. The [script](../../scripts/observer-docs) uses doc-gen4's module commands instead of the full library facet, which would also generate the imported libraries and Lean core.

```bash
tool=$(mktemp -d)
git clone --depth 1 --branch v4.36.0 https://github.com/leanprover/doc-gen4.git "$tool"
test "$(git -C "$tool" rev-parse HEAD)" = b3ed25bf7905565f793c47f2a13737d742d96f14
(cd "$tool" && lake build)
scripts/observer-docs "$tool/.lake/build/bin/doc-gen4"
```

Serve the printed site directory with `python3 -m http.server --bind 127.0.0.1` from inside it. Open `/search.html` on that server. Use a pushed commit for working GitHub links. No publishing step is needed.

The [Apache-2.0 generator](https://github.com/leanprover/doc-gen4/tree/b3ed25bf7905565f793c47f2a13737d742d96f14) tracks Lean releases. Its own manifest fetched five dependencies over the network. Keep the C compiler, matching toolchain and generator cache separate from CRT's dependency graph. Recheck the CLI and data format on upgrades.

| Local operation on Lean 4.36.0 | Elapsed | Disk |
| --- | ---: | ---: |
| Shallow clone, then first Lake build including fetch | 0.93 + 110.58 s | 351 MiB in tool .lake |
| Repeat tool build | 0.77 s | same cache |
| Four observer modules from source in isolation, including staging | 3.72 s | 2 MiB with sources |
| Six-module script including retained Lake build and header index | 11.17 s | 2 MiB including 972 KiB site |
| Refresh EventObserver in the database and render six pages again | 0.39 + 0.11 s | prior database |

Single observations, without a cold Mathlib build. Incremental timing excludes header indexing and recompilation. Prefer fresh output directories to avoid stale modules.

## What readers and tools can find

Counts at [v0.2.0](https://github.com/barriecooper/computational-representation-theory/tree/v0.2.0) distinguish explicit declarations from Lean environment constants, which also include projections, recursors, equation lemmas and proof helpers. No sampled file had a module introduction. The three observer files now do.

| Module | Written public / private | Environment nonprivate / private | Source docstrings before → after | Generated entries |
| --- | ---: | ---: | ---: | ---: |
| EventObserver | 24 / 0 | 71 / 3 | 5 → 7 | 32 |
| EventExecution | 20 / 0 | 58 / 1 | 4 → 7 | 25 |
| EventErasure | 44 / 0 | 110 / 10 | 10 → 12 | 57 |
| TruncatedMultiplication | 26 / 27 | 29 / 87 | 11 → 11 | 26 |
| RegularPencil | 3 / 0 | 3 / 0 | 1 → 1 | 3 |

All 117 explicit public names appeared. Private source comments count in the table but do not all appear in search. Including EventStaging gives 159 entries. Read each printed `declaration-data-*.bmp` as JSON. Module `name` and `imports` give the narrow import and its direct dependencies. Each declaration has an HTML `header` with the elaborated, pretty-printed signature and `info` with qualified name, docstring, line, source URL and page anchor. This is presentation data. Use Lean's `#check` or an application for type checking.

- Chromium search with external requests blocked reached `runPlain` and `observerIndependent` in EventExecution. Independence compares algorithm states at equal fuel. It says nothing about time or observer outputs.
- In EventErasure, `compile_factorised` requires `Factors` for all states and packets. Projected correctness alone cannot restore a discarded update.
- In TruncatedMultiplication, `truncated_exact_minimum` uses polynomial equality. The displayed `truncated_border_minimum` retains the quadratic box bound. Search also found `adjugate_criterion` in RegularPencil.

All declaration anchors and source ranges resolved locally. Ten import links lead outside the sample to Init, Mathlib and two CRT modules. MathJax and a polyfill use external hosts. This was self-review, without editor hover, a blind reader trial or certification of live GitHub rendering.

## Maintenance decision

Seven line references across three Markdown files moved for comment changes alone. The [execution list](../../lean/statements/execution.md#certified-event-observers-and-execution) repeats three narrow module names and three erasure laws. The [algebra list](../../lean/statements/incidence.md#truncated-multiplication) names eleven truncated results and links four lines, plus one pencil link in its [pencil section](../../lean/statements/incidence.md#regular-pencils-and-sharp-approximation). Preserve its explanation of competitor support and the observer guide's endpoint probe and cost caveats.

On a disposable rebuild, comparing qualified names, modules and plain header text caught a renamed fold, a moved projection theorem and an extra fold parameter. The other 29 entries were stable. Pretty-print changes can trigger review. No comparison proves the prose true.

1. Keep Lean types authoritative. Follow [Mathlib's documentation examples](https://github.com/leanprover-community/mathlib-landing/blob/1bba48c6a4fb944b458136791f47e1a2c7800841/community/templates/contribute/doc.md) for meaningful module summaries and important definitions and theorems. Skip coverage quotas for generated and auxiliary names.
2. For now use module links with qualified names for durable prose and commit-pinned ranges for dated evidence. A rename still needs a prose search. For a move, regenerate and check the import. For a changed type, recheck consumers and mathematical hypotheses.
3. Only after approval and equivalent coverage, replace repeated lists one topic at a time with question routes. Preserve the existing headings, including [declared support](../../lean/statements/execution.md#declared-support-and-erasure), and check inbound links. Put any adopted contributor and agent instructions in existing maintenance guidance. A versioned hosted site would require complete dependencies, asset and licence review, storage and a separate publishing decision.

[Verso](https://github.com/leanprover/verso/tree/6674cf83c82a2c260bf5827d44e58f26568f7cbe) has a matching release for checked examples and references in longer exposition. [Verso Blueprint](https://github.com/leanprover/verso-blueprint/tree/d9b96c1f54f3347213fd7aa34ae757eb8df77ab5) also has a 4.36 port for linking informal arguments to declarations and tracking progress. Neither was built. Both add authoring work beyond this lookup problem.

Keep [#244](https://github.com/barriecooper/computational-representation-theory/issues/244) open. A local Pandoc test distinguished math from literal code, but a source check cannot establish GitHub Preview support. No workflow change.
