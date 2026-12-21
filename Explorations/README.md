# What can a computation forget while preserving its answer?

[Sharing](Sharing.md) → [Cycle](Cycle.md) → [Diamond](Diamond.md)

Read the calculations and predictions in order, skipping the edits if you do not use Lean. In the [generated reference](../docs/contributing/reference.md), links on theorem names open generated signatures beside links to their sources. Here they open the source files directly.

## Edit one calculation

Use the [pinned Linux environment](../docs/contributing/development-environment.md) from the repository root. On a fresh checkout run `scripts/lean-dev setup` first. Keep the same Elan and Mathlib cache settings.

```bash
scripts/lean-dev verify
Explorations/check.sh
```

Open **lean/** in VS Code with Lean 4 and the Elan shims on PATH. Open the printed directory with Ctrl+O even if hidden. Put the cursor on a `#eval` in the corresponding .lean file, make the chapter edit and save. Inspect the result in Lean Infoview. Recheck a saved file from the repository root, substituting your printed directory.

```bash
Explorations/check.sh --saved lean/.lake/labsXXXXXXXX/Explorations/Sharing.lean
```

Each invocation copies into a fresh ignored directory and verifies byte equality. Save valued edits outside .lake before cleanup. The templates adapt the [#267 pilot](https://github.com/barriecooper/computational-representation-theory/tree/f7d8841ab28a05a9fb65b910398980dab4c67141/Explorations) to the accepted CRT sources at f4dde3073b16bfcaf9c2200670d3ddcd02c048b1 after v0.3.0. They import CRT in one direction. Production verification excludes these templates. The separate checker compiles with warnings as errors and audits transitive axioms of compiled lab constants, including private helpers, against the same three allowed axioms as [Audit](../lean/Audit.lean). Printed evaluations are observations, not proofs.

## Build the local reference

Run after verification on a clean, committed revision. Record `git rev-parse HEAD`. Generated links point to that commit, so GitHub source links require the commit to be available there. The mathematical baseline above has the same Lean tree as the peeled v0.3.0 tag at 207d45c. The chapters and reference build belong to the later checkout.

Use Bash on Linux, Python 3.10+ with SQLite, Pandoc, Git and a C compiler. The [observer pilot](../docs/evidence/2026-12-14-observer-docs.md) tested this matching doc-gen4 release. Clone it outside CRT. Its own Lake build needs network access and uses its own manifest. The generator never enters CRT's build graph.

```bash
set -e
export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
tool=$(mktemp -d)
git clone --depth 1 --branch v4.36.0 https://github.com/leanprover/doc-gen4.git "$tool"
test "$(git -C "$tool" rev-parse HEAD)" = b3ed25bf7905565f793c47f2a13737d742d96f14
(cd "$tool" && lake build)
gen="$tool/.lake/build/bin/doc-gen4"
scripts/crt-reference "$gen" full
```

For a quick first pass use `sharing` instead of `full`. Use `journey` for all three chapters, their imports, modules linked from the text and the six pilot modules. Reuse the tool and Lake cache. Each invocation prints a fresh build directory. Substitute it below.

```bash
out=/tmp/REPLACE_WITH_BUILD_DIRECTORY
python3 -m http.server 8000 --bind 127.0.0.1 --directory "$out/preview"
```

Open [the local start page](http://127.0.0.1:8000/computational-representation-theory/). Use HTTP so search can fetch its index. Search by a phrase such as **closing edge**, then Tab to the chapter and press Enter. Follow the named theorem to the signature, compare its assumptions with your edit and use **source** for the proof. Use the CRT link in the header to return. To make a local review archive, run the following in a shell with the same `out` value. Extract it into an empty directory and serve that directory with the same command in place of `"$out/preview"`.

```bash
tar -C "$out/preview" -chzf "$out/crt-reference.tar.gz" computational-representation-theory
```

## What the coverage count means

[The builder](../scripts/crt-reference) uses the pinned generator's prefix command on the CRT root for one shared import environment. It checks the database module set against tracked Lean files and fills the per-module source URL column before rendering. Partial runs use the generator's single-module command instead. Recheck that schema and the [postprocessor](reference.py) on generator upgrades.

The inventory links each count to a module name and lists omitted modules and unavailable page targets. The postprocessor checks module pages, declaration anchors, source paths and line positions against local files, and compares names with doc-gen4's search index. Counts describe generated entries. Private helpers and every constant counted by the axiom audit need not have public documentation. Lean and dependency reference pages are outside the build. Missing import links are disabled. Remote font and typesetting requests are removed. Lean notation stays textual and TeX in comments may remain raw. Search covers chapters, generated names, module names, signatures and docstrings. All words must occur somewhere in a result, in any order. Page through matches with Next and Previous. Back restores the selected result. It does not infer equivalent theorem statements.

For the new measurements and reader tasks see the [reference comparison](../docs/evidence/reference-comparison.md). For the original measurements, controls and limitations see the [implementation report](https://github.com/barriecooper/computational-representation-theory/issues/348).

## Why use the Lean editor for the changes?

On Lean 4.36.0 the local language server sent the new replay counts after a single document change. This exercises the diagnostics behind Infoview. It does not test the VS Code interface. Keeping the calculations in small editable files lets you try incorrect answers without modifying the library. The reference and chapter text remain static.

The [tooling discussion](https://github.com/barriecooper/computational-representation-theory/issues/243#issuecomment-7823039910) suggests three other routes. These comparisons concern fit and maintenance. None of the three was installed.

- [Verso](https://github.com/leanprover/verso/tree/6674cf83c82a2c260bf5827d44e58f26568f7cbe) could check snippets inside the prose. The 4.36 release identified in the observer pilot would require a separate authoring build. Here you can change the actual lab and compare the result with the prediction, but the prose itself is not typechecked.
- [Verso Blueprint](https://github.com/leanprover/verso-blueprint/tree/d9b96c1f54f3347213fd7aa34ae757eb8df77ab5) has a 4.36 port. A maintained dependency graph could connect the two diamond complexes. It would need informal nodes and links in addition to the declaration index.
- [Lean Workbench](https://github.com/leanprover/lean-workbench) could remove local installation for readers. Its experimental multi-user server requires sandbox administration and toolchain provisioning. Compatibility with this checkout was not tested. Hosting is outside this local exercise.

## Match a revision

Compare the full revision printed on the chapter with the first line in the lab. Run **Tasks: Run Task → CRT: Compare chapter revision** and paste that revision. A branch link can open a different checkout. The check compares HEAD and the three origin stamps. It does not check that your files are unedited.

Keep the original folder and edits. For a mismatch, run the following from the repository root, replacing the value with the chapter’s full commit. Inspect the revision before trusting its setup. A detached worktree has separate build files and needs additional disk space.

```bash
rev=PASTE_FULL_COMMIT_HERE
git fetch origin main
git worktree add --detach "../crt-$rev" "$rev"
bash "../crt-$rev/Explorations/start.sh"
```

Open the new folder’s **lean** subdirectory with File → Open Folder. If the directory already exists, use a fresh name or reopen it and check the revision. Compare or copy your own edits explicitly. Save copies outside the Codespace before deleting it.
