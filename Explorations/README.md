# What can a computation forget while preserving its answer?

[Feedback](Feedback.md) · [Sharing](Sharing.md) → [Cycle](Cycle.md) → [Diamond](Diamond.md)

Start with any question, skipping the edits if you do not use Lean. In the [generated reference](../docs/contributing/reference.md), links on theorem names open generated signatures beside links to their sources. Here they open the source files directly.

In the generated chapters try a bit on a loop before locking a default, compare two recipes after discarding the record of every product, spread one unit of error along a longer edge, or move the weak arrow in a diamond. Start with a prediction. Each article also gives the calculation on this page’s linked Markdown route without requiring scripts or an editor.

## Edit one calculation

The [published chapters](https://barriecooper.github.io/computational-representation-theory/) work without signing in. To edit a calculation, select **Open in Codespaces** in a chapter. The [launch page](https://codespaces.new/barriecooper/computational-representation-theory/tree/main?quickstart=1) offers creation or resumption for main. Sign in, check your remaining allowance and confirm only if you want to use it. There is no prebuild. Initial toolchain, Mathlib and CRT preparation can take several minutes and multiple gigabytes. Look for **Ready** in the creation log.

Choose the tab or use Explorer → Explorations → the named file. Ctrl+P may omit ignored files. Look for `Feedback.lean`, `Sharing.lean`, `Cycle.lean` or `Diamond.lean` under **Explorations**. The web configuration requests all four on first open. Keep one tab open while you work if memory is tight. Resume can restore a different tab. Compare the chapter SHA with the first line and [check the checkout](#match-a-revision) before editing. Use the Lean 4 extension’s Infoview with the cursor on an evaluation or inside a proof. Hover over a named result to see its premises. Save with Ctrl+S, then choose **Tasks: Run Task → CRT: Check saved labs** from the command palette. The task checks what is on disk.

### Reader acceptance

Predict each change before editing. In each file try the challenge before scrolling to the solution at the end. Undo a failed proof and wait for the diagnostics to clear. Keep your changes in the editable files.

| Lab | Edit and expected observation | Proof to try |
|---|---|---|
| Feedback | In `picture` replace `Bool.not false` with `(fun x => x && false) true`. Expect 1 → 0 → 0 → 0 → 0. | Change the switch to report the new bit and update its proof. |
| Sharing | Change both true flags on the evaluation line to false. The pair of counts goes from [2, 3] to [0, 0]. Stored budgets remain two and three. | Change 16 to 15 in atTwo, see the false goal and restore 16. In tooSmall rename h to bound throughout and check why degree four exceeds two. |
| Cycle | Replace the final 0 in the closing-rise list by 1. The defect becomes four and the forced closing rise stays −3. Change 2 to 4 in the list immediately above `let r`. Both unit prices become 1/6. Read the doubled-defect table at fixed lengths separately. | In doubledEnergy remove the positive b premise and its use in simp. Find the unsolved closing inequality, restore the premise and rename pos to positive throughout the proof. |
| Diamond | Append 1/8 to the inspectMark list. Expect rank 9, sum 7/8, relation 0 and last arrow −1/8. Compare the zero arrow at zero with path cancellation at one. | In quarter replace both occurrences of 1/4 by 1/8 and the claimed norm 4 by 8. Check the nonzero premise. The coordinate cost doubles with no implication for runtime. |

Stop the workspace and resume the **same** one. Check the changed lines and rerun the saved task. If startup fails, check available disk and connectivity, then run **CRT: Prepare or retry** and reopen the file. If the editor cannot attach, inspect the creation log and use the recovery container to repair the checkout or retry the rebuild. Do not discard edits to fix a failed build.

### Build your own

In **lean/** open a new temporary file called Try.lean. Start with the import from the comment after `BEGIN REUSE`, then build your own version of the small construction between that marker and `END REUSE`. Keep this scratch file outside commits. The standalone blocks need no other lab code. Put the cursor at a proof step to see the goal, hover over a name for the assumptions and Ctrl-click to find the definition. Search the [reference](https://barriecooper.github.io/computational-representation-theory/) by the words in the final column and follow **source** to see the proof at the displayed revision.

| Starting object | Try a different construction | Search |
|---|---|---|
| A delayed Step | Report the new bit instead of the previous bit | equilibrium_iff_one_tick |
| A Program.push | Use the latest product twice instead of multiplying by x | output_degree_le |
| A Graph with ordered endpoints | Reverse the fourth edge and repair the consistency proof | total_delta |
| The path action | Move the variable factor from the last to the first lower arrow | actual_kernel_line |

The full examples use imports at the top of each template. To read the evaluated pictures, inspect `picture` and `grid` at their printing commands. The bit labels duplicate the symbols. Each arrow matrix uses destination rows and source columns.

### Keep your work

At [Your codespaces](https://github.com/codespaces) use the ⋯ menu to stop compute. Storage can still accrue while stopped. Download your saved files from the Explorer before deletion or expiry. They are ignored by Git and will not be included in a normal push. Files under /workspaces persist through a container rebuild. A new Codespace does not inherit them. Delete an unwanted workspace only after checking your exported files. See [billing](https://docs.github.com/en/billing/concepts/product-billing/github-codespaces) and [lifecycle](https://docs.github.com/en/codespaces/about-codespaces/understanding-the-codespace-lifecycle).

### Local editor and verification

With the [Linux prerequisites](../docs/contributing/development-environment.md), run `bash Explorations/start.sh` from the repository root. Open **lean/** in VS Code with Lean 4 and the Elan shims on PATH. Files in **lean/Explorations/** are created only if missing. Restarting setup leaves existing files intact. Move an old copy to safety before requesting a fresh one.

From the repository root, maintainers should run the following checks. Edit the canonical .lean.in templates for contributions. A saved lab is a private working copy. Review code before running it, as Lean can execute commands during elaboration.

```bash
scripts/lean-dev verify
Explorations/check.sh
Explorations/test-controls.sh
Explorations/check-reuse.sh
Explorations/check.sh --saved lean/Explorations/{Feedback,Sharing,Cycle,Diamond}.lean
```

The [devcontainer](../.devcontainer/devcontainer.json) uses the Lean project as the workspace. The [startup script](start.sh) calls the repository setup and builds only the direct template imports and their dependencies. The extension runs in the workspace. GitHub documents [launch and resume](https://docs.github.com/en/codespaces/setting-up-your-project-for-codespaces/setting-up-your-repository/facilitating-quick-creation-and-resumption-of-codespaces) separately from [first-open files](https://docs.github.com/en/codespaces/setting-up-your-project-for-codespaces/configuring-dev-containers/automatically-opening-files-in-the-codespaces-for-a-repository). The same configuration serves all four chapters. The normal route needs no terminal commands.

The reuse check extracts the four marked variants with only their stated imports and submits those files to the same checker. The checker stages byte-identical copies in a fresh build directory. It rejects unexpected lab sources and limits resolved direct imports to Init and tracked CRT modules. The templates adapt the [#267 pilot](https://github.com/barriecooper/computational-representation-theory/tree/f7d8841ab28a05a9fb65b910398980dab4c67141/Explorations) to the accepted CRT sources at f4dde3073b16bfcaf9c2200670d3ddcd02c048b1 after v0.3.0. They import CRT in one direction. Production verification excludes these templates. The separate checker compiles with warnings as errors and audits transitive axioms of compiled lab constants, including private helpers, against the same three allowed axioms as [Audit](../lean/Audit.lean). Printed evaluations are observations, not proofs.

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

For a quick first pass use `sharing` instead of `full`. Use `journey` for all four chapters, their imports, modules linked from the text and the six pilot modules. Reuse the tool and Lake cache. Each invocation prints a fresh build directory. Substitute it below.

```bash
out=/tmp/REPLACE_WITH_BUILD_DIRECTORY
python3 -m http.server 8000 --bind 127.0.0.1 --directory "$out/preview"
```

Open [the local start page](http://127.0.0.1:8000/computational-representation-theory/). Use HTTP so search can fetch its index. Search by a phrase such as **closing edge**, then Tab to the chapter and press Enter. Follow the named theorem to the signature, compare its assumptions with your edit and use **source** for the proof. Use the CRT link in the header to return. To make a local review archive, run the following in a shell with the same `out` value. Extract it into an empty directory and serve that directory with the same command in place of `"$out/preview"`.

```bash
tar -C "$out/preview" -chzf "$out/crt-reference.tar.gz" computational-representation-theory
```

The full build opens with a six-sign experiment. Follow **Make your prediction** or open `Sensors.html`. The article and table work without scripts. Changing a key starts a separate example. This page has no editable lab. The smaller `sharing` and `journey` builds omit it and its assets.

With Chromium and Python Playwright installed, run `python3 Explorations/check-browser.py "$out/preview"` on the full build from the matching checkout. The browser test compares each offered rule and weight with the two exact Python optimizers. It also tests the prediction, keyboard controls, reset, narrow layouts and reading without JavaScript.

Run `python3 -B Explorations/check-investigations.py "$out/preview"` on **each** of the three builds. It visits the available chapters directly at 320, 390 and 1280 pixels, with and without scripts. It checks the locked replay against both fixed bills, the product traces and observer counts, both repair prices reconstructed from the displayed heights and the cost of hitting the marked entry. It also compares the two Boolean recipes on all 64 inputs. Run `python3 -B docs/mathematics/incidence/preview-check.py` for an independent finite replay of the preview game through length ten.

The articles are the static source. The generator turns each `<!-- try:… -->` marker into a hidden slot. [Local controls](investigate.js) fill it and reveal it only after setup. Keep the worked reasoning outside those slots. JavaScript, Python, Pandoc and the generated pages are unverified aids. A mistake could affect the demonstration or its tests. The linked Lean statements establish the mathematical bounds independently of that code. Layout and keyboard checks do not establish reader understanding.

## From a question to an import

In a full build try **pebbling**, **which sensor can I afford?** or **treewidth**. Compare **worst path** with **expected reads**, or try **repair cost** to see both the uniform rate and the energy. The questions **How much does repair cost?** and **Can two outputs share multiplications?** use the same searches as **repair cost** and **share multiplications**. Follow the question on a result for assumptions and examples. Copy the defining import and use the qualified name in Lean. The import comes from the declaration's module, which can differ from its namespace or a guide's suggested entry. If clipboard access fails, the button selects the text for manual copying. With scripting off, follow **Choose a question** below search. Old bookmarks for `first_use` and `volume` on ReplayFrontier lead to static links to their new home.

To maintain these routes, edit the marked list in the [question index](../lean/statements/README.md#find-a-result-by-question). Use level-three headings to group the static list. Each row has a distinct question linked to a simple statement heading, search hints and one code link to a Lean range beginning on the first line doc-gen4 reports (including a docstring). Keep the label equal to the theorem's short name. The generator checks the file, line range, name and owner, skips omitted modules and rejects ambiguous matches. Several questions may reach one module. Each points to a distinct declaration. An exact qualified name selects its own entry. Questions covering all query words in their title and hints come before broader substring matches in the index. Keep hints specific to the hypotheses of that result. Put competing models in the linked guide. Run `python3 -B Explorations/test-imports.py` for failure controls and rebuild the reference to check real metadata.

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

Compare the full revision printed on the chapter with the first line in the lab. Run **Tasks: Run Task → CRT: Compare chapter revision** and paste that revision. A branch link can open a different checkout. The check compares HEAD and the four origin stamps. It does not check that your files are unedited.

Upgrading a three-lab folder adds Feedback but leaves the earlier files intact, even if their templates have changed. Keep the original folder and edits. For a mismatch, run the following from the repository root, replacing the value with the chapter’s full commit. Inspect the revision before trusting its setup. A detached worktree has separate build files and needs additional disk space.

```bash
rev=PASTE_FULL_COMMIT_HERE
git fetch origin main
git worktree add --detach "../crt-$rev" "$rev"
bash "../crt-$rev/Explorations/start.sh"
```

Open the new folder’s **lean** subdirectory with File → Open Folder. If the directory already exists, use a fresh name or reopen it and check the revision. Compare or copy your own edits explicitly. Save copies outside the Codespace before deleting it.
