# Verification receipt · 29 December 2026

[Decision](2026-12-29-release-assessment.md) · [Prompts and checked examples](2026-12-29-release-discovery.md) · [Run record](https://github.com/barriecooper/computational-representation-theory/issues/466#issuecomment-8194847073)

## Identity and clean run

Linux x86-64, four CPU quota, 16 GiB memory. Preinstalled Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) and Lake 5.0.0-src+611c117. About 42 MiB free on the workspace volume required separate scratch storage (8.8 GiB memory-backed). The first local clone could not hard-link across filesystems. The following replay uses a prepared repository `R` with tags and a fresh writable scratch directory `A`. See [environment](../contributing/development-environment.md) and [producer instructions](../../lean/README.md#reproduce-the-verification).

```bash
B=9d8bd10535f5c427f92a885141c81e8efe1e5175
git -C "$R" rev-parse v0.3.0 'v0.3.0^{}'
git -C "$R" diff --shortstat v0.3.0 "$B"
git -C "$R" log --first-parent --format='%s %b' v0.3.0.."$B"
git clone --no-hardlinks --no-checkout "$R" "$A/candidate"
cd "$A/candidate"
git checkout --detach "$B"
git status --porcelain
export TMPDIR="$A" LEAN_NUM_THREADS=4
mkdir -p lean/.lake
cp -a "$R/lean/.lake/packages" lean/.lake/
test ! -e lean/.lake/build
jq -r '.packages[] | [.name,.rev] | @tsv' lean/lake-manifest.json |
while read -r name rev
do
  dep=lean/.lake/packages/$name
  test "$(git -C "$dep" rev-parse HEAD)" = "$rev" || exit 1
  test -z "$(git -C "$dep" status --porcelain)" || exit 1
done
scripts/lean-dev setup
scripts/lean-dev verify
scripts/lean-dev check
git rev-parse HEAD
git status --porcelain
```

All nine clean upstream checkouts matched the [manifest](https://github.com/barriecooper/computational-representation-theory/blob/9d8bd10535f5c427f92a885141c81e8efe1e5175/lean/lake-manifest.json). Neither pins nor Lake configuration changed from the tag. Resolved prefixes were Mathlib fc4f59e5, plausible 054b228c, LeanSearchClient 4fb58e74, importGraph 8370c640, proofwidgets 2f0f3520, aesop 66ff77cf, Qq ff055a2f, batteries b4b25a38 and Cli 50810f72. The installed dependencies and their build caches were warm. No CRT artifacts came from the original workspace. No cold toolchain, upstream checkout or cache service measurement.

- 17:58:34 UTC detached clone, clean status. Dependency copy took 26.357 s. Setup at 17:59:02 took 8.197 s, 7,100 jobs up to date. An extra pre-build `check` correctly rejected incomplete products in 0.193 s.
- `verify` started at 17:59:10. The [interruption](https://github.com/barriecooper/computational-representation-theory/issues/466#issuecomment-8203244345) left 524 compiled CRT modules, last log entry 18:26:42. The process was gone on recovery. Rechecked SHA and clean status, then resumed the same command in that isolated build at 23:23:12. Treat this as one fresh project build with an incremental restart. No continuous wall-time or credit estimate.
- [Pass](https://github.com/barriecooper/computational-representation-theory/issues/466#issuecomment-8203794097) at 23:46:35. The resumed command took 23m22.830s. Layout passed, Lake built the remaining 508 CRT modules (9,169 jobs overall, 22m45.783s resumed). The strict [transitive audit](../../lean/Audit.lean) took 9.518 s for **30,874 declarations including 5,542 private across 1,032 modules**, allowing only `propext`, `Classical.choice` and `Quot.sound`. For comparison the release receipt counted 23,155 including 3,460 private. The two benchmark targets built in 5.493 s. Strict elaboration of SATBenchmark and EventErasureBenchmark passed in 4.105 and 1.865 s. The [fixtures](../../scripts/test-lean-assurance) passed in 12.469 s, including expected rejections of an omitted source, stale artifact, forbidden transitive private axiom, direct forbidden axiom and tracked Lean outside the layout. The final `check` found the products in 0.284 s. Project build directory 1.9 GiB, Git status clean.

For import coverage I walked leading Lean import lines (strip public, private, meta and all modifiers, deduplicate module names and follow imports to a fixed point). At both revisions start at `lean/CRT.lean` and resolve dotted CRT names under `lean/`. At both revisions `CRT.Execution.Observers.EventErasureCost` reaches five CRT modules without a Mathlib import. The tag reaches 665 CRT modules from 420 direct imports. The candidate reaches all 1,032 including the root from 755 direct imports. Distinct direct Mathlib imports throughout the tree rise from 154 to 181. Starting instead at [shared cache roots](../../scripts/mathlib-cache-roots.txt) and following Mathlib modules in the pinned package reached 3,254 and missed none of the 181. Added roots cover König's lemma, character theory, Maschke, singular values and bilinear orthogonality. This is a source check alongside setup. Counts alone say little about elaboration cost.

## Consumer replay

In a fresh directory outside both checkouts, copy `lean/lean-toolchain` from the candidate. Remove inherited path overrides with `unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT LAKE_HOME LAKE_PACKAGES_DIR`. Use the matching toolchain on PATH. Save this as `lakefile.toml`.

```toml
name = "probe"
[[require]]
name = "crt"
git = "https://github.com/barriecooper/computational-representation-theory.git"
rev = "9d8bd10535f5c427f92a885141c81e8efe1e5175"
subDir = "lean"
```

Save [the Euclid block](../../lean/README.md#run-a-small-example) as `ObserverDemo.lean` and this as `Price.lean`.

```lean
import CRT.Boolean.Quadratic.CubicDecision
open Incidence.BooleanQuadratic Incidence.BooleanQuadratic.Pairs
example : ¬ XAG.Realizes false (Triples.outputs 2) 8 :=
  fun h => (by decide : ¬ 9 ≤ 8) (Triples.circuitTwo.2 h)
```

```bash
lake update
git -C .lake/packages/crt rev-parse HEAD
jq -r '.packages[] | [.name,.rev,.subDir] | @tsv' lake-manifest.json
lake env printenv LEAN_PATH
lake build CRT.Examples.Execution.EventExecutionExamples
lake env lean -DwarningAsError=true ObserverDemo.lean
lake build CRT.Boolean.Quadratic.CubicDecision
lake env lean -DwarningAsError=true Price.lean
```

**What was warm?** Before update I cloned the nine upstream packages locally into the consumer's `.lake/packages`, retained their upstream origins and linked their corresponding build directories to the warm copies in scratch. I used `MATHLIB_NO_CACHE_ON_UPDATE=1` and two Lean threads. Omit that cache override on a machine needing downloads. Lake actually fetched CRT from GitHub with no prior CRT source or build in the consumer. Search paths showed only its own package paths, build and toolchain. All ten HEADs matched the consumer manifest and the nine inherited pins matched the producer. CRT status clean.

- [Remote exercise](https://github.com/barriecooper/computational-representation-theory/issues/466#issuecomment-8195121632), 18:00:13–18:08:23 concurrent with verification. Update 19.345 s. Three CRT modules in 9.953 s for Euclid, then 47 more in 429.781 s for the Boolean proof (build times only). The two closures are disjoint inside CRT. They import zero and six distinct Mathlib modules directly. Both strict checks passed, returning (1, 6) and [1, 1, 1, 1, 1, 2] for the guards.
- Separate upgrade run, 18:03:52–18:05:49, one thread, same upstream directories. Start with rev `207d45cd973f179e93af8b7d27f4ea62c80fa0f1`, update (32.417 s), build and check Euclid. Price failed with missing CubicDecision as expected, a module absent at that tag. Change only rev to the candidate and run `lake update crt` (26.331 s), build and check Euclid again. Same guards passed. This tests one existing client.
- **Path and aggregate.** Separate fresh consumer at 23:46:25–23:47:03 overlapping the last fixtures and reference generation. Used the [path configuration](../../lean/README.md#use-a-module-from-another-lean-project) pointing at the detached checkout's `lean/`, linking only the nine shared upstream directories into `.lake/packages`. Repeated update, pin comparison, path inspection and the Euclid build. On warm CRT products both strict narrow runs passed (2.246 and 7.210 s). Joining the same bodies with only `import CRT` passed in 7.259 s. The [algebra example](../../lean/README.md#use-the-algebra-results) passed in 6.420 s. A separate `import CRT` with `#check Incidence.…` on 23 declarations from the reader tests passed in 6.576 s. Single timings under contention cannot rank imports.

```bash
{ echo 'import CRT'; grep -vh '^import ' ObserverDemo.lean Price.lean; } > Both.lean
lake env lean -DwarningAsError=true Both.lean
```

**Compatible files only.** In another empty directory copy just the toolchain file and consumers. From the remote consumer's CRT build under `lean/.lake/build/lib/lean` copy the CRT subtree preserving paths for `.olean`, `.olean.private`, `.olean.server`, `.ir` and `.ir.sig`. With the same unsets, set LEAN_PATH to the nine upstream library paths from the printed list. Plain `lean Price.lean` correctly failed with unknown CRT. Prepend the copied library root only and run `lean -DwarningAsError=true` on each file. Omitting the signatures initially broke interpreter evaluation of Euclid. With signatures both passed (1.893 and 14.450 s). No CRT source directory on this path. The 250 files in 50 modules occupied 25,851,232 apparent bytes including directories. Running `find CRT -type f | LC_ALL=C sort | xargs sha256sum | sha256sum` from that root gave `4ae6680c84c9b99062b6fa5a1bc9cccb0cbceac36d36321151754d62e9ef6c98`. This fingerprints one copy. It implies neither reproducible binaries nor checked certificate installation.

## Independent controls

From the candidate root, 18:02:03–18:03:59 UTC during the build. Python 3.12.14 with SymPy 1.14.0, NumPy 2.3.5 and SciPy 1.17.0. All fifteen default runs exited successfully.

```bash
for f in docs/mathematics/{boolean-sat/{anchor,circuit,cubic,defect,pair,pencil,prefix,translated,wedge},incidence/{preview,safety,observer,phase,quiet,guard}}-check.py
do
  OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 nice -n 10 python3 -B "$f" || exit 1
done
```

The [cubic replay](../mathematics/boolean-sat/cubic-check.py) reports 64 single and 4,096 double rows, costs five and nine, and exercises failed prescriptions and grid overlap. The [prefix control](../mathematics/boolean-sat/prefix-check.py) passes all fifteen pairs before the third triple fails. The [guard control](../mathematics/incidence/guard-check.py) gives positive slack in five boxes and bounds worst damage at (1,2) between 0.1161859 and 0.116186. Finite and numerical checks complement the proofs. No extended search or external experiment.

## Link and rendering tests

At the candidate, enumerate `git ls-tree -r --name-only "$B"`. For each of the 160 Markdown paths pipe `git show "$B:$file"` through `pandoc -f gfm -t html --no-highlight --wrap=none`. Collect href and src, unescape HTML and URL encoding, resolve relative to each containing directory and compare with the tree. For fragments compare id and name values in target HTML or ordered positive line bounds against the pinned file length. Confirm directories with `git cat-file -t "$B:$target"`. This approximates GitHub anchors.

All 4,176 local references resolved, including five directory occurrences, 1,889 Lean links and 1,529 fragments (338 line references). **Line existence misses drift.** This Python subset checks simple single-name labels with a unique lexical declaration in the target. It flags 22 of 272 distinct tuples. Five flags in observer modules, nine across BlockPrograms, FourierMoments and TruncatedMultiplication, eight in PresentationContraction. A nearby docstring can be helpful. Landing in another proof misleads.

```python
from pathlib import Path
import re, subprocess
seen = set()
decl = r'\b(?:theorem|lemma|def|structure|instance|inductive|class|abbrev)\s+(?:\w+\.)*'
for doc in map(Path, subprocess.check_output(['git','ls-files','*.md'], text=True).splitlines()):
    for name, path, line in re.findall(
        r'\[\x60([\w.]+)\x60\]\(([^)]+\.lean)#L(\d+)\)', doc.read_text()
    ):
        key = name.split('.')[-1]
        lines = (doc.parent / path).read_text().splitlines()
        ns = [i for i,s in enumerate(lines,1) if re.search(decl + key + r'\b', s)]
        if len(ns) == 1:
            seen.add((str(doc),path,name,int(line),ns[0]))
off = [x for x in seen if x[-2] != x[-1]]
print(len(seen),len(off))
for x in sorted(off):
    print(*x)
```

Examples include [compiled zero instrumentation](https://github.com/barriecooper/computational-representation-theory/blob/9d8bd10535f5c427f92a885141c81e8efe1e5175/lean/CRT/Execution/Observers/EventErasureCost.lean#L401-L414) (401 → 414) and [exact minimum](https://github.com/barriecooper/computational-representation-theory/blob/9d8bd10535f5c427f92a885141c81e8efe1e5175/lean/CRT/Algebraic/Deformation/Lifting/TruncatedMultiplication.lean#L543-L553) (543 → 553). The [walk](2026-12-29-release-discovery.md) also tests descriptive labels. Namespace resolution, unlinked identifiers, multi-name prose and historical links are outside this regex.

For GitHub-rendered HTML run this for each stem below.

```bash
gh api "repos/barriecooper/computational-representation-theory/contents/docs/mathematics/$stem.md?ref=$B" \
  -H 'Accept: application/vnd.github.html+json'
```

Sampled `overview`, `eml/README`, `execution/event-erasure`, `boolean-sat/quadratic-sharing` and five Incidence chapters (`feedback`, `diamond-column-homology`, `regular-pencils`, `probe-reconstruction`, `witness-coefficient-tangents` under `incidence/`). Compared inline dollar, double dollar and fenced math payloads in source order with HTML-unescaped `math-renderer` bodies. Checked 36 tables (191 rows, consistent cell counts) including the two minimum programs and the 3/20/8 versus 3/16/12 rank distributions.

- 4,423 source expressions parsed by KaTeX 0.19.1 with strict warnings ignored. GitHub returned 4,421 math elements. In [the Gram passage](https://github.com/barriecooper/computational-representation-theory/blob/9d8bd10535f5c427f92a885141c81e8efe1e5175/docs/mathematics/incidence/witness-coefficient-tangents.md#L95-L97) the asterisks in `AA^*` and `\ker A^*` produce emphasis across the two expressions. At [the projector](https://github.com/barriecooper/computational-representation-theory/blob/9d8bd10535f5c427f92a885141c81e8efe1e5175/docs/mathematics/incidence/probe-reconstruction.md#L32) the escaped set braces become grouping braces.
- Eleven comparisons retained entities after one decode and failed direct KaTeX replay. Two aligned displays had different backslash runs. Check those in the live renderer, including the [six-gate display](https://github.com/barriecooper/computational-representation-theory/blob/9d8bd10535f5c427f92a885141c81e8efe1e5175/docs/mathematics/boolean-sat/quadratic-sharing.md#L27). API serialization alone cannot establish their final appearance. Whitespace also changed in the diamond sequence.

## Local reference

At the detached candidate root, used the prebuilt doc-gen4 executable from a clean v4.36.0 checkout (`b3ed25bf7905565f793c47f2a13737d742d96f14`). To recreate, follow [the workflow](../../.github/workflows/reference.yml) in a separate directory, check that tag's SHA and run `lake build` there.

```bash
scripts/crt-reference "$tool/.lake/build/bin/doc-gen4" full
# out is the build directory printed by the command
python3 Explorations/check-browser.py "$out/preview"
```

[23:46:35–23:49:06 UTC](https://github.com/barriecooper/computational-representation-theory/issues/466#issuecomment-8203858989), 2m31.171s including an incremental build. All 1,032 modules, 13,645 indexed declarations, 1,044 HTML pages, 12,280 distinct source ranges, 89 MiB site. Index size and audited environment size measure different populations. Site checks passed, 186 unavailable page targets disabled by design. Compared generated LICENSE.txt and the beginning of NOTICE.txt against the originals and checked the generator credit. Clean status afterwards.

For each `doc-data/declaration-data-*.bmp` read the JSON declarations' `info.sourceLink`, split at the hash and require the candidate SHA and file for the named module, with the recorded line between the range endpoints and both in file bounds. All 13,645 passed. For the 23 checked names also required the final identifier in the indicated text. Examples include [compile_factorised](https://github.com/barriecooper/computational-representation-theory/blob/9d8bd10535f5c427f92a885141c81e8efe1e5175/lean/CRT/Execution/Observers/EventErasure.lean#L248-L267), [threeSlot](https://github.com/barriecooper/computational-representation-theory/blob/9d8bd10535f5c427f92a885141c81e8efe1e5175/lean/CRT/Algebraic/Observation/FixedGap.lean#L57-L66) and [circuitTwo](https://github.com/barriecooper/computational-representation-theory/blob/9d8bd10535f5c427f92a885141c81e8efe1e5175/lean/CRT/Boolean/Quadratic/CubicDecision.lean#L32-L35).

**The optional browser test failed.** In Chromium on loopback, [line 37](https://github.com/barriecooper/computational-representation-theory/blob/9d8bd10535f5c427f92a885141c81e8efe1e5175/Explorations/check-browser.py#L37) expects one result for “indistinguishable”. The query now correctly finds both `Incidence.Instrumentation.EventObserver.fold_project` and `Incidence.TimeExpansion.Slice.Request.causal_iff`. In an external diagnostic copy only, replacing the count assertion with set equality to those names allowed the rest to pass, including pagination, reload and Back, the four chapters, stock search and the missing-index control. This leaves the original failure outstanding.

Separately at 390 and 1,280 pixels, fill the topic search, focus the named link and press Enter. Check the target statement, pinned source URL and viewport width. All twenty paths passed for “nine shared ANDs” → `Triples.circuitTwo`, `Triples.benchmark`, `Blocks.circuitOptimum`, `mel_power8_global_cost`, `compile_factorised`, `paid_minimax`, `Three.six_rank`, `Noisy.minimax`, `Monitor.threeSlot` and `witnessSafe`. No deployment, live search or hosted archive result.

## Publication boundary

The candidate has 1,311 tracked regular files including 1,035 Lean sources, 160 Markdown files, 41 Python programs, 34 CSVs and 13 templates. `git diff --name-status v0.3.0 "$B"` gives 434 additions and 138 modifications (+60,047/−591 lines). No binary delta in `--numstat`, gitlinks, tracked Jupyter notebooks or attached assets in the previous release. Dated research notebooks are Markdown. No new notebook entry in the delta. The public surface also includes Git history, discussions, source archives and separately generated reference material.

- Checked [licence](../../LICENSE), [notices](../../NOTICE), [citation](../../CITATION.cff) and [provenance](../contributing/source-provenance.md). Keep the original graph and seminar observer lineage, modified CSLib excerpt, Frontier layout adaptation and template attribution. These records predate the delta. Root licence files in the nine external packages indicate MIT for Cli and Apache-2.0 for the others. Those checkouts are separate. Any redistribution needs its own review of the actual closure.
- Reviewed changed file classes and attribution markers, including [editable investigations](../../Explorations/README.md), scripts and [payoff data](../mathematics/incidence/payoff.csv) with its [driver](../mathematics/incidence/payoff.sh). Keep the [reference adaptations](../../Explorations/reference.py) to doc-gen4 HTML, loading, scheduling and styles with their notices. Check credit for translated examples and linked literature at source. This is a sample, without line-by-line originality review.
- Git author fields in the interval have two distinct names and three addresses, with no co-author trailers found. These counts do not identify distinct people or prove consent. A bounded pattern scan of the candidate archive and non-merge patches and messages found no matching private-key headers or selected provider token formats. This leaves personal data, unrecognized credentials, deleted or inaccessible content, older history and attachments for human review.
- Of 1,524 external references (1,085 distinct), 475 distinct URLs point into this repository's Issues and PRs. Sampled publication decisions, [previous receipt](https://github.com/barriecooper/computational-representation-theory/issues/343#issuecomment-7825217295), [audit](https://github.com/barriecooper/computational-representation-theory/issues/447) and the linked reviews and acceptances in the reader tests. Repository metadata for eight linked same-owner projects indicated six restricted projects, covering 64 occurrences in twelve contextual documents. Keep public explanations self-contained, particularly for observer provenance, reuse and methodological decisions. No exhaustive link availability, discussion or attachment review. Access to a record does not authorize republication.
- The researcher must confirm rights to prose, mathematics, code, transcriptions and assets, contributor credit and consent, confidentiality and distribution scope. This evidence grants no clearance or permission. No release, deployment or visibility change.
