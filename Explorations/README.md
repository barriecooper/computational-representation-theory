# Three editable experiments in computational representation theory

Choose one question. Read down to the first task, predict the result, then
change a value or attempt the proof in your own copy. Each task has its
completed solution directly below it. Fold the proof to hide the answer.

* **[Does sharing matter?](Sharing.lean.in)** Start here with polynomial
  arithmetic. Compare two ways to compute the fourth power. Look at the
  type of each [program](../lean/CRT/Algebraic/Deformation/Results/SquareFold.lean)
  before revealing the gate counts. Try inputs 1 and 2. The degree argument
  rules out one product even with arbitrary affine readout. See the
  [mathematical introduction](../docs/mathematics/introduction.md) for why
  matching outputs alone cannot glue hidden values.
* **[Can rises around a triangle come from heights?](Cycle.lean.in)**
  Start with rational differences. The triples report total rise, integrated
  heights and the closing rise forced by those heights. Try changing the
  last mark before changing the lengths. Compare the
  [solver](../lean/CRT/Algebraic/Affine/CycleCorrection.lean) with the
  [harmonic solution](../lean/CRT/Algebraic/Affine/CycleHarmonic.lean).
  [Cycle repair](../docs/mathematics/incidence/folding-and-sections.md#higher-overlap-descent-and-cycle-repair)
  explains which norm is being minimized and what subdivision preserves.
* **[When does a diamond lose information?](Diamond.lean.in)** Start with
  matrix entries. For parameters 1, 0 and 2, compare the sum of the two
  paths with the last arrow. Then use kernels and quotients to follow the
  [column comparison](../lean/CRT/Homological/Quivers/Results/Diamond/QuotientHomology.lean)
  into [homology](../docs/mathematics/incidence/diamond-column-homology.md).
  The [projection and lift estimates](../lean/CRT/Homological/Quivers/Results/Diamond/MetricSpecialization.lean)
  depend on the chosen coordinates and inner product. They leave open
  how other metrics change the cost.

## Open an experiment

This [#243 pilot](https://github.com/barriecooper/computational-representation-theory/issues/243)
uses CRT at main `8937d2f126a993d1113f7d06a514e2a4e7f15d5d` with Lean
4.36.0. Stay on the pilot checkout to keep the templates. Record its exact
revision with `git rev-parse HEAD`. Use the existing
[Linux environment](../docs/contributing/development-environment.md).
On Windows use WSL with the checkout, Elan and Lean extension in the same
Linux environment and VS Code connected through WSL. Native Windows and
WSL were not tested.

Run from the repository root in Bash with standard Unix utilities and awk.
Keep any configured ELAN_HOME and MATHLIB_CACHE_DIR. On a fresh checkout
run `scripts/lean-dev setup` first.

```bash
scripts/lean-dev check
scripts/lean-dev exec lake build
bash Explorations/check.sh
```

The last command prints a fresh directory under ignored `lean/.lake/`.
Each `Name.lean.in` becomes a byte-identical `Name.lean` there, checked
by cmp. No previous copy is overwritten. Save valued edits elsewhere
before clearing Lake artifacts.

Open **lean/** as the VS Code project folder with the Lean 4 extension
and Elan shims on PATH. If needed launch from the repository root with
`scripts/lean-dev exec code .` when the code CLI is available. Use
Ctrl+O to open the printed file even if .lake is hidden. Lake resolves
`CRT.…` from `lean/CRT/` via `lean/.lake/build/lib/lean` and supplies the
pinned dependency paths. Place the cursor on a command to see messages
in Lean Infoview. Ctrl-click a declaration to open its definition.
Try editing a #eval list and saving. To replay your saved edit from the
root, substitute the printed directory suffix below.

```bash
scripts/lean-dev exec lake env lean -DwarningAsError=true .lake/ExplorationsXXXXXXXX/Cycle.lean
```

## What was checked

The script uses that invocation for each fresh copy. This pin offers no
`--no-sorries` flag. Warnings are errors. Each named declaration has a
transitive `#print axioms` report checked against `propext`,
`Classical.choice` and `Quot.sound`. The script expects the current
one-namespace, one-line declaration headers and Lean report format.
Review source changes too. This small report check cannot police arbitrary
Lean syntax. Keep every solution complete and every task in comments.
Only the templates are tracked. Run `scripts/lean-dev verify` separately
for production. Neither its audit nor hosted production CI checks these
templates.

Linux wall seconds for two fresh-copy passes, including Lake startup,
with existing library artifacts and no compiled tutorial modules.

| File | Named declarations | First pass | Repeat |
| --- | ---: | ---: | ---: |
| Sharing | 7 | 3.54 | 4.52 |
| Cycle | 6 | 5.46 | 3.52 |
| Diamond | 7 | 6.35 | 5.00 |

These are cold tutorial elaborations in separate processes with warm
dependencies. Earlier development runs could warm filesystem caches.
No clean dependency build or editor latency was measured. Editing the last
cycle test from 0 to 1 changed the observed total from 3 to 4 while the
heights stayed [0,1,3]. Rational evaluations are experiments. Proofs cover
the stated quantified claims, including symbolic real and complex results.

## Design decision for review

[Mathematics in Lean](https://github.com/avigad/mathematics_in_lean_source)
generates Sphinx input, exercises and solutions from marked Lean sources.
Here the prose and answers travel together, which avoids generation and
makes spoilers easier to see. [Verso](https://github.com/leanprover/verso)
could improve rendered references and proof context. Online editing needs
a running Lean session. [Workbench](https://github.com/leanprover/lean-workbench)
describes experimental sandboxed servers and warns about security.
[Blueprint](https://github.com/leanprover/verso-blueprint) offers dependency
views that would need comparison with existing Atlas navigation before
adding a second index. This comparison draws on upstream documentation
only. Compatibility, licensing for integration, hosting and learning
outcomes remain unevaluated.

Before expanding, ask a reader to predict and edit the triangle and find
the lost diamond coordinate. Measure time to first Infoview response and
after an edit. Recheck all three templates against each proposed CRT base.
Seek researcher approval before moving to a downstream package, adding
generators or deploying anything.
