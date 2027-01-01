# Contributing

You can propose a focused correction, a worked example or an extension. For a prose correction, give the location, proposed wording and mathematical evidence. For a checked example, name the relevant declaration, expected result and reproduction commands. Use a fork and pull request where available. A small correction can be reviewed directly. [Mathematical topics](../mathematics/README.md) · [Lean quick start](../../lean/README.md)

For Linux and Codex setup, cache maintenance and exact-revision checks, use the [Lean development environment guide](development-environment.md).

## Commission and review workflow

For a new mathematical direction or formalisation, agree the model, scope and stopping conditions with the researcher in a bounded Issue. Link the Issue from the PR. Record exact commands and results, changed hypotheses, unresolved goals and the evidence for review. Use the repository’s Issue and PR templates where applicable. The researcher decides acceptance and merge. [Project requirements and reporting](../../AGENTS.md) · [Current priorities](../../ROADMAP.md)

For consequential work, use the [context recovery record](../../AGENTS.md#recover-context-before-work). In independent review, follow its sources and compare the actual diff and decisions with the approved scope and evidence. Identify any discrepancy even if the author confirms reading the instructions.

Apply the [programme checkpoints](#commission-and-review) in the Issue and revisit them in independent review. Compare predictions with outcomes, check any claimed bridge and record the next priority and rationale at closeout. For exploratory work, name the uncertainty the investigation should resolve. For maintenance, explain which research activity benefits and mark irrelevant mathematical questions as such.

Independent work can use a separate repository. The [same-pin source example](../../lean/README.md#use-a-module-from-another-lean-project) shows how to import a selected module when you have source access and permission. Access and redistribution rights are separate decisions. [Release readiness and rights](release-readiness.md)

### Commission and review

Answer briefly in the Issue before implementation and revisit against evidence in review. Exploration can start with competing conjectures or a missing mechanism. Cite an existing answer when unchanged.

1. **Question and mechanism.** What general question motivates the work? Which reusable construction, theorem or counterexample would change our understanding? Separate prior results from the proposed advance and one marked implementation from every witness at a stated budget.
2. **Contribution.** Infrastructure enables a test. Explanation identifies why an effect occurs. Prediction states a consequence and a possible refutation before testing. Transfer specifies what carries between settings. Identify the intended contribution and what was achieved. No task owes all four, and filling in these answers cannot establish explanatory power.
3. **Bridge.** Distinguish shared vocabulary, reuse of a method and a theorem predicting a target result from source data. For the last, give the map, preserved hypotheses, target prediction and failure test. Otherwise say why cross-model transfer is outside scope.
4. **Examples and exit.** Which example discovers a mechanism, refutes a claim, tests sharpness or validates a necessary step? Stop adding cases once that purpose is met. Set a stopping condition even without examples.
5. **Decision.** At closeout record what to pursue, revise, defer or stop next and why, including when no PR results. At substantive milestones and release reviews, synthesise what now explains or predicts more across the programme and revisit priorities.

[Standing decision](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7783369802) · [Deliberate forgetting](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7407600216) · [Explanatory synthesis](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7682570263) · [Symmetry and decomposition](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7709723983) · [Witness scope](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7712177654)

### Semantic and hypothesis review

Apply these checks in proportion to the claim and record the outcome at the reviewed revision.

1. Identify the exact declaration, its material premises, and the semantic bridges on which its stated interpretation depends. Give the status of each bridge as checked, assumed, reviewed on paper, or open.
2. Compare quantifier order, domains, allowed witnesses and cost measures to the intended claim. Distinguish a pointwise existence result from a uniform effective construction. Check the representation map in each claimed direction and account for its effect on observations and resources.
3. Check joint sufficiency of the premises and ask whether the conclusion implies them, or whether they already encode a comparable or stronger problem. Identify which premises have independent justification. An equivalence may be a useful characterization even when it leaves the original existence problem open.
4. Check nonvacuity with an actual witness and a nontrivial instance. Use relevant empty, singleton, zero-budget or singular cases, and a known-negative control for an overbroad inference. Reuse the checked examples where they exercise the actual model.
5. Separate a certified implication from an unconditional result. For an exceptional claim about a standard model, independently inspect the exact source and the bridge to the standard formulation. A successful kernel check or a report from another project supplies only its own stated evidence.
6. Record build and audit evidence, the exact revision and any reproduction limits. Human review decides semantic adequacy, acceptance and merge.

[Applied reviews of quadratic cost, W and marked tangents](../evidence/README.md#semantic-review-of-three-checked-results) · [Verification coverage and limits](#lean-assurance-coverage) · [Research motivation](https://github.com/barriecooper/computational-representation-theory/issues/231)

### Lean documentation

Write documentation in the defining Lean file in the same PR as the code. A reader arriving through search should be able to understand a result without reading its commission.

- Give each new Lean file a `/-! … -/` introduction after the imports. Explain the question, conventions, main results and how to start using the module. For an import index or executable, explain its role and entry point.
- Place `/-- … -/` docstrings on new public definitions, structures, classes, instances and results. Explain the meaning of the objects, significant hypotheses and limits of the conclusion. Give a small example when it clarifies usage. Distinguish a bound for a chosen implementation from a minimum over all witnesses. Avoid paraphrasing the type. Document non-obvious private arguments where they occur. Generated declarations do not need duplicate prose.
- Inspect the existing CRT modules directly used by the argument. Add missing introductions and document the definitions and lemmas a reader needs to follow it. Keep these edits local to the dependency path, preserve existing statements and proofs, and leave third-party sources alone. Record broader gaps on the originating Issue.
- In review, compare the prose with the Lean statements and inspect representative generated pages or Infoview hovers. Check a search starting from the mathematical idea and follow a source link. Report what was tested, any unavailable checks and any exceptions. See the [reference guide](reference.md) and [researcher decision](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7921179195).

### Lean assurance coverage

| Surface | Check and boundary |
| --- | --- |
| Tracked Lean sources | The layout check accepts the CRT tree, its root, the audit and the two standalone benchmark roots. Unknown tracked paths, including standalone test files, fail. A permitted path under CRT still has to appear in the audit's import inventory. |
| CRT root and examples | The audit compares source paths to the loaded CRT module names in both directions. It then checks transitive axioms of declarations by defining CRT module, including private and generated declarations. The allowlist is `propext`, `Classical.choice`, and `Quot.sound`. EquationTangent and BilinearTensor are included through the root. A theorem premise is a binder. An axiom is an environment declaration whose use can appear in the dependency traversal. |
| Standalone benchmarks | SATBenchmark and EventErasureBenchmark are built as modules and elaborated as source under warnings-as-errors. Their imported CRT modules are covered by the CRT audit. Declarations owned by the standalone roots are outside that audit. Verification does not execute benchmark `main` or certify its performance measurements. |
| Controls and indexes | CRT controls are built with the modules that define them. A compile-time evaluation runs when its source elaborates. Statement indexes and mathematical notes route reviewers to definitions and hypotheses and require human review. |
| Audit regression fixtures | The pinned toolchain checks the production audit against disposable Lean sources. The suite accepts an explicit theorem premise and a newly imported source, and rejects direct and transitive forbidden axioms, an omitted source, a stale imported artifact and an out-of-layout tracked source. Fixtures stay outside normal imports. |
| Revision and repetition | Hosted CI checks the requested head and calls the same `scripts/lean-dev verify` used locally. That result records the hosted run. An independent rebuild records the independently checked revision, cache state and commands. |

See [verification by revision](../evidence/README.md#which-revision-was-checked) for the scope of individual checks. [Environment provenance](https://github.com/barriecooper/computational-representation-theory/issues/235) is separate.

The audit checks a trust policy over the CRT declarations and their proof dependencies. Assessment of hypothesis strength, circularity, nonvacuity and the fidelity of an informal interpretation uses the semantic review above.

### Closing a commission

When the researcher accepts the agreed scope, link the outcome, evidence and limitations on the originating Issue and close it. Distinguish unfinished commitments from questions raised by the results. Keep incomplete commitments visible and respect explicit holds until the researcher resolves them.

For each new research question, link the existing thematic account or record the question there with its hypotheses, what remains unknown and a link back to the Issue. Use the roadmap to signal priorities and point to that account. Open a separate bounded commission when the researcher prioritises the work. Standing discussions can remain open. See the [researcher decision](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7824918493).

## Maintaining the reading routes

The root README introduces the mathematical problem and offers first steps for a newcomer. Keep it understandable without project history. Put working instructions in [AGENTS.md](../../AGENTS.md), standing decision links in the [decision map](../../ROADMAP.md#current-decision-map) and the research trail in Issues, reviews and notebooks. When reviewing a change, check that each affected page still serves its intended reader. [Introduction brief](https://github.com/barriecooper/computational-representation-theory/issues/220) · [Document roles](https://github.com/barriecooper/computational-representation-theory/issues/222)

When consolidating guidance, compare the old and new obligations, including later refinements. Check who must act, when and what evidence they must leave. Record where each duty survives or the decision authorising a change. Test whether a fresh participant can continue from repository records alone. [Preservation rationale](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7789501230)

Give each document an audience and purpose. Introduce concepts before the reader relies on them. A specialist note may name its prerequisites and link to an explanation. Expand acronyms and identify the model, notation and scope on independently entered pages.

Keep the [mathematical introduction](../mathematics/introduction.md) stable. Revise it infrequently when a change improves the reader’s path through the ideas. Use the mathematical overview, thematic notes, statement index and evidence index to record new results.

Maintain each result in one thematic note. Use the introduction for the motivating argument, the overview for connections between subjects and the directory for links. When a result changes, update its explanation and check existing routes to it. Add a glossary entry only when a term needs clarification. Keep version history in [GitHub Releases](https://github.com/barriecooper/computational-representation-theory/releases) and revision-specific checks in evidence. Preserve meaningful anchors when consolidating pages.

[Git history is part of the publication record](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-8259466585). Remove superseded text when it no longer helps readers. Link the earlier commit if its wording matters. Keep evidence, provenance and live obligations accessible, and repair links to anything you move or remove.

Before review, follow the intended entry routes and check that each deeper link adds detail. Verify formulas, first uses, model assumptions and exact statement links. For example, follow a release preparation record from the evidence index. Can a reader tell which commit was actually published? Compare the answer with the tag, qualification receipt and GitHub Release. A link can resolve while still describing a completed check as pending.

### Check the reading routes locally

From the repository root run `python3 scripts/check-discovery.py` with Pandoc supporting `gfm+sourcepos`. The [check](../../scripts/check-discovery.py) runs small failure and control cases, then scans the working copies of tracked Markdown files. A local Lean line link labelled with one code span must include a declaration head with that final name. A range may begin at its docstring. A reference to the name inside another proof is insufficient. Review descriptive labels, pinned URLs, namespaces and examples separately. A multiline declaration head can give a false alarm and another namespace can supply the same short name.

The math check includes inline, display and fenced math. It skips literal code and flags the macro below, unprotected set braces and pairs of trailing adjoint stars between blank lines. The last two are warnings about Markdown interpretation. Protect the inline expression using backticks inside the dollars and check the rendered result. Isolated stars, table escaping, row alignment and other unsupported commands still need inspection. [Issue #244](https://github.com/barriecooper/computational-representation-theory/issues/244) records a mobile Preview rejection even though earlier rendering checks had passed. A preserved payload can still fail the site's macro policy.

After a [full reference build](../../Explorations/README.md), run `python3 Explorations/check-browser.py "$out/preview"` with Playwright and Chromium, setting `out` to the printed build directory. Check broad search by membership and exact search separately. For example follow [expected reads](../mathematics/incidence/stopped-risk.md) to the [statement and import](../../lean/statements/incidence.md#stopped-innovations-and-expected-reads). Search for `Incidence.Transcript.Parity.Tilt.switch` and compare the source revision and both inequalities with the row for 7/17.

### Dense pages and old bookmarks

Use `python3 -B scripts/check-discovery.py --inventory` for counts per file. The last column before the path counts expressions to inspect for literal braces, adjoints, environments, bars or the unsupported command. Ordinary mathematical notation can trigger this count. At 800 expressions the checker also requests a full Preview review. This puts growth beyond the next largest comparison page (732) under review well before the [observed failure](https://github.com/barriecooper/computational-representation-theory/issues/244#issuecomment-8248918489). The cause is unknown. Even a short file can fail.

To reproduce [the probe split](https://github.com/barriecooper/computational-representation-theory/issues/492) run `python3 -B scripts/check-probes.py` at the split revision in a checkout containing its parent history. It compares with fe44e2b, including section order, explicit and repeated anchors, direct destinations, formulas, proof links and original text. Only navigation, chapter introductions, boundary whitespace and paths to moved sections may differ. Use this historical comparison when reviewing the move. Later intentional edits need their own baseline.

### Live GitHub Preview checklist

1. Open the GitHub file at the full pushed SHA in **Preview** on desktop and separately on a phone. Record device, browser, revision and URL. Scroll to the last paragraph, return to the start and let typesetting finish. Check the first and last prose against source. A blank article, partial load or missing end is inconclusive.
2. Compare all math elements with the inventory count. On desktop use the rendered article in developer tools. Inspect each math element for actual typeset output, including its shadow tree where applicable. Search the entire visible text for “Unable to render expression”, macro errors, raw delimiters and TeX commands. Count errors even if they occur after the last good formula. A matching count of unprocessed elements cannot pass. If a client prevents inspection, record the coverage gap.
3. Read the first, middle and final formulas against source. In [redesign](../mathematics/incidence/near-silent-directions.md#a-second-test-forced-by-the-pins) compare the bound on B, p+q, the projections, H and the norm with the original line 1444. Reach both fraktur symbols under Sources. Try an old [subsection bookmark](../mathematics/incidence/probe-reconstruction.md#a-second-test-forced-by-the-pins) and follow its direct link.
4. Repeat on the five [dense guides](https://github.com/barriecooper/computational-representation-theory/issues/491#issuecomment-8249049226). Check the [symbol and table cases](https://github.com/barriecooper/computational-representation-theory/issues/491#issuecomment-8248284535), including upright rank, both Gram stars, literal sets, aligned rows and strict inequalities. Scroll wide tables and equations to their right edges. Record real mobile, narrow emulation, Pages, GitHub HTML payload and local typesetting separately.

## Markdown mathematics

Avoid the TeX command `operatorname` in repository Markdown. Use `\mathop{\mathrm{im}}\nolimits` for an upright image operator with operator spacing, for example. From the repository root run `git grep -nF '\'operatorname -- '*.md'`. Expect no matches (exit 1). The shell joins the quoted backslash to the command name so the check skips its own example. Counting math nodes alone misses unsupported commands. [Researcher report](https://github.com/barriecooper/computational-representation-theory/issues/343#issuecomment-7824346128)

Use a fenced `math` block with blank lines around displayed equations. The checker flags double-dollar displays joined to prose on the preceding or following line. GitHub can leave those delimiters visible even when Pandoc counts the formula. Protect inline norms and thin spaces with backticks inside dollars so Markdown preserves the backslashes. Check the authenticated GitHub Preview or rendered file for the display, nearby prose and table formulas containing bars or pipes. When checking via the Markdown API, compare source displays with the math payload before typesetting it. A missing math node can leave the typesetter with zero errors. A hyphen next to an inline delimiter or a subscript containing an asterisk can make GitHub treat a formula as prose. Rephrase the sentence or use the [GitHub inline math syntax](https://docs.github.com/en/get-started/writing-on-github/working-with-advanced-formatting/writing-mathematical-expressions) with backticks inside the dollar signs. Check norms, braces and matrix rows against the original expression. [Rendering evidence and examples](../research/issue-210/README.md#display-math-findings)

[Documentation guide](../README.md) · [Repository home](../../README.md)
