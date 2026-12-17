# Proposed v0.3.0 · Decomposition, reconstruction and computational realisability

[Mathematical overview](../mathematics/overview.md) · [Commission](https://github.com/barriecooper/computational-representation-theory/issues/341) · [Approved sequence](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7822901759)

**Preparation only.** The mathematical cutoff is the accepted [#340 merge](https://github.com/barriecooper/computational-representation-theory/commit/5b0c87564814de059f50b310a7972446e2fd0947). The eventual release candidate needs its own frozen revision, receipt and researcher decision. This note and the overview are subsequent documentation.

## What can be recovered?

* **Pieces and maps.** [Composition rank](2026-12-17-summands.md) counts copies of a supplied piece. [Probe recovery](2026-12-17-presentations.md) can determine a unique linear map even when a presentation does not split. A recovered map may still fail to come from any combination of substitutions.
* **Whole diagrams.** The predicted shared-pair failure survives every individual port test. [Join-tree gluing](2026-12-17-port-rows.md) detects it. [Boolean closure](2026-12-17-moments.md) handles cycles given semantic support. [Affine observations](2026-12-17-affine-tables.md) confirm the predicted field dependence with all consumer rows retained. The Fano ranks are deductions from checked families. [Dot’s Berman comparison](https://github.com/barriecooper/computational-representation-theory/pull/340#pullrequestreview-6400765774) is recorded in review.
* **Repair and resources.** [Bounded repair](2026-12-17-repair-budget.md) transfers a limiting price law to actual gain banks. Equal attainable directions can have different costs. As in [minimum product budgets](../mathematics/incidence/regular-pencils.md#restriction-and-recombination-at-minimum-cost), the resource claim needs its own hypotheses. Row rank alone gives no all-program bound.

## Reproduce the comparison

From a checkout containing the [v0.2.0 tag and cutoff](https://github.com/barriecooper/computational-representation-theory/compare/v0.2.0...5b0c87564814de059f50b310a7972446e2fd0947), run

```sh
base=$(git rev-parse 'v0.2.0^{}')
cut=5b0c87564814de059f50b310a7972446e2fd0947
git rev-list --count "$base..$cut"
git log --merges --format=%s "$base..$cut" | grep -c '^Merge pull request'
git diff --name-only "$base" "$cut" | awk '/[.]lean$/{l++} END{print NR,l}'
```

The base is `db9f8f21bd62a3942136aaa361e4d5748a0ae25b`. The comparison gives 254 commits, 23 pull request merges and 281 changed paths including 218 Lean files. These counts describe scope.

## Receipts and remaining checks

[Previous preparation](2026-12-14-release-preparation.md) · [#293 receipt](https://github.com/barriecooper/computational-representation-theory/issues/293) · [v0.2.0 CI](https://github.com/barriecooper/computational-representation-theory/actions/runs/49305164697) · [Corrected #340 head](https://github.com/barriecooper/computational-representation-theory/actions/runs/50164862328) · [Cutoff merge CI](https://github.com/barriecooper/computational-representation-theory/actions/runs/50167144420)

For the actual candidate follow [release readiness](../contributing/release-readiness.md). Record its SHA, resolved pins, clean setup, full verification, strict transitive audit, benchmarks, negative controls and matching hosted results. Check downstream consumption, rendered mathematics and navigation, attribution, provenance, licences and distribution rights. Earlier receipts cover only their named revisions. The source access gaps recorded in the topical evidence remain open.

The approved next priority is a source-generated reference alongside the authored entry route, followed by reconnecting structure to actual resource bounds and implementation. The [documentation pilot](https://github.com/barriecooper/computational-representation-theory/issues/295#issuecomment-7707998887) settles no hosting choice. [Cubic cancellation](../mathematics/incidence/affine-tables.md#scope-and-next-question) and [second-order repair](../mathematics/incidence/repair-budget.md#relation-to-earlier-work) remain open.
