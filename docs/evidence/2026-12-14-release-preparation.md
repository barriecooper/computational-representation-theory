# Release preparation for v0.2.0 · 14 December 2026

**Proposed, pending researcher acceptance.** [Commission and exact candidate receipt](https://github.com/barriecooper/computational-representation-theory/issues/293)
· [Release policy](../contributing/release-readiness.md)
· [Mathematical overview](../mathematics/overview.md)
· [Mathematical comparisons](../mathematics/comparisons.md)

The mathematical snapshot is accepted merge
`c823eec981469d37a01c1d72784980c14430dcd3` (#292).
Each documentation candidate is identified by its full PR head SHA in
the corresponding verification receipt. Use that immutable SHA, even if the branch
moves. A different merge or release target needs its own checks.

## Inventory since v0.1.0

From `d3b6a809ead184fd9f94f0b5578d6c726d546cdc` to the accepted snapshot,
`git rev-list --count` on the range gives 100 commits. Endpoint
`git diff --shortstat` gives 242 files (216 added, 26 modified),
43,553 insertions and 80 deletions. GitHub's compare API reported the same
commit and file counts but +17,868/−36. Matching by path against
`git diff --numstat` finds 136 zero/zero API entries with local changes.
The remaining counts agree. This inventory excludes the candidate's
documentation edits.

* The Lean tree grew from 246 to 451 files under `lean/CRT`.
  Assurance work covers module layout, cache roots, verification and
  negative fixtures. The workflow and PR template changed within the
  historical range. This proposal changes documentation alone.
  The toolchain, Lake configuration and manifest are unchanged.
  Prefer named modules to the aggregate `CRT`. This check exercises
  selected imports and makes no future compatibility guarantee.

## Reproduce the candidate

Set `SHA` from the receipt. Start in a separate clone with the PR head
available. Record upstream cache sources separately from project builds.

```sh
git checkout --detach "$SHA"
git status --porcelain
sha256sum lean/lean-toolchain lean/lakefile.toml lean/lake-manifest.json
scripts/lean-dev setup
scripts/lean-dev verify
git status --porcelain
```

[Environment](../contributing/development-environment.md) · [Audit coverage](../contributing/README.md#lean-assurance-coverage).
Use Lean 4.36.0 and [manifest](../../lean/lake-manifest.json) revisions,
including Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
Only `propext`, `Classical.choice` and `Quot.sound` are allowed transitively.

Use the [worked consumer example](../../lean/README.md#use-the-algebra-results) against this checkout.

## Review history

The [earlier synthesis at cb9b40d](https://github.com/barriecooper/computational-representation-theory/blob/cb9b40d8e00fe53e4bf0a0d865430286e725b31a/docs/mathematics/milestone.md) preserves the text and headings cited in the reader review. The overview and subject notes now carry those connections.

- [Initial candidate a4c48cc](https://github.com/barriecooper/computational-representation-theory/pull/294#issuecomment-7691175227) and [surface and discovery checks](https://github.com/barriecooper/computational-representation-theory/pull/294#issuecomment-7690895284).
- [Scope correction 05fe746](https://github.com/barriecooper/computational-representation-theory/pull/294#issuecomment-7691995404) distinguishes full exact equality from coefficient projection. Its pinned clean verification covered 18,463 declarations across 452 modules. These receipts apply to their named commits. See [the review discussion](https://github.com/barriecooper/computational-representation-theory/pull/294) for subsequent documentation changes. Recheck the final release target separately.
- The literature pass inspected the linked Stacks, Mathlib and kernel-rank source snapshots in [Connections with existing mathematics](../mathematics/comparisons.md). Requests for arXiv PDFs returned HTTP 403. The other classical references are contextual comparisons without full-text verification here. The independent review checked the abstracts and bibliographic details of Alder–Strassen and Landsberg–Michałek.

## Publication review

[Apache 2.0](../../LICENSE) and [citation metadata](../../CITATION.cff) are unchanged. The reader review revised the observer summary in [NOTICE](../../NOTICE) while retaining attribution and all third-party notices. Keep the
[observer and third-party provenance](../contributing/source-provenance.md),
[paper audit](../research/audits/2026-12-12-codex-71c9-1406.md),
[Dot attribution](../mathematics/incidence/regular-pencils.md#sources)
and original discussion with the AI-assisted record. Author labels in
the post-tag history include Barrie Cooper, barriecooper and Codex.
Git identities alone cannot establish consent.

The repository is public. Some historical links under barriecooper require
separate access, including ai-assisted-formalisation-study, eml-project,
eml-theory, graph-algorithms-complexity, lean-certificate-distribution
and lean-dependency-atlas. The mathematical routes and verification above
stand independently. No certificate distribution is proposed.

**Draft citation for approval.** Barrie Cooper, *Computational representation
theory*, proposed v0.2.0, AI-assisted software and mathematical exposition,
[repository](https://github.com/barriecooper/computational-representation-theory),
commit `05fe746980de724a5fbbf2104e9990a8f9f6718d` for the scope-corrected snapshot. Cite the accepted mathematical
snapshot above if using that revision instead.

## Decision checklist

* **Passed at inventory** — accepted parentage, tag comparison, pin and
  metadata comparison. See the [#293 receipt](https://github.com/barriecooper/computational-representation-theory/issues/293)
  for head-specific pass, failure or access status on clean and retained
  verification, downstream use, hosted CI, discovery and surface review.
* **Open for review** — independent semantic and discovery checks,
  author and third-party rights, consent, sensitive history, external
  access and final citation. Pattern checks cannot clear these alone.
* **Not checked by the mathematical proofs** — external search visibility,
  all downstream projects, independent reproduction of the literature
  or the paper predictions.
* **Blocked pending researcher decision** — acceptance and publication.
  Reconcile any new commits, review the actual target and rerun checks
  there before approving a tag. No tag, release, policy or rights change
  is included.
