# Public release readiness

This inventory records the work needed for a separately approved GitHub release. It draws on the tracked tree and verification records at the accepted PR #91 baseline. [Release decision and scope](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7349069777)

| Area | Present evidence | Before release |
| --- | --- | --- |
| Rights and licence | The tracked tree has no root licence file. Notes cite and link upstream code and published literature. | Confirm ownership and contributor permissions for prose, Lean code and any included source material. Review reuse terms, attribution and notices. Decide separately how to license code and prose. |
| Privacy and access | The repository is private and the documentation links to research discussions, notebooks and upstream records. | Review the proposed public surface, including Git history, issues, PRs, linked study records, author metadata and artifacts. Obtain consent or decide how to handle sensitive material and links. Verify what an unauthenticated reader can reach after an approved release. |
| Dependencies | The Lean toolchain and Mathlib and its transitive dependencies are pinned. The workflow uses commit-pinned actions. Certain mathematical claims have external prerequisites. | Review third-party terms and access to pinned sources, action revisions and cache endpoints. Keep the external multiplicity premise and the permanent adapter visible in the evidence index. |
| CI and integrity | The Lean workflow filters on Lean and workflow paths, builds the library and runs the transitive axiom audit. Accepted PR #87 has passing CI evidence. | Verify a release candidate in an approved run and retain the CI and audit links for the exact revision. Check that the public reproduction instructions match the workflow. |
| Reproduction and navigation | The statement index pairs prose with source modules, commands and pins. Thematic paths and the notebook link to verification history. | Try the documented commands from a clean checkout and check navigation with public access. Document any prerequisites still requiring private access. |

The inventory establishes neither rights clearance nor a fresh reproduction run. Visibility, licensing, history and access decisions require explicit researcher approval. [Pinned reproduction instructions](../lean/README.md#reproduce-the-verification) · [Dependency manifest](../lean/lake-manifest.json) · [CI workflow](../.github/workflows/lean.yml)
