# Licence scope and source provenance

[Apache-2.0](../../LICENSE) applies to material the project is entitled to license under those terms. Existing third-party terms and source notices apply to their respective material. [Attribution notices](../../NOTICE)

Barrie Cooper is the researcher and maintainer. The project uses AI assistance in development, exposition and formalization. Cite the exact release tag or commit underlying a claim or downstream import. [Citation metadata](../../CITATION.cff)

## Observer instrumentation

Events and Observers developed iteratively across several Lean projects, from [instrumentation for graph algorithms](https://github.com/barriecooper/graph-algorithms-complexity/tree/5a758b721293a5e06d6b242b8392d7f8c77e187c) through the [LeanAIseminar teaching examples](https://github.com/barriecooper/LeanAIseminar/tree/534db0c3f27ef9808595a823b8d5c40a73615bc7) to the [general observer framework](../../lean/CRT/Execution/Observers) in Computational representation theory.

The [execution guide](../mathematics/execution/README.md) explains how the same computation can support different observations. See the [Euclid example](../../lean/CRT/Examples/Execution/EventExecutionExamples.lean) for a working instance. The graph repository may require access. Neither pinned teaching repository has a top-level licence. Their original histories and [compatibility records](../evidence/observer-sources.md) document the earlier versions.

## Historical Frontier transport

The archived transport encodes the bounded local machine as a CSLib multitape machine, relates its accepting bit to Frontier's Boolean tableau, and builds circuit and CNF adapters and bit-level serialization. For example, the archived ExecutableCNF.lean uses Frontier's binary word implementation and length lemmas for its literal writer and reader, with local tags, clauses and round-trip proofs. The archived Transport.lean and WritableTransport.lean use the upstream tableau correctness API and supply the local bounded-machine simulation proofs. These dependencies remain part of the historical reproduction procedure. The current Lean package uses the native Post development. [Archive and reproduction](https://github.com/barriecooper/computational-representation-theory/tree/2988155fcf15f20ee6eac2009f7ceeaaa9e16b41/experiments/frontier-transport) · [Native Post](../mathematics/execution/native-post/README.md)

The archived NumberedLayout.lean adapts two indexing proof fragments from the upstream Tableau/Layout.lean. The global-index inverse uses the same division and remainder argument with the local numbered layout's attribute ordering. The local gadget-decoding lemma retains the upstream case split and arithmetic proof under a different declaration name. The [NOTICE](../../NOTICE) retains the pinned Layout.lean header attribution. [Archived numbered layout](https://github.com/barriecooper/computational-representation-theory/blob/2988155fcf15f20ee6eac2009f7ceeaaa9e16b41/experiments/frontier-transport/NumberedLayout.lean) · [Pinned Frontier layout](https://github.com/cslib-community/cslib-frontier/blob/4f395a73378a5ccaf83b5ad6b26875b4955f9080/CslibFrontier/Computability/Circuit/Boolean/Tableau/Layout.lean)

The one-lemma trial reproduces a CSLib source excerpt and identifies the change to PMF.lean. The patch exchanges two equivalent Mathlib lemma invocations. The local [NOTICE](../../NOTICE) retains the pinned source's header attribution. The disposable patched package is acquired separately for replay. [Documented diff](../research/machine-foundation-validation.md#one-lemma-lake-trial) · [Original CSLib source](https://github.com/leanprover/cslib/blob/5d861be63267a0680e6123f6a0e90a56b4c9fc22/Cslib/Probability/PMF.lean)

Frontier's inspected revisions use Apache-2.0 and carry their own NOTICE. Their notices apply when redistributing the upstream material to which they refer. The historical import instructions point to those notices and do not bundle the upstream package. [Older Frontier notice](https://github.com/cslib-community/cslib-frontier/blob/eb7faf65e4cc45c81ec0eedc8d0932e394342066/NOTICE) · [Later Frontier notice](https://github.com/cslib-community/cslib-frontier/blob/4f395a73378a5ccaf83b5ad6b26875b4955f9080/NOTICE) · [Pinned CSLib licence](https://github.com/leanprover/cslib/blob/5d861be63267a0680e6123f6a0e90a56b4c9fc22/LICENSE)

## Project template

The initial project tree matches the pinned AI math formalisation template. Earlier general guides were retired, and the issue and pull request templates retain adapted material. [Template revision and scope](../evidence/README.md#methodology-and-template-provenance)
