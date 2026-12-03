# Research roadmap

[PR #130](https://github.com/barriecooper/computational-representation-theory/pull/130) established the mathematics-first documentation structure accepted under [Issue #129](https://github.com/barriecooper/computational-representation-theory/issues/129#issuecomment-7387695852). The accepted machine baseline is [PR #128](https://github.com/barriecooper/computational-representation-theory/pull/128), which completes the bounded TM0 pilot under Issue #127. [Issue #1](https://github.com/barriecooper/computational-representation-theory/issues/1) remains the standing research record. [Issue #106](https://github.com/barriecooper/computational-representation-theory/issues/106) is closed and documents the earlier consolidation.

## Formalisation priorities

1. **External foundation gate.** Issue #135 checks the transport from right-moving, read-only bounded TM0 tables to Frontier’s deterministic tableau at the accepted disposable pins. It gives a fuel-exact acceptance wire for arbitrary Boolean input and a checked live-output control. Review the result before expanding the tape fragment or choosing a dependency. Native verification, adjacent succinct CNF roots and effective generation remain separate targets. Legacy V1 tableau correctness remains the CNF fallback. [Validation and remaining obligations](docs/research/machine-foundation-validation.md#restricted-multitape-transport) · [Issue #135](https://github.com/barriecooper/computational-representation-theory/issues/135)
2. **Deferred Lean layout and reuse.** After the foundation decision and before stable public interfaces, review thematic modules, compatibility imports and the existing dependency atlas. Evaluate standard same-pin modules and caches first. Selected certificates, independent observer packaging and a richer matched-observer SAT application remain separate deferred work. [Layout and application decision](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7387862939) · [Release readiness](docs/contributing/release-readiness.md)
3. **Further bounded mathematical targets.** Retain descriptive complexity and effective uniformity, proof complexity, deformation, border complexity and KE approximation in the research programme. Reopen EML boundary growth when there is a concrete approach to the residual-order estimate. The external permanent witness adapter and multiplicity premise retain their separate dependencies. [Research programme](docs/research/programme.md#programme) · [External permanent blocker](https://github.com/barriecooper/eml-theory/issues/24)

Codex environment refresh is separate setup work. Keep setup and cache acquisition, cold builds, incremental checks and proof development costs distinct.

## Current decision map

- **Publication and downstream reuse.** Start with pinned Lake dependencies, compatible compiled modules and caches, and stable tagged releases. Prefer a single repository subject to audit. Branch policy is undecided. Bespoke certificates require a demonstrated reuse gap. [Standing decision](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7388259409) · [Study #3 clarification](https://github.com/barriecooper/ai-assisted-formalisation-study/issues/3#issuecomment-7388260051) · [Certificate architecture](https://github.com/barriecooper/lean-certificate-distribution/blob/main/ARCHITECTURE.md) · [Certificate #24 audit](https://github.com/barriecooper/lean-certificate-distribution/issues/24) · [Certificate #25 decision](https://github.com/barriecooper/lean-certificate-distribution/issues/25#issuecomment-7388260744)
- **Dependency atlas and mathematical evidence.** Use the existing atlas evidence when the Lean layout review is commissioned and the study’s pilot record for accepted results and their limits. [Study #11 pilot record](https://github.com/barriecooper/ai-assisted-formalisation-study/issues/11) · [Atlas acceptance](https://github.com/barriecooper/ai-assisted-formalisation-study/issues/11#issuecomment-7341406085) · [Recent evidence checkpoint](https://github.com/barriecooper/ai-assisted-formalisation-study/issues/11#issuecomment-7388046455)
- **Topic-specific dependencies.** Check the permanent witness blocker before revisiting the EML lower-bound route. Consult the teaching-source provenance and the approved observer design direction before packaging or extending observers. [Upstream EML #24](https://github.com/barriecooper/eml-theory/issues/24) · [Teaching observer provenance](docs/mathematics/execution/event-observer-laws.md#source-provenance) · [Instrumentation by construction and certified erasure](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7378047078) · [Observer layout and deferred application](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7387862939)

## Completed priorities at accepted scope

- The concrete assignment and boundary-span comparison, charged gluing, the full-class connected $x^8$ gap and restricted radius-one cancellation and counting complete the earlier A–D sequence at its commissioned scopes. [A+B commission](#ab-commission) · [Connected gap](docs/evidence/README.md#connected-intrinsic-circuit-gap) · [Radius-one controls](docs/evidence/README.md#principal-eml-cancellation-and-finite-counting-on-the-radius-one-disk)
- Polynomial lifts, reciprocal comparisons and specialization controls remain available through their exact model and unit assumptions. [Transformation statements](lean/statements/transformations.md)

## Classical complexity programme

The checked sequence runs from Boolean circuits and Tseitin CNF through supplied-interface SAT, reusable observers and certified erasure to the bounded TM0 pilot. The next phase depends on the external foundation gate above. General lower-bound proposals must address the relevant barriers and specify their witness model and uniformity. [Researcher direction](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7372778910) · [Reading paths](docs/mathematics/boolean-sat/README.md)

## A+B commission

The [original specification](https://github.com/barriecooper/computational-representation-theory/blob/1bf2363a34ed8c1101c9b4eb9e980af6cf5ccfff/ROADMAP.md#ab-commission) is historical. [PR #109](https://github.com/barriecooper/computational-representation-theory/pull/109) records the accepted scope.

## Issue disposition

Keep Issue #1 as the standing record. The [post-PR #105 disposition](https://github.com/barriecooper/computational-representation-theory/blob/1bf2363a34ed8c1101c9b4eb9e980af6cf5ccfff/ROADMAP.md#issue-disposition) explains the earlier #106 recommendation.
