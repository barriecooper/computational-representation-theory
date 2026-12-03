# Research roadmap

The accepted baseline is [PR #128](https://github.com/barriecooper/computational-representation-theory/pull/128), which completes the bounded TM0 pilot under Issue #127. [Issue #1](https://github.com/barriecooper/computational-representation-theory/issues/1) remains the standing research record. [Issue #106](https://github.com/barriecooper/computational-representation-theory/issues/106) is closed and documents the earlier consolidation.

## Formalisation priorities

1. **External foundation gate.** The next mathematical commission should test narrow CSLib/Frontier and legacy Complexitylib import closures for pin compatibility, actual axiom dependencies and semantic and cost transport to the bounded TM0 and Boolean interfaces. Assess upstream reuse before building standard infrastructure. Tableau, CNF and uniform generation work depends on that gate. A bounded size theorem alone leaves effective generation, encodings and uniformity to be established. [Foundation assessment](docs/research/machine-foundation-assessment.md) · [Issue #127](https://github.com/barriecooper/computational-representation-theory/issues/127)
2. **Observer reuse and research outputs.** Keep a potential independent observer library and selective proof-certificate experiments as release-design strands. Test a narrow consumer interface and dependency closure before proposing packaging or extraction. [Downstream tests](docs/contributing/release-readiness.md#downstream-reuse)
3. **Further bounded mathematical targets.** Retain descriptive complexity and effective uniformity, proof complexity, deformation, border complexity and KE approximation in the research programme. Reopen EML boundary growth when there is a concrete approach to the residual-order estimate. The external permanent witness adapter and multiplicity premise retain their separate dependencies. [Research programme](docs/research/programme.md#programme) · [External permanent blocker](https://github.com/barriecooper/eml-theory/issues/24)

Codex environment refresh is separate setup work. Keep setup and cache acquisition, cold builds, incremental checks and proof development costs distinct.

## Completed priorities at accepted scope

- The concrete assignment and boundary-span comparison, charged gluing, the full-class connected $x^8$ gap and restricted radius-one cancellation and counting complete the earlier A–D sequence at its commissioned scopes. [A+B commission](#ab-commission) · [Connected gap](docs/evidence/README.md#connected-intrinsic-circuit-gap) · [Radius-one controls](docs/evidence/README.md#principal-eml-cancellation-and-finite-counting-on-the-radius-one-disk)
- Polynomial lifts, reciprocal comparisons and specialization controls remain available through their exact model and unit assumptions. [Transformation statements](lean/statements/transformations.md)

## Classical complexity programme

The checked sequence runs from Boolean circuits and Tseitin CNF through supplied-interface SAT, reusable observers and certified erasure to the bounded TM0 pilot. The next phase depends on the external foundation gate above. General lower-bound proposals must address the relevant barriers and specify their witness model and uniformity. [Researcher direction](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7372778910) · [Reading paths](docs/mathematics/boolean-sat/README.md)

## A+B commission

The [original specification](https://github.com/barriecooper/computational-representation-theory/blob/1bf2363a34ed8c1101c9b4eb9e980af6cf5ccfff/ROADMAP.md#ab-commission) is historical. [PR #109](https://github.com/barriecooper/computational-representation-theory/pull/109) records the accepted scope.

## Issue disposition

Keep Issue #1 as the standing record. The [post-PR #105 disposition](https://github.com/barriecooper/computational-representation-theory/blob/1bf2363a34ed8c1101c9b4eb9e980af6cf5ccfff/ROADMAP.md#issue-disposition) explains the earlier #106 recommendation.
