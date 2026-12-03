# Agent instructions

Read the [architecture](ARCHITECTURE.md), [roadmap](ROADMAP.md), relevant Issues, sources and PR discussions. Preserve intent, integrity and confidentiality. Record substantive decisions in the shared record and ask the researcher about missing decisions. If posting is unavailable, supply ready-to-paste text and its destination.

## Current scope

Use mathematical notes for exploration and the pinned Lean library for approved formalisation. An approved commission can specify implementation and verification on the existing pins. Obtain explicit researcher approval for new implementation scope, dependency pins or CI changes.

## Planning

Explore objectives, definitions, libraries, dependencies, architecture and roadmap with the researcher, including before an Issue exists. Agree significant decisions and use the Issue templates to draft bounded commissions for human approval before implementation. Informal planning can end in discussion.

## Implementation and investigation

Start from the approved Issue and its discussion. Follow its scope, integrity checks and budget. Assess existing libraries and prior art before building standard infrastructure. Start with library results and native automation, then escalate to a focused attempt, targeted decomposition and mathematical review. Use parallel competing approaches only if justified. Unless the Issue sets a stopping rule, stop after three substantively different failures without new insight. Escalate earlier if a mathematical decision is needed. Before retrying, consult prior failures and identify what changed. Record intermediate checkpoints for substantial investigations.

Open a linked PR for useful, reviewable changes. Run the checks appropriate to the commission and record exact commands, results, limitations and unresolved goals using the PR template.

## Lean integrity and cost

Use the committed Lean and dependency pins. Reject unfinished proofs (`sorry` or `admit`), custom axioms and any weakening of the audit. Run the pinned build and transitive axiom audit. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. Require successful exact-head CI when the workflow applies and report any checks that did not run. Keep mathematical hypotheses, witness classes and semantic equivalences explicit. Separate source-level counts from native measurements and from time or space claims in a different model. Record environment refresh and cache acquisition separately from cold builds, incremental checks and proof work. [Verification commands](lean/README.md#reproduce-the-verification)

## Review

Assess the reviewed commit independently against the Issue and informal intent. Check the actual statement and hypotheses for semantic fidelity and vacuity, and check transitive dependencies, executable controls and exact-head verification evidence. Post findings in the PR and recheck revisions. Implementers reply with changes, evidence or blockers. Leave acceptance and merge to the researcher.

## Reporting

Post an outcome on the originating Issue when work stops or is handed over, including planning, review, interruptions and outcomes without a PR. Give the objective and outcome, baseline and revision, exact checks and results, approaches and informative failures, outstanding goals, observed costs and stopping reason. Link the PR or identify any recoverable artifacts. If posting is unavailable, provide the report and its intended destination.

Preserve research decisions and evidence. Release, licensing, visibility and distribution require separate researcher approval. [Release and rights decisions](docs/contributing/release-readiness.md)
