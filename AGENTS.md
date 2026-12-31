# Agent instructions

## Recover context before work

**The repository, including its Issues and PR discussions, is the sole project record.** Never rely on conversation history or assistant memory, even as a supplementary record. Follow the [standing decision](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7789238629) and [template methodology](https://github.com/barriecooper/ai-math-formalisation-template/blob/b8421043601e605644f27cbaae79c426f81fb298/METHODOLOGY.md).

When substantive project information arises elsewhere, record it promptly on the relevant Issue. Include the instruction or proposal, its source, rationale and approval status. Preserve relevant prompts and unsuccessful approaches subject to confidentiality. Link PR reviews and replies back to the Issue and update affected standing guidance. If a decision is missing, ask the researcher and record the answer.

Before planning, auditing, implementing, reviewing, releasing or handing over work, consult the [current decision map](ROADMAP.md#current-decision-map) and the guidance for the affected topic. Check the latest relevant researcher-approved decisions in [standing Issue #1 and its comments](https://github.com/barriecooper/computational-representation-theory/issues/1#comments). Read the originating Issue discussion for the approved commission and its limits. Read prior PR reviews and replies for outstanding findings and acceptance at the reviewed revision.

Use the [roadmap and decision map](ROADMAP.md#current-decision-map) for priorities and topical sources, the [architecture](ARCHITECTURE.md) for repository design, and the [thematic statements](lean/README.md), [evidence](docs/evidence/README.md) and [dated notebook](docs/research/notebook/README.md) for claims, verification and historical context. Follow only the cross-repository records relevant to the task. Before publication or reuse decisions, read [release readiness](docs/contributing/release-readiness.md) and the [researcher’s distribution and reuse decision](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7388259409).

Give recorded researcher approval precedence over newer summaries. Record access gaps and ask the researcher to resolve genuine conflicts or missing decisions. Preserve intent, integrity and confidentiality.

For consequential commissions, implementations, reviews, audits, releases and handovers, keep a brief context recovery record in the existing Issue or PR. Identify the commission and accepted baseline or exact head under review. Link the governing instructions and researcher decisions and explain how they limit the work. Cite the latest accepted evidence, scope, open questions, conflicts or access gaps and any decision needed from the researcher.

Each new participant must read the governing sources directly. Recheck material decisions when the task, baseline or phase changes. If a required source is inaccessible, report the blocker and seek the researcher’s decision before proceeding on the affected point. A minor correction can cite a still-current record. A short starting prompt may point here but carries no project history.

Two standing decisions apply together.

- **Publication.** This public repository is the publication and a transparent case study of human–AI research. Direct synthesis, attribution and verification here. Do not propose traditional research papers or journal submission unless the researcher changes [this decision](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7789055401).
- **Reader entry.** Keep the root README focused on mathematical motivation and first steps. Preserve the [reading routes](docs/contributing/README.md#maintaining-the-reading-routes). Record working practices and decision history in their designated locations.

For a change involving standing decisions, identify the governing sources and affected audience in the existing Issue or PR. At review, check the actual diff against both. If a correction reaffirms an existing decision, fix the missed guidance or retrieval path. Do not infer a new public-facing requirement.

## Current scope

Use mathematical notes for exploration and the pinned Lean library for approved formalisation. An approved commission can specify implementation and verification on the existing pins. Obtain explicit researcher approval for new implementation scope, dependency pins or CI changes.

## Planning

A fresh agent should be able to continue from the Issue and its comments alone. Before handoff, record scope changes, priorities, acceptance criteria, residuals and rationale there. Link concrete revisions and evidence in the PR. Preserve [earlier decisions and explicit supersession](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7614222354). For substantial mathematical work, follow the [current guidance on commission size and checkpoints](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7769923777).

Before implementation, answer the [programme checkpoints](docs/contributing/README.md#commission-and-review) in the commission. Identify the general question, reusable mechanism, intended contribution, prior work and witness scope. Give transfer hypotheses or explain why they do not apply. State the purpose and stopping rule for examples.

Recover the relevant methodological decisions as well as the mathematical ones. Choose commission, PR, commit and thread boundaries independently. When continuing an existing thread, verify the accepted baseline, clean source and retained artifacts. Record internal verification milestones and useful partial outcomes. [Commission and thread decision](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7395624929)

Explore objectives, definitions, libraries, dependencies, architecture and roadmap with the researcher, including before an Issue exists. Agree significant decisions and use the Issue templates to draft bounded commissions for human approval before implementation. Informal planning can end in discussion.

## Implementation and investigation

Before significant external integration, assess concrete proof savings, mathematical fit and the actual computational dependency cone. Reassess when noncomputable data or costly adapters change the case for reuse. [Standing decision](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7396790002) · [Suitability criteria](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7396916685)

Start from the approved Issue and its discussion. Follow its scope, integrity checks and budget. Assess existing libraries and prior art before building standard infrastructure. Start with library results and native automation, then escalate to a focused attempt, targeted decomposition and mathematical review. Use parallel competing approaches only if justified. Unless the Issue sets a stopping rule, stop after three substantively different failures without new insight. Escalate earlier if a mathematical decision is needed. Before retrying, consult prior failures and identify what changed. Record intermediate checkpoints for substantial investigations.

Document Lean code as you write it. Include a module introduction and docstrings for new public declarations. Check the CRT dependencies used in the argument and fill relevant gaps under [Lean documentation](docs/contributing/README.md#lean-documentation). Report coverage and check the rendered result in review. [Researcher decision](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7921179195)

Open a linked PR for useful, reviewable changes. Run the checks appropriate to the commission and record exact commands, results, limitations and unresolved goals using the PR template.

## Definition of proved and done

A theorem is proved and its commission complete at the stated scope when the intended statement and semantics are formalised, all required checks pass on the exact reviewed head, and the review confirms the integrity of the proof and process. Record paper arguments, partial formalisation, certified implications with named external premises, and unconditional certified theorems distinctly. A certified implication establishes the implication at its named premises. A reviewed paper argument can be accepted as research evidence while certification remains open or explicitly deferred.

Preserve the actual model and resource measure. Reject hidden premises, silent weakening, toy substitutes, unfinished proofs, custom axioms, trust bypasses, suppression of checks and reliance on stale CI. Where work stops, name the precise remaining obligation. Previously deferred paper refinements remain deferred at their recorded scope. [Researcher decision](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7438104768) · [Issue #173 clarification](https://github.com/barriecooper/computational-representation-theory/issues/173#issuecomment-7438105249)

## Lean integrity and cost

Use the [repository-owned development environment](docs/contributing/development-environment.md) for setup, task startup, incremental builds and full verification. Preserve existing state during isolated bootstrap tests. Maintain the shared [Mathlib cache roots](scripts/mathlib-cache-roots.txt) when imports change and verify coverage in a fresh state. [Approved infrastructure commission](https://github.com/barriecooper/computational-representation-theory/issues/233)

Use the committed Lean and dependency pins. Reject unfinished proofs (`sorry` or `admit`), custom axioms and any weakening of the audit. Run the pinned build and transitive axiom audit. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. Require successful relevant GitHub Lean CI on the exact reviewed head before merging every PR that changes Lean source or its build configuration, including new modules and experimental code. Local checks are required alongside CI. Report any checks that did not run. Keep mathematical hypotheses, witness classes and semantic equivalences explicit. Separate source-level counts from native measurements and from time or space claims in a different model. Record environment refresh and cache acquisition separately from cold builds, incremental checks and proof work. [Verification commands](lean/README.md#reproduce-the-verification)

During local checks and hosted CI, use otherwise idle time for independent mathematical review, library research or evidence where useful. Freeze verification inputs and leave build and cache state undisturbed. Record paper arguments separately from checked results. Respond to failures and reverify a corrected head. Avoid unnecessary reruns or delays. Report concurrent work, interruptions and elapsed checks separately without inferring usage. [Researcher decision](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7669419659)

Under the [early handoff pilot](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7946266122), routine research implementers finish local verification, open the PR, report the exact head and pending checks, then stop without waiting or polling solely for hosted CI. The [review handoff decision](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7965972438) extends this rule to independent reviewers. Finish substantive review, report findings and available check status for the exact head, then return without waiting or polling solely for CI. For an otherwise clear review, [recommend merge conditional on outstanding required workflows passing on that same commit](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7966001352). This supersedes withholding a recommendation until CI finishes. Report failures or blockers directly. Before merge, confirm successful Lean and reference workflows on the current head. Reverify any changed head. Resume implementation on failure and reverify corrections. Keep attended verification for hosted acceptance, deployment, workflows, packaging, environment changes and releases. Researcher retains acceptance and merge.

Use timestamped Issue checkpoints and a compact PR [time breakdown](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7946184093). Give UTC start, pauses and resumptions, PR opening, local completion and handoff. Separate research and paper arguments, Lean implementation and debugging, documentation, setup/cache and local checks. Mark overlaps, link useful concurrent outputs and identify post-opening work, hosted-only checks, polling, idle time and interruptions. Report zero or unknown where appropriate. Never infer active work or credits from elapsed time or add work to fill waits.

## Review

Compare the evidence with the intended contribution and any prior prediction. Identify what is explained, what transfers under which assumptions and where the argument stops. Recommend a next priority with reasons.

Assess the reviewed commit independently against the Issue and informal intent. Check the actual statement and hypotheses for semantic fidelity and vacuity, and check transitive dependencies, executable controls and exact-head verification evidence. Post findings in the PR and recheck revisions. Implementers reply with changes, evidence or blockers. Leave acceptance and merge to the researcher. Apply the [semantic and hypothesis review](docs/contributing/README.md#semantic-and-hypothesis-review) in proportion to the claim.

## Reporting

Post an outcome on the originating Issue when work stops or is handed over, including planning, review, interruptions and outcomes without a PR. Give the objective and outcome, baseline and revision, exact checks and results, approaches and informative failures, outstanding goals, observed costs and stopping reason. Link the PR or identify any recoverable artifacts. If posting is unavailable, provide the report and its intended destination.

Record the next-priority decision and rationale on the Issue even without a PR. Distinguish recommendations from researcher approval.

Before handover, verify that a fresh participant can recover the decisions, evidence, current state and unresolved work from the repository alone. Repair omissions or report any recording blocker and the intended destination.

Once the researcher accepts the agreed scope, record the outcome and close the commissioned Issue. Follow the [commission closeout guidance](docs/contributing/README.md#closing-a-commission) to preserve new questions without extending the commission. This [decision](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7824918493) supersedes the practice of keeping accepted commissions open solely for follow-up questions.

At closeout, check whether a substantive decision changed. Update the canonical topical guidance or roadmap, link the exact originating decision, and mark superseded policy as historical. Preserve research decisions and evidence. Release, licensing, visibility and distribution require separate researcher approval. [Release and rights decisions](docs/contributing/release-readiness.md)
