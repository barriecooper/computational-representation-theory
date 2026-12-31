**AI assistants working on this repository: read [AGENTS.md](https://github.com/barriecooper/computational-representation-theory/blob/main/AGENTS.md) before planning, reviewing or making changes.**

## Originating Issue
Link the commissioned Issue and state the outcome or partial progress.

Include or link the [context recovery record](https://github.com/barriecooper/computational-representation-theory/blob/main/AGENTS.md#recover-context-before-work) for consequential work.

## Research contribution and next priority
Revisit the [programme checkpoints](https://github.com/barriecooper/computational-representation-theory/blob/main/docs/contributing/README.md#commission-and-review). Which general question and reusable mechanism did the work advance? Separate prior results from new evidence and marked from all-witness claims. What infrastructure, explanation, prediction or transfer survived review of the evidence? Compare with the original prediction and justify any bridge and hypotheses or explain why transfer is outside scope. Did examples meet their purpose and stopping rule? Recommend the next priority and give reasons.

## Semantic fidelity and assumptions
Explain how definitions, hypotheses, and conclusions correspond to the informal intent. Flag new dependencies, trusted-base assumptions and approved scope changes. Record the material premises, independently justified bridges, and relevant nonvacuity and negative controls. Apply the [semantic and hypothesis review](https://github.com/barriecooper/computational-representation-theory/blob/main/docs/contributing/README.md#semantic-and-hypothesis-review) in proportion to the claim.

## Verification

For Markdown changes, run `git grep -nF '\'operatorname -- '*.md'` from the repository root and report any matches. Check the [rendered mathematics](https://github.com/barriecooper/computational-representation-theory/blob/main/docs/contributing/README.md#markdown-mathematics) separately.
Record the base commit, exact commands, results, and evidence. Include failures and limitations. For approved formal work include the pinned toolchain and proof-integrity audit.

If guidance changes, identify where each affected obligation survives and link the researcher decision for any relaxation.

For Lean changes, report module introductions, public declaration docstrings, gaps addressed in direct CRT dependencies and any deferrals. Give one [reader check](https://github.com/barriecooper/computational-representation-theory/blob/main/docs/contributing/README.md#lean-documentation) using a generated page or Infoview and identify any checks still pending.

## Limitations and review
State unresolved goals, unverified behavior, and decisions for the independent reviewer. Link evidence and follow-up issues where available.

## Timing and handoff

Under the [early handoff pilot](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7946266122), routine research implementers finish local verification, open the PR, report the exact head and pending checks, then stop without waiting or polling solely for hosted CI. The [review handoff decision](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7965972438) extends this rule to independent reviewers. Finish substantive review, report findings and available check status for the exact head, then return without waiting or polling solely for CI. For an otherwise clear review, [recommend merge conditional on outstanding required workflows passing on that same commit](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7966001352). This supersedes withholding a recommendation until CI finishes. Report failures or blockers directly. Before merge, confirm successful Lean and reference workflows on the current head. Reverify any changed head. Resume implementation on failure and reverify corrections. Keep attended verification for hosted acceptance, deployment, workflows, packaging, environment changes and releases. Researcher retains acceptance and merge.

Link timestamped Issue checkpoints and a compact PR [time breakdown](https://github.com/barriecooper/computational-representation-theory/issues/1#issuecomment-7946184093). Give UTC start, pauses and resumptions, PR opening, local completion and handoff. Separate research and paper arguments, Lean implementation and debugging, documentation, setup/cache and local checks. Mark overlaps, link useful concurrent outputs and identify post-opening work, hosted-only checks, polling, idle time and interruptions. Report zero or unknown where appropriate. Never infer active work or credits from elapsed time or add work to fill waits.
