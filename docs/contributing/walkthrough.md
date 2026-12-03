# Contributing and research workflow

[Documentation guide](../README.md)

With repository access, you can fork the project and propose a focused correction, worked example or extension. Give the mathematical statement or expected result, the relevant source or declaration, and the steps needed to reproduce any executable change. For a prose correction, provide the location, suggested wording and evidence. For a new mathematical direction, start with a short proposal and identify the hypotheses or model decisions that need agreement. [Mathematical introduction](../paper-outlines.md) · [Lean quick start](../../lean/README.md)

Independent work can use its own repository and choose its own research direction. The [source dependency example](../../lean/README.md#use-a-module-from-another-lean-project) shows how to use a selected module when you have source access and permission. Access to a private checkout and permission to redistribute code or prose are separate. Rights and release decisions are recorded in the [release design](release-readiness.md).

## Commission and review workflow

Replace the bracketed fields in the prompts below. Use the same Issue and PR links when handing work to a new session.

1. **Orient yourself.** Read the [programme](../research/programme.md), [roadmap](../../ROADMAP.md) and [GitHub setup guide](github-setup.md). This project uses mathematical notes and a pinned Lean library. Agree the scope of a formalisation commission before implementation. [Methodology](../../METHODOLOGY.md) · [Agent instructions](../../AGENTS.md)
2. **Explore the mathematics.** Work with a planning assistant before commissioning individual investigations.

   > Act as my planning assistant for [repository URL]. Read METHODOLOGY.md and AGENTS.md there. Explore [mathematical objective], candidate definitions, library results and dependencies. Use that exploration to develop the initial architecture and roadmap with me and flag decisions that need my mathematical judgement.

3. **Plan and approve the commission.** As researcher, supply the informal claim and sources, review the draft, and resolve open mathematical choices. Use **Issues → New issue** if posting it yourself. Select **Mathematical investigation** for a mathematical question or bounded exploratory result, or **Project review** for a milestone assessment. Use **Formalisation task** when formalisation is approved.

   > Read the methodology and [prior Issue URLs]. Draft an Issue for [objective and sources] with semantic acceptance criteria, allowed scope, verification and a stopping rule. Show me the draft. After I approve the text and authorise posting, post it in [repository] and return its URL.

4. **Commission implementation.** Give the approved Issue URL to the implementation agent. Record substantive clarifications in the Issue discussion so they reach the next session.

   > Implement [approved Issue URL]. Read AGENTS.md, the Issue discussion and linked prior reports first. Follow the agreed scope and stopping rule. Open a linked PR if there is useful work to review and post a completion report on the Issue.

5. **Record the outcome.** Use the [completion report](completion-report.md) as soon as the investigation stops or is handed over for review. Include failures and interruptions, even without a PR. See the [worked examples](examples.md). For the next session, share the Issue and any active PR URLs.

6. **Review and revise.** Use the [review guide](review.md). If there is a PR, open **Files changed** to compare the statement with the Issue and informal source, and **Checks** to inspect verification. Use **Review changes** to submit findings. After the implementer replies, have the reviewer recheck revisions. Repeat as needed. Merge only after required checks pass and the researcher accepts the result.

   > Independently review [PR URL and commit] against [Issue URL and informal source] using the reviewer guide. Post findings in the PR review with locations and evidence.

   > Address the review requests in [PR discussion URL] within the scope of [Issue URL]. Reply to each finding with the change and verification evidence or the reason it remains open. Record any substantive revision to the commission on the Issue.

If an assistant cannot read GitHub, share relevant excerpts that the project's confidentiality rules permit. If it cannot post, have it return the finished Issue, PR description, review, reply or completion report with its intended destination, then paste it there yourself.
