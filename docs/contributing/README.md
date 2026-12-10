# Contributing

With repository access, you can propose a focused correction, a worked example or an extension. For a prose correction, give the location, proposed wording and mathematical evidence. For a checked example, name the relevant declaration, expected result and reproduction commands. Use a fork and pull request where available. A small correction can be reviewed directly. [Mathematical topics](../mathematics/README.md) · [Lean quick start](../../lean/README.md)

For Linux and Codex setup, cache maintenance and exact-revision checks, use the [Lean development environment guide](development-environment.md).

## Commission and review workflow

For a new mathematical direction or formalisation, agree the model, scope and stopping conditions with the researcher in a bounded Issue. Link the Issue from the PR. Record exact commands and results, changed hypotheses, unresolved goals and the evidence for review. Use the repository’s Issue and PR templates where applicable. The researcher decides acceptance and merge. [Project requirements and reporting](../../AGENTS.md) · [Current priorities](../../ROADMAP.md)

Independent work can use a separate repository. The [same-pin source example](../../lean/README.md#use-a-module-from-another-lean-project) shows how to import a selected module when you have source access and permission. Access and redistribution rights are separate decisions. [Release readiness and rights](release-readiness.md)

## Markdown mathematics

Use a fenced `math` block with blank lines around displayed equations. Check the authenticated GitHub Preview or rendered file for the display, nearby prose and table formulas containing bars or pipes. When checking via the Markdown API, compare source displays with the math payload before typesetting it. A missing math node can leave the typesetter with zero errors. [Rendering evidence and examples](../research/issue-210/README.md#display-math-findings)

[Documentation guide](../README.md) · [Repository home](../../README.md)
