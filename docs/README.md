# Documentation guide

- [Mathematical introduction](mathematics/introduction.md) develops the motivation and ideas from elementary examples.
- [Mathematics at a glance](mathematics/overview.md) compares reusable theory and selected results. The [mathematical topic directory](mathematics/README.md) routes readers to detailed examples and exact statements.
- [Terminology index](mathematics/terminology.md) supports lookup and distinguishes meanings across models.
- [Version notes](releases/v0.2.0.md) cover changes since v0.1.0.
- [Research](research/README.md) contains the programme, open investigations and dated notebooks.
- [Evidence](evidence/README.md) records claim dependencies, verification history and source provenance. Benchmark data sit with the mathematics that uses them.
- [Contributing](contributing/README.md) explains corrections, examples, independent use, review and release rights.
- [Lean quick start](../lean/README.md) covers building, running an example and using a module from another project. The [statement reference](../lean/README.md#statement-reference) gives the exact hypotheses and declarations.

A checked statement refers to a Lean result at the documented pins. A conditional checked statement takes an explicit premise. Reviewed prose has mathematical review at the recorded scope. Exploratory notes preserve proposed arguments, controls and questions. Blocked and superseded work stays available with its original context.

[Repository home](../README.md) · [Find a moved page](evidence/README.md#documentation-path-migration)


## Maintaining the reading routes

Give each document an audience and purpose. Introduce concepts before the reader relies on them. A specialist note may name its prerequisites and link to an explanation. Expand acronyms and identify the model, notation and scope on independently entered pages.

Maintain each result in one thematic note. Use the introduction for the motivating argument, the overview for connections between subjects and the directory for links. When a result changes, update its explanation and check existing routes to it. Add a glossary entry only when a term needs clarification. Keep version history in release notes and revision-specific checks in evidence. Preserve meaningful anchors when consolidating pages.

For math, check the rendered output as well as the source. A hyphen next to an inline delimiter or a subscript containing an asterisk can make GitHub treat a formula as prose. Rephrase the sentence or use the [GitHub inline math syntax](https://docs.github.com/en/get-started/writing-on-github/working-with-advanced-formatting/writing-mathematical-expressions) with backticks inside the dollar signs. Check norms, braces and matrix rows against the original expression.

Before review, follow the intended entry routes and check that each deeper link adds detail. Verify formulas, first uses, model assumptions and exact statement links.
