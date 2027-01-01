# Documentation guide

[Why share a square?](mathematics/introduction.md) Start with two ways to compute the same power and ask what changes when you reuse a result.

[Which sensor would you buy?](https://barriecooper.github.io/computational-representation-theory/Sensors.html) Spend five units. When reads are charged on average, two purchases can tie. Would they still tie if you could report **any** estimate? [Work through the rounding step](mathematics/incidence/stopped-risk.md) or [reproduce the comparisons](evidence/README.md#reproduce-the-sensor-decisions).

## Find a result

- [Mathematics at a glance](mathematics/overview.md) compares reusable theory and selected results. The [mathematical topic directory](mathematics/README.md) routes readers to detailed examples and exact statements.
- [Terminology index](mathematics/terminology.md) supports lookup and distinguishes meanings across models.
- [Research priorities](../ROADMAP.md#current-priority) link to the researcher’s decisions and distinguish them from proposed investigations.
- [Research](research/README.md) contains the programme, open investigations and dated notebooks.
- [Evidence](evidence/README.md) records claim dependencies, verification history and source provenance. Benchmark data sit with the mathematics that uses them.
- [Contributing](contributing/README.md) explains corrections, examples, independent use, review and release rights.
- [Lean quick start](../lean/README.md) covers building, running an example and using a module from another project. The [statement reference](../lean/README.md#statement-reference) gives the exact hypotheses and declarations.

A checked statement refers to a Lean result at the documented pins. A conditional checked statement takes an explicit premise. Reviewed prose has mathematical review at the recorded scope. Exploratory notes preserve proposed arguments, controls and questions. Earlier versions of these pages are available in Git history.

## Which version am I reading?

For published versions see [GitHub Releases](https://github.com/barriecooper/computational-representation-theory/releases). [Check the exact source and verification](evidence/README.md#which-revision-was-checked) for the version you used. The sensor decisions and live experiments came after v0.3.0. The revision on a live page can differ from the one you’re reading here. [How to cite a result](../README.md#licence-and-citation)

[Repository home](../README.md) · [Find a moved page](#documentation-path-migration)

## Documentation path migration

For an old `docs/<filename>` link, look for the filename in the corresponding folder. If the page has since changed, consult the [reviewed tree](https://github.com/barriecooper/computational-representation-theory/tree/2530c57f6bc934173e28fd4e15c1a6cfe8a64121/docs) or the revision cited with the result.

| Former pages | Current folder |
| --- | --- |
| Presentations and gluing, folding and sections, quantitative composition, deformation and obstruction | [Incidence](mathematics/incidence/README.md) |
| Principal powers, bounded strips, multiplicity, global EML and parameter jets | [EML](mathematics/eml/README.md) |
| Implicit and block lifts, coarsenings, contractions, reciprocal certificates, relative Jacobians, witnessed equivalence and checked specialization | [Transformations](mathematics/transformations/README.md) |
| Boolean circuits, bounded-interface SAT and both `bounded-*.csv` files | [Boolean circuits and SAT](mathematics/boolean-sat/README.md) |
| Certified observers, observer laws, erasure and bounded TM0, with the three `event-*.csv` files | [Execution](mathematics/execution/README.md) |
| Programme, readiness and foundation assessments, exploratory regular deformation, singular limits, morphisms and border complexity | [Research](research/README.md) |
| `docs/notebook/<date>.md` | [Research notebooks](research/notebook/README.md), under `docs/research/notebook/` |
| Release readiness | [Contributing](contributing/README.md) |
| Generic methodology, walkthrough, setup, review, completion report and fictional workflow examples | Retired. Local operating rules are in [AGENTS.md](../AGENTS.md) and [Contributing](contributing/README.md). |
| `docs/paper-outlines.md` | Retired. Use the [mathematical topic folders](mathematics/README.md) or the [immutable historical reading page](https://github.com/barriecooper/computational-representation-theory/blob/2530c57f6bc934173e28fd4e15c1a6cfe8a64121/docs/paper-outlines.md) for former anchors. |
| `evidence.md` | [Evidence index](evidence/README.md) |
