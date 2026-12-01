# Evidence index

## Certified external results

[EML theory PR #58](https://github.com/barriecooper/eml-theory/pull/58) consolidates previously certified results and reports a successful Lean build and transitive axiom audit. See the pinned [complexity bridge](https://github.com/barriecooper/eml-theory/blob/ef17fcf2b2177ddc542d16a4a453faa1a0a774bc/docs/complexity-bridges.md), [pointed germ results](https://github.com/barriecooper/eml-theory/blob/ef17fcf2b2177ddc542d16a4a453faa1a0a774bc/docs/pointed-germs.md) and [analytic jet results](https://github.com/barriecooper/eml-theory/blob/ef17fcf2b2177ddc542d16a4a453faa1a0a774bc/docs/analytic-jets.md) for scope and hypotheses. The evidence here is the upstream verification record.

## Conditional and exploratory material

- [EML theory #24](https://github.com/barriecooper/eml-theory/issues/24) tracks independent verification and adaptation of external arithmetic complexity results. The permanent lower-bound transfer has an external hypothesis whose verification remains blocked.
- [EML theory #39](https://github.com/barriecooper/eml-theory/issues/39) records exploratory representation and deformation directions. The quiver classification comparison is an analogy.
- The [original EML project](https://github.com/barriecooper/eml-project) is a source of earlier work on witness fibres, congruence certificates, syzygies and bounded rewrite searches. Check the specific result and hypotheses before using it.
- The [programme](programme.md#complexity-bridges-and-literature) records broader literature leads outside the focused audit below. Its proposed constructions and questions record candidates for future proof, counterexample or reformulation. A project proof should identify its hypotheses and evidence, with unformalised arguments distinguished from formal verification.

## Methodology and template provenance

The [AI-assisted formalisation study](https://github.com/barriecooper/ai-assisted-formalisation-study) is retained for methodology, including its [methodology notebook commission](https://github.com/barriecooper/ai-assisted-formalisation-study/issues/5), and for the migration history recorded in the [research notebook](notebook/2026-12-01.md).

The project’s [initial commit](https://github.com/barriecooper/computational-representation-theory/commit/955b69a2d2f36465c24d5f50e2fa641c1581fada) and the [AI math formalisation template revision `32dedb79c7c9388ee28f90f188caa11dec7fe4a9`](https://github.com/barriecooper/ai-math-formalisation-template/tree/32dedb79c7c9388ee28f90f188caa11dec7fe4a9) share tree `532144299f9c52ee4af5b6d0b7748e00026fdc8f`. The template supplies the methodology, agent instructions, walkthrough, review and reporting guides, and GitHub templates. Project-specific adaptations reflect the exploratory phase. The pinned tree contains no licence or notice file. Publication and licence selection require researcher approval.

## Foundational literature audit

The following sources were read for the scope of the [foundational note](presentations-and-gluing.md).

- Brendan Fong, *Decorated Cospans*, arXiv v3, §3 and the graph example in §5. The construction puts a decoration on a cospan apex and composes by pushout with a lax monoidal rule for the decorations. Here the ordered incidence structure is already in the apex, and a fixed model evaluates the whole presentation. [Author preprint](https://arxiv.org/pdf/1502.00872v3)
- John C. Baez and Kenny Courser, *Structured Cospans*, arXiv v3, §2 and §5 (open graphs). Their diagrams have boundary objects inserted by a functor and compose by pushout. The discrete-vertex boundary embedding in this note is an instance of that setup. Applying the contravariant representation functor gives the corresponding pullback composition of spans. The occurrence-count identity is a separate componentwise calculation in the chosen syntax. [Author preprint](https://arxiv.org/pdf/1911.04630v3)
- Víctor Dalmau, Phokion G. Kolaitis and Moshe Y. Vardi, *Constraint Satisfaction, Bounded Treewidth, and Finite-Variable Logics* (CP 2002), §§1–3. They formulate CSP as existence of a relational homomorphism and study bounded treewidth through finite-variable logic and Datalog. The set-valued representation in this note recovers homomorphisms for ordinary relations, with separate occurrence records retained for cost. The note's bag recurrence is the direct bounded-primal-width comparison with a supplied decomposition. [Author-hosted paper](https://www.cs.rice.edu/~vardi/papers/cp02.pdf)
- *The Stacks Project*, Categories §4.14, gives the Hom characterisations of limits and colimits and their determination by Yoneda. The generalised-assignment proof uses these universal properties to establish the finite-colimit comparison, including the span pullback, for the incidence diagrams here. [Limits and colimits](https://stacks.math.columbia.edu/tag/002D)
