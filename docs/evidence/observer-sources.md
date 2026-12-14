# Observer source snapshots and compatibility checks

These historical checks record the revisions used for the graph and seminar comparisons. The earlier compatibility experiment and the later integration used different seminar snapshots. See [source provenance](../contributing/source-provenance.md#observer-instrumentation) for the development history.

Issue #119 pilots observer-based execution on the accepted bounded-interface SAT
decomposition. The baseline is `1b1c1575e16046ce78baf296bd15a9eb1d0a81f6`.
[Commission and supplementary source assessment](https://github.com/barriecooper/computational-representation-theory/issues/119#issuecomment-7374661943)

## Source and compatibility

- The graph repository at commit `5a758b721293a5e06d6b242b8392d7f8c77e187c`
  supplies the three-field `EventObserver` structure and identity update for
  the no-op observer in `Basic.lean` (blob
  `e97abaf6aebd4f077bbbd61fc8ad0c73d33bbf3b`). `SearchTrace.lean` (blob
  `b803face61e2a4c38c3b6612c85cf0cb20c9c5d7`) supplies the optional
  rich-to-coarse lifting pattern and reverse-list recording. The port factors
  those patterns over arbitrary vocabularies. Graph events, resource profiles and
  search instrumentation remain graph-specific. BFS relates visited sets and
  queues, DFS relates its own search state, and the public
  `run_visited_independent` results concern visited sets. Their traversal
  proofs quantify over observers and use graph-specific transitions.
  [Pinned graph source](https://github.com/barriecooper/graph-algorithms-complexity/tree/5a758b721293a5e06d6b242b8392d7f8c77e187c/GraphAlgorithmsComplexity)
- The seminar repository at commit `43953c8cbe20d6d17a3c9abb863bd9bbb4ef8b80`
  has the same observer structure. `Workshop/Instrumentation/Basic.lean`
  (blob `fdea688ba43bf8f23d8772205f0b7f0a398721ad`) defines
  `AlgorithmStep S E := Option (S × E)` and provides the fuelled runners
  `runObserved` and `runPlain`. `Proofs.lean` (blob
  `57a1d927aa52aa7cbe252c197755af1bf42f78d9`) proves
  `runObserved_correct` and `observerIndependent` for arbitrary observers
  and starting observation states. `observation_eq_trace_fold` starts at
  the observer's initial state. The Euclid example (blob
  `8e4b0738403e61d82f174658b50313779b75dfea`) proves fuel sufficiency and GCD
  preservation separately from runner independence. The actual seminar pin is
  Lean 4.37.0-rc1. All three unchanged files accepted Lean 4.36.0 without
  workshop dependencies using the commands below.
  [Pinned seminar source](https://github.com/barriecooper/LeanAIseminar/tree/43953c8cbe20d6d17a3c9abb863bd9bbb4ef8b80/Workshop)

From the pinned seminar checkout, with the target `lean` on PATH:

```sh
export LEAN_PATH=/tmp/issue119-seminar-oleans
mkdir -p "$LEAN_PATH/Workshop/Instrumentation"
lean -o "$LEAN_PATH/Workshop/Instrumentation/Basic.olean" Workshop/Instrumentation/Basic.lean
lean -o "$LEAN_PATH/Workshop/Instrumentation/Proofs.olean" Workshop/Instrumentation/Proofs.lean
lean Workshop/Algorithms/Euclid.lean
```

[Issue #121](https://github.com/barriecooper/computational-representation-theory/issues/121)
commissions this work on baseline `32a8fe5ac35b6a300a79d4ddf094fc6bf48bde45`.

## Source provenance

The graph-derived interface, reverse trace and optional projection were already in the baseline. Their exact graph source blobs and original port are recorded in the [Issue #119 observer notes](#source-and-compatibility).

The integrated version includes Lean module headers. The table compares its file identifiers with an earlier seminar merge.

| Seminar file | Used at `534db0c3f27ef9808595a823b8d5c40a73615bc7` | At `24e8bccf3cb2ee641bb74d3a2bb474e65c4d6407` |
| --- | --- | --- |
| `Workshop/Instrumentation/Basic.lean` | `fdea688ba43bf8f23d8772205f0b7f0a398721ad` | `ec1223369dac092d4fee0b1a59bf98a1e8afe207` |
| `Workshop/Instrumentation/Proofs.lean` | `57a1d927aa52aa7cbe252c197755af1bf42f78d9` | `56dd11ad1e21570a9016a573a0df96ae3a5c80ca` |
| `Workshop/Algorithms/Euclid.lean` | `8e4b0738403e61d82f174658b50313779b75dfea` | `48faa4af4f8706092d3fea7e2344cbf00351b8a0` |

The seminar's [PR #10](https://github.com/barriecooper/LeanAIseminar/pull/10) introduced the runners. [PR #12](https://github.com/barriecooper/LeanAIseminar/pull/12) added replay and Euclid proofs.
