# Test three selective imports

[Question index](../../../lean/statements/README.md#find-a-result-by-question) · [Implementation and verification record](https://github.com/barriecooper/computational-representation-theory/issues/483) · [Prior audit](../library-audit/README.md)

The baseline is 501e1046ed035688fdb4f3f8f740acf12016f416. Searches below start on the full reference. The three entry pages previously offered coefficient replay and the basic SAT module but missed these ordinary questions. The candidate adds the same routes to architecture, the Lean introduction and the statement index.

| Question or search | Baseline result | Candidate result and defining import | Checked conclusion |
|---|---|---|---|
| Replay work and storage, pebbling or recomputation | No hits for pebbling or recomputation. Replay had 261 matches. | [first_use](../../../lean/statements/incidence.md#work-and-storage-for-replay) via `CRT.Execution.Observers.ReplayBounds` | [Two ports, one parent](Bounds.lean.in). Retaining both values costs one new step and two slots. Both are necessary. |
| Which sensor can I afford? | No hits. Expected reads had 16. | [decision](../../../lean/statements/incidence.md#stopped-innovations-and-expected-reads) via `CRT.Algebraic.Observation.TiltDecision` | [At odds one to two](../library-audit/client/Choice.lean.in), mixing ties the purchases at twelve signs and favors fine at eight. Without mixing, noisy wins at eight. |
| Supplied tree decomposition, treewidth or bag size | Treewidth missed. Bag size gave two unrelated hits. | [work_bounds](../../../lean/statements/boolean-sat.md#bounded-interface-sat-and-semantic-summaries) via `CRT.SAT.Bounded.Cost` | [At maximum bag length three](../library-audit/client/Width.lean.in), pair tests plus bit comparisons cost at most 256 per edge. |

## Standalone clients

Check out the exact candidate from the Issue verification record. Its Git revision supplies the candidate pin, so there is no commit containing its own hash. Use Bash, Git, Python 3.12 and the pinned Lean toolchain. With prepared dependencies a warm client can use existing compatible artifacts. The connected recipe below may download and build missing dependencies. Check [space and compatibility](../../contributing/development-environment.md#space-and-warm-starts) first.

```bash
set -eu
D="$PWD/docs/research/reuse"
B=501e1046ed035688fdb4f3f8f740acf12016f416
H=$(git rev-parse HEAD)
out=$(mktemp -d)
for rev in "$B" "$H"; do
  mkdir "$out/$rev"
  cp lean/lean-toolchain "$out/$rev"
  sed "s/^rev = .*/rev = \"$rev\"/" "$D/../library-audit/client/lakefile.toml" > "$out/$rev/lakefile.toml"
  (
    cd "$out/$rev"
    unset LEAN_PATH LEAN_SRC_PATH
    lake update
    lake build CRT.Examples.Representations.Unfolding.SharedLeaves \
      CRT.Algebraic.Observation.TiltDecision CRT.SAT.Bounded.Cost
    bash "$D/check.sh" "$rev"
  )
done
```

The [runner](check.sh) checks pins and the unchanged [old client](../library-audit/client/Replay.lean.in) at both commits. On the candidate it checks the three single imports and both existing consumers. Negative controls require failure on the specific missing name. A missing example or search interface is intentional for the bounds-only import. Recompute and ReplaySearch alone should lack the new bounds. These checks establish availability at the tested pins. They cannot establish import minimality.

## Graph and site

From each matching, fully verified producer use the [audit recipe](../library-audit/README.md#static-graph-compiled-cross-check-and-controls) with its own revision, fresh metadata and full site inventory. Compare the public and inclusive closure lists for the names above and `CRT.Examples.Representations.Unfolding.ReplayFrontier`. Compare the D records by name, owner and privacy, and the generated name indexes by name and page. The two public results should retain their names and change pages. Inspect generated auxiliaries separately. Root coverage should increase by one module. The compatibility import grows from 14 to 15 CRT modules. The bounds entry uses 12. These counts say nothing about elapsed time.

Run `python3 scripts/check-discovery.py` and `python3 -B Explorations/test-imports.py`. Follow [the reference instructions](../../../Explorations/README.md#build-the-local-reference) for full, sharing and journey, then run the browser test on the full preview. Check both old ReplayFrontier bookmarks with scripting disabled. Each opens a link to the original name on ReplayBounds. The [old report](../library-audit/README.md) describes source ranges at its historical revision. Use that revision for its scratch cuts.

For rollback before adoption, revert the extraction and associated discovery, client and reference changes together. Rebuild the original aggregate and site and run the old client at the restored sources. After publishing any new import or URL, keep a forwarding entry for users of that path or agree a migration before removing it.
