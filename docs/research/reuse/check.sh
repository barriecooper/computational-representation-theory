#!/usr/bin/env bash
# Run from a prepared, standalone Lake project with the chosen revision.
set -euo pipefail
unset LEAN_PATH LEAN_SRC_PATH
here=$(cd "$(dirname "$0")" && pwd)
old="$here/../library-audit/client"
base=501e1046ed035688fdb4f3f8f740acf12016f416
head=$(git -C "$here" rev-parse HEAD)
rev=${1:?pass the full tested commit}
[[ "$rev" == "$head" || "$rev" == "$base" ]]
pkg=.lake/packages/crt
test "$(git -C "$pkg" rev-parse HEAD)" = "$rev"
git -C "$pkg" diff --exit-code HEAD -- lean
cmp lean-toolchain "$pkg/lean/lean-toolchain"
python3 - "$rev" <<'PY'
import json
from pathlib import Path
import sys

def pins(path):
    return {p["name"]: p["rev"] for p in json.loads(Path(path).read_text())["packages"]}

expected = pins(".lake/packages/crt/lean/lake-manifest.json")
expected["crt"] = sys.argv[1]
if pins("lake-manifest.json") != expected:
    raise SystemExit("unexpected client pins")
print(expected)
PY
lake env lean --version
mkdir checks
check() {
  echo "Checking $1"
  lake env lean -DwarningAsError=true "checks/$1.lean"
}
cmp "$old/Replay.lean.in" "$pkg/docs/research/library-audit/client/Replay.lean.in"
cp "$old/Replay.lean.in" checks/Replay.lean
check Replay
cat > checks/Old.lean <<'LEAN'
import CRT.Examples.Representations.Unfolding.ReplayFrontier
#check Incidence.ReplayChecks.net
#check Incidence.ReplayChecks.frontier
#check Incidence.RootedPorts.Replay.star_frontier
#check Incidence.RootedPorts.Replay.Feasible
#check Incidence.RootedPorts.Replay.shortest_spec
LEAN
check Old
if [[ "$rev" == "$base" ]]; then exit 0; fi

cp "$here/Bounds.lean.in" checks/Bounds.lean
check Bounds
for name in Choice Width; do
  cp "$old/$name.lean.in" "checks/$name.lean"
  check "$name"
done
cat > checks/Consumers.lean <<'LEAN'
import CRT.Examples.Representations.Unfolding.SharedLeaves
#check Incidence.NestedSquare.optimum_shared
#check Incidence.NestedSquare.middle_frontier
#check Incidence.RootedPorts.Replay.Feasible
LEAN
check Consumers

# Distinguish a missing declaration from a broken import or an unrelated error.
reject() {
  printf 'import %s\n#check %s\n' "$1" "$2" > checks/Probe.lean
  if lake env lean checks/Probe.lean > checks/log 2>&1; then
    echo "Unexpectedly available via $1" >&2
    exit 1
  fi
  test "$(grep -c 'error' checks/log)" = 1
  grep -Ei ':2:[0-9]+: error.*unknown (identifier|constant)' checks/log | grep -F "$2"
}
reject CRT.Execution.Observers.ReplayBounds Incidence.ReplayChecks.net
reject CRT.Execution.Observers.ReplayBounds Incidence.RootedPorts.Replay.Feasible
reject CRT.Execution.Observers.Recompute Incidence.RootedPorts.Replay.first_use
reject CRT.Execution.Observers.ReplaySearch Incidence.RootedPorts.Replay.volume
reject CRT.Algebraic.Observation.CodedSensor Incidence.Transcript.Parity.Tilt.decision
reject CRT.SAT.Bounded.Core Incidence.BoundedSAT.Tree.work_bounds
