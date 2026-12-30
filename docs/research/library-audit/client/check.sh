#!/usr/bin/env bash
# Run in a separate, prepared client directory with a populated Lake manifest.
set -euo pipefail
unset LEAN_PATH LEAN_SRC_PATH
here=$(cd "$(dirname "$0")" && pwd)
cmp "$here/lakefile.toml" lakefile.toml
producer=.lake/packages/crt
test "$(git -C "$producer" rev-parse HEAD)" = 118c567d042ad4af767c1e6f90014f50e055ff65
git -C "$producer" diff --exit-code HEAD -- lean
cmp "$producer/lean/lean-toolchain" lean-toolchain
python3 - <<'PY'
import json
from pathlib import Path
def pins(p):
    return {d['name']:d['rev'] for d in json.loads(Path(p).read_text())['packages']}
expected = pins('.lake/packages/crt/lean/lake-manifest.json')
expected['crt'] = '118c567d042ad4af767c1e6f90014f50e055ff65'
if pins('lake-manifest.json') != expected:
    raise SystemExit("unexpected dependency pins")
print(expected)
PY
lake env lean --version
mkdir checks
for f in Replay Choice Width Affine; do
  cp "$here/$f.lean.in" "checks/$f.lean"
  echo "Checking $f"
  time lake env lean -DwarningAsError=true "checks/$f.lean"
done

# Each weaker import must itself load, but fail on the named declaration.
probe() {
  local mod=$1 decl=$2
  echo "import $mod" > checks/Probe.lean
  echo "#check $decl" >> checks/Probe.lean
  if lake env lean checks/Probe.lean > checks/log 2>&1; then
    echo "Unexpectedly available via $mod" >&2
    exit 1
  fi
  grep -i 'unknown identifier\|unknown constant' checks/log | grep -F "$decl"
}
probe CRT.Execution.Observers.ReplaySearch Incidence.RootedPorts.Replay.first_use
probe CRT.Algebraic.Observation.CodedSensor Incidence.Transcript.Parity.Tilt.decision
probe CRT.SAT.Bounded.Core Incidence.BoundedSAT.Tree.work_bounds
probe CRT.Execution.Atlases.ErrorPropagation Incidence.AtlasDispatch.ErrorPropagation.iterate_formula
