#!/usr/bin/env bash
# Run at the repository root. Keep the native executable out of the public library.
set -euo pipefail
case "${1:-quick}" in quick|full) ;; *) echo "expected quick or full" >&2; exit 2;; esac
dir=$(mktemp -d)
cp lean/{lakefile.toml,lake-manifest.json,lean-toolchain} "$dir"
ln -s "$PWD/lean/.lake" "$PWD/lean/CRT" "$dir/"
cp docs/mathematics/incidence/Payoff415.lean.in "$dir/Payoff415.lean"
cat >>"$dir/lakefile.toml" <<'LAKE'

[[lean_exe]]
name = "payoff"
root = "Payoff415"
LAKE
LEAN_NUM_THREADS=2 scripts/lean-dev exec lake -d "$dir" build payoff >&2
lean/.lake/build/bin/payoff "${1:-quick}"
