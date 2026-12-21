#!/usr/bin/env bash
# Run from the repository root after preparing the imports. All failures are disposable.
set -euo pipefail
tmp=$(mktemp -d)
echo "Control directory: $tmp"
reject() {
  local expected=$1
  shift
  if "$@" >"$tmp/result" 2>&1 || ! grep -Fq "$expected" "$tmp/result"; then
    cat "$tmp/result" >&2
    exit 1
  fi
  echo "Confirmed rejection: $expected"
}
git -C "$tmp" init -q
touch "$tmp/Stray.lean"
git -C "$tmp" add Stray.lean
reject 'outside verified targets' bash scripts/check-lean-layout "$tmp"

file="$tmp/Sharing.lean"
printf 'import Lean\ndef unexpected := 1\n' > "$file"
reject 'Unverified lab import' Explorations/check.sh --saved "$file"
printf 'theorem unfinished : True := by sorry\n' > "$file"
reject 'uses `sorry`' Explorations/check.sh --saved "$file"
printf 'private axiom forbidden : False\nprivate theorem hidden : False := forbidden\n' > "$file"
reject 'disallowed axiom' Explorations/check.sh --saved "$file"
