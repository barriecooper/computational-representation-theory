#!/usr/bin/env bash
# Run from the lean workspace or the repository root. Never replace a reader's file.
set -euo pipefail
cd "$(dirname "$0")/.."
sha=$(git rev-parse HEAD)
echo "CRT checkout $sha"
if [[ ${1:-} == --compare ]]; then
  [[ $# == 2 && $2 =~ ^[0-9a-f]{40}$ ]] || { echo "Enter the full lowercase chapter SHA."; exit 2; }
  if [[ $sha != "$2" ]]; then
    echo "Chapter mismatch. Keep your edits. See Explorations/README.md for a separate checkout."
    exit 1
  fi
elif (($#)); then
  echo "Usage: bash Explorations/start.sh [--compare SHA]"
  exit 2
fi

dir=lean/Explorations
if [[ $# == 0 ]]; then
  trap 'echo "Preparation failed. Check the first error, network and disk space, then run Tasks: Run Task → CRT: Prepare or retry." >&2' ERR
  echo "Preparing Lean and Mathlib. The first download can take several minutes."
  scripts/lean-dev setup
  mapfile -t modules < <(awk '/^import CRT\./ {print $2}' Explorations/{Feedback,Sharing,Cycle,Diamond}.lean.in | sort -u)
  scripts/lean-dev exec lake build "${modules[@]}"
  mkdir -p "$dir"
fi

mismatch=0
for chapter in Feedback Sharing Cycle Diamond; do
  file="$dir/$chapter.lean"
  if [[ $# == 0 && ! -e $file && ! -L $file ]]; then
    tmp=$(mktemp "$dir/.new.XXXXXXXX")
    { echo "-- CRT checkout $sha"; cat "Explorations/$chapter.lean.in"; } >"$tmp"
    ln -T "$tmp" "$file"
    unlink "$tmp"
  fi
  if [[ ! -f $file || $(head -n1 "$file") != "-- CRT checkout $sha" ]]; then
    echo "$file is missing or from another revision. Preserve it and follow Explorations/README.md."
    mismatch=1
  fi
done
if ((mismatch)); then
  # Allow attachment even when a previous workspace contains older edits.
  if (($#)); then exit 1; fi
  exit 0
fi
echo "Ready at $sha. Open Explorations → Feedback.lean, Sharing.lean, Cycle.lean or Diamond.lean."
