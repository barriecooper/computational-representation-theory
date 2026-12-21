#!/usr/bin/env bash
# Run from the root. With --saved, copy the edited file into a fresh build.
set -euo pipefail
dir=$(mktemp -d lean/.lake/labsXXXXXXXX)
echo "Editable directory: $dir/Explorations"
mkdir "$dir/Explorations"
if [[ ${1:-} == --saved ]]; then
  shift
  (($#)) || exit 2
  files=("$@")
else
  (($# == 0)) || { echo "Expected --saved before file names" >&2; exit 2; }
  files=(Explorations/{Sharing,Cycle,Diamond}.lean.in)
fi
audit="$dir/Check.lean"
for src in "${files[@]}"; do
  name=$(basename "${src%.in}" .lean)
  case "$name" in Sharing|Cycle|Diamond) ;; *) exit 2;; esac
  dest="$dir/Explorations/$name.lean"
  [[ ! -e $dest ]] || { echo "Duplicate lab: $name" >&2; exit 2; }
  cp "$src" "$dest"
  cmp "$src" "$dest"
  echo "import Explorations.$name" >> "$audit"
done
cat Explorations/Audit.lean.in >> "$audit"
scripts/lean-dev exec lake env bash -eu -s -- "${dir#lean/}" <<'BUILD'
dir=$1
export LEAN_PATH="$PWD/$dir:$LEAN_PATH"
for f in "$dir"/Explorations/*.lean; do
  time lean -DwarningAsError=true -R "$dir" -o "${f%.lean}.olean" "$f"
done
time lean -DwarningAsError=true "$dir/Check.lean"
BUILD
