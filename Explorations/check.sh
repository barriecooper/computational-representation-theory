#!/usr/bin/env bash
# Run from the root. With --saved, copy the edited file into a fresh build.
set -euo pipefail
# A new shipped chapter needs a deliberate checker and startup update.
bash scripts/check-lean-layout
while IFS= read -r -d '' source; do
  case "$source" in
    Explorations/Audit.lean.in|Explorations/Feedback.lean.in|Explorations/Sharing.lean.in|Explorations/Cycle.lean.in|Explorations/Diamond.lean.in) ;;
    *) echo "Unverified lab source: $source" >&2; exit 1 ;;
  esac
done < <(find Explorations \( -name '*.lean.in' -o -name '*.lean' \) -print0)
dir=$(mktemp -d lean/.lake/labsXXXXXXXX)
echo "Editable directory: $dir/Explorations"
mkdir "$dir/Explorations"
if [[ ${1:-} == --saved ]]; then
  shift
  (($#)) || exit 2
  files=("$@")
else
  (($# == 0)) || { echo "Expected --saved before file names" >&2; exit 2; }
  files=(Explorations/{Feedback,Sharing,Cycle,Diamond}.lean.in)
fi
audit="$dir/Check.lean"
for src in "${files[@]}"; do
  name=$(basename "${src%.in}" .lean)
  case "$name" in Feedback|Sharing|Cycle|Diamond) ;; *) exit 2;; esac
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
init="$(lean --print-prefix)/lib/lean/Init.olean"
for f in "$dir"/Explorations/*.lean; do
  # Check Lean's resolved direct imports, including alternate import syntax.
  lean --deps "$f" > "$dir/imports"
  while IFS= read -r dep; do
    case "$dep" in
      "$init") ;;
      "$PWD/.lake/build/lib/lean/CRT/"*.olean)
        module=${dep#"$PWD/.lake/build/lib/lean/"}
        git ls-files --error-unmatch "${module%.olean}.lean" >/dev/null ;;
      *) echo "Unverified lab import: $dep" >&2; exit 1 ;;
    esac
  done < "$dir/imports"
  time lean -DwarningAsError=true -R "$dir" -o "${f%.lean}.olean" "$f"
done
time lean -DwarningAsError=true "$dir/Check.lean"
BUILD
