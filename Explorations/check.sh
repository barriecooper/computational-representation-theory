#!/usr/bin/env bash
# Run from checkout root. Keep every attempt for editing.
set -euo pipefail
dir=$(mktemp -d lean/.lake/ExplorationsXXXXXXXX)
echo "Editable copies in $dir"
for src in Explorations/*.lean.in; do
  file=$dir/$(basename "$src" .in)
  cp "$src" "$file"
  cmp "$src" "$file"
  echo "$file"
  time scripts/lean-dev exec lake env lean -DwarningAsError=true "${file#lean/}" | tee "$file.log"

  # Check the reports for this pilot's single namespace per file.
  # Fail closed if Lean changes its output format or a report is missing.
  awk '
    $1 == "namespace" { ns = $2 }
    $1 == "noncomputable" { sub(/^noncomputable /, "") }
    $1 == "def" || $1 == "theorem" { expected[ns "." $2] = 1 }
    / depends on axioms: / {
      name = substr($1, 2, length($1)-2)
      if (!(name in expected) || !/ depends on axioms: \[(propext|Classical[.]choice|Quot[.]sound)(, (propext|Classical[.]choice|Quot[.]sound))*\]$/) exit 1
      delete expected[name]
      checked++
    }
    END {
      for (name in expected) { print "Missing or invalid audit for", name; exit 1 }
      if (!checked) exit 1
    }
  ' "$file" "$file.log"
done
