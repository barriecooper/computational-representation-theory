#!/usr/bin/env bash
# Compile just the marked constructions with the stated CRT imports.
set -euo pipefail
dir=$(mktemp -d lean/.lake/reuseXXXXXXXX)
echo "Standalone sources: $dir"
for name in Feedback Sharing Cycle Diamond; do
  awk '
    /^-- BEGIN REUSE$/ { active = 1; starts++; next }
    /^-- END REUSE$/ { active = 0; ends++; next }
    active && /^-- Use import CRT\./ { print "import " $4; imports++; next }
    active { print }
    END { if (starts != 1 || ends != 1 || imports != 1 || active) exit 1 }
  ' "Explorations/$name.lean.in" > "$dir/$name.lean"
done
Explorations/check.sh --saved "$dir"/*.lean
