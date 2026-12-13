#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
lean --version | grep -q 'version 4.34.1,'
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
mkdir "$out/FVLT"
export LEAN_NUM_THREADS=1
export LEAN_PATH="$out:${LEAN_PATH:?Run under lake env in the pinned Mathlib checkout}"
for m in Container ContainerPhase; do
  src="FVLT/$m.lean"
  lean -DautoImplicit=false -DwarningAsError=true -o "$out/FVLT/$m.olean" "$src"
  echo "PASS compile FVLT.$m"
  echo "import FVLT.$m" > "$out/Audit.lean"
  awk '/^theorem / {print "#print axioms FVLT.Container." $2}' "$src" >> "$out/Audit.lean"
  lean -DautoImplicit=false -DwarningAsError=true "$out/Audit.lean" | tee "$out/log"
  test "$(grep -c '^theorem ' "$src")" = "$(grep -c 'depends on axioms\|does not depend on any axioms' "$out/log")"
  if grep 'depends on axioms' "$out/log" | grep -Ev '\[propext, Classical.choice(, Quot.sound)?\]$'; then exit 1; fi
  leanchecker -v "FVLT.$m"
  echo "PASS replay FVLT.$m"
done
