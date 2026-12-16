#!/usr/bin/env bash
# Run from the extracted repository, with the pinned mathlib cache ready.
set -euo pipefail
cd "$(dirname "$0")"
if [[ -x .lake/toolchain/bin/lake ]]; then
  export PATH="$PWD/.lake/toolchain/bin:$PATH"
fi
if grep -nE '\b(sorry|admit|axiom|unsafe|native_decide|run_tac)\b' TwoBatch/*.lean TwoBatch.lean Audit.lean; then
  echo 'Unexpected bypass or assumption; stopping.' >&2
  exit 1
fi
lake build TwoBatch
mkdir -p .lake
lake env lean -DwarningAsError=true Audit.lean | tee .lake/printed-audit.txt
declarations=$(awk '/^#print axioms TwoBatch\./ {print $3}' Audit.lean)
test -n "$declarations"
while IFS= read -r name; do
  if ! grep -Fxq "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" .lake/printed-audit.txt; then
    printf 'Unexpected axiom report for %s\n' "$name" >&2
    exit 1
  fi
done <<< "$declarations"
echo 'All audited theorems use only the three standard axioms.'
