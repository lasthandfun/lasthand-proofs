#!/bin/sh
# Fails if any theorem rests on `sorry` or on an axiom beyond Lean's own three (no native_decide, no bv_decide, no
# axioms of ours), or if the sources declare one. Run after `lake build`, from anywhere.
set -eu
cd "$(dirname "$0")"
if grep -rnE '\b(sorry|admit|axiom|opaque|unsafe|native_decide|bv_decide|implemented_by|extern)\b' Lasthand Lasthand.lean; then
  echo "not allowed in a proof"; exit 1
fi
names=$(grep -rhoE "^theorem [^ :({]+" Lasthand | awk '{print $2}')
f=.lake/Axioms.lean
{ echo 'import Lasthand'; echo 'open Lasthand'; for n in $names; do echo "#print axioms $n"; done; } > "$f"
out=$(lake env lean "$f" 2>&1 || true)
left=$(printf '%s\n' "$out" | tr '\n' ' ' | grep -oE '\[[^]]*\]' | tr -d '[] ' | tr ',' '\n' | sort -u |
  grep -vxE 'propext|Classical\.choice|Quot\.sound' || true)
if [ -n "$left" ]; then echo "unexpected axioms: $left"; exit 1; fi
want=$(printf '%s\n' "$names" | wc -l | tr -d ' ')
got=$(printf '%s\n' "$out" | grep -cE "depends on axioms|does not depend")
[ "$want" = "$got" ] || { echo "$got of $want theorems checked"; printf '%s\n' "$out" | grep -i error; exit 1; }
echo "$got theorems, no sorry, no axiom beyond propext, Classical.choice and Quot.sound"
