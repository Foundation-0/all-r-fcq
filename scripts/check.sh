#!/usr/bin/env bash
# Re-run every machine check of this repository.  Needs: elan (the toolchain is pinned by
# `lean-toolchain`) and python3.  No network access beyond the toolchain download, no Mathlib.
#
#   scripts/check.sh            all checks (about three minutes from a clean checkout)
#   scripts/check.sh --quick    skip the from-scratch kernel replay
set -euo pipefail
cd "$(dirname "$0")/.."

quick=0
[ "${1:-}" = "--quick" ] && quick=1

step() { printf '\n=== %s\n' "$*"; }
fail() { printf 'FAILED: %s\n' "$*" >&2; exit 1; }

step "1/6  lake build (Challenge, Solution, Supplement, all proof modules)"
lake build

step "2/6  source hygiene"
proofs=(Solution.lean Supplement.lean AllRFussCatalan.lean AllRFussCatalan/*.lean)
# Escape hatches must not occur in proof sources (mentions inside `backticks` are prose).
if grep -nE '(^|[^`A-Za-z_.])(sorry|native_decide|implemented_by|extern|ofReduceBool)([^`A-Za-z_]|$)' \
     "${proofs[@]}"; then
  fail "escape hatch found in proof sources"
fi
if grep -nE '^[[:space:]]*(private |protected |public )?(axiom|opaque|unsafe|set_option)[[:space:]]' \
     "${proofs[@]}" Challenge.lean; then
  fail "axiom / opaque / unsafe / set_option declaration found"
fi
if grep -nE '^[[:space:]]*import ' Challenge.lean; then
  fail "Challenge.lean must not import anything (it is the self-contained specification)"
fi
# Every Lean source, scripts included, must use the module system (a submission requirement):
# its first line that is neither blank nor a comment must be `module`.
for f in Challenge.lean "${proofs[@]}" scripts/*.lean; do
  first=$(awk 'BEGIN { c = 0 }
    { if (c == 0 && $0 ~ /^\/-/) c = 1
      if (c == 1) { if ($0 ~ /-\/[[:space:]]*$/) c = 0; next }
      if ($0 ~ /^[[:space:]]*$/ || $0 ~ /^--/) next
      print; exit }' "$f")
  [ "$first" = "module" ] || fail "$f does not begin with the module header"
done
echo "no sorry, native_decide, axiom, opaque, unsafe or set_option in ${#proofs[@]} proof files;" \
     "every Lean file is a module"

step "3/6  Challenge.lean: review surface, definitions = AllRFussCatalan/Defs.lean, theorem lists"
# The submission pipeline prefers a challenge file of at most 300 lines and 32 KiB.
lines=$(wc -l < Challenge.lean | tr -d ' ')
bytes=$(wc -c < Challenge.lean | tr -d ' ')
[ "$lines" -le 300 ] || fail "Challenge.lean has $lines lines; the preferred review surface is 300"
[ "$bytes" -le 32768 ] || fail "Challenge.lean has $bytes bytes; the preferred review surface is 32 KiB"
n=$(grep -n '^end FussCatalanQuasimodular$' AllRFussCatalan/Defs.lean | head -1 | cut -d: -f1)
[ -n "$n" ] || fail "cannot locate the end of the definitions in Defs.lean"
n=$((n - 1))
cmp <(head -n "$n" AllRFussCatalan/Defs.lean) <(head -n "$n" Challenge.lean) \
  || fail "the definition block of Challenge.lean differs from AllRFussCatalan/Defs.lean"
if tail -n +"$((n + 1))" Challenge.lean \
     | grep -nE '^[[:space:]]*(def|abbrev|structure|class|instance|inductive|notation|macro|syntax|attribute)[[:space:]]'; then
  fail "Challenge.lean declares something other than theorems after the shared definitions"
fi
names() { grep -E '^theorem ' "$1" | sed -E 's/^theorem ([A-Za-z0-9_'"'"']+).*/\1/'; }
cfg=$(grep -oE '"FussCatalanQuasimodular\.[A-Za-z0-9_'"'"']+"' comparator.json | tr -d '"' | sed 's/^FussCatalanQuasimodular\.//')
[ "$(names Challenge.lean)" = "$cfg" ] || fail "Challenge.lean theorems and comparator.json theorem_names differ"
[ "$(names Solution.lean)" = "$cfg" ] || fail "Solution.lean theorems and comparator.json theorem_names differ"
[ "$(grep -c ':= by sorry$' Challenge.lean)" = "$(echo "$cfg" | wc -l | tr -d ' ')" ] \
  || fail "every Challenge theorem must end in ':= by sorry'"
meta() { grep -oE "^ *(- )?$1: \"FussCatalanQuasimodular\.[A-Za-z0-9_']+\"" formalization.yaml \
           | sed -E 's/.*FussCatalanQuasimodular\.([^"]+)"/\1/'; }
sup=$(names Supplement.lean)
[ -n "$sup" ] || fail "no theorem found in Supplement.lean"
[ "$(meta declaration)" = "$cfg" ] || fail "formalization.yaml main_results and comparator.json differ"
[ "$(meta lean | sort)" = "$(printf '%s\n%s\n' "$cfg" "$sup" | sort)" ] \
  || fail "formalization.yaml alignment.statements must list the challenge and supplementary theorems"
echo "Challenge.lean: $lines lines, $bytes bytes; $n definition lines identical to Defs.lean;" \
     "$(echo "$cfg" | wc -l | tr -d ' ') challenge and $(echo "$sup" | wc -l | tr -d ' ') supplementary" \
     "theorems listed consistently"

step "4/6  statements identical in Challenge and Solution; supplementary statements; axiom audit"
lake env lean --run scripts/CheckStatements.lean comparator.json Supplement

if [ "$quick" = 1 ]; then
  step "5/6  kernel replay skipped (--quick)"
else
  step "5/6  independent kernel replay of Solution, Supplement and all their imports (leanchecker --fresh)"
  lake env leanchecker --fresh Solution
  lake env leanchecker --fresh Supplement
  echo "replayed"
fi

step "6/6  independent exact-arithmetic verification (python3, standard library only)"
python3 verification/verify.py

printf '\nAll checks passed.\n'
