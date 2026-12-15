#!/usr/bin/env bash
# Re-run every machine check of this repository. Needs: elan (the toolchain is pinned by
# `lean-toolchain`) and python3. No network access beyond the toolchain download, no Mathlib.
#
#   scripts/check.sh              all checks
#   scripts/check.sh --quick      skip the from-scratch kernel replay
#   LAKE_SERIAL=1 scripts/check.sh  build Lean modules sequentially on memory-constrained hosts
set -euo pipefail
cd "$(dirname "$0")/.."

quick=0
[ "${1:-}" = "--quick" ] && quick=1

step() { printf '\n=== %s\n' "$*"; }
fail() { printf 'FAILED: %s\n' "$*" >&2; exit 1; }

step "1/6  lake build (Challenge, Solution, all proof modules)"
if [ "${LAKE_SERIAL:-0}" = "1" ]; then
  for mod in \
    AllRFussCatalan.RatQ \
    AllRFussCatalan.FPS \
    AllRFussCatalan.LagrangeBurgers \
    AllRFussCatalan.QuasimodularRing \
    AllRFussCatalan.ColumnsK1ToK8 \
    AllRFussCatalan.Defs \
    AllRFussCatalan.Bridge \
    AllRFussCatalan.Sharpness \
    AllRFussCatalan \
    Challenge \
    Solution; do
    lake build "$mod"
  done
else
  lake build
fi

step "2/6  source hygiene"
proofs=(Solution.lean AllRFussCatalan.lean AllRFussCatalan/*.lean)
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
# Every Lean source must begin with the `module` header (ordinary comments may precede it).
for f in Challenge.lean "${proofs[@]}"; do
  first=$(awk 'BEGIN { c = 0 }
    { if (c == 0 && $0 ~ /^\/-/) c = 1
      if (c == 1) { if ($0 ~ /-\/[[:space:]]*$/) c = 0; next }
      if ($0 ~ /^[[:space:]]*$/ || $0 ~ /^--/) next
      print; exit }' "$f")
  [ "$first" = "module" ] || fail "$f does not begin with the module header"
done
echo "no sorry, native_decide, axiom, opaque, unsafe or set_option in ${#proofs[@]} proof files; every Lean file is a module"

step "3/6  Challenge.lean: review surface, Defs.lean identity, and 16-theorem parity"
lines=$(wc -l < Challenge.lean | tr -d ' ')
bytes=$(wc -c < Challenge.lean | tr -d ' ')
[ "$lines" -le 300 ] || fail "Challenge.lean has $lines lines; review-surface target is <= 300"
[ "$bytes" -le 32768 ] || fail "Challenge.lean has $bytes bytes; review-surface target is <= 32 KiB"
n=$(grep -n '^end FussCatalanQuasimodular$' AllRFussCatalan/Defs.lean | head -1 | cut -d: -f1)
[ -n "$n" ] || fail "cannot locate the end of the definitions in AllRFussCatalan/Defs.lean"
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
[ "$(meta declaration)" = "$cfg" ] || fail "formalization.yaml main_results and comparator.json differ"
[ "$(meta lean)" = "$cfg" ] || fail "formalization.yaml alignment.statements and comparator.json differ"
# Verify theorem declarations (types/binders) in Challenge.lean and Solution.lean match identically.
python3 -I -B - << 'PY'
import re, sys
def extract_sigs(path):
    text = open(path, encoding="utf-8").read()
    # Grab each theorem from `theorem name` up to `:=`
    sigs = {}
    for m in re.finditer(r'(?m)^theorem\s+([A-Za-z0-9_\']+)(.*?):=', text, re.S):
        name = m.group(1)
        body = re.sub(r'\s+', ' ', m.group(2)).strip()
        sigs[name] = body
    return sigs
c = extract_sigs("Challenge.lean")
s = extract_sigs("Solution.lean")
if c != s:
    for k in sorted(set(c) | set(s)):
        if c.get(k) != s.get(k):
            print(f"Signature mismatch on {k}:\n  Challenge: {c.get(k)}\n  Solution : {s.get(k)}", file=sys.stderr)
    sys.exit(1)
print(f"Challenge.lean and Solution.lean match on all {len(c)} theorem signatures")
PY
echo "Challenge.lean: $lines lines, $bytes bytes; $n definition lines identical to Defs.lean; $(echo "$cfg" | wc -l | tr -d ' ') theorems aligned across all 4 files"

step "4/6  axiom audit (Solution exported theorems + constructive computational core)"
axiom_out=$(
  {
    echo "import Solution"
    echo "import AllRFussCatalan.ColumnsK1ToK8"
    for t in $cfg; do
      echo "#print axioms FussCatalanQuasimodular.$t"
    done
    echo "#print axioms AllRFussCatalan.LagrangeBurgers.lagrangeFlow_quadratic_onset"
    echo "#print axioms AllRFussCatalan.Quasimodular.masterFormula_eq_lagrangeFlow"
    echo "#print axioms AllRFussCatalan.Columns.k13_ramanujan_delta_decomp1"
    echo "#print axioms AllRFussCatalan.Columns.k13_ramanujan_delta_decomp2"
  } | lake env lean --stdin
)
printf '%s\n' "$axiom_out"
python3 -I -B - "$axiom_out" << 'PY'
import re, sys
text = sys.argv[1]
allowed_pub = {"propext", "Classical.choice", "Quot.sound"}
allowed_core = {"propext"}
# Join wrapped `#print axioms` lines so each declaration is one record.
records = []
for line in text.splitlines():
    if line.startswith("'"):
        records.append(line.strip())
    elif records and line.strip():
        records[-1] += " " + line.strip()
    elif line.strip():
        print(f"Unexpected #print axioms output: {line}", file=sys.stderr)
        sys.exit(1)
seen = 0
for rec in records:
    if "does not depend on any axioms" in rec:
        seen += 1
        continue
    m = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", rec)
    if not m:
        print(f"Unexpected #print axioms record: {rec}", file=sys.stderr)
        sys.exit(1)
    name, raw = m.group(1), m.group(2)
    axs = {a.strip() for a in raw.split(",") if a.strip()}
    limit = allowed_core if name.startswith("AllRFussCatalan.") else allowed_pub
    extra = axs - limit
    if extra:
        print(f"Disallowed axioms on {name}: {sorted(extra)}", file=sys.stderr)
        sys.exit(1)
    seen += 1
if seen != 20:
    print(f"Expected 20 axiom audit records, saw {seen}", file=sys.stderr)
    sys.exit(1)
print(f"Axiom audit passed ({seen} declarations checked: public <= standard 3, constructive core <= propext)")
PY

if [ "$quick" = 1 ]; then
  step "5/6  kernel replay skipped (--quick)"
else
  step "5/6  independent kernel replay of Solution and all its imports (leanchecker --fresh)"
  lake env leanchecker --fresh Solution
  echo "replayed"
fi

step "6/6  independent exact-arithmetic verification (python3, standard library only)"
python3 -I -B verification/verify.py

printf '\nAll checks passed.\n'
