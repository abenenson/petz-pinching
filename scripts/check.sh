#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build --wfail
lake build --wfail PetzPinching.BlochBand
lake env lean -DwarningAsError=true --stdin <<'LEAN'
import Mathlib
import PetzPinching
LEAN
log=$(mktemp)
trap 'rm -f "$log"' EXIT
lake env lean -DautoImplicit=false -DwarningAsError=true Verify.lean 2>&1 | tee "$log"

python3 - "$log" <<'PY'
import re
import sys
from collections import Counter
from pathlib import Path

headlines = [
    'sInf_couplingFractions_eq_limitFraction_of_pos',
    'limitFraction_lt_goodFraction_of_coupling_pos',
    'familyParam_posDef',
    'familyParam_coupling',
    'tendsto_goodFraction_family',
    'exists_min_limitFraction',
    'sharpConstant_eq_iInf_limitFraction',
    'exists_limitFraction_eq_sharpConstant',
    'sharpConstant_lt_goodFraction_of_posDef',
    'exists_tendsto_goodFraction_sharpConstant',
    'couplingFractions_zero',
    'sInf_couplingFractions_zero',
    'antipodal_log_margin',
    'limitSlack_neg_one_lt_latitudeSlack',
    'le_sharpConstant',
    'sharpConstant_le_rational',
    'zero_phase_log_margin',
]
directives = re.findall(r'^#print axioms (\w+)$', Path('Verify.lean').read_text(), re.M)
if directives != headlines:
    sys.exit(f'Unexpected headline list in Verify.lean: {directives}')
expected = Counter(headlines)

allowed = {'propext', 'Classical.choice', 'Quot.sound'}
report = re.compile(r"'PetzPinching\.(\w+)' (?:does not depend on any axioms|"
                    r"depends on axioms:\s*\[([^\[\]]+)\])")
output = Path(sys.argv[1]).read_text().strip()
seen = Counter()
for record in re.split(r"\n(?=')", output):
    match = report.fullmatch(record)
    if not match:
        sys.exit(f'Unexpected axiom report: {record!r}')
    name, axioms = match.groups()
    unexpected = {a.strip() for a in axioms.split(',')} - allowed if axioms else set()
    if unexpected:
        sys.exit(f'{name} depends on unexpected axioms: {sorted(unexpected)}')
    seen[name] += 1
if seen != expected:
    sys.exit(f'Audit mismatch: missing {expected - seen}, unexpected {seen - expected}')
print(f'Checked {sum(seen.values())} axiom reports.')
PY

python3 -IB scripts/test_readme.py
python3 -IB scripts/readme_examples.py

# CI runs the bracket in its own step.
if [[ ${1:-} == --lean-and-readme-only ]]; then
    exit 0
fi

python3 -IB scripts/test_bracket_cstar.py
python3 -IB scripts/bracket_cstar.py
