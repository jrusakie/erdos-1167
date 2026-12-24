#!/usr/bin/env bash
# Check in Lean that the statement of this repository is that of formal-conjectures; see README.md.
# Needs elan, git, python3, a network connection and about 12 GB of disk. Runs from any directory.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

python3 make_bridge.py --check
lean --version
if [ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]; then
  lake exe cache get
else
  echo "Using pinned compiled Mathlib cache"
fi
lake build Bridge | grep -v '^✔'                 # compiles the needed files of formal-conjectures

# `erdos_1167` itself is included as a control: its proof is `sorry`, which must be visible here.
cat > "$tmp/Axioms.lean" <<'EOF'
import Bridge
/-! Check the two identities and an external negative control. -/
#check statement_eq
#print axioms relation_eq
#print axioms statement_eq
#print axioms Erdos1167.erdos_1167
EOF
lake env lean "$tmp/Axioms.lean" | tee "$tmp/axioms"
python3 - "$tmp/axioms" <<'EOF'
import re, sys
text = open(sys.argv[1], encoding='utf-8').read()
got = {name: set(re.split(r',\s*', axioms.strip()))
       for name, axioms in re.findall(r"'(\S+)' depends on axioms:\s*\[(.*?)\]", text, re.S)}
got.update((name, set()) for name in re.findall(r"'(\S+)' does not depend on any axioms", text))
if set(got) != {'relation_eq', 'statement_eq', 'Erdos1167.erdos_1167'}:
    raise SystemExit('Unexpected axiom report')
for name in ('relation_eq', 'statement_eq'):
    if not got[name] <= {'propext', 'Classical.choice', 'Quot.sound'}:
        raise SystemExit('Unexpected axioms in ' + name)
if 'sorryAx' not in got['Erdos1167.erdos_1167']:
    raise SystemExit('The control does not show sorryAx')
print('Axioms checked: no sorryAx in the two theorems of the bridge.')
EOF

# Altered.lean must fail, but only in its last theorem, the altered statement_eq: Lean must report a type
# mismatch at the last `rfl`, and no error above that theorem.
if lake env lean --json Altered.lean > "$tmp/altered"; then
  echo 'Altered.lean compiles'; exit 1
fi
python3 - "$tmp/altered" <<'EOF'
import json, sys
errors = [m for m in map(json.loads, open(sys.argv[1], encoding='utf-8')) if m['severity'] == 'error']
for m in errors:
    print('Altered.lean:{line}:{column}: '.format(**m['pos']) + m['data'])
lines = open('Altered.lean', encoding='utf-8').read().splitlines()
last = len(lines) - lines[::-1].index('')   # the line before the last theorem and its comment
if (lines[-1].strip() != 'rfl' or not any(line.startswith('theorem statement_eq') for line in lines[last:])
        or any(m['pos']['line'] <= last for m in errors)
        or not any(m['pos']['line'] == len(lines) and 'mismatch' in m['data'] for m in errors)):
    raise SystemExit('Altered.lean does not fail as expected')
print('Altered.lean fails in its last theorem, as it must.')
EOF
