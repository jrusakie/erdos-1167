"""Compare the statement in lean/Erdos1167/Partition.lean with Formal Conjectures, as text.

usage: compare.py [DIRECTORY] [--controls]

The upstream files are the two snapshots in checks/upstream/, which Lean never reads. If a directory
with the layout of formal-conjectures is given, the files are taken from there, and they must be
identical to the snapshots. With --controls, altered copies of the local file are compared as well:
each altered condition must be reported as a mismatch, a change of white space must not, and a copy in
which the right text is only a comment must be refused.
"""
from pathlib import Path
import hashlib
import sys
import tempfile

from scan_sources import strip

BASE = Path(__file__).resolve().parent
LOCAL = BASE.parent / 'lean/Erdos1167/Partition.lean'
REV = 'e67fd72ee1f47cc0f1056536be90f642ba124d55'
FILES = ('FormalConjectures/ErdosProblems/1167.lean',
         'FormalConjecturesForMathlib/Combinatorics/SetTheory/PartitionRelation.lean')
STATEMENT = 'erdos_1167, proposition'
RELATION = 'cardinalPartitionRel, signature and body'

# (text in the local file, replacement, the comparison that must fail; None: it must still succeed)
CONTROLS = (
    ('∀ (r : ℕ), 2 ≤ r →', '∀ (r : ℕ), 1 ≤ r →', STATEMENT),
    ('ℵ₀ ≤ lam →', 'ℵ₀ < lam →', STATEMENT),
    ('∀ (γ : Ordinal.{u}), 2 ≤ γ →', '∀ (γ : Ordinal.{u}),', STATEMENT),
    ('(r : Cardinal.{u}) < κ α', '(r : Cardinal.{u}) ≤ κ α', STATEMENT),
    ('^ lam) (r + 1) γ', '^ lam) r γ', STATEMENT),
    ('(fun α => κ α + 1)', '(fun α => κ α)', STATEMENT),
    ('cardinalPartitionRel lam r γ κ\n', 'cardinalPartitionRel lam r γ κ\n\n      ∨ True\n', STATEMENT),
    ('#H = ν i ∧\n        ∀ (s', '#H ≤ ν i ∧\n        ∀ (s', RELATION),
    ('(↑s : Set A) ⊆ H → col', '(↑s : Set A) ⊂ H → col', RELATION),
    ('(↑s : Set A) ⊆ H → col', '(↑s : Set A) ⊆ H →\n          col', None),
)

def upstream(p, root):
    copy = BASE / 'upstream' / (Path(p).name + '.txt')
    data = (Path(root) / p if root else copy).read_bytes()
    if data != copy.read_bytes():
        raise SystemExit('Different upstream file ' + p)
    print(hashlib.sha256(data).hexdigest(), p)
    return data.decode('utf-8')

def extract(s, a, b):
    """The text between a, which must occur once, and the next b."""
    if s.count(a) != 1:
        raise SystemExit(f'{a!r} occurs {s.count(a)} times')
    return s.split(a, 1)[1].split(b, 1)[0].strip()

def compiled(local):
    """Stop if one of the two definitions is not code, but occurs only in a comment or in a string."""
    code = strip(local)
    for a in ('def Statement : Prop :=', 'def cardinalPartitionRel'):
        if code.count(a) != 1:
            raise SystemExit(f'{a!r} occurs {code.count(a)} times in the code')

def compare(problem, relation, local):
    """The pairs (label, upstream text, local text) that differ modulo white space."""
    prefix = 'def cardinalPartitionRel'
    pairs = ((STATEMENT, extract(problem, 'theorem erdos_1167 :', ' := by\n  sorry\n\n'),
              extract(local, 'def Statement : Prop :=', '\n\n/--')),
             (RELATION, extract(relation, prefix, '\n\nend '), extract(local, prefix, '\n\nend ')))
    return [(k, x, y) for k, x, y in pairs if not x or x.split() != y.split()]

def main(args):
    controls = '--controls' in args
    args = [a for a in args if a != '--controls']
    if len(args) > 1 or any(a.startswith('-') for a in args):
        raise SystemExit(__doc__)
    print('formal-conjectures', REV)
    problem, relation = (upstream(p, args[0] if args else None) for p in FILES)
    local = LOCAL.read_text(encoding='utf-8')
    compiled(local)
    for k, x, y in compare(problem, relation, local):
        raise SystemExit(f'Mismatch in {k}\n{x}\n{y}')
    for k in (STATEMENT, RELATION):
        print('MATCH', k, 'modulo white space')
    if not controls:
        return
    with tempfile.TemporaryDirectory() as tmp:
        copy = Path(tmp) / LOCAL.name
        for old, new, expected in CONTROLS:
            if local.count(old) != 1:
                raise SystemExit(f'Control: {old!r} occurs {local.count(old)} times')
            copy.write_text(local.replace(old, new), encoding='utf-8')
            found = [k for k, _, _ in compare(problem, relation, copy.read_text(encoding='utf-8'))]
            if found != ([expected] if expected else []):
                raise SystemExit(f'Control failed: {old!r} -> {new!r}: {found}')
            print('control:', 'mismatch' if expected else 'match   ', f'{old!r} -> {new!r}')
    # the right text in a comment, and another definition in the code
    start = local.index('def Statement : Prop :=')
    end = local.index('\n\n/--', start)
    try:
        compiled(local[:start] + '/-\n' + local[start:end] + '\n\n/--/ -/-/\ndef  Statement : Prop := True' + local[end:])
    except SystemExit as e:
        print('control: refused  the statement in a comment:', e)
    else:
        raise SystemExit('Control failed: the statement in a comment')

if __name__ == '__main__':
    main(sys.argv[1:])
