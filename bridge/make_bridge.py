"""Write Bridge.lean and Altered.lean from ../lean/Erdos1167/Partition.lean.

With --check nothing is written, and the two files must be what this program would write.
"""
from pathlib import Path
import sys

BASE = Path(__file__).resolve().parent
sys.path.insert(0, str(BASE.parent / 'checks'))
from scan_sources import strip
SOURCE = BASE.parent / 'lean/Erdos1167/Partition.lean'

TEMPLATE = '''\
-- Written by make_bridge.py from ../lean/Erdos1167/Partition.lean. Do not edit.
{note}import FormalConjectures.ErdosProblems.«1167»

{opens}

namespace ThisRepository

{relation}

{statement}

end ThisRepository

/-- The partition relation of this repository is that of Formal Conjectures. -/
theorem relation_eq :
    @ThisRepository.cardinalPartitionRel.{{u}} = @Combinatorics.cardinalPartitionRel.{{u}} :=
  rfl

/-- The statement of this repository is the proposition that `erdos_1167` asserts in Formal Conjectures.
`type_of%` takes the type of that theorem from the compiled library. -/
theorem statement_eq :
    ThisRepository.Statement.{{u}} = type_of% @Erdos1167.erdos_1167.{{u}} :=
  rfl
'''
ALTER = ('(r : Cardinal.{u}) < κ α', '(r : Cardinal.{u}) ≤ κ α')
NOTE = '-- One condition is altered: `<` in the hypothesis on `κ` is `≤`. This file must not compile.\n'

def once(s, a):
    if s.count(a) != 1:
        raise SystemExit(f'{a!r} occurs {s.count(a)} times in {SOURCE.name}')

def block(s, a, b):
    """The text from a, which must occur once, to the next b, which is left out."""
    once(s, a)
    head, tail = s.split(a)
    if b not in tail:
        raise SystemExit(f'no {b!r} after {a!r} in {SOURCE.name}')
    return a + tail.split(b)[0]

def main(args):
    if args not in ([], ['--check']):
        raise SystemExit(__doc__)
    s = SOURCE.read_text(encoding='utf-8')
    for a in ('def cardinalPartitionRel', 'def Statement'):
        once(strip(s), a)   # the definition is code, not a comment
    parts = dict(opens=block(s, 'open Cardinal Set Ordinal\n', '\n\n'),
                 relation=block(s, 'def cardinalPartitionRel', '\n\nend '),
                 statement=block(s, 'def Statement', '\n\n/--'))
    once(parts['statement'], ALTER[0])
    altered = dict(parts, statement=parts['statement'].replace(*ALTER))
    for name, text in (('Bridge.lean', TEMPLATE.format(note='', **parts)),
                       ('Altered.lean', TEMPLATE.format(note=NOTE, **altered))):
        if not args:
            (BASE / name).write_text(text, encoding='utf-8')
        elif (BASE / name).read_text(encoding='utf-8') != text:
            raise SystemExit(name + ' is not what make_bridge.py writes')
        print(name, 'unchanged' if args else 'written')

if __name__ == '__main__':
    main(sys.argv[1:])
