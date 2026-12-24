"""Check the lists of axioms that Lean printed for the theorems in a Lean file.

usage: axiom_lists.py SOURCE OUTPUT [THEOREM...]
       axiom_lists.py --self-test

SOURCE is a Lean file with commands `#print axioms NAME`, where NAME is relative to the namespace
Erdos1167, and OUTPUT is what Lean printed for this file. There must be exactly one list for each of
these commands and no other list, and every list must be a part of propext, Classical.choice,
Quot.sound. If theorems are given, they must be exactly those in SOURCE.
"""
from collections import Counter
from pathlib import Path
import re
import sys

ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
NAMESPACE = 'Erdos1167.'


def lists(output):
    """The pairs (theorem, set of axioms); Lean may break a long list into several lines."""
    found = [(name, set(re.split(r',\s*', axioms.strip())))
             for name, axioms in re.findall(r"'([^'\s]+)' depends on axioms:\s*\[(.*?)\]", output, re.S)]
    found += [(name, set()) for name in re.findall(r"'([^'\s]+)' does not depend on any axioms", output)]
    return found


def errors(source, output, expected=()):
    commands = [NAMESPACE + name for name in re.findall(r'^#print axioms (\S+)$', source, re.M)]
    found = lists(output)
    result = []
    if not commands:
        result.append('the source file contains no command #print axioms')
    if expected and Counter(commands) != Counter(NAMESPACE + name for name in expected):
        result.append('the theorems in the source file are not the expected ones')
    if Counter(commands) != Counter(name for name, _ in found):
        result.append('the lists do not correspond to the commands in the source file')
    result += [f'{name}: unexpected axioms {sorted(axioms - ALLOWED)}' for name, axioms in found if axioms - ALLOWED]
    return result


def self_test():
    source = '#check a\n#print axioms a\n#print axioms F.b\n'
    good = ("Erdos1167.a : 1 = 1\n'Erdos1167.a' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n"
            "'Erdos1167.F.b' does not depend on any axioms\n")
    cases = (
        (source, good, (), True),
        (source, good, ('F.b', 'a'), True),
        (source, good, ('a',), False),
        (source, good.replace('propext', 'sorryAx'), (), False),
        (source, good.replace('Quot.sound', 'Quot.sound,\n Lean.ofReduceBool'), (), False),
        (source, good.splitlines()[-1], (), False),
        (source, good + "'Erdos1167.c' depends on axioms: [propext]\n", (), False),
        (source, good + good, (), False),
        (source, '', (), False),
        ('', '', (), False),
    )
    for i, (*case, accepted) in enumerate(cases):
        if (not errors(*case)) != accepted:
            raise SystemExit(f'self test: case {i} failed')
    print(f'self test: {len(cases)} cases passed')


def main(args):
    if args == ['--self-test']:
        return self_test()
    if len(args) < 2 or any(a.startswith('-') for a in args):
        raise SystemExit(__doc__)
    source, output = (Path(a).read_text(encoding='utf-8') for a in args[:2])
    bad = errors(source, output, args[2:])
    if bad:
        raise SystemExit('\n'.join(bad))
    print(f'{len(lists(output))} lists of axioms, one for each theorem; '
          'no axiom except propext, Classical.choice, Quot.sound')


if __name__ == '__main__':
    main(sys.argv[1:])
