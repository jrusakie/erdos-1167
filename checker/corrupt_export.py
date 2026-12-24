"""Replace the type of one theorem in an export file (format 3.1.0 of lean4export) by `False`.

usage: corrupt_export.py INPUT OUTPUT THEOREM

Everything else is copied. This makes the control for checker/nanoda.sh: the result must be rejected.
"""
import json
import sys


def main(source, target, theorem):
    names = {0: ''}      # index of a name -> the name
    false = None         # index of the expression `False`
    changed = 0
    with open(source, encoding='utf-8') as f, open(target, 'w', encoding='utf-8') as g:
        for line in f:
            if '"str":{' in line:
                x = json.loads(line)
                if 'in' in x:
                    pre = names.get(x['str']['pre'])
                    if pre is not None:
                        names[x['in']] = (pre + '.' if pre else '') + x['str']['str']
            elif '"const":{' in line and false is None:
                x = json.loads(line)
                if names.get(x['const']['name']) == 'False':
                    false = x['ie']
            elif '"thm":{' in line:
                x = json.loads(line)
                if names.get(x['thm']['name']) == theorem:
                    if false is None:
                        raise SystemExit('the expression False does not occur before the theorem')
                    x['thm']['type'] = false
                    line = json.dumps(x, separators=(',', ':'), ensure_ascii=False) + '\n'
                    changed += 1
            g.write(line)
    if changed != 1:
        raise SystemExit(f'{theorem}: {changed} theorems changed, expected 1')


if __name__ == '__main__':
    if len(sys.argv) != 4:
        raise SystemExit(__doc__)
    main(*sys.argv[1:])
