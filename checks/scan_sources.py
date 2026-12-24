"""Scan the Lean sources for words that can bypass the kernel or leave a proof open.

usage: scan_sources.py [--self-test]

All .lean files under lean/ are read, except lean/.lake. Comments and strings are removed first; the
terms inside {...} of an interpolated string (s!"...", m!"...", f!"...") are kept. The scan fails if a
word of FORBIDDEN occurs in the rest. The exceptions are listed in EXCEPTIONS by digest, relative file name, line and word,
and every use of an exception is printed. This is a check of the text; lean/AxiomAudit.lean checks the
compiled declarations.
"""
from pathlib import Path
import hashlib
import re
import sys

ROOT = Path(__file__).resolve().parent.parent / 'lean'

# Lean identifiers may contain ' ! ? besides the characters of \w.
WORD = r"(?<![\w'!?]){}(?![\w'!?])"
FORBIDDEN = {name: re.compile(p) for name, p in [(w, WORD.format(w)) for w in (
    'sorry', 'sorryAx', 'admit', 'axiom', 'native_decide', 'unsafe', 'implemented_by', 'extern', 'csimp',
    'skipKernelTC', 'reduceBool', 'ofReduceBool', 'reduceNat', 'ofReduceNat', 'trustCompiler',
    'stop', 'bv_decide', 'addDeclWithoutChecking')] + [
    ('debug.*', r"(?<![\w'!?.])debug\s*\.\s*\w+"),
    ('decide +native', r'\+\s*native\b|\bnative\s*:=\s*true')]}

# The programs that inspect the compiled declarations name some of these words. They are not imported by the library.
EXCEPTIONS = {
    'AxiomAudit.lean': {(111,'sorryAx'), (117,'unsafe'), (120,'ofReduceBool'), (120,'ofReduceNat')},
    'Dependencies.lean': {(234,'sorryAx'), (192,'reduceBool'), (192,'reduceNat'), (196,'reduceBool'), (196,'reduceNat')},
}
# Pin the complete standalone programs, not just the names or line numbers of controls.
INSPECTORS = {
    'AxiomAudit.lean': '6e9a104db75202104579e26121390775a5b4db3cb5ccf5537c54b4143c184ce5',
    'Dependencies.lean': 'fcb9f3141f8926c839088e5bfaac971c7a8bf624b931e3dff39e275c73a62b17',
}

CHAR = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^\\'])'", re.S)
RAW = re.compile(r'r(#*)"')


def strip(s):
    """Replace comments, strings and character literals by spaces; line breaks are kept."""
    out = []
    n = len(s)

    def blank(i, j):
        out.append(''.join('\n' if c == '\n' else ' ' for c in s[i:j]))

    def in_word(i):
        return i > 0 and (s[i - 1].isalnum() or s[i - 1] in "_'!?")

    def code(i, closing):
        """Copy code from position i. If closing is set, stop at the brace that closes an interpolated term."""
        depth = 0
        while i < n:
            c = s[i]
            if s.startswith('/-', i):
                j, level = i + 2, 1
                while level:
                    k = re.compile(r'/-|-/').search(s, j)
                    if not k:
                        raise ValueError('open comment at the end of the file')
                    level += 1 if k.group() == '/-' else -1
                    j = k.end()
                blank(i, j)
                i = j
            elif s.startswith('--', i):
                j = s.find('\n', i)
                j = n if j < 0 else j
                blank(i, j)
                i = j
            elif c == 'r' and not in_word(i) and RAW.match(s, i):
                m = RAW.match(s, i)
                end = '"' + m.group(1)
                j = s.find(end, m.end())
                if j < 0:
                    raise ValueError('open raw string at the end of the file')
                blank(i, j + len(end))
                i = j + len(end)
            elif c == '«':
                raise ValueError('names in «...» are not supported')   # they may contain quotation marks
            elif c == '"':
                i = string(i, re.search(r'(?<![\w.])[a-z]+!$', s[max(0, i - 20):i]) is not None)
            elif c == "'" and not in_word(i) and CHAR.match(s, i):
                j = CHAR.match(s, i).end()
                blank(i, j)
                i = j
            else:
                if closing and c == '{':
                    depth += 1
                elif closing and c == '}':
                    if depth == 0:
                        return i
                    depth -= 1
                out.append(c)
                i += 1
        if closing:
            raise ValueError('open interpolated string at the end of the file')
        return i

    def string(i, interpolated):
        blank(i, i + 1)
        i += 1
        while i < n:
            if s[i] == '\\':
                blank(i, i + 2)
                i += 2
            elif s[i] == '"':
                blank(i, i + 1)
                return i + 1
            elif interpolated and s[i] == '{':
                out.append(' ')
                i = code(i + 1, True)
                out.append(' ')
                i += 1
            else:
                blank(i, i + 1)
                i += 1
        raise ValueError('open string at the end of the file')

    code(0, False)
    return ''.join(out)


def scan(text):
    """The pairs (line, forbidden word) in the code of text."""
    clean = strip(text)
    return sorted((clean.count('\n', 0, m.start()) + 1, name) for name, p in FORBIDDEN.items() for m in p.finditer(clean))


def self_test():
    clean = [
        '-- sorry\n', '/- sorry /- axiom -/ admit -/\n', '/-- no `sorry`, no `axiom` -/\ntheorem a : True := trivial\n',
        'def s := "sorry axiom"\n', 'def s := "a \\" sorry"\n', 'def s := r"\\" ++ "sorry"\n', 'def s := r#"a "sorry" b"#\n',
        "def c := '\"'\n-- sorry\ndef d := '\"'\n", "theorem h' : x' = x' := rfl\n", "def c := '\\''\n/- unsafe -/\n", "def c := '\\x41'\n",
        'def f := s!"a {x} sorry {y}"\n', 'def f := s!"{f "sorry" {a := 1}} unsafe"\n', '#print axioms foo\n', 'def isUnsafe := 1\n',
        'def unsafe_ := 1\n', "def sorry' := 1\n", 'theorem admitted : True := trivial\n', 'def a := x.debugInfo\n', 'def native := 1\n']
    dirty = [
        ('theorem a : False := sorry\n', 1, 'sorry'), ('theorem a : False := by\n  admit\n', 2, 'admit'), ('axiom a : False\n', 1, 'axiom'),
        ('private axiom a : False\n', 1, 'axiom'), ('/- x -/ axiom a : False\n', 1, 'axiom'), ('by native_decide\n', 1, 'native_decide'),
        ('by decide +native\n', 1, 'decide +native'), ('by decide (config := { native := true })\n', 1, 'decide +native'),
        ('unsafe def a := 1\n', 1, 'unsafe'), ('@[implemented_by b] def a := 1\n', 1, 'implemented_by'), ('@[extern "x"] def a := 1\n', 1, 'extern'),
        ('@[csimp] theorem a : b = c := rfl\n', 1, 'csimp'), ('set_option debug.skipKernelTC true\n', 1, 'skipKernelTC'),
        ('set_option debug.byAsSorry true\n', 1, 'debug.*'), ('Lean.ofReduceBool a b rfl\n', 1, 'ofReduceBool'), ('Lean.reduceBool a\n', 1, 'reduceBool'),
        ("def c := '\"'\ntheorem a : False := sorry\ndef d := '\"'\n", 2, 'sorry'), ('def s := "-- "; theorem a : False := sorry\n', 1, 'sorry'),
        ('def s := "/-"\ntheorem a : False := sorry\n-- -/\n', 2, 'sorry'), ('def f := s!"a {(sorry : Nat)}"\n', 1, 'sorry'),
        ('def f := s!"{f "}"} b"; axiom a : False\n', 1, 'axiom'), ('def s := r"\\"\naxiom a : False\n-- "\n', 2, 'axiom'),
        ('/- /- -/ -/ axiom a : False\n', 1, 'axiom'), ('exact sorryAx _ true\n', 1, 'sorryAx'),
        ('theorem a : False := by\n  stop\n  trivial\n', 2, 'stop'), ('by bv_decide\n', 1, 'bv_decide')]
    bad = [f'false alarm: {t!r}: {scan(t)}' for t in clean if scan(t)]
    bad += [f'not found: {t!r}: {scan(t)}' for t, line, word in dirty if (line, word) not in scan(t)]
    for t in ('/- open', 'def s := "open', 'def s := s!"{open', 'def «a» := 1'):
        try:
            strip(t)
            bad.append(f'accepted: {t!r}')
        except ValueError:
            pass
    if bad:
        raise SystemExit('self test failed\n' + '\n'.join(bad))
    print(f'self test: {len(clean)} clean texts accepted, {len(dirty)} texts with a forbidden word and 4 unreadable texts rejected')


def main(args):
    if args == ['--self-test']:
        return self_test()
    if args:
        raise SystemExit(__doc__)
    files = sorted(p for p in ROOT.rglob('*.lean') if '.lake' not in p.relative_to(ROOT).parts)
    if not files:
        raise SystemExit(f'no .lean files in {ROOT.name}/')
    bad, lines = [], 0
    for p in files:
        name = p.relative_to(ROOT).as_posix()
        text = p.read_text(encoding='utf-8')
        lines += text.count('\n')
        try:
            found = scan(text)
        except ValueError as e:
            raise SystemExit(f'lean/{name}: {e}')
        if name in INSPECTORS and hashlib.sha256(p.read_bytes()).hexdigest()!=INSPECTORS[name]:
            raise SystemExit('changed audit program '+name)
        for line, word in found:
            if (line,word) in EXCEPTIONS.get(name, ()):
                print(f'exception: lean/{name}:{line}: {word}')
            else:
                bad.append(f'lean/{name}:{line}: {word}')
    if bad:
        raise SystemExit('forbidden words\n' + '\n'.join(bad))
    print(f'{len(files)} files, {lines} lines: no forbidden word outside the exceptions above')


if __name__ == '__main__':
    main(sys.argv[1:])
