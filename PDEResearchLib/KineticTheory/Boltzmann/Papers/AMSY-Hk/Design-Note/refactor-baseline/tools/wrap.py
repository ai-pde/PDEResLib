"""Wrap non-import lines over 100 characters in main AMSY-Hk files: break at the last space before
column 100 (outside backticks/strings), continuation indented 4 more (2 more inside comments)."""
import os, re
BASE = os.path.expanduser('~/pde_ai/PDEResLib/KineticTheory/Boltzmann/Papers/AMSY-Hk')

def split_line(line, in_comment):
    ind = len(line) - len(line.lstrip(' '))
    extra = '' if in_comment else '    '
    out = []
    while len(line) > 100:
        cut = None; tick = False; quote = False
        for i, ch in enumerate(line[:101]):
            if ch == '`': tick = not tick
            if ch == '"' and not in_comment: quote = not quote
            if ch == ' ' and i > ind + 10 and not tick and not quote:
                prev = line[i - 1]
                if prev not in '(⟨[{' and line[i + 1:i + 2] not in (')', '⟩', ']', '}', ',', ':'):
                    cut = i
        if cut is None: break
        out.append(line[:cut].rstrip())
        line = ' ' * ind + extra + line[cut + 1:].lstrip()
        extra = ''  # further pieces keep the continuation indent already in `line`
        ind = len(line) - len(line.lstrip(' '))
    out.append(line)
    return out

for r, d, fs in os.walk(BASE):
    if 'Supplementary' in r: continue
    for f in fs:
        if not f.endswith('.lean'): continue
        p = os.path.join(r, f); lines = open(p, encoding='utf8').read().split('\n')
        new = []; changed = False; depth = 0
        for line in lines:
            in_comment = depth > 0 or line.lstrip().startswith(('--', '/-'))
            if len(line) > 100 and not line.startswith('import '):
                parts = split_line(line, in_comment)
                if len(parts) > 1: changed = True
                new += parts
            else:
                new.append(line)
            depth += line.count('/-') - line.count('-/')
            depth = max(depth, 0)
        if changed:
            open(p, 'w', encoding='utf8').write('\n'.join(new)); print('wrapped', f)
