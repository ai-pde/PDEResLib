#!/usr/bin/env python3
"""Check that every declaration in the README tables is defined in the file of its row."""
import os, re, sys

readme, repo = sys.argv[1], os.path.expanduser(sys.argv[2])
amsy = os.path.join(repo, 'PDEResearchLib/KineticTheory/Boltzmann/Papers/AMSY-Hk')
bad = ok = 0
for line in open(readme, encoding='utf8'):
    cells = [c.strip() for c in line.strip().strip('|').split('|')]
    if len(cells) < 3 or not cells[-1].startswith('`'):
        continue
    paths = re.findall(r'`([^`]+\.lean)`', cells[-1])
    if not paths:
        continue
    sources = []
    for path in paths:
        full = os.path.join(repo, 'PDEResearchLib', path) if path.startswith('Toolkit/') \
            else os.path.join(amsy, path)
        if not os.path.exists(full):
            print('MISSING FILE', path); bad += 1; continue
        with open(full, encoding='utf8') as source:
            sources.append(source.read())
    for name in re.findall(r'`([^`\s]+)`', cells[-2]):
        last = name.split('.')[-1]
        pat = (r'^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable |nonrec )*'
               r'(?:theorem|lemma|def|structure|abbrev|class|instance)\s+(?:[\w.]*\.)?'
               + re.escape(last) + r'\b')
        if any(re.search(pat, text, re.M) for text in sources):
            ok += 1
        else:
            print('NOT IN FILE', name, ', '.join(paths)); bad += 1
print(f'{ok} declarations found, {bad} problems')
