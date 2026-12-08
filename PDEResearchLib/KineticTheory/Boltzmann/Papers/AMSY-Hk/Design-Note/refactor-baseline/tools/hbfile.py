"""Roadmap §9.2 for file-level options: try to drop each file-level `set_option` line (no `in`) of one
main file; keep the drop if the file still compiles. usage: hbfile.py <relative path>"""
import os, re, sys, subprocess, json
REPO = os.path.expanduser('~/pde_ai')
BASE = f'{REPO}/PDEResLib/KineticTheory/Boltzmann/Papers/AMSY-Hk'
rel = sys.argv[1]; path = f'{BASE}/{rel}'
OPT = re.compile(r"^set_option (maxHeartbeats|synthInstance\.maxHeartbeats|backward\.isDefEq\.respectTransparency) \S+$")
orig = open(path, encoding='utf8').read()
lines = orig.split('\n')
idx = [i for i, l in enumerate(lines) if OPT.match(l)]

def ok(drop):
    open(path, 'w', encoding='utf8').write('\n'.join(l for i, l in enumerate(lines) if i not in drop))
    r = subprocess.run(['lake', 'env', 'lean', path], cwd=REPO, capture_output=True, text=True,
                       encoding='utf8', errors='replace', timeout=5400)
    return r.returncode == 0 and ': error' not in r.stdout + r.stderr

drop = set()
try:
    for i in idx:
        if ok(drop | {i}): drop.add(i)
    if not ok(drop):
        open(path, 'w', encoding='utf8').write(orig); drop = set()
    print(json.dumps({'file': rel, 'options': len(idx), 'removed': [lines[i] for i in sorted(drop)]}))
except Exception as ex:
    open(path, 'w', encoding='utf8').write(orig)
    print(json.dumps({'file': rel, 'error': repr(ex)}))
