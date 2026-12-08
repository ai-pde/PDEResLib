"""Roadmap §9.2: set each remaining `set_option maxHeartbeats N in` of one main file to what the
declaration needs. Replace every such line by `count_heartbeats in` (Mathlib), compile once, read the
reported use U, and set the option to U * 1.25 rounded up to 50000; drop it when that is at most the
default 200000. Verify by compiling; restore the file on failure.
usage: hbcount.py <relative path>"""
import os, re, sys, subprocess, json, math
REPO = os.path.expanduser('~/pde_ai')
BASE = f'{REPO}/PDEResLib/KineticTheory/Boltzmann/Papers/AMSY-Hk'
rel = sys.argv[1]; path = f'{BASE}/{rel}'
OPT = re.compile(r"^set_option maxHeartbeats (\d+) in$")
orig = open(path, encoding='utf8').read()
lines = orig.split('\n')
idx = [i for i, l in enumerate(lines) if OPT.match(l)]
if not idx:
    print(json.dumps({'file': rel, 'options': 0})); sys.exit(0)

def compile_(text):
    open(path, 'w', encoding='utf8').write(text)
    r = subprocess.run(['lake', 'env', 'lean', '--json', path], cwd=REPO, capture_output=True, text=True,
                       encoding='utf8', errors='replace', timeout=7200)
    return r.returncode, r.stdout + r.stderr

try:
    trial = list(lines)
    for i in idx: trial[i] = 'set_option Elab.async false in #count_heartbeats in'
    rc, out = compile_('\n'.join(trial))
    used = {}
    for l in out.splitlines():
        try: d = json.loads(l)
        except Exception: continue
        m = re.match(r"Used (\d+) heartbeats", d.get('data', ''))
        if m and d.get('fileName', '').endswith(rel): used[d['pos']['line'] - 1] = int(m.group(1))
    new = list(lines); res = []
    for i in idx:
        old = int(OPT.match(lines[i]).group(1))
        # the message is reported at the `count_heartbeats` line itself
        u = used.get(i)
        if u is None:
            res.append((old, None, old)); continue
        v = math.ceil(u * 1.25 / 50000) * 50000
        if v <= 200000:
            new[i] = None; res.append((old, u, 0))
        elif v < old:
            new[i] = f'set_option maxHeartbeats {v} in'; res.append((old, u, v))
        else:
            res.append((old, u, old))
    final = '\n'.join(l for l in new if l is not None)
    rc, out = compile_(final)
    if rc != 0 or '"severity":"error"' in out:
        open(path, 'w', encoding='utf8').write(orig)
        print(json.dumps({'file': rel, 'error': 'final compile failed; restored', 'res': res,
                          'msg': out[-600:]}))
        sys.exit(0)
    print(json.dumps({'file': rel, 'options': len(idx), 'res': res}))
except Exception as ex:
    open(path, 'w', encoding='utf8').write(orig)
    print(json.dumps({'file': rel, 'error': repr(ex)}))
