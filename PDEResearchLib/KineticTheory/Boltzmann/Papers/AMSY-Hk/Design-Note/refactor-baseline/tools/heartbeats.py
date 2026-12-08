"""Roadmap §9.2: remove stale `set_option ... in` options (maxHeartbeats, synthInstance.maxHeartbeats,
backward.isDefEq.respectTransparency) from one main AMSY-Hk file.
Method: drop all options, compile with `lake env lean`, restore the options of every declaration that
errors, repeat until the file compiles. Then try to drop single options of the restored declarations.
usage: heartbeats.py <relative file path>   (prints a JSON summary line)"""
import os, re, sys, subprocess, json, time
REPO = os.path.expanduser('~/pde_ai')
BASE = f'{REPO}/PDEResLib/KineticTheory/Boltzmann/Papers/AMSY-Hk'
rel = sys.argv[1]
path = f'{BASE}/{rel}'
LOCKS = os.path.expanduser('~/hb_locks')
os.makedirs(LOCKS, exist_ok=True)
try:
    os.mkdir(f"{LOCKS}/{rel.replace('/', '__')}")
except FileExistsError:
    sys.exit(0)
OPT = re.compile(r"^set_option (maxHeartbeats|synthInstance\.maxHeartbeats|backward\.isDefEq\.respectTransparency) [^\n]* in\n", re.M)
orig = open(path, encoding='utf8').read()
lines = orig.split('\n')

# group options with the declaration that follows
opts = []   # (line index, text)
for i, l in enumerate(lines):
    if OPT.match(l + '\n'):
        opts.append(i)
if not opts:
    print(json.dumps({'file': rel, 'options': 0})); sys.exit(0)

def owner(i):
    """first non-option, non-doc line after option i: the declaration line index"""
    j = i
    while j < len(lines) and (OPT.match(lines[j] + '\n')):
        j += 1
    return j

own = {i: owner(i) for i in opts}
decls = sorted(set(own.values()))

def render(keep):
    return '\n'.join(l for i, l in enumerate(lines) if not (i in own and i not in keep))

def compile_text(text):
    open(path, 'w', encoding='utf8').write(text)
    t = time.time()
    r = subprocess.run(['lake', 'env', 'lean', path], cwd=REPO, capture_output=True, text=True,
                       encoding='utf8', errors='replace', timeout=3600)
    out = r.stdout + r.stderr
    errs = [int(m.group(1)) for m in re.finditer(re.escape(path) + r":(\d+):\d+: error", out)]
    errs += [int(m.group(1)) for m in re.finditer(r"PDEResLib/KineticTheory/Boltzmann/Papers/AMSY-Hk/" + re.escape(rel) + r":(\d+):\d+: error", out)]
    ok = r.returncode == 0 and not errs
    return ok, errs, time.time() - t

def line_map(keep):
    """map rendered line numbers (1-based) to original indices"""
    m = [];
    for i, l in enumerate(lines):
        if i in own and i not in keep: continue
        m.append(i)
    return m

def decl_of(orig_idx):
    best = None
    for d in decls:
        if d <= orig_idx: best = d
    return best

keep = set()
rounds = 0
try:
    while True:
        rounds += 1
        ok, errs, dt = compile_text(render(keep))
        if ok: break
        lm = line_map(keep)
        bad = set()
        for e in errs:
            oi = lm[e - 1] if e - 1 < len(lm) else len(lines) - 1
            d = decl_of(oi)
            if d is not None: bad.add(d)
        newkeep = keep | {i for i in opts if own[i] in bad}
        if newkeep == keep or rounds > 6:
            keep = set(opts)  # give up: restore everything
            ok, errs, dt = compile_text(render(keep))
            break
        keep = newkeep
    # second pass: within kept declarations, try dropping single options
    for i in sorted(keep):
        trial = keep - {i}
        ok2, _, _ = compile_text(render(trial))
        if ok2: keep = trial
    final = render(keep)
    ok, errs, dt = compile_text(final)
    if not ok:
        open(path, 'w', encoding='utf8').write(orig)
        print(json.dumps({'file': rel, 'options': len(opts), 'error': 'final compile failed; restored'}))
        sys.exit(0)
    print(json.dumps({'file': rel, 'options': len(opts), 'kept': len(keep), 'removed': len(opts) - len(keep),
                      'kept_lines': [lines[i] for i in sorted(keep)][:50]}, ensure_ascii=False))
except Exception as ex:
    open(path, 'w', encoding='utf8').write(orig)
    print(json.dumps({'file': rel, 'error': repr(ex)}))
