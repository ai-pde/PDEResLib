"""Build PDEResLib by copying (never moving) files from the originals.
usage: python3 PDEResLib/tools/make_reslib.py dry|apply|add

* Sources: the research folders and all of the top-level `Toolkit/` (ConvexIntegration/Earlier-Tests
  excluded: an unbuilt archive), plus the `PDE/` modules they need (transitive import closure).
* Each copy differs from its original only in its `import` lines.
* Destination path of a file, in order:
  1. folder mapping (`PDE_MAP` below; research folders and Toolkit keep their paths);
  2. `moves.json`: per-module moves of the reclassification (2026-11-20);
  3. `rules.json`: the flattening of the former `Toolkit/Foundations/` (first matching prefix);
  4. `post_rules.json`: a second layer of prefix rules on the result (HarmonicAnalysis and
     Calculus subfolders).
* `dry` writes the plan to `$TMPDIR/pdereslib-plan/plan.tsv`.
* `apply` builds a fresh tree and refuses to run if `PDEResLib/` exists.
* `add` writes only missing files and refuses if an existing copy differs from its source.
"""
import os, re, sys, shutil, collections, json
ROOT = '/Users/weiran/pde_ai'
OUT = os.path.join(ROOT, 'PDEResLib')
TOOLS = os.path.dirname(os.path.abspath(__file__))  # rule files live next to this script
S = os.path.join(__import__('tempfile').gettempdir(), 'pdereslib-plan')  # plan.tsv, added.txt
os.chdir(ROOT)
ROOTS = ['ConvexIntegration', 'EllipticRegularity', 'FluidEquations', 'Galerkin',
         'HyperbolicEquations', 'KineticTheory', 'Toolkit']
EXCLUDE = {'Toolkit/Sobolev/Classical/SobolevClassical.lean'}  # user decision (b): integrate later, split
# foundational modules from the split of SobolevClassical.lean (user, 2026-11-19); the Evans index and
# the Fourier characterization (already in Toolkit/Sobolev/Classical/Bridge) are left out
EXTRA_PDE = [
    'PDE.FunctionSpaces.HolderSpace.HolderSpaceComplete',
    'PDE.FunctionSpaces.SobolevSpace.WeakDerivativeElementaryProperties',
    'PDE.FunctionSpaces.SobolevSpace.WkpUComponentBookkeeping',
    'PDE.FunctionSpaces.SobolevSpace.MeyersSerrinWkp',
    'PDE.FunctionSpaces.SobolevSpace.SmoothApproximationUpToBoundaryWkp',
    'PDE.FunctionSpaces.SobolevSpace.TraceOperatorLpC1Domain',
    'PDE.FunctionSpaces.SobolevSpace.TraceZeroW0LpC1Domain',
    'PDE.Inequalities.MorreyEstimateC1Domain',
    'PDE.FunctionSpaces.SobolevSpace.ContinuousWeakDerivativesCkRep',
    'PDE.FunctionSpaces.SobolevSpace.GeneralSobolevEmbeddingC1Domain',
    'PDE.FunctionSpaces.SobolevSpace.RellichKondrachovC1DomainSubcritical',
    'PDE.FunctionSpaces.SobolevSpace.DifferenceQuotientLp',
    'PDE.FunctionSpaces.SobolevSpace.LipschitzW1inftyC1Domain',
    'PDE.FunctionSpaces.SobolevSpace.DifferentiableAEW1p',
    'PDE.Inequalities.HardyInequalityWholeSpace',
    'PDE.Background.FunctionalAnalysis.BochnerW1pSupEstimate',
    'PDE.Background.FunctionalAnalysis.LionsMagenesAbstract',
    'PDE.FunctionSpaces.SobolevSpace.HkExtensionOperatorSmoothDomain',
    'PDE.Methods.Galerkin.Parabolic.HkTimeTraceBetterSpaces',
]
LIBS = ('Mathlib', 'Std', 'Batteries', 'Lean', 'Aesop', 'Qq', 'Plausible', 'ProofWidgets', 'Init')
F = 'PDEResLib.Toolkit.Foundations.'
PDE_MAP = [  # longest prefix first
    ('PDE.Background.CalculusMeasureTheory', F + 'Calculus'),
    ('PDE.Background.Calculus', F + 'Calculus'),
    ('PDE.Background.FunctionalAnalysis', F + 'FunctionalAnalysis'),
    ('PDE.Background.HarmonicAnalysis', F + 'HarmonicAnalysis'),
    ('PDE.Background.MeasureTheory', F + 'MeasureTheory'),
    ('PDE.FunctionSpaces.SobolevSpace', F + 'FunctionSpaces.Sobolev'),
    ('PDE.FunctionSpaces.HolderSpace', F + 'FunctionSpaces.Holder'),
    ('PDE.Inequalities', F + 'Inequalities'),
    ('PDE.Methods.ODEMethods', F + 'ODE'),
    ('PDE.Methods.Galerkin', F + 'Galerkin'),
    ('PDE.Methods.Semigroup', F + 'Semigroup'),
    ('PDE.Basics.Laplace', F + 'Equations.Laplace'),
    ('PDE.Basics.Heat', F + 'Equations.Heat'),
    ('PDE.Basics.Transport', F + 'Equations.Transport'),
    ('PDE.Basics.Wave', F + 'Equations.Wave'),
    ('PDE.Basics', F + 'Equations.Laplace'),
    ('PDE.Equations.Elliptic', F + 'Equations.Elliptic'),
    ('PDE.Equations.Parabolic', F + 'Equations.Parabolic'),
    ('PDE.Regularity.Elliptic', F + 'Equations.Elliptic.Regularity'),
]


def imps(path):
    return [m.group(1) for l in open(path, errors='replace')
            for m in [re.match(r'import\s+(\S+)\s*$', l)] if m]


def mpath(m):
    return m.replace('«', '').replace('»', '').replace('.', '/') + '.lean'


def src_files():
    out = []
    for r in ROOTS:
        for d, _, fs in os.walk(r):
            if 'Earlier-Tests' in d:
                continue
            out += [os.path.join(d, f) for f in fs if (f.endswith('.lean') or f.endswith('.md'))
                    and os.path.join(d, f) not in EXCLUDE]
    return sorted(out)


def pde_closure(files):
    st = [m for f in files if f.endswith('.lean') for m in imps(f) if m.startswith('PDE.')] + EXTRA_PDE
    seen = set()
    while st:
        m = st.pop()
        if m in seen:
            continue
        seen.add(m)
        st += [i for i in imps(mpath(m)) if i.startswith('PDE.')]
    return sorted(seen)


# per-module reclassification of 2026-11-20 (Foundations -> Sobolev subfolders / Toolkit.Semigroup);
# written by ../reclass/move.py
_MV = os.path.join(TOOLS, 'moves.json')
MOVES = json.load(open(_MV)) if os.path.exists(_MV) else {}


# directory flattening of 2026-11-20 (Foundations -> Toolkit, function spaces grouped);
# written by ../flatten/flatten.py, applied after MOVES (paths, so also used for .md files)
_FR = os.path.join(TOOLS, 'rules.json')
FLAT = json.load(open(_FR)) if os.path.exists(_FR) else []


_PR = os.path.join(TOOLS, 'post_rules.json')
POST = json.load(open(_PR)) if os.path.exists(_PR) else []  # second layer, on the flattened paths


def _first(rules, p):
    for a, b in rules:
        if p.startswith(a):
            return b + p[len(a):]
    return p


def flat_path(p):
    return _first(POST, _first(FLAT, p))


def map_mod(m):
    r = MOVES.get(_map_mod(m), _map_mod(m))
    if not r.startswith('PDEResLib.'):
        return r
    return flat_path(r.replace('.', '/') + '.lean')[:-5].replace('/', '.')


def _map_mod(m):
    top = m.split('.')[0]
    if top in LIBS:
        return m
    if top in ROOTS:
        return 'PDEResLib.' + m
    if top == 'PDE':
        for a, b in PDE_MAP:
            if m == a or m.startswith(a + '.'):
                return b + m[len(a):]
        raise KeyError('no PDE mapping for ' + m)
    raise KeyError('import outside the allowed roots: ' + m)


def main(mode):
    files = src_files()
    lean = [f for f in files if f.endswith('.lean')]
    pde = pde_closure(lean)
    plan = []  # (src, dst, kind)
    for f in files:
        plan.append((f, flat_path(os.path.join('PDEResLib', f)), 'copy'))
    for m in pde:
        nm = map_mod(m)
        plan.append((mpath(m), mpath(nm), 'pde'))
    dsts = collections.Counter(d for _, d, _ in plan)
    clash = [d for d, c in dsts.items() if c > 1]
    unmapped = []
    for s, _, _ in plan:
        if s.endswith('.lean'):
            for i in imps(s):
                try:
                    map_mod(i)
                except KeyError as e:
                    unmapped.append((s, str(e)))
    topic = collections.Counter('/'.join(d.split('/')[:4]) for _, d, k in plan if k == 'pde')
    summary = {'files_copied': len(files), 'lean': len(lean), 'md': len(files) - len(lean),
               'pde_modules': len(pde), 'dest_clashes': clash, 'unmapped_imports': unmapped[:20],
               'foundations_topics': dict(sorted(topic.items())), 'out_exists': os.path.exists(OUT)}
    os.makedirs(S, exist_ok=True)
    with open(os.path.join(S, 'plan.tsv'), 'w') as fh:
        fh.write('\n'.join(f'{k}\t{s}\t{d}' for s, d, k in plan))
    print(json.dumps(summary, indent=1, ensure_ascii=False))
    if mode not in ('apply', 'add'):
        return
    assert not clash and not unmapped, 'refusing'
    assert mode == 'add' or not os.path.exists(OUT), 'refusing to apply over an existing tree'

    def render(s):
        if not s.endswith('.lean'):
            return open(s, 'rb').read()
        out = []
        for l in open(s, errors='strict').read().split('\n'):
            m = re.match(r'import\s+(\S+)\s*$', l)
            out.append('import ' + map_mod(m.group(1)) if m else l)
        return '\n'.join(out).encode()
    if mode == 'add':
        new, same, differ = [], 0, []
        for s, d, k in plan:
            if os.path.exists(d):
                if open(d, 'rb').read() == render(s): same += 1
                else: differ.append(d)
            else:
                new.append((s, d))
        print('existing identical:', same, 'existing different:', len(differ), differ[:5], 'new:', len(new))
        assert not differ, 'existing files differ from their sources; refusing'
        for s, d in new:
            os.makedirs(os.path.dirname(d), exist_ok=True)
            open(d, 'wb').write(render(s))
        open(os.path.join(S, 'added.txt'), 'w').write('\n'.join(d for _, d in new))
        return
    for s, d, k in plan:
        os.makedirs(os.path.dirname(d), exist_ok=True)
        if not s.endswith('.lean'):
            shutil.copy2(s, d)
            continue
        out = []
        for l in open(s, errors='strict').read().split('\n'):
            m = re.match(r'import\s+(\S+)\s*$', l)
            out.append('import ' + map_mod(m.group(1)) if m else l)
        open(d, 'w').write('\n'.join(out))
    print('applied:', len(plan), 'files written under', OUT)


main(sys.argv[1] if len(sys.argv) > 1 else 'dry')
