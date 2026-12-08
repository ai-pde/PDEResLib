"""Phase 2.1 renames for AMSY-Hk main code (Supplementary untouched).
usage: rename.py dry|apply"""
import os, re, sys, collections
ROOT = os.path.expanduser('~/pde_ai/PDEResLib')
BASE = f'{ROOT}/KineticTheory/Boltzmann/Papers/AMSY-Hk'
DN = f'{ROOT}/KineticTheory/Design-Note/AMSY-Hk'
mode = sys.argv[1]

decl_short = set(); supp_short = set()
for l in open(f'{DN}/refactor-baseline/decls-2026-12-05.tsv', encoding='utf8'):
    p = l.rstrip('\n').split('\t')
    if p[0] == 'MODULE': continue
    m, n = p[0], p[3]
    (supp_short if 'Supplementary' in m else decl_short).update(n.split('.'))

SUB = [
    ('adjointTimeTestJet', 'adjointTimeTest'),
    ('realViscousJetToEnergyPhase', 'realViscousToEnergyPhase'),
    ('interpolatedJetWeight', 'interpolatedDerivativeWeight'),
    ('spatialCollisionJetModes', 'spatialCollisionModes'),
    ('WeightedJet', 'PhaseSobolev'),
    ('weightedJet', 'phaseSobolev'),
    ('PhaseJet', 'PhaseDerivativeProduct'),
    ('SameTopCoeffs', 'SameFunction'),
    ('sameTopCoeffs', 'sameFunction'),
    ('jetCoeff', 'derivativeCoeff'),
    ('jetEnergy', 'phaseSobolevEnergy'),
]
SPECIAL = {'RJet': 'RealPhaseSobolev', 'exists_real_viscous_jet_adjoint_riesz': 'exists_real_viscous_energy_riesz'}

def seg_new(seg):
    if seg in SPECIAL: return SPECIAL[seg]
    s = seg
    for a, b in SUB: s = s.replace(a, b)
    parts = s.split('_')
    if len(parts) > 1 or s in ('component',):
        parts = ['derivative' if x == 'component' else x for x in parts]
        parts = [x for x in parts if x != 'jet']
        s = '_'.join(parts)
    return s

IDENT = re.compile(r"[^\W\d][\w'!?₀-₉]*")

def renamable(seg, new):
    if new == seg: return False
    if seg == 'component': return True
    if seg in SPECIAL: return True
    return seg in decl_short

def tr_code(text, log):
    def f(m):
        seg = m.group(0); new = seg_new(seg)
        if renamable(seg, new):
            log[(seg, new)] += 1; return new
        return seg
    return IDENT.sub(f, text)

PROSE = [
    (r'weighted Sobolev jet space', 'phase Sobolev space'),
    (r'weighted jet space', 'phase Sobolev space'),
    (r'Sobolev jet', 'phase Sobolev field'),
    (r'jet spaces', 'phase Sobolev spaces'),
    (r'jet space', 'phase Sobolev space'),
    (r'weighted jets', 'phase Sobolev fields'),
    (r'weighted jet', 'phase Sobolev field'),
    (r'Hilbert jets', 'phase Sobolev fields'),
    (r'Hilbert jet', 'phase Sobolev field'),
    (r'\bjets\b', 'phase Sobolev fields'),
    (r'\bjet\b', 'phase Sobolev field'),
    (r'\bJets\b', 'Phase Sobolev fields'),
    (r'\bJet\b', 'Phase Sobolev field'),
]

def tr_prose(text, log):
    out = []
    for i, piece in enumerate(re.split(r'(`[^`\n]*`)', text)):
        if i % 2:
            out.append(tr_code(piece, log))
        else:
            for a, b in PROSE: piece = re.sub(a, b, piece)
            out.append(piece)
    return ''.join(out)

def transform(src, log):
    out = []; i = 0; n = len(src); code = []
    def flush():
        if code:
            out.append(tr_code(''.join(code), log)); code.clear()
    while i < n:
        if src.startswith('--', i):
            j = src.find('\n', i); j = n if j < 0 else j
            flush(); out.append(tr_prose(src[i:j], log)); i = j
        elif src.startswith('/-', i):
            depth = 0; j = i
            while j < n:
                if src.startswith('/-', j): depth += 1; j += 2
                elif src.startswith('-/', j):
                    depth -= 1; j += 2
                    if depth == 0: break
                else: j += 1
            flush(); out.append(tr_prose(src[i:j], log)); i = j
        elif src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == '\\' else 1
            flush(); out.append(src[i:j + 1]); i = j + 1
        else:
            code.append(src[i]); i += 1
    flush()
    return ''.join(out)

FILE_RENAMES = {
    'Spaces/RealJet.lean': 'Spaces/RealPhaseSobolev.lean',
    'Spaces/JetEmbedding.lean': 'Spaces/PhaseSobolevEmbedding.lean',
    'Spaces/JetProduct.lean': 'Spaces/PhaseSobolevProduct.lean',
    'Energy/JetEnergy.lean': 'Energy/PhaseSobolevEnergy.lean',
    'UpperBounds/SpatialCollisionJetExtension.lean': 'UpperBounds/SpatialCollisionExtension.lean',
}
MOD = 'PDEResLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».'
def modname(p): return MOD + p[:-5].replace('/', '.')
MOD_RENAMES = {modname(a): modname(b) for a, b in FILE_RENAMES.items()}

files = []
for r, d, fs in os.walk(BASE):
    if 'Supplementary' in r: continue
    files += [os.path.join(r, f) for f in fs if f.endswith('.lean')]

log = collections.Counter(); changed = 0
for p in files:
    src = open(p, encoding='utf8').read()
    new = src
    imports, sep, body = new.partition('\n\n')
    for a, b in MOD_RENAMES.items(): imports = imports.replace(a, b)
    new = imports + sep + body
    new = new.replace('local notation "GJet[" s "," m "," k "]" => WeightedJet s m k\n', '')
    new = re.sub(r'GJet\[([^,\]]+),\s*([^,\]]+),\s*([^\]]+)\]', r'(WeightedJet \1 \2 \3)', new)
    # import lines are not transformed by identifier rules
    head, sep2, rest = new.partition('\n\n')
    new = head + sep2 + transform(rest, log)
    if new != src:
        changed += 1
        if mode == 'apply':
            open(p, 'w', encoding='utf8').write(new)

news = collections.defaultdict(set)
for (a, b) in log: news[b].add(a)
coll = [(b, sorted(a)) for b, a in news.items() if (b in decl_short and b not in a) or len(a) > 1]
print('renamed tokens', len(log), 'files changed', changed)
print('COLLISIONS', coll)
supp_hit = sorted(a for (a, b) in log if a in supp_short)
print('names also used in Supplementary:', len(supp_hit))
for (a, b), c in sorted(log.items(), key=lambda x: -x[1]): print(f'{c}\t{a} -> {b}')

if mode == 'apply':
    for a, b in FILE_RENAMES.items(): os.rename(f'{BASE}/{a}', f'{BASE}/{b}')
    allf = f'{ROOT}/KineticTheory/All.lean'
    s = open(allf, encoding='utf8').read()
    for a, b in MOD_RENAMES.items(): s = s.replace(a, b)
    open(allf, 'w', encoding='utf8').write(s)
