"""Phase 2.2: replace the 12-hypothesis kernel block by (hK : AMSYKernel K s γ).
usage: bundle.py dry|apply"""
import os, re, sys, collections
BASE = os.path.expanduser('~/pde_ai/PDEResLib/KineticTheory/Boltzmann/Papers/AMSY-Hk')
mode = sys.argv[1]
FORCE_FILE = os.environ.get('FORCE_FILE', '')
FORCE = False
KMOD = 'PDEResLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».Preliminaries.Kernel'

W = r"[^\W\d][\w'₀-₉]*"
PI = r"\((?:Real\.pi|π) / 2\)"
COS = r"\((?:Real\.)?cos θ\)"
PATS = {
    'tail': rf"^(?:NonCutoff.)?HasAngularTailBound K s ({W})$",
    'fwd': r"^(?:NonCutoff.)?IsForwardSupported K$",
    'meas': r"^Measurable K\.kin$",
    'kin': r"^∀ r ≥ 0, K\.kin r = r \^ γ$",
    's0': r"^0 < s$", 's1': r"^s < 1$", 'g0': r"^0 < γ$", 'g1': r"^γ ≤ 1$",
    'a': rf"^({W}) ∈ (?:Set\.)?Ioc 0 {PI}$",
    'pos': rf"^0 < ({W})$",
    'ang': rf"^∀ θ ∈ (?:Set\.)?Ioc 0 ({W}), ({W}) \* θ \^ \(-2 - 2 \* s\) ≤ K\.ang {COS} ∧ "
           rf"K\.ang {COS} ≤ ({W}) \* θ \^ \(-2 - 2 \* s\)$",
}
TOK = re.compile(r"[^\W\d][\w'!?₀-₉]*")
DECL = re.compile(r"^[ \t]*(?:@\[[^\]]*\]\s*)?(?:private |protected )?(?:theorem|lemma) ", re.M)


def proof_start(chunk, frm):
    depth = 0
    for i in range(frm, len(chunk)):
        ch = chunk[i]
        if ch in '([{⟨': depth += 1
        elif ch in ')]}⟩': depth -= 1
        elif depth == 0 and chunk.startswith(':=', i):
            line = chunk[chunk.rfind('\n', 0, i) + 1:i]
            if re.search(r"\b(let|have)\b", line): continue
            return i
    return None


def binders(header):
    out = []; i = 0; n = len(header)
    while i < n:
        c = header[i]
        if c in '({[⦃':
            close = {'(': ')', '{': '}', '[': ']', '⦃': '⦄'}[c]
            depth = 0; j = i
            while j < n:
                if header[j] == c: depth += 1
                elif header[j] == close: depth -= 1
                if depth == 0: break
                j += 1
            if c == '(':
                m = re.match(rf"^\s*({W})\s*:\s*(.*)$", header[i + 1:j], re.S)
                if m: out.append((i, j + 1, m.group(1), ' '.join(m.group(2).split())))
            i = j + 1
        else:
            i += 1
    return out


def do_decl(chunk, fname, log):
    global FORCE
    FORCE = bool(FORCE_FILE) and fname.endswith(FORCE_FILE)
    hend = proof_start(chunk, 0)
    if hend is None: return chunk
    header, body = chunk[:hend], chunk[hend:]
    bs = binders(header)
    found = {}; pos_list = []
    for b in bs:
        for key, pat in PATS.items():
            mm = re.match(pat, b[3])
            if mm:
                if key == 'pos': pos_list.append((b, mm.group(1)))
                elif key not in found: found[key] = (b, mm)
    need = ['tail', 'fwd', 'meas', 'kin', 's0', 's1', 'g0', 'g1', 'a', 'ang']
    if not all(k in found for k in need): return chunk
    angm = found['ang'][1]; av, cv, Cv = angm.group(1), angm.group(2), angm.group(3)
    if found['a'][1].group(1) != av: return chunk
    pc = [b for b, v in pos_list if v == cv]; pC = [b for b, v in pos_list if v == Cv]
    if not pc or not pC: return chunk
    Bv = found['tail'][1].group(1)
    used = [found[k][0] for k in need] + [pc[0], pC[0]]
    names = {k: found[k][0][2] for k in need}
    names['c'] = pc[0][2]; names['C'] = pC[0][2]
    used_sorted = sorted(used, key=lambda b: b[0])
    pieces = []; last = 0
    for idx, b in enumerate(used_sorted):
        seg = header[last:b[0]]
        if idx > 0:
            seg = seg.rstrip(' \t\n')
        pieces.append(seg)
        if idx == 0: pieces.append('(hK : AMSYKernel K s γ)')
        last = b[1]
    rest = header[last:]
    pieces.append(rest)
    nh = ''.join(pieces)
    for v in (Bv, av, cv, Cv):
        others = re.sub(r"\{[^}]*\}", "", nh)
        if v in TOK.findall(others) and not FORCE: return chunk
        def drop(mb):
            vars_, typ = mb.group(1).split(':', 1)
            vs = [x for x in vars_.split() if x != v]
            return '{' + ' '.join(vs) + ' :' + typ + '}' if vs else ''
        nh = re.sub(r"\{([^{}:]*(?<![\w'₀-₉])" + re.escape(v) + r"(?![\w'₀-₉])[^{}:]*:[^{}]*)\}",
                    drop, nh, count=1)
    nh = re.sub(r"[ \t]+\n", "\n", nh)
    nh = re.sub(r"\n[ \t]*\n", "\n", nh)
    nh = re.sub(r"\} +\(", "} (", nh)
    nh = re.sub(r"(?<=[^\s])  +\{", " {", nh)
    # statement uses of the bundled hypotheses become projections
    proj = {names['fwd']: 'hK.forward', names['meas']: 'hK.measurable_kin',
            names['kin']: 'hK.kin_eq', names['s0']: 'hK.s_pos', names['s1']: 'hK.s_lt_one',
            names['g0']: 'hK.γ_pos', names['g1']: 'hK.γ_le_one'}
    hb = nh.index('(hK : AMSYKernel K s γ)') + len('(hK : AMSYKernel K s γ)')
    for v in (names['tail'], names['a'], names['c'], names['C'], names['ang']):
        if v in TOK.findall(nh[hb:]): return chunk
    tailpart = TOK.sub(lambda t: proj.get(t.group(0), t.group(0)), nh[hb:])
    nh = nh[:hb] + tailpart
    the12 = [names[k] for k in ['tail', 'fwd', 'meas', 'kin', 's0', 's1', 'g0', 'g1', 'a', 'c', 'C', 'ang']]
    setn = set(the12)
    toks = list(TOK.finditer(body))
    repl = []; i = 0
    while i + 12 <= len(toks):
        win = toks[i:i + 12]
        between = [body[win[j].end():win[j + 1].start()] for j in range(11)]
        if {t.group(0) for t in win} == setn and all(x.strip() == '' for x in between):
            repl.append((win[0].start(), win[-1].end())); log['calls'] += 1; i += 12
        else:
            i += 1
    PH = '\x00B\x00'
    nb = body
    for a_, b_ in reversed(repl): nb = nb[:a_] + PH + nb[b_:]
    tailname = names['tail']
    if tailname == 'hK':
        nb = TOK.sub(lambda t: 'hKt' if t.group(0) == 'hK' else t.group(0), nb); tailname = 'hKt'
    nb = nb.replace(PH, 'hK')
    pat = (f"⟨⟨{Bv}, {tailname}⟩, {names['fwd']}, {names['meas']}, {names['kin']}, "
           f"{names['s0']}, {names['s1']}, {names['g0']}, {names['g1']}, "
           f"⟨{av}, {cv}, {Cv}, {names['a']}, {names['c']}, {names['C']}, {names['ang']}⟩⟩")
    usedb = set(TOK.findall(nb[2:]))
    pat = TOK.sub(lambda t: t.group(0) if t.group(0) in usedb else '_', pat)
    if re.search(r"[^\W\d_]", pat):
        destr = f"obtain {pat} := id hK"
        mb = re.match(r":=\s*by[ \t]*\n([ \t]*)", nb)
        mb2 = re.match(r":=\s*by[ \t]+", nb)
        if mb:
            nb = nb[:mb.end()] + destr + '\n' + mb.group(1) + nb[mb.end():]
        elif mb2:
            nb = ':= by\n  ' + destr + '\n  ' + nb[mb2.end():]
        else:
            log['termmode'] += 1
            mt = re.match(r":=[ \t]*\n?[ \t]*", nb)
            rest = nb[mt.end():]
            k = len(rest.rstrip())
            nb = ':= by\n  ' + destr + '\n  exact ' + rest[:k].replace('\n', '\n  ') + rest[k:]
    log['bundled'] += 1
    log['files'] = log.get('files', set()) | {fname}
    return nh + nb


files = []
for r, d, fs in os.walk(BASE):
    if 'Supplementary' in r: continue
    fs = [x for x in fs if x != 'LowerProfile.lean']
    files += [os.path.join(r, f) for f in fs if f.endswith('.lean')]
log = collections.Counter()
for p in files:
    src = open(p, encoding='utf8').read()
    starts = [m.start() for m in DECL.finditer(src)] + [len(src)]
    out = [src[:starts[0]]]
    for k in range(len(starts) - 1):
        out.append(do_decl(src[starts[k]:starts[k + 1]], os.path.relpath(p, BASE), log))
    new = ''.join(out)
    if new != src:
        if KMOD not in new:
            lines = new.split('\n'); k = 0
            while k < len(lines) and lines[k].startswith('import '): k += 1
            lines.insert(k, 'import ' + KMOD); new = '\n'.join(lines)
        if mode == 'apply': open(p, 'w', encoding='utf8').write(new)
print({k: v for k, v in log.items() if k != 'files'})
print(sorted(log.get('files', [])))
