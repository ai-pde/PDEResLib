"""Remove declarations of main AMSY-Hk that the main theorems do not use.
Input: a fresh closure file (decls tsv: module, first line, last line, name, used).
A declaration block is removed only if
  - no constant of the block is used by the closure,
  - it is not an instance, structure, inductive or class, and
  - none of its names (last component, or full) appears textually in any other main or
    Supplementary file, or elsewhere in its own file outside the block.
Preceding `set_option ... in` lines and a doc comment directly above are removed with it.
usage: deadcode.py <decls.tsv> dry|apply"""
import os, re, sys, collections
REPO = os.path.expanduser('~/pde_ai')
BASE = f'{REPO}/PDEResLib/KineticTheory/Boltzmann/Papers/AMSY-Hk'
PREF = 'PDEResLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».'
tsv, mode = sys.argv[1], sys.argv[2]
GEN = re.compile(r"(\.match_\d+|\._proof_\d+|\.proof_\d+|\.eq_\d+|\.eq_def|_sunfold|\._unfold|\.inj|\.injEq|"
                 r"\.sizeOf_spec|\.noConfusion|\.rec|\.recOn|\.casesOn|\.below|\.brecOn|\.binductionOn|"
                 r"\.ibelow|\._cstage|\._closed|\._aux|\.ext_iff|\._simp_|\._private|\.congr_simp|_def$|"
                 r"\.mk$|\._unsafe_rec|\.elim)")
blocks = collections.defaultdict(dict)
for l in open(tsv, encoding='utf8'):
    p = l.rstrip('\n').split('\t')
    if p[0] == 'MODULE' or 'Supplementary' in p[0]: continue
    m, a, b, n, u = p[0], int(p[1]), int(p[2]), p[3], int(p[4])
    if a == 0: continue
    blk = blocks[m].setdefault(a, {'a': a, 'b': b, 'names': [], 'used': 0})
    blk['b'] = max(blk['b'], b); blk['names'].append(n); blk['used'] |= u

texts = {}
for r, d, fs in os.walk(BASE):
    for f in fs:
        if f.endswith('.lean'):
            p = os.path.join(r, f); texts[p] = open(p, encoding='utf8').read()
TOK = re.compile(r"[^\W\d][\w'!?₀-₉.]*")
alltok = collections.Counter()
filetok = {}
for p, s in texts.items():
    c = collections.Counter(TOK.findall(s)); filetok[p] = c
    for t in c: alltok[t] += c[t]

def short_forms(n):
    parts = n.split('.')
    forms = {parts[-1]}
    if len(parts) >= 2: forms.add('.'.join(parts[-2:]))
    return forms

removed = collections.defaultdict(list); total = 0; kept_textual = 0
for m, bl in blocks.items():
    path = f'{BASE}/{m[len(PREF):].replace(".", "/")}.lean'
    if path not in texts: continue
    lines = texts[path].split('\n')
    for a, blk in bl.items():
        if blk['used']: continue
        main = [n for n in blk['names'] if not GEN.search(n)]
        if not main: continue
        head = '\n'.join(lines[a - 1:blk['b']])
        # whitelist: only plain theorems, lemmas and defs
        nocom = re.sub(r"/-.*?-/", "", head, flags=re.S)
        first = next((l for l in nocom.split('\n')
                      if l.strip() and not l.lstrip().startswith(('--', '@[', 'set_option'))), '')
        if not re.match(r"^(?:(?:private|protected|noncomputable) )*(theorem|lemma|def) ", first) \
                or re.search(r"\binstance\b", head.split(':=')[0]):
            continue
        # lemmas that tactics find through an attribute may be used without being named
        pre = '\n'.join(lines[max(0, a - 4):a - 1])
        if re.search(r"@\[[^\]]*\b(simp|fun_prop|measurability|continuity|aesop|ext|norm_cast|push_cast|"
                     r"gcongr|bound|positivity|to_additive|reducible|instance)\b", head + '\n' + pre):
            continue
        # textual references outside the block
        blocktok = collections.Counter(TOK.findall(head))
        refs = 0
        for n in main:
            for form in short_forms(n):
                refs += alltok[form] - blocktok[form]
                # dotted uses like `.foo` or `x.foo`
                refs += sum(c for t, c in alltok.items() if t.endswith('.' + form.split('.')[-1])
                            and t != form) - sum(c for t, c in blocktok.items()
                                                 if t.endswith('.' + form.split('.')[-1]) and t != form)
        if refs > 0:
            kept_textual += 1; continue
        removed[path].append((a, blk['b'], main[0]))
        total += blk['b'] - a + 1

print('blocks to remove', sum(len(v) for v in removed.values()), 'lines', total,
      'kept (textual refs)', kept_textual)
if mode == 'apply':
    for path, rs in removed.items():
        lines = texts[path].split('\n')
        drop = set()
        for a, b, n in rs:
            s = a - 1
            # include doc comment directly above and set_option ... in lines
            while s - 1 >= 0 and re.match(r"^set_option .* in$", lines[s - 1]): s -= 1
            if s - 1 >= 0 and lines[s - 1].rstrip().endswith('-/'):
                j = s - 1
                while j >= 0 and not lines[j].lstrip().startswith('/--'): j -= 1
                if j >= 0 and not any(lines[x].strip() == '' for x in range(j, s)):
                    s = j
                    while s - 1 >= 0 and re.match(r"^set_option .* in$", lines[s - 1]): s -= 1
            for x in range(s, b): drop.add(x)
            # one blank line after
            if b < len(lines) and lines[b].strip() == '' and (s == 0 or lines[s - 1].strip() == ''):
                drop.add(b)
        new = '\n'.join(l for i, l in enumerate(lines) if i not in drop)
        open(path, 'w', encoding='utf8').write(new)
    with open(os.path.expanduser('~/deadcode_removed.tsv'), 'a', encoding='utf8') as h:
        for path, rs in removed.items():
            for a, b, n in rs:
                h.write(f'{os.path.relpath(path, BASE)}\t{a}\t{b}\t{n}\n')
if mode == 'dry':
    with open(os.path.expanduser('~/deadcode_dry.tsv'), 'w', encoding='utf8') as h:
        for path, rs in removed.items():
            for a, b, n in rs:
                h.write(f'{os.path.relpath(path, BASE)}\t{a}\t{b}\t{n}\n')
