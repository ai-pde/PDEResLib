"""Generate the Sobolev coverage ledger (stage 0 of the unified Sobolev core).

usage: python3 PDEResLib/tools/sobolev_coverage.py        (run from the repository root)

Writes `PDEResLib/tools/sobolev-coverage.tsv` (one row per public declaration) and
`PDEResLib/tools/sobolev-coverage.md` (summary and headline list). Sources: every `.lean` file under
`PDEResLib/Toolkit/FunctionSpaces/Sobolev/`, plus the Sobolev part of the Rev folders
(`Toolkit/RevFoundations/{LpSpaces,WeakDerivatives,Sobolev,ZeroTrace}`,
`Toolkit/RevBasis/{Mollification,Rellich}`), which are not in PDEResLib.

Existing `status` / `new_name` / `note` entries of a previous ledger are kept (matched by source
and full name), so the script can be rerun during the migration.
"""
import collections
import csv
import os
import re

ROOT = os.getcwd()
SOB = 'PDEResLib/Toolkit/FunctionSpaces/Sobolev'
REV = ['Toolkit/RevFoundations/LpSpaces.lean', 'Toolkit/RevFoundations/WeakDerivatives.lean',
       'Toolkit/RevFoundations/Sobolev.lean', 'Toolkit/RevFoundations/ZeroTrace.lean',
       'Toolkit/RevBasis/Mollification.lean', 'Toolkit/RevBasis/Rellich.lean']
OUT_TSV = 'PDEResLib/tools/sobolev-coverage.tsv'
OUT_MD = 'PDEResLib/tools/sobolev-coverage.md'

KINDS = ('theorem', 'lemma', 'def', 'abbrev', 'structure', 'class', 'instance', 'inductive')
MODS = ('private', 'protected', 'noncomputable', 'nonrec', 'partial', 'unsafe', 'scoped')
DECL = re.compile(r'^((?:@\[[^\]]*\]\s*)*)((?:(?:' + '|'.join(MODS) + r')\s+)*)(' +
                  '|'.join(KINDS) + r')\b\s*([^\s:({\[]*)')


def module_doc(text):
    m = re.search(r'/-!(.*?)-/', text, re.S)
    return m.group(1) if m else ''


def signature(lines, i):
    """The declaration from line i up to its `:=` / `where` / first `|` alternative, one line."""
    out = []
    for j in range(i, min(i + 40, len(lines))):
        ln = lines[j]
        cut = None
        for tok in (':=', ' where', '\n  |'):
            k = ln.find(tok)
            if k >= 0 and (cut is None or k < cut):
                cut = k
        if j > i and ln.lstrip().startswith('|'):
            break
        if cut is not None:
            out.append(ln[:cut])
            break
        out.append(ln)
    return re.sub(r'\s+', ' ', ' '.join(out)).strip()


def scan(path, source):
    text = open(path, encoding='utf-8').read()
    lines = text.split('\n')
    doc = module_doc(text)
    ns = []
    rows = []
    in_block_comment = 0
    for i, ln in enumerate(lines):
        s = ln.strip()
        # crude block-comment tracking (module docs and long comments)
        if in_block_comment:
            in_block_comment += s.count('/-') - s.count('-/')
            continue
        if s.startswith('/-'):
            in_block_comment = s.count('/-') - s.count('-/')
            continue
        m = re.match(r'namespace\s+(\S+)', s)
        if m and ln.startswith('namespace'):
            ns.append(m.group(1))
            continue
        m = re.match(r'end\s+(\S+)\s*$', s)
        if m and ln.startswith('end') and ns and ns[-1] == m.group(1):
            ns.pop()
            continue
        m = DECL.match(ln)
        if not m:
            continue
        mods, kind, name = m.group(2), m.group(3), m.group(4)
        if 'private' in mods:
            continue
        if not name or kind == 'instance' and (name.startswith('[') or name == ''):
            name = f'instance@{i + 1}'
        full = '.'.join(ns + [name]) if not name.startswith('_root_.') else name[7:]
        short = name.split('.')[-1]
        if kind in ('theorem', 'lemma'):
            headline = 'Y' if re.search(r"(?<![\w'])" + re.escape(short) + r"(?![\w'])", doc) else 'N'
        else:
            headline = 'def'
        rows.append({'source': source, 'folder': folder_of(path, source), 'file': path,
                     'line': i + 1, 'kind': kind, 'name': full, 'headline': headline,
                     'signature': signature(lines, i)})
    return rows


def folder_of(path, source):
    if source == 'Rev':
        return 'Rev/' + path.split('/')[1]
    rel = path[len(SOB) + 1:]
    return rel.split('/')[0] if '/' in rel else '(top)'


def main():
    rows = []
    for d, _, fs in sorted(os.walk(SOB)):
        for f in sorted(fs):
            if f.endswith('.lean'):
                rows += scan(os.path.join(d, f), 'PDEResLib')
    for p in REV:
        if os.path.exists(p):
            rows += scan(p, 'Rev')
    old = {}
    if os.path.exists(OUT_TSV):
        with open(OUT_TSV, encoding='utf-8') as fh:
            for r in csv.DictReader(fh, delimiter='\t'):
                old[(r['source'], r['name'])] = r
    cols = ['id', 'source', 'folder', 'file', 'line', 'kind', 'name', 'headline', 'status',
            'new_name', 'note', 'signature']
    with open(OUT_TSV, 'w', encoding='utf-8', newline='') as fh:
        w = csv.DictWriter(fh, fieldnames=cols, delimiter='\t', lineterminator='\n')
        w.writeheader()
        for k, r in enumerate(rows, 1):
            o = old.get((r['source'], r['name']), {})
            r.update(id=k, status=o.get('status', 'todo'), new_name=o.get('new_name', ''),
                     note=o.get('note', ''))
            w.writerow(r)
    # summary
    by = collections.OrderedDict()
    for r in rows:
        c = by.setdefault((r['source'], r['folder']), collections.Counter())
        c['files'] += 0
        c[r['headline']] += 1
        c['all'] += 1
    files = collections.Counter((r['source'], r['folder']) for r in
                                {(r['source'], r['folder'], r['file']): r for r in rows}.values())
    md = ['# Sobolev coverage ledger', '',
          'Stage 0 of the unified Sobolev core (design note `meso-sobolev-core-design.pdf`, 2026-11-21).',
          'Generated by `tools/sobolev_coverage.py`; rerun it to refresh (manual `status`, `new_name`',
          'and `note` entries are kept).', '',
          '**Scope rule.** The new core must cover at least everything listed here. An old file is',
          'deleted only when every headline result in it has a counterpart on the new definitions',
          '(same or more general statement) and every helper is ported or shown unneeded; the',
          '`status` column records this (`todo`, `ported`, `generalized`, `unneeded`, `retired-def`).', '',
          '**Columns** of `sobolev-coverage.tsv`: `source` (PDEResLib or Rev), `folder`, `file`,',
          '`line`, `kind`, `name` (full name, namespaces resolved by a simple parser), `headline`',
          '(`Y`: named in its file\'s module docstring, i.e. a result the file advertises; `N`: helper;',
          '`def`: definitions, structures, instances), `status`, `new_name`, `note`, `signature`',
          '(the statement up to `:=`, on one line).', '',
          '## Counts', '',
          '| Source | Folder | Files | Headline theorems | Helper theorems | Definitions etc. | Total |',
          '|---|---|---:|---:|---:|---:|---:|']
    tot = collections.Counter()
    for (src, fol), c in by.items():
        md.append(f"| {src} | {fol} | {files[(src, fol)]} | {c['Y']} | {c['N']} | {c['def']} | {c['all']} |")
        tot['files'] += files[(src, fol)]
        for k in ('Y', 'N', 'def', 'all'):
            tot[k] += c[k]
    md.append(f"| **total** | | **{tot['files']}** | **{tot['Y']}** | **{tot['N']}** | "
              f"**{tot['def']}** | **{tot['all']}** |")
    md += ['', '## Headline theorems by file', '',
           'Names as resolved by the parser; see the TSV for statements.', '']
    cur = None
    for r in rows:
        if r['headline'] != 'Y':
            continue
        if r['file'] != cur:
            cur = r['file']
            md.append(f"\n**{cur}**\n")
        md.append(f"- `{r['name']}`")
    open(OUT_MD, 'w', encoding='utf-8').write('\n'.join(md) + '\n')
    print('rows', len(rows), dict(tot))


main()
