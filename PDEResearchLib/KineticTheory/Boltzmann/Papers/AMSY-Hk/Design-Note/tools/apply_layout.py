#!/usr/bin/env python3
"""Apply the AMSY-Hk folder layout of REFACTOR-ROADMAP §9.1.

usage: apply_layout.py [--root REPO] [--dry-run] [LAYOUT-PLAN.tsv]

REPO is the directory that contains `PDEResearchLib/` (default: found from this script's location).
The plan has the columns `old path`, `new path`, `reason`, relative to the AMSY-Hk folder;
`new path` = `delete` marks a re-export stub, whose importers are repointed to the stub's own
imports.  The script

* moves the files (plain moves, no git), creating folders and removing emptied ones;
* rewrites every `import` of a moved or deleted module in all of `PDEResearchLib/` except
  `AMSY-Hk/Supplementary/` (whose broken imports are only listed) and `Design-Note/`;
* updates the `file` column of `AMSY-Hk/LOCAL-STATEMENTS.tsv` and module names or paths in
  `Design-Note/AMSY-Hk/tools/`.

It is idempotent: a second run finds nothing to do.
"""
import argparse, os, re, shutil, sys

PREF = 'PDEResearchLib.KineticTheory.Boltzmann.Papers.«AMSY-Hk».'
SUB = 'PDEResearchLib/KineticTheory/Boltzmann/Papers/AMSY-Hk'


def mod(rel):
    return PREF + rel[:-5].replace('/', '.')


def header(lines):
    """Return (start, end, modules) of the import block: lines `start:end` hold the `import`
    statements (a module may sit on the indented line after a bare `import`), after an optional
    leading block comment and blank lines."""
    k = 0
    if lines and lines[0].startswith('/-'):
        while k < len(lines) and '-/' not in lines[k]:
            k += 1
        k += 1
    while k < len(lines) and lines[k].strip() == '':
        k += 1
    start, end, mods, j = k, k, [], k
    while j < len(lines):
        t = lines[j].split()
        if t[:1] == ['import']:
            if len(t) == 1 and j + 1 < len(lines) and lines[j + 1].startswith(' '):
                mods.append(lines[j + 1].split()[0])
                j += 2
            else:
                mods += t[1:]
                j += 1
            end = j
        elif not t:
            j += 1
        else:
            break
    return start, end, mods


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    ap = argparse.ArgumentParser()
    ap.add_argument('plan', nargs='?', default=os.path.join(here, '..', 'LAYOUT-PLAN.tsv'))
    ap.add_argument('--root', default=os.path.normpath(os.path.join(here, *['..'] * (len(SUB.split('/')) + 2))))
    ap.add_argument('--dry-run', action='store_true')
    ap.add_argument('-v', '--verbose', action='store_true', help='list edited files')
    a = ap.parse_args()
    root = os.path.abspath(a.root)
    base = os.path.join(root, SUB)
    if not os.path.isdir(base):
        sys.exit(f'no AMSY-Hk folder under {root}')
    rows = []
    for i, line in enumerate(open(a.plan, encoding='utf8')):
        p = line.rstrip('\n').split('\t')
        if i == 0 or len(p) < 2 or not p[0]:
            continue
        rows.append((p[0], p[1], p[2] if len(p) > 2 else ''))
    dry = a.dry_run
    stat = dict(moved=0, already=0, deleted=0, stubgone=0, edited=0, conflicts=[])

    # 1. stubs: target = the stub's own AMSY imports, mapped to their new names
    newpath = {o: n for o, n, _ in rows if n != 'delete'}
    modmap = {mod(o): mod(n) for o, n in newpath.items() if o.endswith('.lean') and o != n}
    # The replacement comes from the plan's reason column (`importers import X.lean instead`),
    # so a second run still knows it after the stub is gone; it is checked against the stub.
    stubmap = {}
    for o, n, why in rows:
        if n != 'delete':
            continue
        m = re.search(r'import (\S+\.lean) instead', why)
        if not m:
            sys.exit(f'no replacement named for stub {o}')
        stubmap[mod(o)] = [mod(m.group(1))]
        p = os.path.join(base, o)
        if os.path.exists(p):
            imps = [l.split()[1] for l in open(p, encoding='utf8') if l.startswith('import ')]
            if [modmap.get(i, i) for i in imps] != stubmap[mod(o)]:
                print(f'warning: stub {o} imports {imps}, plan says {m.group(1)}')
        else:
            stat['stubgone'] += 1

    # 2. moves
    for o, n in newpath.items():
        if o == n:
            continue
        src, dst = os.path.join(base, o), os.path.join(base, n)
        if os.path.exists(src) and not os.path.exists(dst):
            if not dry:
                os.makedirs(os.path.dirname(dst), exist_ok=True)
                shutil.move(src, dst)
            stat['moved'] += 1
        elif os.path.exists(dst) and not os.path.exists(src):
            stat['already'] += 1
        elif os.path.exists(src) and os.path.exists(dst):
            stat['conflicts'].append(o)
        else:
            stat['conflicts'].append(o + ' (missing)')

    # 3. imports everywhere in PDEResearchLib except Supplementary
    supp_broken = {}
    full = dict(modmap)
    for k, v in stubmap.items():
        full[k] = v
    for r, ds, fs in os.walk(os.path.join(root, 'PDEResearchLib')):
        # Design-Note holds backups and snapshots (tmp_backup/, refactor-baseline/): left alone
        ds[:] = [d for d in ds if d not in ('.lake', '.git', 'Design-Note')]
        for f in fs:
            if not f.endswith('.lean'):
                continue
            p = os.path.join(r, f)
            relp = os.path.relpath(p, root)
            lines = open(p, encoding='utf8').read().split('\n')
            own = relp[:-5].replace('/', '.').replace('AMSY-Hk', '«AMSY-Hk»')
            h0, h1, imps = header(lines)
            hits = [m for m in imps if m in full]
            if not hits:
                continue
            if '/AMSY-Hk/Supplementary/' in relp:
                supp_broken[relp] = hits
                continue
            out, seen = [], set()
            for m in imps:
                rep = full.get(m, m)
                for x in (rep if isinstance(rep, list) else [rep]):
                    if x not in seen and x != own:
                        seen.add(x)
                        line = 'import ' + x
                        out += [line] if len(line) <= 100 else ['import', '  ' + x]
            new = '\n'.join(lines[:h0] + out + lines[h1:])
            if not dry:
                open(p, 'w', encoding='utf8').write(new)
            stat['edited'] += 1
            if a.verbose:
                print('  imports rewritten: ' + relp)

    # 4. delete stubs
    for o, n, _ in rows:
        if n == 'delete':
            p = os.path.join(base, o)
            if os.path.exists(p):
                if not dry:
                    os.remove(p)
                stat['deleted'] += 1

    # 5. remove emptied folders
    emptied = []
    if not dry:
        for r, ds, fs in sorted(os.walk(base), key=lambda t: -len(t[0])):
            if r != base and not os.listdir(r):
                os.rmdir(r); emptied.append(os.path.relpath(r, base))

    # 6. LOCAL-STATEMENTS.tsv and Design-Note tools
    texts = 0
    pathmap = {o: n for o, n in newpath.items() if o != n}
    targets = [os.path.join(base, 'LOCAL-STATEMENTS.tsv')]
    tools = os.path.join(root, 'PDEResearchLib/KineticTheory/Boltzmann/Papers/AMSY-Hk/Design-Note/tools')
    if os.path.isdir(tools):
        targets += [os.path.join(tools, f) for f in os.listdir(tools)
                    if f != os.path.basename(__file__) and os.path.isfile(os.path.join(tools, f))]
    word = re.compile(r'(?<![\w/.])([A-Za-z]+(?:/[A-Za-z]+)*\.lean)\b')
    for t in targets:
        if not os.path.exists(t):
            continue
        s = open(t, encoding='utf8').read()
        s2 = word.sub(lambda m: pathmap.get(m.group(1), m.group(1)), s)
        for om, nm in modmap.items():
            s2 = re.sub(re.escape(om) + r'(?![\w.])', nm, s2)
        if s2 != s:
            texts += 1
            if not dry:
                open(t, 'w', encoding='utf8').write(s2)

    print(f"{'DRY RUN: ' if dry else ''}moved {stat['moved']} "
          f"(already in place {stat['already']}), "
          f"stubs deleted {stat['deleted']} (already gone {stat['stubgone']}), "
          f"files with rewritten imports {stat['edited']}, text files updated {texts}, "
          f"folders removed {len(emptied)}")
    if stat['conflicts']:
        print('CONFLICTS (left alone):'); [print('  ' + c) for c in stat['conflicts']]
    if supp_broken:
        print(f'Supplementary files importing moved or deleted modules ({len(supp_broken)}), '
              'left unchanged:')
        for p in sorted(supp_broken):
            print('  ' + p.split('/AMSY-Hk/')[1] + ' : ' +
                  ', '.join(h[len(PREF):] for h in supp_broken[p]))


if __name__ == '__main__':
    main()
