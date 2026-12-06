import os,re,sys,json
root='/Users/weiran/pde_ai/PDEResLib'
def mod(rel): return 'PDEResLib.'+rel[:-5].replace('/','.')
def run(mapping,mapfile,title):
    for a,b in mapping.items():
        assert os.path.exists(os.path.join(root,a)),a
        assert not os.path.exists(os.path.join(root,b)),b
    mm={mod(a):mod(b) for a,b in mapping.items()}
    pat=re.compile(r'^(import\s+)(\S+)',re.M)
    changed=0
    for dp,dn,fs in os.walk(root):
        if '.build' in dp or '.lake' in dp: continue
        for f in fs:
            if not f.endswith('.lean'): continue
            p=os.path.join(dp,f); s=open(p).read()
            s2=pat.sub(lambda m: m.group(1)+mm.get(m.group(2),m.group(2)),s)
            if s2!=s: open(p,'w').write(s2); changed+=1
    for a,b in mapping.items():
        os.makedirs(os.path.dirname(os.path.join(root,b)),exist_ok=True)
        os.rename(os.path.join(root,a),os.path.join(root,b))
    # notes: rewrite path mentions in .md files
    md=0
    for dp,dn,fs in os.walk(root):
        if '.build' in dp: continue
        for f in fs:
            if f.endswith('.md'):
                p=os.path.join(dp,f); s=open(p).read(); s2=s
                for a,b in mapping.items(): s2=s2.replace(a,b)
                if s2!=s: open(p,'w').write(s2); md+=1
    L=[f"# {title}","","| Old | New |","|---|---|"]+[f"| `{a}` | `{b}` |" for a,b in sorted(mapping.items())]
    open(mapfile,'w').write('\n'.join(L)+'\n')
    print('moved',len(mapping),'lean files rewritten',changed,'md rewritten',md)
if __name__=='__main__':
    spec=json.load(open(sys.argv[1])); run(spec['map'],spec['mapfile'],spec['title'])
