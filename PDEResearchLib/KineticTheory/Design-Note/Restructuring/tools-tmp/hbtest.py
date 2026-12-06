import sys,subprocess,re,shutil,os
root='/Users/weiran/pde_ai'
# args: file:line pairs; removes the 'set_option maxHeartbeats N in' line at that line, compiles, reverts on failure
for arg in sys.argv[1:]:
    f,ln=arg.rsplit(':',1); ln=int(ln); p=os.path.join(root,'PDEResLib',f)
    L=open(p).read().split('\n')
    assert re.match(r'\s*set_option maxHeartbeats \d+ in\s*$',L[ln-1]),(f,L[ln-1])
    bak=p+'.hbbak'; shutil.copy(p,bak)
    del L[ln-1]; open(p,'w').write('\n'.join(L))
    r=subprocess.run(['lake','env','lean',p],cwd=root,capture_output=True,text=True,timeout=1800)
    errs=[l for l in (r.stdout+r.stderr).split('\n') if 'error' in l]
    if errs:
        shutil.move(bak,p); print('NEEDS WORK',f,ln,errs[0][:160],flush=True)
    else:
        os.remove(bak); print('STALE, removed',f,ln,flush=True)
