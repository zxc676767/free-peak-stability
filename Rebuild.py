"""Lean 4.19.0 recompilation of the source DAG in a new empty directory.

python Rebuild.py SOURCE OUTPUT LEAN_BIN MATHLIB [JOBS]
The two toolchain paths refer to Lean's bin and the checked-out, prebuilt
mathlib dependency. Only pinned third-party libraries are used. No lake
build cache or existing object file of the project is on the search path.
"""
from pathlib import Path
import concurrent.futures as cf
import subprocess, time, json, os, sys, graphlib, hashlib, re, tomllib
from datetime import datetime, timezone

def now():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")
def read(p):
    return p.read_text("utf-8-sig")
def write(p,s):
    p.write_text(s,encoding="utf-8",newline="\n")
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

src,root,binpath,mathlib=map(lambda t:Path(t).resolve(),sys.argv[1:5])
jobs=int(sys.argv[5]) if len(sys.argv)>5 else 6
lean=binpath/('lean.exe' if os.name=='nt' else 'lean')
pinned=json.loads(read(src/'lake-manifest.json'))['packages']
def run_git(p,*args):
    return subprocess.check_output(['git','-C',str(p),*args],text=True,stderr=subprocess.STDOUT).strip()
lib=[]
for pkg in pinned:
    p=mathlib if pkg['name']=='mathlib' else mathlib/'.lake/packages'/pkg['name']
    rev=run_git(p,'rev-parse','HEAD')
    if rev!=pkg['rev']:raise ValueError('Unexpected '+pkg['name']+' revision: '+rev)
    dep=p/'.lake/build/lib/lean'
    if dep.exists():lib.append(dep)
obj=root/'objects'
logs=root/'checks'
env={k:v for k,v in os.environ.items() if not k.upper().startswith(('LEAN','LAKE','ELAN'))}
env['LEAN_PATH']=os.pathsep.join(str(p) for p in [obj]+lib)
env['PATH']=str(binpath)+os.pathsep+env['PATH']
env['LEAN_NUM_THREADS']='1'
version=subprocess.check_output([str(lean),'--version'],env=env,text=True).strip()
if '4.19.0' not in version:raise RuntimeError(version)
roots=tomllib.loads(read(src/'lakefile.toml'))['lean_lib'][0]['roots']
allmods=set(roots)
if len(roots)!=len(allmods):raise RuntimeError('duplicate roots')
imports={m:re.findall(r'^import\s+([\w.]+)',read(src/(m+'.lean')),re.M) for m in roots}
deps={m:set(d)&allmods for m,d in imports.items()}
for d in lib:
    for file in d.glob('*.olean'):
        if file.stem in allmods:raise ValueError('shadowed '+file.name)
for m,dd in imports.items():
    for k in set(dd)-allmods:
        if not k.startswith(('Mathlib.','Lean.')):raise ValueError((m,k))
        if not any((d/(k.replace('.','/')+'.olean')).exists() for d in lib+[binpath.parent/'lib/lean']): raise ValueError('missing dependency '+k)
if list(src.rglob('*.olean')):raise RuntimeError('Source contains .olean')
nexts={m:set() for m in roots}
for m,dd in deps.items():
    for d in dd:nexts[d].add(m)
height={}
for m in reversed(list(graphlib.TopologicalSorter(deps).static_order())):
    height[m]=1+max([height[k] for k in nexts[m]]+[0])
if __name__=='__main__':
    obj.mkdir(parents=True,exist_ok=False)
    logs.mkdir(exist_ok=False)
    start=time.monotonic()
    write(root/'config.json',json.dumps({'started':now(),'version':version,'pinned':{p['name']:p['rev'] for p in pinned},'modules':len(roots),'project_cache':False},indent=2))
    print(version,len(roots),'modules',jobs,'jobs',flush=True)
    def build(m):
        t=time.monotonic()
        dt=now()
        file=src/(m+'.lean')
        result=obj/(m+'.olean')
        if result.exists() or not all((obj/(k+'.olean')).is_file() for k in deps[m]):raise RuntimeError(m)
        job=subprocess.run([str(lean),'-j1','-o',str(result),file.name],cwd=src,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        s=job.stdout.decode('utf8','replace').replace('\r','')
        if s:write(logs/(m+'.out'),s)
        ok=job.returncode==0 and result.is_file() and not re.search('error:|PANIC|sorryAx',s)
        return dict(module=m,started=dt,finished=now(),seconds=round(time.monotonic()-t,2),source=sha(file),object=sha(result) if ok else None,exit=job.returncode,warnings=s.count('warning:'),ok=ok)
    ts=graphlib.TopologicalSorter(deps);ts.prepare()
    pending=set();running={};done={};bad=[]
    with cf.ThreadPoolExecutor(max_workers=16) as pool, (root/'events.jsonl').open('w',encoding='utf8',newline='\n') as log:
        while ts.is_active():
            pending.update(ts.get_ready())
            if (root/'jobs.txt').exists():jobs=min(16,max(1,int(read(root/'jobs.txt').strip() or jobs)))
            for m in sorted(pending,key=lambda m:(-height[m],-len(nexts[m]),m))[:max(0,jobs-len(running))]:
                pending.remove(m)
                running[pool.submit(build,m)]=m
            if not running:break
            for fu in cf.wait(running,return_when=cf.FIRST_COMPLETED).done:
                m=running.pop(fu)
                r=fu.result()
                done[m]=r
                log.write(json.dumps(r,ensure_ascii=True)+'\n');log.flush()
                if r['ok']:ts.done(m)
                else:bad.append(m)
                if not r['ok'] or r['warnings'] or len(done) in (1,5,10,20) or len(done)%100==0:
                    print(len(done),m,r['exit'],r['seconds'],r['warnings'],round(time.monotonic()-start),flush=True)
        if bad or len(done)!=len(roots):raise RuntimeError((len(done),bad))
    print('Build complete',len(done),'in',round(time.monotonic()-start),'s',now(),flush=True)
