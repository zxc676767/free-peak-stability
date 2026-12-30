"""Run after Rebuild.py (or while it is running). Same arguments.
Create an additional axiom audit for each disjoint kernel replay batch.
Run every non-library Lean source, including the project's original
audits, the replays, the statement and definition inventories and Results.
"""
from Rebuild import *
from collections import defaultdict
generated=root/'generated'
generated.mkdir(exist_ok=True)
public=defaultdict(list)
for file in ('Index','Section7Index','Section73Index','GlobalIndex'):
    for l in read(src/(file+'.tsv')).splitlines()[1:]:
        row=l.split('\t')
        if len(row)==3:
            name,f,_=row
            mod=Path(f).stem
        else:
            mod,_,kind,name=row
            if kind not in ('theorem','lemma'):continue
        public[mod].append(name)
if set(public)-allmods:raise RuntimeError('Index refers to unknown modules')
def batch_members(i):
    s=read(src/f'Replay{i}.lean')
    sub=s.split('let modules : Array Name := #[',1)[1].split(']',1)[0]
    return re.findall(chr(96)+r'(\w+)',sub)
groups={i:batch_members(i) for i in range(1,17)}
if sorted(sum(groups.values(),[]))!=sorted(allmods-{'Planar'}):raise RuntimeError('Incomplete replay partition')
audit=read(src/'GlobalAudit.lean').split('#print axioms')[0]
def array(entries):
    return '#['+', '.join(chr(96)+n for n in entries)+']'
def generate(i,members):
    names=[n for m in members for n in public[m]]
    core=audit[audit.index('import Lean.Util.CollectAxioms'):]
    core=re.sub(r'  let modules : Array Name := #\[.*?\]',lambda _: '  let modules : Array Name := '+array(members),core,flags=re.S)
    core=re.sub(r'  let inventory : Array Name := #\[.*?\]',lambda _: '  let inventory : Array Name := '+array(names),core,flags=re.S)
    body=''.join('import '+m+'\n' for m in members)+core
    if body.count('  let inventory')!=1 or 'CollectAxioms.collect' not in core:raise RuntimeError('Template')
    name=f'FreshBatch{i:02}'
    f=generated/(name+'.lean')
    write(f,body.rstrip()+'\n')
    return name,f
def dependencies(path):
    return set(re.findall(r'^import\s+([\w.]+)',read(path),re.M))&allmods
tasks={}
for i,members in groups.items():
    name,f=generate(i,members)
    tasks[name]=(f,set(members))
    fp=src/f'Replay{i}.lean'
    tasks[fp.stem]=(fp,set(members)|dependencies(fp))
for f in sorted(src.glob('*.lean')):
    if f.stem not in allmods and f.stem not in tasks:
        tasks[f.stem]=(f,dependencies(f))
if len(tasks)+len(allmods)-16!=len(list(src.rglob('*.lean'))):raise RuntimeError('Not all sources scheduled')
def execute(name):
    file=tasks[name][0]
    objpath=obj/(name+'.olean')
    if objpath.exists():raise RuntimeError('Nonempty result path '+name)
    dt=now()
    t=time.monotonic()
    res=subprocess.run([str(lean),'-j1','-o',str(objpath),file.name],cwd=file.parent,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    s=res.stdout.decode('utf8','replace').replace('\r','')
    out=logs/(name+'.out')
    write(out,s)
    good=res.returncode==0 and objpath.exists() and not re.search(r'error:|warning:|PANIC|sorryAx',s)
    if name.startswith('FreshBatch'):
        i=int(name[-2:])
        good=good and 'AUDIT OK | modules '+str(len(groups[i]))+' |' in s and ('Public theorem inventory '+str(sum(len(public[m]) for m in groups[i]))+'\n') in s
    if name.startswith('Replay'):good=good and 'KERNEL REPLAY OK' in s
    return dict(module=name,started=dt,finished=now(),seconds=round(time.monotonic()-t,2),source=sha(file),object=sha(objpath) if good else None,log=sha(out),exit=res.returncode,ok=good)
def completed():
    data=read(root/'events.jsonl')
    return {d['module'] for l in data.splitlines() if l.endswith('}') and (d:=json.loads(l))['ok']}
if __name__=='__main__':
    print('Queued',len(tasks),'checks, grouped by source',list(map(len,groups.values())),flush=True)
    pending=set(tasks)
    running={};done=[]
    report=root/'scan.ndjson'
    if report.exists():raise RuntimeError('Need a new check directory')
    with cf.ThreadPoolExecutor(max_workers=4) as pool, report.open('x',encoding='utf-8',newline='\n') as log:
        while running or pending:
            ready=completed()
            nworkers=4 if 'Planar' in ready else 1
            free=nworkers-len(running)
            if free>0:
                names=[name for name in tasks if name in pending and tasks[name][1]<=ready]
                def priority(key):
                    if key in ('ProofAudit','Section7Audit','Replay2','Replay15'):return -1
                    return 0
                for name in sorted(names,key=priority)[:free]:
                    running[pool.submit(execute,name)]=name
                    pending.remove(name)
            if not running:
                time.sleep(15)
                continue
            for fut in cf.wait(running,timeout=30,return_when=cf.FIRST_COMPLETED).done:
                key=running.pop(fut)
                row=fut.result()
                log.write(json.dumps(row)+'\n');log.flush()
                print(key,row['ok'],row['exit'],row['seconds'],flush=True)
                done.append(row)
    if not all(r['ok'] for r in done):raise RuntimeError('Some checks failed')
    print('Source and replay audits complete',len(done))
