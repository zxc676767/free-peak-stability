"""Check the isolated build and 16 paired audits. Does not invoke Lean.
Run this from a release, or use 'python CheckFresh.py SOURCE RUN' after
Rebuild.py and FreshAudit.py have finished in a new RUN directory.
"""
from pathlib import Path
from datetime import datetime
from collections import defaultdict
from hashlib import sha256
import json, re, sys, tomllib

def require(test, label):
    if not test:
        raise ValueError(label)

def digest(path):
    return sha256(path.read_bytes()).hexdigest()

def read(file):
    return file.read_text(encoding="utf-8-sig")

def label(m):
    if m.startswith("FreshBatch"):return 'axioms-'+m[-2:]
    if m.startswith('Replay'):return 'proof-replay'+m[6:]
    if m in ('ProofAudit','EnvelopeAudit'):
        return 'proof-audit' if m=='ProofAudit' else 'proof-envelope'
    if m in ('Results','Definitions','Statements'):return m.lower()
    match=re.fullmatch(r'(Section73|Section7|Global)(Audit|Statements|Definitions)',m)
    if match:return match[1].lower()+'-'+match[2].lower()
    raise ValueError('Unknown module '+m)

def audit_hash(base, members, names):
    """Reproduce the exact audited imports and index even without object files."""
    body=read(base/'GlobalAudit.lean').partition('#print axioms')[0]
    body=body[body.index('import Lean.Util.CollectAxioms'):]
    for var, values in [('modules',members),('inventory',names)]:
        prefix='  let '+var+' : Array Name := #['
        start=body.index(prefix)+len(prefix)
        end=body.index(']',start)
        body=body[:start]+', '.join(chr(96)+name for name in values)+body[end:]
    text=''.join('import '+m+'\n' for m in members)+body.rstrip()+'\n'
    return sha256(text.encode('utf-8')).hexdigest()

def checker(base, raw=None):
    records=raw if raw else base/'logs/fresh'
    cfg=json.loads(read(records/'config.json'))
    require(not cfg['project_cache'] and '4.19.0' in cfg['version'],'Lean environment')
    pins=json.loads(read(base/'lake-manifest.json'))['packages']
    require(cfg['pinned']=={x['name']:x['rev'] for x in pins},'Dependency revisions')
    mods=tomllib.loads(read(base/'lakefile.toml'))['lean_lib'][0]['roots']
    files={p.stem:p for p in base.glob('*.lean')}
    generated={f'FreshBatch{i:02}' for i in range(1,17)}
    require(set(mods)<=files.keys() and len(set(mods))==len(mods),'Module names')
    require(not generated.intersection(files),'Unexpected audit input')
    done={}
    for path,group in [('events.jsonl',set(mods)),('scan.ndjson',(set(files)-set(mods))|generated)]:
        rows=[json.loads(x) for x in read(records/path).splitlines()]
        require(sorted(r['module'] for r in rows)==sorted(group),path+' coverage')
        for r in rows:
            m=r['module']
            require(r['ok'] and r['exit']==0 and r.get('warnings',0)==0 and
                    re.fullmatch('[a-f0-9]{64}',r['object']),m+' build')
            require(datetime.fromisoformat(cfg['started'])<=datetime.fromisoformat(r['started'])<=datetime.fromisoformat(r['finished']),m+' times')
            if m in files:
                require(digest(files[m])==r['source'],m+' source')
            if raw:
                require(digest(raw/'objects'/(m+'.olean'))==r['object'],m+' output')
                if m in generated:require(digest(raw/'generated'/(m+'.lean'))==r['source'],m+' audit input')
            if 'log' in r:
                log=(raw/'checks'/(m+'.out')) if raw else (base/'logs'/(label(m)+'.log'))
                require(digest(log)==r['log'],m+' log mismatch')
                r['_text']=read(log)
                require(not re.search(r'error:|warning:|PANIC|sorryAx',r['_text']),m+' diagnostic')
            done[m]=r
    for m,file in files.items():
        for prev in set(re.findall(r'^import\s+([\w.]+)',read(file),re.M))&set(files):
            require(done[prev]['finished']<=done[m]['started'],f'{m} before {prev}')
    public=defaultdict(list)
    for file in ('Index','Section7Index','Section73Index','GlobalIndex'):
        for row in read(base/(file+'.tsv')).splitlines()[1:]:
            fields=row.split('\t')
            if len(fields)==3:
                name,src,_=fields
                m=Path(src).stem
            else:
                m,_,kind,name=fields
                if kind not in ('theorem','lemma'):continue
            public[m].append(name)
    allnames=sum(public.values(),[])
    require(len(set(allnames))==len(allnames) and set(public)<=set(mods),'Public names')
    batches=[];summary=[];omissions=[]
    for i in range(1,17):
        replay='Replay'+str(i)
        audit=f'FreshBatch{i:02}'
        text=read(files[replay]).split('let modules : Array Name := #[',1)[1].split(']',1)[0]
        batch=re.findall(chr(96)+r'(\w+)',text)
        batches.extend(batch)
        names=[n for m in batch for n in public[m]]
        require(audit_hash(base,batch,names)==done[audit]['source'],f'Batch {i} audit source')
        for m in batch:
            require(done[m]['finished']<=min(done[audit]['started'],done[replay]['started']),m+' audit before compile')
        a=done[audit]['_text'];r=done[replay]['_text']
        aa=re.findall(r'Public theorem inventory (\d+)\s+AUDIT OK \| modules (\d+) \| safe declarations (\d+) \| theorem declarations (\d+) \| axioms \[([^\]]*)\]',a)
        rr=re.findall(r'KERNEL REPLAY OK \| modules (\d+) \| safe declarations (\d+) \| theorem declarations (\d+) \| kernel additions (\d+) \| repeated proofs checked under fresh names (\d+)',r)
        require(len(aa)==len(rr)==1,f'Batch {i} log')
        count,ma,safe,thm=map(int,aa[0][:4])
        mr,checked,proved,added,shared=map(int,rr[0])
        ax={x.strip() for x in aa[0][4].split(',')}
        require(ax<={'propext','Classical.choice','Quot.sound'},f'Batch {i} axioms')
        drop=re.findall(r'^Compiler helper omitted by Lean replay: (\S+)$',r,re.M)
        require(all(n.endswith('._unsafe_rec') for n in drop),f'Batch {i} omitted non-helper')
        omissions.extend(drop)
        require(sum(len(public[m]) for m in batch)==count and ma==mr==len(batch),f'Batch {i} modules')
        require(checked==added and checked+len(drop)==safe and thm==proved and thm>=count,f'Batch {i} counts')
        summary.append((i,ma,count,safe,checked,thm,len(drop),shared))
    require(sorted(batches)==sorted(set(mods)-{'Planar'}),'Replay partition')
    require(len(omissions)==len(set(omissions)),'Duplicate exception')
    sums=tuple(map(sum,zip(*summary)))
    require(sums[2]==len(allnames),'Public inventory')
    print(f"FRESH OK | {len(files)} project sources | {len(generated)} batch audits | {sums[3]} audited | {sums[4]} replayed | {sums[5]} theorems | {len(omissions)} non-theorem helpers")
    return summary,omissions,done

if __name__=='__main__':
    if len(sys.argv)==1:checker(Path(__file__).resolve().parent)
    elif len(sys.argv)==3:checker(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve())
    else:raise SystemExit('usage: python CheckFresh.py [SOURCE RUN]')
