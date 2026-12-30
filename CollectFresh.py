"""Collect checked outputs of a new isolated run in a separate release.
Usage: python CollectFresh.py SOURCE RUN RELEASE
SOURCE and RELEASE must contain byte-identical Lean sources.
"""
from CheckFresh import checker, digest, label, read, require
from pathlib import Path
from shutil import copyfile
from datetime import datetime
import json,sys,tomllib

def write(p,s):
    p.write_text(s,encoding='utf-8',newline='\n')
def collect(src,run,dst):
    summary,omissions,done=checker(src,run)
    require(src!=dst,'Use a separate release directory')
    files={p.name:digest(p) for p in src.glob('*.lean')}
    require(files=={p.name:digest(p) for p in dst.glob('*.lean')},'different sources')
    dest=dst/'logs'
    fresh=dest/'fresh'
    fresh.mkdir(exist_ok=True,parents=True)
    for key in ('events.jsonl','scan.ndjson','config.json'):
        copyfile(run/key,fresh/key)
    for name,row in done.items():
        if 'log' in row:copyfile(run/'checks'/(name+'.out'),dest/(label(name)+'.log'))
        elif (run/'checks'/(name+'.out')).is_file():
            diag=fresh/'messages';diag.mkdir(exist_ok=True)
            copyfile(run/'checks'/(name+'.out'),diag/(name+'.log'))
    mods=tomllib.loads(read(src/'lakefile.toml'))['lean_lib'][0]['roots']
    cfg=json.loads(read(run/'config.json'))
    header=cfg['version']+'\nCompiled from project source in an empty object directory (ordered by library root).\n'
    for name,group in [('build',mods),('build-section7',mods[3043:3080]+['Planar']),
                       ('build-section73',mods[3080:3205]),('build-global',mods[3205:])]:
        require(all(done[k]['ok'] and 'log' not in done[k] for k in group),name)
        write(dest/(name+'.log'),header+''.join('Built '+m+'\n' for m in group))
    latest=max(d['finished'] for d in done.values())
    write(dest/'final-build.log',cfg['version']+'\nStart UTC '+cfg['started']+'\nEnd UTC '+latest+'\n'+
          f'{len(files)} repository Lean sources and {len(summary)} generated audit sources compiled.\n'+
          'All build events and hashes are in logs/fresh. No project build cache was imported.\n'+
          'Build completed successfully.\n')
    rows=['batch\tmodules\tpublic_theorems\taudited\treplayed\ttheorems\tpartial_helpers\tfresh_names']
    rows+=['\t'.join(map(str,z)) for z in summary]
    write(fresh/'batches.tsv','\n'.join(rows)+'\n')
    write(fresh/'compiler-helpers.txt','\n'.join(omissions)+'\n')
    checker(dst)

if __name__=='__main__':
    collect(*(Path(t).resolve() for t in sys.argv[1:4]))
