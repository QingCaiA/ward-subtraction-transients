"""Cross-check the completed logs, re-read the project-only dependency graph."""
from pathlib import Path
import csv, hashlib, os, re, subprocess, sys
from collections import Counter, deque

here = Path(__file__).resolve().parent
package,work = map(lambda f: Path(f).resolve(),sys.argv[1:3])
logs = work/'logs'
sys.path.insert(0,str(package))
import verify as v


def require(test, message):
    if not test:
        raise ValueError(message)


def normalize(tag):
    before=(package/'Archive'/tag/'verification.txt').read_text(encoding='utf8')
    after=(logs/(tag+'.log')).read_text(encoding='utf8')
    head='PureGame | clean' if tag=='R16' else '$ lean --version'
    after=after[after.index(head):after.index('Verifier exit 0')]
    after=after.replace('$ lean -j1 -DwarningAsError=true ', '$ lean ' if tag=='R18' else '$ lean -DwarningAsError=true ')
    if tag=='R16':
        def norm(s):
            s=re.sub(r'^PureGame \| clean source build, LEAN_PATH=<build> \| [0-9TZ.:-]+\n', '', s)
            return re.sub(r'(?m)^[a-f0-9]{64}  verify\.mjs\n','',s)
        before,after=map(norm,(before,after))
    if tag=='R30':
        before=re.sub(r'(?m)^\$ git .+\nexit 0\n','',before)
    require(before==after,tag+' historical audit')
    print('PASS normalized',tag,len(before.splitlines()),'lines')


def trace(stage):
    env={k:v for k,v in os.environ.items() if not k.upper().startswith('LEAN_')}
    env.update(LEAN_PATH=str(stage),LEAN_SRC_PATH=str(stage),LEAN_NUM_THREADS='1')
    p=subprocess.run(['lean','-j1','-DwarningAsError=true','--run',str(here/'Trace.lean')],
        cwd=stage,env=env,check=True,encoding='utf8',stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    lines=sorted(p.stdout.splitlines())
    graph={s[0]:([] if s[1:]==[''] else s[1:]) for s in (line.split('\t') for line in lines)}
    require(len(lines)==len(graph) and all(n in graph for vs in graph.values() for n in vs),'graph')
    (logs/'dependencies.tsv').write_bytes(('\n'.join(lines)+'\n').encode())
    return graph


def checkpaths(graph,root,targets):
    paths={root:[root]}
    todo=deque([root])
    while todo:
        n=todo.popleft()
        for m in graph[n]:
            if m not in paths:
                paths[m]=paths[n]+[m]
                todo.append(m)
    print(root,'reach',len(paths))
    for m in targets.split():
        require(m in paths,'missing dependency '+m)
        print(' -> '.join(paths[m]))
    return set(paths)


def main():
    v.inventory()
    require(v.sourcehash()==(package/'sources.sha256').read_bytes(),'source manifest')
    for tag in ('R16','R18','R30'):
        normalize(tag)
    dirs=[d for d in work.glob('joint-*') if d.is_dir() and (d/'Joint.olean').is_file()]
    require(len(dirs)==1,'provide a clean rerun directory')
    stage=dirs[0]
    for f in v.files+['Audit.lean','Replay.lean','check_replay.py','lean-toolchain']:
        require(v.digest(stage/f)==v.digest(package/f),f)
    report=(logs/'Joint.log').read_text(encoding='utf8')
    require('PASS | 57 mathematics modules' in report,'joint log incomplete')
    require(report.count('$ lean -j1 -DwarningAsError=true -o ')==len(v.mods),'build calls')
    require((logs/'Joint.term.txt').read_text(encoding='utf8').strip() in report,'proof')
    rows=list(csv.DictReader((logs/'inventory.tsv').read_text(encoding='utf8').splitlines(),delimiter='\t'))
    sig=list(csv.DictReader((logs/'signatures.tsv').read_text(encoding='utf8').splitlines(),delimiter='\t'))
    keys={(r['module'],r['name']) for r in rows}
    names={n for m,n in keys}
    require(len(keys)==len(rows),'duplicated inventory rows')
    require({(r['module'],r['name'],r['sourceTheorem'],r['axioms']) for r in rows if r['sourceTheorem']}==
            {(r['module'],r['name'],r['scope'],r['transitive_axioms']) for r in sig},'signatures')
    for tag in ['AX','SIG','REPLAY','RECHECK','SOURCE','MODULE','COMPANION']:
        expected={'AX':len(rows),'SIG':len(sig),'REPLAY':len(names),'RECHECK':len(rows)-len(names),
                  'SOURCE':len(sig),'MODULE':len(v.mods),'COMPANION':sum(r['kind']=='generated-rec' for r in rows)}[tag]
        require(sum(l.startswith(tag+'\t') for l in report.splitlines())==expected,tag)
    print('slots',len(rows),'names',len(names),'copies',len(rows)-len(names))
    print('kinds',Counter(r['kind'] for r in rows))
    print('named',Counter(r['scope'] for r in sig))
    print('entry',Counter(r['kind'] for r in rows if r['module']=='Joint'))
    graph=trace(stage)
    require(set(graph)==names,'trace and inventory mismatch')
    reach=checkpaths(graph,'Shift.joint',"""
        Shift.layout Shift.normal_game Shift.eight Shift.nine Shift.first_difference Shift.source_split
        Shift.sg_spec Shift.lost Shift.same_mex Shift.zero_heap Shift.tri_exact Shift.quad_exact
        Ward.Params.outcome_period_iff Ward.Params.interval_periods Band.Params.outcome_period_iff
        Ward.Params.first_divergence Ward.Params.legacy_sg PureGame.transfer PureGame.encode
        PureGame.decode_tail PureGame.least_profile PureGame.game_bound PureGame.unique
        Shift.schedule Shift.common_cut Shift.last_row Shift.two_tests Shift.aligned Shift.filled
        Shift.nine_direct Shift.masked Shift.early_shadow""")
    print('source theorems reachable',sum(s['name'] in reach for s in sig))
    checkpaths(graph,'Shift.window','Shift.finite_test Shift.two_tests Shift.mark_stable Shift.previous')
    print('PASS post-build cross-check')


if __name__=='__main__':
    main()
