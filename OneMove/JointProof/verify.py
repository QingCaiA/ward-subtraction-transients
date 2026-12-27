"""Pinned Windows Lean 4.36.0. No project cache or external Lean libraries."""
import sys, re, os, subprocess as sp, tempfile, shutil, hashlib, time
from pathlib import Path
root=Path(__file__).resolve().parent
mods='PureGame/Basic PureGame/Encode PureGame/Transfer Basic Period Ward Expansion Coverage Game Sharp Classification Maki Recognition Prefixes BandResults Data Nim Rows Wave Step Initial Growth Caps Stable Transfer Formula Primitive Onset Arithmetic Scale Delay Periods Pulse Restrictions Inverse Identification Sampling Results Compare PureGame/Sources PureGame/Paired PureGame/Other PureGame/Five PureGame/Criterion PureGame/Aperiodic PureGame/Simulation PureGame/RigidityTree PureGame/Rigidity PureGame/Optimal PureGame Sources First Window Nine Last Schedule Joint'.split()
files=[m+'.lean' for m in mods]
allow={'Classical.choice','propext','Quot.sound'}
def require(b,msg):
    if not b: raise RuntimeError(msg)
def digest(p):
    with p.open('rb') as f: return hashlib.file_digest(f,'sha256').hexdigest()
def hashes(home,paths):
    return ''.join(digest(home/f)+'  '+f+'\n' for f in sorted(paths)).encode()
def read(name):return (root/name).read_text(encoding='utf8')
def names():
    out=[]
    for f in files:
        stack=[]
        s=read(f)
        # Only the two archived, local R18 'facts' tactics. The entire files
        # are checked byte for byte here and against the prior archive lock.
        if f in ('Classification.lean','Coverage.lean'):
            require(digest(root/f)==digest(root/'Archive/R18'/f) and s.count('local macro "facts" : tactic')==1,f)
            s=s.replace('local macro "facts" : tactic','local facts_tactic')
        require(not re.search(r'\b(sorry|admit|axiom|native_decide|sorryAx|unsafe|extern|implemented_by|trustCompiler|ofReduceBool|ofReduceNat|run_tac|partial|opaque|elab|macro|run_cmd)\b',s),f)
        for line in s.splitlines():
            if line.startswith('namespace '): stack.append(line.split()[1])
            if line.startswith('end '):require(stack.pop()==line.split()[1],line)
            if line.startswith('theorem '):out.append('.'.join(stack+[line.split()[1]]))
        require(not stack,f)
    require(len(set(out))==len(out) and 'Shift.joint' in out,'duplicate or missing entry')
    return out
def audit(ns):
    return 'import Joint\n\n'+'\n'.join('#check '+n+'\n#print axioms '+n+'\n' for n in ns)+'\nset_option pp.proofs true\nset_option pp.maxSteps 10000000\n#print Shift.joint\n'
def toolhash():
    lean=Path(shutil.which('lean')).resolve()
    prefix=lean.parent.parent
    require(Path(shutil.which('leanchecker')).resolve()==lean.parent/'leanchecker.exe','mismatched checker')
    paths=['bin/lean.exe','bin/leanchecker.exe']
    for p in (prefix/'bin').glob('*.dll'):paths.append(p.relative_to(prefix).as_posix())
    for p in (prefix/'lib/lean').rglob('*'):
        if p.is_file() and p.name.endswith(('.olean','.olean.private','.olean.server','.ir')):
            paths.append(p.relative_to(prefix).as_posix())
    require('lib/lean/Std.olean' in paths and 'lib/lean/Init.olean' in paths,'wrong Lean tree')
    return hashes(prefix,paths)
def sourcehash():
    return hashes(root,files+['lean-toolchain','Audit.lean','verify.py','check_replay.py','Replay.lean','originals.py','toolchain.sha256']+
        [p.relative_to(root).as_posix() for p in (root/'Archive').rglob('*') if p.is_file()])
def inventory():
    lean={p.relative_to(root).as_posix() for p in root.rglob('*.lean') if 'Archive' not in p.relative_to(root).parts}
    require(lean==set(files+['Replay.lean','Audit.lean']),lean ^ set(files+['Replay.lean','Audit.lean']))
    require(len(set(mods))==len(mods),'module list')
    import originals
    old=set()
    for tag in ['R16','R18','R30']:
        arc=root/'Archive'/tag
        originals.verify_archive(tag,arc)
        require((arc/'lean-toolchain').read_bytes()==(root/'lean-toolchain').read_bytes(),'version pin')
        for p in arc.rglob('*.lean'):
            if p.name=='Audit.lean':continue
            f=p.relative_to(arc).as_posix()
            if tag=='R18' and f=='Results.lean': f='BandResults.lean'
            require(f not in old and digest(p)==digest(root/f),f)
            old.add(f)
    require(old==set(files[:-7]) and len(old)==50,'originals inventory')
    require(digest(root/'toolchain.sha256')==originals.LOCK,'tool lock')
def main():
    sys.stdout.reconfigure(encoding='utf8')
    ns=names()
    if sys.argv[1:] == ['--seal']:
        (root/'Audit.lean').write_bytes(audit(ns).encode())
        inventory()
        require(toolhash()==(root/'toolchain.sha256').read_bytes(),'toolchain drift')
        (root/'sources.sha256').write_bytes(sourcehash())
        print('Sealed',len(ns),'public theorems')
        return
    inventory()
    require(read('Audit.lean')==audit(ns),'outdated public audit')
    require(sourcehash()==(root/'sources.sha256').read_bytes(),'source hashes')
    work=Path(sys.argv[1]).resolve()
    require(not work.is_relative_to(root),'place build outside source package')
    work.mkdir(parents=True,exist_ok=True)
    stage=Path(tempfile.mkdtemp(prefix='joint-',dir=work))
    logs=work/'logs'
    logs.mkdir(exist_ok=True)
    log=(logs/'Joint.log').open('w',encoding='utf8',newline='\n')
    def emit(s):
        s=s.replace(str(stage),'<build>').strip('\n')
        print(s,file=log,flush=True)
        if len(s)<512:print(s,flush=True)
    def run(*args):
        emit('$ '+' '.join(args))
        t=time.monotonic()
        env={k:v for k,v in os.environ.items() if not k.upper().startswith('LEAN_')}
        env.update(LEAN_PATH=str(stage),LEAN_SRC_PATH=str(stage),LEAN_NUM_THREADS='1')
        env.update(TEMP=str(stage),TMP=str(stage),TMPDIR=str(stage))
        x=sp.run(args,cwd=stage,env=env,encoding='utf8',stdout=sp.PIPE,stderr=sp.STDOUT)
        if x.stdout:emit(x.stdout)
        emit('exit '+str(x.returncode)+' seconds %.2f'%(time.monotonic()-t))
        require(x.returncode==0 and not re.search(r'\b(warning|error):',x.stdout),'command failed '+str(args))
        return x.stdout
    emit('Joint | clean '+time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime())+' | Python '+sys.version)
    require(not list(stage.iterdir()),'initial directory')
    emit('empty build, LEAN_PATH=LEAN_SRC_PATH=<build>, LEAN_NUM_THREADS=1')
    require(toolhash()==(root/'toolchain.sha256').read_bytes(),'toolchain drift')
    emit('Toolchain files matched '+str(len(read('toolchain.sha256').splitlines())))
    emit(read('sources.sha256'))
    for f in files+['lean-toolchain','Audit.lean','check_replay.py','Replay.lean']:
        (stage/f).parent.mkdir(exist_ok=True,parents=True)
        shutil.copyfile(root/f,stage/f)
        require(digest(stage/f)==digest(root/f),f)
    version=run('lean','--version')
    require('version 4.36.0,' in version and '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' in version,'version')
    opts=['lean','-j1','-DwarningAsError=true']
    for m in mods:run(*opts,'-o',m+'.olean',m+'.lean')
    require({p.relative_to(stage).as_posix() for p in stage.rglob('*.olean')}=={m+'.olean' for m in mods},'oleans')
    report=run(*opts,'Audit.lean')
    proof=report[report.index('theorem Shift.joint :'):]
    require(':=\n' in proof and 'Shift.eight' in proof and 'Shift.nine' in proof and 'Shift.first_difference' in proof and '⋯' not in proof,'main term')
    (logs/'Joint.term.txt').write_bytes(proof.encode())
    rows=re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",report)
    require([n for n,_ in rows]==ns,'audit coverage / order')
    deps={n:{x.strip() for x in xs.split(',') if x.strip()} for n,xs in rows}
    require(set.union(*deps.values())<=allow,'axioms')
    emit('PUBLIC PASS '+str(len(ns))+' '+str(sorted(set.union(*deps.values()))))
    rr=run(sys.executable,'-B','-X','utf8','check_replay.py','Joint',*(m.replace('/','.') for m in mods))
    last=rr.splitlines()[-1]
    require(last.startswith('REPLAY PASS ') and 'public='+str(len(ns))+' ' in last,'inventory stats')
    emit(last)
    iv=(stage/'inventory.tsv').read_text(encoding='utf8').splitlines()[1:]
    pub={n:set(ax.split(','))-{''} for _,n,_,ax,src,_ in (r.split('\t') for r in iv) if src=='public'}
    require(pub==deps,'independent report discrepancy')
    shutil.copyfile(stage/'inventory.tsv',logs/'inventory.tsv')
    shutil.copyfile(stage/'signatures.tsv',logs/'signatures.tsv')
    chk=run('leanchecker','--fresh','--verbose','Joint')
    require('replaying Joint with --fresh' in chk,'fresh checker')
    require(sourcehash()==(root/'sources.sha256').read_bytes(),'source drift')
    emit('PASS | '+str(len(files))+' mathematics modules + Audit.lean + independent inventory/replay + fresh kernel replay of Joint')
if __name__=='__main__':main()
