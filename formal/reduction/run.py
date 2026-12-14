"""Low-priority one-at-a-time Lean runner, using the existing verified Mathlib checkout."""
import os,sys,re,hashlib,subprocess,time,shutil,ctypes,tempfile,json
from pathlib import Path
here=Path(__file__).resolve().parent
default=next((p/'formal' for p in here.parents if (p/'formal'/'lean-toolchain').exists()),here)
formal=Path(os.environ.get('NRED_FORMAL',default)).resolve()
if not (formal/'lean-toolchain').is_file():raise RuntimeError('Set NRED_FORMAL to the Mathlib checkout')
if os.name=='nt':
    import msvcrt
    kernel=ctypes.windll.kernel32
    kernel.GetCurrentProcess.restype=ctypes.c_void_p
    if not kernel.SetPriorityClass(ctypes.c_void_p(kernel.GetCurrentProcess()),0x40):raise RuntimeError('failed to lower priority')
else:
    import fcntl
    os.nice(12)
sys.stdout.reconfigure(encoding='utf8')
if '--record' in sys.argv:
    if '--fresh' not in sys.argv:raise RuntimeError('--record requires --fresh')
    class Tee:
        def __init__(self,stdout):
            self.stdout=stdout
            self.log=open(here/'replay.log','w',encoding='utf8',newline='\n')
        def write(self,s):
            self.log.write(s)
            return self.stdout.write(s)
        def flush(self):
            self.log.flush()
            self.stdout.flush()
    sys.stdout=Tee(sys.stdout)
out=here/'.check'
out.mkdir(exist_ok=True)
def lowlock():
    file=open(out/'lock','a+b')
    if not file.tell():
        file.write(b'.')
        file.flush()
    start=time.monotonic()
    while True:
        try:
            file.seek(0)
            if os.name=='nt':msvcrt.locking(file.fileno(),msvcrt.LK_NBLCK,1)
            else:fcntl.flock(file.fileno(),fcntl.LOCK_EX|fcntl.LOCK_NB)
            return file
        except (OSError,BlockingIOError):
            if time.monotonic()-start>100:raise TimeoutError('another proof is running; please retry')
            time.sleep(.25)
guard=lowlock()
fresh='--fresh' in sys.argv
if fresh:
    clean=tempfile.TemporaryDirectory(prefix='fresh-',dir=out)
    out=Path(clean.name)
    print('isolated clean rebuild; no prior local olean files',flush=True)
toolchain=(formal/'lean-toolchain').read_text().strip()
if toolchain!='leanprover/lean4:v4.36.0':raise RuntimeError('Lean 4.36.0 required')
rev=next(p['rev'] for p in json.loads((formal/'lake-manifest.json').read_text(encoding='utf8'))['packages'] if p['name']=='mathlib')
if rev!='fc4f59e577feb1a4956671bc04ac18aaaf8cd842':raise RuntimeError('unexpected Mathlib revision')
version=subprocess.check_output(['lean','--version'],cwd=formal,timeout=15,encoding='utf8').strip()
if 'version 4.36.0' not in version:raise RuntimeError(version)
print(version,'Mathlib manifest revision',rev,'-j1 -M1350, timeout 55 s per module',flush=True)
files=sorted(here.glob('*.lean'))
names={p.stem:p for p in files}
paths=[out,formal/'.lake/build/lib/lean',*(p/'.lake/build/lib/lean' for p in (formal/'.lake/packages').iterdir() if p.is_dir())]
env=dict(os.environ,LEAN_NUM_THREADS='1',LEAN_PATH=os.pathsep.join(map(str,paths)))
done={}
def compile(name):
    if name in done:return done[name]
    f=names[name]; b=f.read_bytes(); s=b.decode('utf8')
    if re.search(r'\b(sorry|admit|unsafe|native_decide|axiom)\b|#eval!',s):
        raise RuntimeError('untrusted declaration or proof in '+name)
    deps=[q for q in re.findall(r'(?m)^\s*import\s+(\w[\w.]*)',s) if q in names]
    marks=[compile(q) for q in deps]
    dig=hashlib.sha256(b).hexdigest()
    stamp=hashlib.sha256((dig+' '.join(marks)).encode('ascii')).hexdigest()
    ok=out/(name+'.ok');obj=out/(name+'.olean')
    if not fresh and ok.exists() and obj.exists() and ok.read_text()==stamp:
        done[name]=stamp
        if name in sys.argv:print('cached',name,(out/(name+'.log')).read_text(encoding='utf8'))
        return stamp
    if shutil.disk_usage(out).free<3500000000:raise RuntimeError('low free space')
    cmd=['lean','-j1','-M1350','-R',str(here),'-o',str(obj),str(f)]
    print('checking',name,dig,flush=True)
    if ok.exists():ok.write_text('')
    args={'creationflags':subprocess.IDLE_PRIORITY_CLASS|subprocess.CREATE_NO_WINDOW} if os.name=='nt' else {}
    result=subprocess.run(cmd,cwd=formal,timeout=55,encoding='utf8',errors='replace',stdout=subprocess.PIPE,stderr=subprocess.STDOUT,env=env,**args)
    r=result.stdout.replace(str(here)+os.sep,'')
    (out/(name+'.log')).write_text(r,encoding='utf8')
    print(r,end='',flush=True)
    if result.returncode or 'sorryAx' in r or 'warning:' in r or 'error:' in r:raise SystemExit(1)
    for axioms in re.findall(r'depends on axioms: \[([^\]]*)\]',r):
        if set(axioms.split(', ')) - {'propext','Classical.choice','Quot.sound'}:
            raise RuntimeError('unexpected axiom set: '+axioms)
    if name=='Final':
        for thm in ['end_to_end','transfer']:
            if "'NRed.Instance."+thm+"' depends on axioms: [propext, Classical.choice, Quot.sound]" not in r:
                raise RuntimeError('missing final axiom check')
    if name=='Smoke' and '(153153012, true, false, false, true)' not in r:
        raise RuntimeError('unexpected addressed matrix entries')
    if b!=f.read_bytes():raise RuntimeError('source changed while checking, retry')
    ok.write_text(stamp)
    done[name]=stamp
    return stamp
targets=[q.removesuffix('.lean') for q in sys.argv[1:] if not q.startswith('--')]
for q in targets or ['Final']:compile(q)
print('OK',len(done),'modules:',', '.join(done),flush=True)
if fresh:
    clean.cleanup()

