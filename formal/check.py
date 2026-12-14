"""Check the listed Lean theorems and their axiom dependencies."""
import hashlib,os,subprocess,tempfile
from pathlib import Path
import ctypes
def lowers():
    if os.name == "nt":
        k=ctypes.windll.kernel32
        k.GetCurrentProcess.restype=ctypes.c_void_p
        if not k.SetPriorityClass(ctypes.c_void_p(k.GetCurrentProcess()),0x40):
            raise RuntimeError("Could not set Idle priority")
    elif hasattr(os, "nice"):
        os.nice(12)
lowers()
here=Path(__file__).resolve().parent
import sys
formal=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else here
print((formal/"lean-toolchain").read_text().strip(),"-j1 -M1350 timeout 45 s/call")
with tempfile.TemporaryDirectory(prefix="lean-check-") as d:
    for module,names in [("Wire",("transmission","selector","controlled","forced"))]:
        f=here/(module+".lean")
        print(hashlib.sha256(f.read_bytes()).hexdigest(),f.name,flush=True)
        cmd=["lake","env","lean","-j1","-M1350","-R",str(here)]
        if module=="Trigger":cmd+=["-o",str(Path(d)/"Trigger.olean")]
        r=subprocess.run([*cmd,str(f)],env=dict(os.environ,LEAN_NUM_THREADS="1",LEAN_PATH=d),cwd=formal,timeout=45,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding="utf8",errors="replace")
        print(r.stdout,end="",flush=True)
        if r.returncode or "warning:" in r.stdout or "sorryAx" in r.stdout:raise SystemExit(1)
        for name in names:
            if f"'{module}.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" not in r.stdout:raise SystemExit(1)
print("verified")
