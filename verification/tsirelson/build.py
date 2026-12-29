"""Re-elaborate the five public entry points and the umbrella with Lean.
Run inside 'lake env'. Requires compiled proof modules and a subsequent
kernel replay. Use check.sh for a Lake build from a clean checkout."""
import subprocess
from pathlib import Path

lib = Path(".lake/build/lib/lean")
src = Path("SynchronousBinary/Tsirelson")
sources = sorted(src.glob("*.lean"))
def artifact(p):
    return lib / p.with_suffix(".olean")
def current(p):
    dest = artifact(p)
    return dest.is_file() and dest.stat().st_size and dest.stat().st_mtime_ns >= p.stat().st_mtime_ns

stale = [str(p) for p in sources if not current(p)]
if stale:
    raise SystemExit("Compile missing or modified modules with Lake first.\n" + "\n".join(stale))
print(f"Found compiled Lean artifacts for {len(sources)} manuscript modules",flush=True)
for name in ["TsirelsonCore","TsirelsonCoreChallenge","TsirelsonCoreSolution",
             str(src),"TsirelsonChallenge","TsirelsonSolution"]:
    p = Path(name+".lean")
    print("Compiling",p,flush=True)
    subprocess.run(["lean","-j1","-DautoImplicit=false","-o",str(artifact(p)),str(p)],check=True)
print("PASS incremental Lean build of all six entry modules")
