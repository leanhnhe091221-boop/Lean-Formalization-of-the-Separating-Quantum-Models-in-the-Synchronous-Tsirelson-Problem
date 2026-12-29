"""Positive and negative controls for standalone Comparator, in throwaway Lean projects."""
from pathlib import Path
import json
import os
import shutil
import subprocess
import tempfile

root = Path(__file__).resolve().parents[2]
bin_dir = root / "tools/comparator/.lake/build/bin"
exporter = root / "tools/lean4export/.lake/build/bin/lean4export"
if not (bin_dir / "comparator").is_file() or not exporter.is_file():
    raise SystemExit("Build the vendored comparator and lean4export executables first.")
env = os.environ.copy()
env["COMPARATOR_LEAN4EXPORT"] = str(exporter)
if "COMPARATOR_LANDRUN" not in env and not shutil.which("landrun"):
    raise SystemExit("Select a supported Landrun executable with COMPARATOR_LANDRUN.")
manifest = json.loads((root / "verification/tsirelson/core.json").read_text())
manifest.update(challenge_module="CheckChallenge", solution_module="CheckSolution",
                theorem_names=["checkTest"])
goal = "theorem checkTest (n : Nat) : n + 0 = n := "
cases = [
    ("valid", goal + "by rfl", "Your solution is okay!"),
    ("different goal", "theorem checkTest (n : Nat) : n = n := by rfl",
     "theorem statement do not match"),
    ("missing proof", goal + "by sorry", "Illegal axiom detected: 'sorryAx'"),
    ("new axiom", "axiom extra (n : Nat) : n + 0 = n\n" + goal + "extra n",
     "Illegal axiom detected: 'extra'"),
]
for name, source, expected in cases:
    with tempfile.TemporaryDirectory(prefix="tsirelson-control-") as tmp:
        base = Path(tmp)
        shutil.copyfile(root / "lean-toolchain", base / "lean-toolchain")
        (base / "lakefile.toml").write_text(
            'name = "verification_control"\n[[lean_lib]]\nname = "CheckChallenge"\n'
            '[[lean_lib]]\nname = "CheckSolution"\n')
        (base / "check.json").write_text(json.dumps(manifest))
        (base / "CheckChallenge.lean").write_text(goal + "by sorry\n")
        (base / "CheckSolution.lean").write_text(source + "\n")
        res = subprocess.run(["lake", "env", str(bin_dir / "comparator"), "check.json"],
                             env=env, cwd=base, text=True, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT)
        success = name == "valid"
        if (res.returncode == 0) != success or expected not in res.stdout:
            raise SystemExit(f"Control failed ({name})\n{res.stdout}")
        print("PASS", name, "accepted" if success else "rejected", flush=True)
