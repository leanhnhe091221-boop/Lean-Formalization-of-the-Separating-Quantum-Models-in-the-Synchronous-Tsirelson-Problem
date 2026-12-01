"""Positive and negative controls for the actual pinned Comparator executable."""
import json
import os
from pathlib import Path
import subprocess

root = Path(__file__).resolve().parents[1]
work = root / "verification" / "controls"
work.mkdir(exist_ok=True)
(work / "lean-toolchain").write_text((root / "lean-toolchain").read_text())
(work / "lakefile.toml").write_text(
    'name = "comparator_controls"\n'
    + ''.join(f'\n[[lean_lib]]\nname = "{name}"\n'
              for name in ("Challenge", "Good", "WrongStatement", "Unproved"))
)
(work / "Challenge.lean").write_text('theorem check_target : (1 : Nat) + 1 = 2 := by sorry\n')
(work / "Good.lean").write_text('theorem check_target : (1 : Nat) + 1 = 2 := by decide\n')
(work / "WrongStatement.lean").write_text('theorem check_target : (2 : Nat) + 2 = 4 := by decide\n')
(work / "Unproved.lean").write_text('theorem check_target : (1 : Nat) + 1 = 2 := by sorry\n')
env = os.environ | {
    "COMPARATOR_LANDRUN": str(root / "tools/comparator/scripts/fake-landrun.sh"),
    "COMPARATOR_LEAN4EXPORT": str(root / "tools/lean4export/.lake/build/bin/lean4export"),
}
cases = [("Good", 0, "Your solution is okay!"),
         ("WrongStatement", 1, "theorem statement do not match"),
         ("Unproved", 1, "Illegal axiom detected: 'sorryAx'")]
for module, should_fail, message in cases:
    config = {
        "challenge_module": "Challenge", "solution_module": module,
        "theorem_names": ["check_target"],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": False,
    }
    (work / "config.json").write_text(json.dumps(config))
    result = subprocess.run(
        ["lake", "env", str(root / "tools/comparator/.lake/build/bin/comparator"), "config.json"],
        cwd=work, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        timeout=180,
    )
    (work / f"{module}.log").write_text(result.stdout)
    if bool(result.returncode) != bool(should_fail) or message not in result.stdout:
        raise SystemExit(f"FAIL {module}: exit {result.returncode}\n{result.stdout}")
    print(f"PASS {module}: {'rejected as expected' if should_fail else 'accepted'}", flush=True)
