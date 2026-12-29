"""Check a release checkout against its manifest and the recorded proof inputs.

This command performs file and configuration checks only. Use reproduce.sh to
run Lean on the current sources. Requires Python 3.9 or later.
"""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parents[2]
records = root / "verification/tsirelson"


def check(ok, message):
    if not ok:
        raise SystemExit(message)


def read_json(path):
    return json.loads(path.read_bytes())


def text(path):
    return path.read_text(encoding="utf-8")


manifest = {}
for row in text(root / "MANIFEST.sha256").splitlines():
    match = re.fullmatch(r"([0-9a-f]{64})  (.+)", row)
    check(match, f"Malformed entry: {row}")
    digest, name = match.groups()
    path = root / name
    check(name not in manifest and path.resolve().is_relative_to(root), f"Invalid path: {name}")
    check(path.is_file() and not path.is_symlink(), f"Missing file or unexpected symlink: {name}")
    check(hashlib.sha256(path.read_bytes()).hexdigest() == digest, f"SHA-256 mismatch: {name}")
    manifest[name] = digest

if (root / ".git").exists():
    files = subprocess.check_output(["git", "ls-files", "-z"], cwd=root)
    tracked = {p.decode() for p in files.split(b"\0") if p}
    delta = tracked ^ (set(manifest) | {"MANIFEST.sha256"})
    check(not delta, f"Manifest and Git index disagree: {sorted(delta)[:10]}")

receipt = read_json(records / "result.json")
proofs = read_json(records / "source-sha256.json")
for name, expected in proofs.items():
    check(manifest.get(name) == expected, f"Recorded proof input changed: {name}")

check(text(root / "lean-toolchain").strip() == receipt["lean"], "Lean version changed")
deps = read_json(root / "lake-manifest.json")["packages"]
check([p["rev"] for p in deps if p["name"] == "mathlib"] == [receipt["mathlib"]],
      "mathlib revision changed")
check((root / "README.md").read_bytes() == (records / "readme-release.md").read_bytes(),
      "Release README and root README differ")
check((root / "THIRD_PARTY_NOTICES.md").read_bytes() == (records / "THIRD_PARTY_NOTICES.md").read_bytes(),
      "Release and root third-party notices differ")

allowed = {"propext", "Classical.choice", "Quot.sound"}
for filename in ("core", "v3", "comparator"):
    config = read_json(records / (filename + ".json"))
    check(set(config["permitted_axioms"]) == allowed, f"Unexpected axiom policy in {filename}")
    if filename == "core":
        check(len(config["theorem_names"]) == 30 and
              {"TsirelsonCore.theorem_1_1", "TsirelsonCore.theorem_1_2"} <= set(config["theorem_names"]),
              "Core configuration missing main theorems")
        check(not config["enable_nanoda"], "Core settings differ from the recorded run")

statement = """def Dichotomy : Prop :=
  (∀ n : ℕ, 1 ≤ n → n ≤ 4 → Cq n = Cqa n ∧ Cqa n = Cqc n) ∧
  (∀ n : ℕ, 5 ≤ n → Cq n ⊂ Cqa n ∧ Cqa n ⊂ Cqc n)"""
for file in ("SynchronousBinary/Tsirelson/Endpoints.lean", "TsirelsonCore.lean"):
    check(statement in text(root / file), f"Review the statement of Theorem 1.1 in {file}")
subprocess.run([sys.executable, str(records / "index.py"), "--check"], cwd=root, check=True)
print(f"PASS release files: {len(manifest)} SHA-256 entries and {len(proofs)} recorded source hashes")
print("PASS pinned versions, target configurations, statement text and paper index")
print("This is a source integrity check. Run bash reproduce.sh quick for a Lean build.")
