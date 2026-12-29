"""Read-only checks for both editions, all target configurations and the elaborated API."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys

base = Path(__file__).resolve().parent
root = base.parents[1]
src = root / "SynchronousBinary/Tsirelson"


def read(p):
    return json.loads(p.read_text())


def verify(ok, msg):
    if not ok:
        raise SystemExit(msg)


def index(items):
    by_name = {row["name"]: row for row in items}
    verify(len(by_name) == len(items), "Repeated theorem in inventory")
    return by_name


def declarations(file, prefix):
    matches = re.findall(r"^theorem\s+([^\s:]+)", (root / file).read_text(), flags=re.M)
    return [prefix + "." + name for name in matches]


def imports_of(module):
    """Walk all local imports, including paths through the earlier source tree."""
    todo = [module]
    seen = set()
    while todo:
        name = todo.pop()
        path = root / (name.replace(".", "/") + ".lean")
        if name in seen or not path.is_file():
            continue
        seen.add(name)
        todo.extend(re.findall(r"^(?:public )?import +([.\w]+)", path.read_text(), re.M))
    return seen


expected = index(read(base / "types.json"))
actual = index(read(Path(sys.argv[1])))
verify(actual == expected, "Library inventory has changed. Inspect types, modules and locations.")
targets = read(base / "targets.json")
config = read(base / "comparator.json")
core = read(base / "core.json")
v3 = read(base / "v3.json")
for cfg, kind in [(config, ""), (core, "Core"), (v3, "Core")]:
    for part in ("Challenge", "Solution"):
        module = "Tsirelson" + kind + part
        verify(cfg[part.lower() + "_module"] == module, "Wrong entry point")
    verify(cfg["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"],
           "Unexpected axiom whitelist")
    verify(not cfg.get("definition_names"), "Definition holes are forbidden")
    verify(len(cfg["theorem_names"]) == len(set(cfg["theorem_names"])), "Duplicate target")
verify(all(k in actual for k in targets.values()), "Unresolved wrapper")
verify(config["theorem_names"] == list(targets) + sorted(actual), "Stale Comparator config")
for part in ("Challenge", "Solution"):
    verify(declarations("TsirelsonCore" + part + ".lean", "TsirelsonCore") == core["theorem_names"],
           "Independent " + part + " and core.json disagree")
    verify(declarations("Tsirelson" + part + ".lean", "TsirelsonVerification") == list(targets),
           "Extended " + part + " and targets.json disagree")
verify(len(core["theorem_names"]) == 30, "Expected 25 previous and five new independent statements")
verify([x for x in (root / "TsirelsonCoreChallenge.lean").read_text().splitlines()
        if x.startswith("import ")] == ["import TsirelsonCore"], "Unexpected core imports")
paper = "SynchronousBinary.Tsirelson."
reference = imports_of("TsirelsonCoreChallenge")
expected_core = {"TsirelsonCore", "TsirelsonCoreChallenge"} | {
    paper + name for name in ("Definitions", "BinaryModels", "RestrictedDefinitions", "FiveDefinitions")
}
verify({m for m in reference if m.startswith(("Tsirelson", paper[:-1]))} == expected_core,
       "The independent challenge imports an unexpected module")
verify(not any(n.endswith("Solution") for n in reference), "Solution in independent challenge")
for module in ("TsirelsonCoreSolution", "TsirelsonSolution"):
    verify(not any(n.endswith("Challenge") for n in imports_of(module)),
           "A solution transitively imports a challenge")
    text = (root / (module + ".lean")).read_text()
    verify(not re.search(r"^\s*import .*Challenge|\b(sorry|admit|axiom)\b", text, re.M),
           "Unproved declaration or Challenge import in " + module)
sources = sorted(src.glob("*.lean"))
imports = [s for s in src.with_suffix(".lean").read_text().splitlines() if s.startswith("import ")]
verify(imports == ["import SynchronousBinary.Tsirelson." + p.stem for p in sources], "Incomplete imports")
for item in (base / "six-inputs.txt").read_text().splitlines():
    verify((root / item).is_file(), "Missing earlier proof " + item)

# Compare the old printed theorem types and universe binders after a single rename.
compat = read(base / "compatibility.json")
prefix = "SynchronousBinary.Tsirelson."
old_name = prefix + "theorem_5_1"
verify(compat["renamed"] == {old_name: old_name + "_v2"}, "Unexpected compatibility mapping")
added = set(compat["additions"])
verify(added <= set(actual) and old_name in added and old_name + "_v2" not in added,
       "Wrong list of new declarations")
old = {name: t for name, t in actual.items() if name not in added}
old[old_name] = old.pop(old_name + "_v2")
verify(len(old) == compat["previous_count"] == 6226, "Previous theorem omitted")
rows = [[name, old[name]["params"], old[name]["type"]] for name in sorted(old)]
encoded = json.dumps(rows, ensure_ascii=False, separators=(",", ":")).encode()
verify(sha256(encoded).hexdigest() == compat["old_signatures_sha256"], "Previous type changed")

coverage = read(base / "coverage.json")
previous = read(base / "coverage-previous.json")
ms = read(base / "manuscript.json")
wanted = ["theorem_5_1", "corollary_7_2", "proposition_7_5", "corollary_7_6", "corollary_7_7"]
ids = ["5.1", "7.2", "7.5", "7.6", "7.7"]
verify(coverage["sha256"] == ms["sha256"] and list(ms["labels"]) == ids, "Wrong v3 source")
verify([i["id"] for i in coverage["results"]] == ids, "Missing or reordered v3 statement")
verify(v3["theorem_names"] == ["TsirelsonCore." + n for n in wanted] ==
       [i["core"] for i in coverage["results"]] == core["theorem_names"][-5:], "Wrong v3 selection")
for row, name in zip(coverage["results"], wanted):
    verify(row["tex"] == ms["labels"][row["id"]], "Inconsistent TeX locator")
    verify(row["theorems"][0] == prefix + name == targets["TsirelsonVerification.paper_" + name],
           "Incorrect theorem mapping for " + name)
verify(len(previous["results"]) == len({i["id"] for i in previous["results"]}) == 39,
       "Incomplete previous list of numbered statements")
verify(len(previous["supplement"]) == len({i["id"] for i in previous["supplement"]}) == 13,
       "Incomplete previous supplement")
for item in coverage["results"] + previous["results"] + previous["supplement"]:
    verify(item["theorems"] and item["status"] == "已证", "Unproved result " + item["id"])
    for name in item["theorems"]:
        verify(name in actual, "Unknown declaration in coverage " + name)
subprocess.run([sys.executable, str(base / "index.py"), "--check"], check=True)
print(f"PASS {len(actual)} public theorem types, {len(sources)} modules, "
      "5 v3 targets, 39 previous results and 13 supplementary entries")
print("PASS 6226 previous signatures (theorem_5_1 renamed to theorem_5_1_v2)")
print(f"PASS independent reference imports ({len(reference)} project modules, "
      f"{len(expected_core)} manuscript-layer modules), no Challenge in solution imports")
