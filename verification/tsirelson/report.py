"""Summarize verified runs. Do not infer a successful run from a configuration alone."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re

here = Path(__file__).resolve().parent
root = here.parents[1]


def read(f):
    return (here / f).read_text()


def data(f):
    return json.loads(read(f))


def digest(p):
    return sha256(p.read_bytes()).hexdigest()


def require(ok, where):
    if not ok:
        raise SystemExit("Unfinished or inconsistent check in " + where)


def checked(log):
    text = read(log)
    require(not re.search(r"^error[:(]|^PANIC|uncaught exception|^fatal:", text, re.M), log)
    return text


coverage = data("coverage.json")
previous = data("coverage-previous.json")
modules = sorted((root / "SynchronousBinary/Tsirelson").glob("*.lean"))
files = modules + sorted(root.glob("Tsirelson*.lean")) + [root / "SynchronousBinary/Tsirelson.lean"]
files += [root / path for path in read("six-inputs.txt").splitlines()]
hashes = {p.relative_to(root).as_posix(): digest(p) for p in files}
names = {k: data(k + ".json")["theorem_names"] for k in ("v3", "core", "comparator")}
v, m, n = [len(names[k]) for k in ("v3", "core", "comparator")]
p = len(data("targets.json"))
public = len(data("types.json"))
require(n == public + p and v == 5 and m == 30, "target counts")
result = dict(source=coverage["source"], source_archive_sha256=coverage["sha256"],
              manuscript_date=coverage["manuscript_date"], scope=coverage["scope"],
              complete=coverage["complete"], paper_counts=dict(Counter(x["status"] for x in coverage["results"])),
              previous_edition=dict(results=len(previous["results"]), supplement=len(previous["supplement"]),
                                    map="coverage-previous.json", compatibility="compatibility.json"),
              lean=(root/"lean-toolchain").read_text().strip(),
              mathlib=next(p["rev"] for p in json.loads((root/"lake-manifest.json").read_text())["packages"]
                           if p["name"] == "mathlib"),
              manuscript_modules=len(modules),
              manuscript_source_lines=sum(len(p.read_text().splitlines()) for p in modules),
              source_manifest="source-sha256.json",
              permitted_axioms=data("comparator.json")["permitted_axioms"])

ms = checked("manuscript.log")
require("PASS " + coverage["source"] + " " + coverage["sha256"] in ms, "manuscript.log")
for row in coverage["results"]:
    require("PASS " + row["id"] + " " + row["tex"]["label"] in ms and
            row["tex"]["statement_sha256"] in ms, "manuscript.log " + row["id"])
result["manuscript"] = dict(log="manuscript.log", status="pass", statements=v)

log = checked("build.log")
require("Build completed successfully" in log, "build.log")
built = set(re.findall(r"\bBuilt SynchronousBinary\.Tsirelson\.([\w']+)", log))
require(built <= {x.stem for x in modules}, "build.log modules")
result["lake_build"] = dict(log="build.log", status="pass", uses_cache=True,
                            paper_modules_rebuilt=len(built),
                            fresh_paper_layer=(len(built) == len(modules)))
inventory = checked("inventory.log")
require(f"{public} public theorems" in inventory and
        f"PASS {public} public theorem types, {len(modules)} modules" in inventory and
        "PASS 6226 previous signatures" in inventory, "inventory.log")
result["inventory"] = dict(log="inventory.log", status="pass", previous_types_checked=6226)
audit = checked("audit.log")
require(f"PASS {m} core solutions, {n} extended targets, {p} explicit interfaces" in audit, "audit.log")
result["audit"] = dict(log="audit.log", status="pass",
                       declarations=int(re.search(r"(\d+) declarations audited", audit).group(1)),
                       core=m, extended=n, public_library_theorems=public, interfaces=p)
focused = checked("v3-audit.log")
require("PASS v3 proof dependencies and axioms for all five core targets" in focused, "v3-audit.log")
for name in names["v3"]:
    require("PASS " + name + " " in focused, name)
result["v3_audit"] = dict(log="v3-audit.log", status="pass", targets=names["v3"])
for key, logfile, groups in [("core_replay", "core-replay.log", ["core", "v3"]),
                              ("compiled_module_comparison", "replay.log", ["core", "v3", "comparator"])]:
    text = checked(logfile)
    for group in groups:
        require(f"PASS {group} Comparator.compareAt and Comparator.checkAxioms for {len(names[group])} targets"
                in text, logfile)
    require("PASS Lean kernel replay" in text, logfile)
    result[key] = dict(log=logfile, status="pass", core=m, v3=v,
                       modules=int(re.search(r"kernel replay of (\d+) local modules", text).group(1)),
                       declarations=int(re.search(r"Replaying (\d+) declarations", text).group(1)),
                       method="Comparator on separate compiled modules, Lean kernel replay over prior project and mathlib")
result["compiled_module_comparison"]["extended"] = n

controls = checked("controls.log")
for case in ("valid accepted", "different goal rejected", "missing proof rejected", "new axiom rejected"):
    require("PASS " + case in controls, "controls.log")
result["controls"] = dict(log="controls.log", status="pass", cases=4)
for key in ["v3", "core", "comparator"]:
    path = here / (key + ".log")
    if not path.is_file():
        continue
    text = checked(path.name)
    cfg = data(key + ".json")
    require("Your solution is okay!" in text and "Lean default kernel accepts the solution" in text, path.name)
    for mod in (cfg["challenge_module"], cfg["solution_module"]):
        require("Building " + mod in text, path.name)
    out = re.sub(r"WARNING: THIS IS NOT REAL LANDRUN![^\n]*\n|\[landrun:warn\][^\n]*\n", "", text)
    require(out.count("Exporting #[" + ", ".join(names[key]) + ", propext, Quot.sound, Classical.choice,") == 2,
            path.name + " target list")
    result[key + "_standalone"] = dict(log=path.name, config=key + ".json", status="pass", targets=len(names[key]),
        method="standalone Comparator and lean4export, empty initial kernel environment",
        runner=("development shim" if "THIS IS NOT REAL LANDRUN" in text else "Landrun"),
        nanoda=cfg["enable_nanoda"])
if (here / "base.log").is_file():
    result["historical_record"] = dict(log="base.log", config="base.json", applies_to_v3=False)
(here / "source-sha256.json").write_text(json.dumps(hashes, sort_keys=True, indent=2) + "\n")
(here / "result.json").write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n")
print(json.dumps(result, indent=2, ensure_ascii=False))
