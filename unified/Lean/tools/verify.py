#!/usr/bin/env python3
"""Build Solution, verify the four intended Challenge holes and replay from scratch."""
from pathlib import Path
import argparse
import json
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
LIB = "SynchronousBinary"
TARGETS = [
    "four_binary_equality",
    "eight_binary_separation",
    "six_binary_separation",
    "shuffle_word_counterexample",
]


def require(ok, message):
    if not ok:
        raise SystemExit("FAIL " + message)


def graph():
    paths = sorted((ROOT / LIB).rglob("*.lean")) + sorted(ROOT.glob("*.lean"))
    source = {".".join(p.relative_to(ROOT).with_suffix("").parts):
              p.read_text(encoding="utf-8") for p in paths}
    require({m for m in source if "." not in m} == {"Challenge", "Solution"},
            "the only top-level Lean files must be Challenge and Solution")

    def reachable(root):
        todo, seen = [root], set()
        while todo:
            m = todo.pop()
            if m in seen:
                continue
            require(m in source, f"missing import {m}")
            seen.add(m)
            for dep in re.findall(r"(?m)^(?:public )?import ([\w.]+)", source[m]):
                if dep.split(".")[0] in {LIB, "Challenge", "Solution"}:
                    todo.append(dep)
        return seen - {root}

    decls = reachable("Challenge")
    require(decls and all(m.startswith(LIB + ".Definitions.") for m in decls),
            "a proof module reached Challenge")
    library = set(source) - {"Challenge", "Solution"}
    proof = reachable("Solution")
    require(proof == library, f"unexpected or unaudited modules {sorted(proof ^ library)}")
    for m in library | {"Solution"}:
        require(not re.search(r"\b(?:sorry|sorryAx|native_decide)\b|^ *axiom\s", source[m], re.M),
                f"unexpected proof placeholder or axiom in {m}")
    pattern = r"(?ms)^theorem\s+(\w+)\s*:\s*(.*?)\s*:="
    goals = re.findall(pattern, source["Challenge"])
    require([g[0] for g in goals] == TARGETS and goals == re.findall(pattern, source["Solution"]),
            "the four public statement headers must match")
    lines = [i for i, line in enumerate(source["Challenge"].splitlines(), 1)
             if line.startswith("theorem ")]
    print(f"PASS matched four statements, {len(decls)} definition modules, "
          f"{len(library)} library modules", flush=True)
    return paths, lines, len(library)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build-copy", type=Path,
                        help="Optional identical source copy for the Lake build, e.g. on WSL ext4")
    args = parser.parse_args()
    build = args.build_copy.resolve() if args.build_copy else ROOT
    paths, goal_lines, count = graph()

    def check_copy():
        if build == ROOT:
            return
        for path in paths + [ROOT / p for p in ("lean-toolchain", "lakefile.toml", "lake-manifest.json")]:
            rel = path.relative_to(ROOT)
            require((build / rel).read_bytes() == path.read_bytes(), f"build copy differs at {rel}")
        print(f"PASS identical inputs in {build}", flush=True)

    check_copy()
    subprocess.run(["lake", "build", "Solution"], cwd=build, check=True)
    check_copy()

    # Lake supplies only the environment. Launch each check in the source directory.
    # This also works for an identical build on the WSL filesystem.
    def check_tool(*cmd, expect_failure=False):
        relay = ("import subprocess,sys; "
                 "sys.exit(subprocess.call(sys.argv[2:], cwd=sys.argv[1]))")
        p = subprocess.run(["lake", "env", sys.executable, "-c", relay, str(ROOT), *cmd],
                           cwd=build, text=True, encoding="utf-8", stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT,
                           env={**os.environ, "LEAN_NUM_THREADS": "1"})
        print(p.stdout, end="", flush=True)
        require((p.returncode != 0) == expect_failure, f"{cmd} exited with {p.returncode}")
        return p.stdout

    negative = check_tool("lean", "-DautoImplicit=false", "--json", "Challenge.lean",
                          expect_failure=True)
    events = [json.loads(line) for line in negative.splitlines() if line.startswith("{")]
    errors = [e for e in events if e.get("severity") == "error"]
    require(len(errors) == 4 and all(e["kind"] == "hasSorry" for e in errors)
            and sorted(e["pos"]["line"] for e in errors) == goal_lines,
            "Challenge must fail on exactly its four theorem holes")
    print("PASS Challenge rejected on exactly four intentional placeholders", flush=True)
    audit = check_tool("lean", "-DautoImplicit=false", "-DwarningAsError=true", "Solution.lean")
    require(f"in {count} library modules" in audit, "audit coverage mismatch")
    for name in TARGETS:
        require(f"PASS SynchronousBinary.Main.{name} depends on" in audit,
                f"missing axiom audit for {name}")
    print(f"Replaying Solution and its full import graph from {ROOT}", flush=True)
    check_tool("leanchecker", "--fresh", "--verbose", "Solution")
    check_copy()
    print("PASS fresh kernel replay of Solution and all imports", flush=True)


if __name__ == "__main__":
    main()
