"""Render both editions' statement maps, or check them without changing any files."""
from collections import Counter
import json
from pathlib import Path
import re
import sys

base = Path(__file__).resolve().parent
root = base.parents[1]
ms = json.loads((base / "manuscript.json").read_text())
types = {t["name"]: t for t in json.loads((base / "types.json").read_text())}


def lookup(key):
    matches = [name for name in types if name.endswith("." + key)]
    if len(matches) != 1:
        raise ValueError((key, matches))
    return matches[0]


def rows(stem):
    data = []
    for line in (base / (stem + ".tsv")).read_text().splitlines():
        num, page, kind, status, keys, desc = line.split("\t")
        data.append(dict(id=num, page=int(page), kind=kind, status=status,
                         theorems=[lookup(x) for x in keys.split()], scope=desc))
    return data


def link(name):
    t = types[name]
    path = t["module"].replace(".", "/") + ".lean#L" + str(t["line"])
    return f"[`{name.split('.')[-1]}`](../../{path})"


def declaration(file, name):
    source = (root / file).read_text().splitlines()
    lines = [i for i, s in enumerate(source, 1) if re.match(r"theorem " + re.escape(name) + r"\b", s)]
    if len(lines) != 1:
        raise ValueError((file, name, lines))
    return f"../../{file}#L{lines[0]}"


def title(row):
    n = row["id"]
    if row["kind"] == "节":
        return f"第 {n} 节"
    if row["kind"] == "式":
        return f"式 ({n.split('-')[0]})"
    return row["kind"] + " " + n


def prior_table(data):
    lines = ["| 结果 | 页 | 状态 | 证明范围 | Lean 入口 |", "|---|---:|---|---|---|"]
    for row in data:
        links = " · ".join(map(link, row["theorems"]))
        lines.append(f"| {title(row)} | {row['page']} | {row['status']} | {row['scope']} | {links} |")
    return "\n".join(lines)


def current_table(data):
    lines = ["| v3 结果 | 手稿源码位置 | 结论 | Lean 接口 |", "|---|---|---|---|"]
    for row in data:
        loc = row["tex"]
        source = f"{loc['file']} L{loc['lines'][0]}–{loc['lines'][1]}"
        name = row["theorems"][0].split(".")[-1]
        challenge = declaration("TsirelsonCoreChallenge.lean", name)
        solution = declaration("TsirelsonCoreSolution.lean", name)
        lines.append(f"| {title(row)} | {source} | {row['scope']} | {link(row['theorems'][0])}"
                     f" · [题面]({challenge}) · [解答]({solution}) |")
    return "\n".join(lines)


def generate():
    results = rows("coverage")
    previous = rows("coverage-previous")
    supplement = rows("supplement")
    if [r["id"] for r in results] != list(ms["labels"]) or len(results) != 5:
        raise ValueError("Missing or reordered v3 items")
    if len(previous) != 39 or len(supplement) != 13:
        raise ValueError("Incomplete December 28 map")
    for row in results:
        row["tex"] = ms["labels"][row["id"]]
        if row["tex"]["page"] != row["page"]:
            raise ValueError("Wrong page for " + row["id"])
        row["core"] = "TsirelsonCore." + row["theorems"][0].split(".")[-1]
    current = dict(source=ms["source"], sha256=ms["sha256"], manuscript_date=ms["manuscript_date"],
                   scope=ms["scope"], complete=all(x["status"] == "已证" for x in results),
                   results=results, previous="coverage-previous.json")
    legacy = dict(source="Synchronous_Tsirelson.pdf",
                  sha256="36252dfd18325998d5c8bab98bce8d7a57871042506fd0073e8ed0107a9b16f5",
                  manuscript_date="2026-12-28",
                  complete=all(x["status"] == "已证" for x in previous + supplement),
                  results=previous, supplement=supplement)
    intro = (base / "intro.md").read_text().replace("{sha}", ms["sha256"])
    intro = intro.replace("{core}", str(len(json.loads((base / "core.json").read_text())["theorem_names"])))
    intro = intro.replace("{ext}", str(len(json.loads((base / "targets.json").read_text()))))
    intro = intro.replace("{library}", str(len(types)))
    intro = intro.replace("{table}", current_table(results))
    detail = []
    for row in results:
        detail.append("- " + title(row) + "　" + " · ".join(map(link, row["theorems"][1:])))
    intro = intro.replace("{detail}", "\n".join(detail))
    prior = (base / "intro-previous.md").read_text().replace("{sha}", legacy["sha256"])
    prior = prior.rstrip() + "\n\n" + prior_table(previous) + "\n\n## 其他关键步骤\n\n"
    prior += prior_table(supplement) + "\n"
    print("December 29 (requested)", dict(Counter(x["status"] for x in results)))
    print("December 28", dict(Counter(x["status"] for x in previous)), len(supplement), "supplementary")
    encode = lambda obj: json.dumps(obj, ensure_ascii=False, indent=2) + "\n"
    return {"coverage.json": encode(current), "coverage-previous.json": encode(legacy),
            "INDEX.md": intro, "INDEX-previous.md": prior}


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--check"]):
        raise SystemExit("Expected no arguments or --check")
    for name, text in generate().items():
        dest = base / name
        if sys.argv[1:] == ["--check"]:
            if dest.read_text() != text:
                raise SystemExit("Stale index file " + name)
        else:
            dest.write_text(text)
