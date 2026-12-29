"""Check v3 theorem labels, TeX locations and digests against the supplied archive."""
from hashlib import sha256
import json
from pathlib import Path
import re
import sys
from zipfile import ZipFile

here = Path(__file__).resolve().parent
manifest = json.loads((here / "manuscript.json").read_text())
source = Path(sys.argv[1]) if len(sys.argv) == 2 else here.parents[2] / manifest["source"]
if not source.is_file():
    raise SystemExit("Pass the path to " + manifest["source"] + " as the sole argument.")
if sha256(source.read_bytes()).hexdigest() != manifest["sha256"]:
    raise SystemExit("Unexpected manuscript archive hash")
labels = manifest["labels"]
with ZipFile(source) as archive:
    if archive.testzip() is not None:
        raise SystemExit("Invalid zip checksum")
    main = archive.read("main.tex").decode("utf-8")
    for env in ("lem", "cor", "prop", "defn", "remark"):
        if "\\newtheorem{" + env + "}[thm]" not in main:
            raise SystemExit("The shared theorem counter has changed")
    if r"\newtheorem{thm}{Theorem}[section]" not in main:
        raise SystemExit("The theorem numbering convention has changed")
    inputs = re.findall(r"^\\input\{([^}]+)\}", main, re.M)
    for num, item in labels.items():
        file = item["file"]
        lines = archive.read(file).splitlines(keepends=True)
        first, last = item["lines"]
        block = b"".join(lines[first-1:last])
        if sha256(block).hexdigest() != item["statement_sha256"]:
            raise SystemExit("Statement changed at " + num)
        if "\\label{" + item["label"] + "}" not in lines[first-1].decode("utf-8"):
            raise SystemExit("Unexpected label at " + num)
        if "\\end{" + item["environment"] + "}" not in lines[last-1].decode("utf-8"):
            raise SystemExit("Unexpected end of statement at " + num)
        before = b"".join(lines[:first]).decode("utf-8")
        uncommented = re.sub(r"(?<!\\)%.*", "", before)
        n = len(re.findall(r"\\begin\{(?:thm|lem|prop|cor|defn|remark)\}", uncommented))
        section = inputs.index(file.removesuffix(".tex")) + 1
        if f"{section}.{n}" != num or uncommented.count(r"\section{") != 1:
            raise SystemExit("Theorem numbering changed at " + num)
        print("PASS", num, item["label"], f"{file}:{first}-{last}", item["statement_sha256"])
print("PASS", manifest["source"], manifest["sha256"])
