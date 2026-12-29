"""Bundle a standalone Lake source tree. Run after validating, from the project root."""
from pathlib import Path
import hashlib
import zipfile
import json
import re

v=Path("verification/tsirelson")
out=Path("output/synchronous-tsirelson-lean-v3.zip")
out.parent.mkdir(exist_ok=True)
files={}
def add(path, dest=None):
    p=Path(path)
    assert p.is_file() and not p.is_symlink(), p
    name=dest or p.as_posix()
    assert name not in files and not name.startswith("/") and ".." not in Path(name).parts
    files[name]=p
for file in ["lakefile.toml","lake-manifest.json","lean-toolchain","tools/PROVENANCE.md",
             "verification/reference-port.json"]:
    add(file)
for p in sorted(Path(".").glob("*.lean")):
    add(p)
for p in Path("SynchronousBinary").rglob("*.lean"):
    add(p)
for p in v.iterdir():
    if p.is_file() and p.suffix in {".lean",".py",".sh",".json",".md",".tsv",".txt",".log"}:
        add(p)
add(v/"THIRD_PARTY_NOTICES.md","THIRD_PARTY_NOTICES.md")
add(v/"readme-release.md","README.md")
for file in [".gitattributes", ".gitignore", "reproduce.sh",
             ".github/workflows/integrity.yml", ".github/workflows/lean.yml",
             "LICENSE", "README.zh.md", "docs/paper_tsirelson.pdf",
             "docs/correspondence-tsirelson.md", "docs/correspondence-tsirelson.zh.md"]:
    add(file)
for parent in ["tools/comparator","tools/lean4export"]:
    for p in Path(parent).rglob("*"):
        if set(p.parts).intersection({".git",".lake",".DS_Store","__pycache__"}): continue
        if p.is_file(): add(p)
# Check the local import closure, including prior source modules.
for name,src in files.items():
    if name.endswith(".lean") and not name.startswith("tools/"):
        for mod in re.findall(r"^(?:public )?import +(SynchronousBinary[.\w]*)",src.read_text(encoding="utf-8"),re.M):
            dep=mod.replace(".","/")+".lean"
            assert dep in files,(name,dep)
def sha(b): return hashlib.sha256(b).hexdigest()
hashes={f:sha(p.read_bytes()) for f,p in sorted(files.items())}
# Never package a newer proof under a previous verification record.
for name,expected in json.loads((v/"source-sha256.json").read_text()).items():
    assert hashes.get(name)==expected, "Unverified proof source: " + name
assert (v/"readme-release.md").read_bytes()==Path("README.md").read_bytes()
assert (v/"THIRD_PARTY_NOTICES.md").read_bytes()==Path("THIRD_PARTY_NOTICES.md").read_bytes()
result=json.loads((v/"result.json").read_text())
assert result["complete"] and result["manuscript_date"]=="2026-12-29"
for key in ("lake_build","inventory","audit","core_replay","compiled_module_comparison","v3_audit"):
    assert result[key]["status"]=="pass",key
manifest=''.join(f"{h}  {f}\n" for f,h in hashes.items())
prefix="synchronous-tsirelson-lean/"
def write_entry(z, name, data):
    # ZIPs made on Windows should have the same executable bits as the Git tree.
    entry=zipfile.ZipInfo(prefix+name)
    entry.create_system=3
    entry.external_attr=(0o100755 if name.endswith(".sh") else 0o100644) << 16
    z.writestr(entry, data, compress_type=zipfile.ZIP_DEFLATED, compresslevel=7)

with zipfile.ZipFile(out,"w",compression=zipfile.ZIP_DEFLATED,compresslevel=7) as z:
    for name in sorted(files):
        write_entry(z,name,files[name].read_bytes())
    write_entry(z,"MANIFEST.sha256",manifest)
with zipfile.ZipFile(out) as z:
    assert z.testzip() is None
    for f,h in hashes.items():
        assert sha(z.read(prefix+f))==h,f
    assert z.getinfo(prefix+"tools/comparator/scripts/fake-landrun.sh").external_attr>>16 & 0o111
Path("MANIFEST.sha256").write_bytes(manifest.encode("utf-8"))
print("PASS",len(files),"files",out,out.stat().st_size,sha(out.read_bytes()))
