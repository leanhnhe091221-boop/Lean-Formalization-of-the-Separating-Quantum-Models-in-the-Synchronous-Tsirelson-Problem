"""Refresh only the umbrella import module. Run from the Lake project root."""
from pathlib import Path
new = sorted(Path("SynchronousBinary/Tsirelson").glob("*.lean"))
Path("SynchronousBinary/Tsirelson.lean").write_text(
    "/- Imports of the checked proofs for the December 29 manuscript and the earlier results. -/\n" +
    "".join("import SynchronousBinary.Tsirelson." + p.stem + "\n" for p in new))
print(len(new), 'source modules')
