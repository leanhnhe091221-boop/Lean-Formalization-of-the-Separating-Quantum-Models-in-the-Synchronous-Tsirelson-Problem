"""Freeze the Comparator target list from the reviewed inventory and interfaces."""
from pathlib import Path
import json

base = Path(__file__).resolve().parent
entry = json.loads((base/'targets.json').read_text())
types = json.loads((base/'types.json').read_text())
proofs = sorted({item['name'] for item in types})
assert len(proofs) == len(types)
assert not (set(entry.values()) - set(proofs))
config = dict(challenge_module='TsirelsonChallenge',solution_module='TsirelsonSolution',
              theorem_names=list(entry)+proofs,
              permitted_axioms=['propext','Quot.sound','Classical.choice'], enable_nanoda=False)
(base/'comparator.json').write_text(json.dumps(config, indent=2, ensure_ascii=False)+'\n')
print(len(entry),'entry points,',len(proofs),'library targets')
