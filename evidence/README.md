# Verification records

[Verification guide](../docs/verification.md) · [中文核验说明](../docs/verification.zh.md)

The logs record earlier runs with the pinned dependencies and matching caches. New runs of [reproduce.sh](../reproduce.sh) write to `repro-runs/`.

| Record | Scope |
| --- | --- |
| [quick.log](quick.log) | Six-question statements and axiom checks, final module replay and the five shuffle-word modules built and replayed from source |
| [six-complete.log](six-complete.log) | Integrated build, public statements, recursive axiom checks and 257 module replays |
| [six-comparator-final.log](six-comparator-final.log) | Export and kernel replay for the six-question Comparator target |
| [six-all-project-hashes.txt](six-all-project-hashes.txt) and [six-proof-inputs.json](six-proof-inputs.json) | Hashes for the 2,135 modules under `SynchronousBinary/` and 268 inputs for the six-question run, respectively |
| [full-check.log](full-check.log), [independent-four.log](independent-four.log) and [controls.log](controls.log) | Earlier four/eight checks and controls |

The original [four/eight](../verification/result.json) and [six-question](../verification/six-result.json) records retain their manuscript identifiers. Use [SHA256SUMS](../SHA256SUMS) for the files in this checkout. The `.start`, `.time`, `.err` and `.exit` files belong to the corresponding runs. Some output files are empty. Local path prefixes in supplementary logs have been replaced by placeholders.
