# Verification guide

[中文](verification.zh.md) · [Project overview](../README.md) · [Four/eight correspondence](correspondence.md) · [Six-question correspondence](correspondence-six.md)

## Environment and first build

On Linux or WSL, install Bash, Git, Python 3, [elan](https://github.com/leanprover/elan) and standard build tools. The control tests in `all` require Python 3.9 or later. Run these commands from the repository root.

```sh
sha256sum -c SHA256SUMS --quiet
lake exe cache get
bash reproduce.sh quick
```

The first command checks file integrity. The optional second command downloads mathlib artifacts. [lean-toolchain](../lean-toolchain) selects Lean 4.33.1 and [lake-manifest.json](../lake-manifest.json) pins mathlib and its transitive dependencies. Lake fetches missing dependencies. Even `quick` builds the dependencies of the six-question proof on first use.

## Choose a check

| Command | Scope |
| --- | --- |
| `bash reproduce.sh quick` | Check the three six-question statements and their axioms, replay the final separation module, and check and replay all five shuffle-word modules |
| `bash reproduce.sh shuffle` | Build the supplement and its dependencies, check the statement of Theorem 3.4, audit axioms and replay the five modules |
| `bash reproduce.sh six` | Check the six-question statements, replay all 257 six-question modules and run the six-question Comparator configuration |
| `bash reproduce.sh all` | Check both papers, run all four Comparator configurations and the control tests, and verify the supplement |

[reproduce.sh](../reproduce.sh) saves a separate log directory under `repro-runs/` for each run. To check only the first paper's main theorem, run

```sh
lake build SynchronousBinary.EightQuestionSeparation
lake env lean verification/CheckMain.lean
```

[CheckMain.lean](../verification/CheckMain.lean) prints the definitions and checks the four-projection approximation theorem and the combined four/eight theorem. [CheckSix.lean](../verification/CheckSix.lean) expands the sets in the statements of strict inclusion, inequality and existence of a witness. Both checks traverse axiom dependencies recursively.

## Library audit and Comparator

The default `lake build` builds [SynchronousBinary](../SynchronousBinary.lean), with 1,878 original modules and 257 six-question modules. [check.sh](../tools/check.sh) runs [Audit.lean](../verification/Audit.lean) and the first three configurations below. The `--supporting-only` option skips the third. For [check-six.sh](../tools/check-six.sh), `--compare` runs the fourth configuration and `--replay` checks each six-question module.

| Configuration | Interface | Targets |
| --- | --- | ---: |
| [comparator.json](../verification/comparator.json) | `Challenge` / `Solution` | 263 |
| [four-chain-comparator.json](../verification/four-chain-comparator.json) | `FourChainChallenge` / `FourChainSolution` | 36 |
| [four-comparator.json](../verification/four-comparator.json) | `FourChallenge` / `FourSolution` | 1 |
| [six-comparator.json](../verification/six-comparator.json) | `SixChallenge` / `SixSolution` | 1 |
| Total | | 301 |

The first three Challenge files use `sorry` to specify expected statements. [SixChallenge.lean](../SixChallenge.lean) deduces strict inclusion from inclusion and the existence of a witness. [SixSolution.lean](../SixSolution.lean) invokes the strict inclusion theorem directly. Both proofs depend on [`six_strict`](../SynchronousBinary/SixQuestionSeparation.lean#L38).

Comparator loads the two statements separately, compares their types, checks proof dependencies and replays the exported proofs through Lean's default kernel. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The [controls](../tools/comparator_controls.py) require a correct proof to pass, a changed statement to fail and a solution using `sorry` to fail. All four configurations use the development runner without Landrun isolation. Nanoda is disabled. See [tool provenance](../tools/PROVENANCE.md).

## Supplement to Theorems 3.3 and 3.4

[check-shuffle.sh](../tools/check-shuffle.sh) separately builds [ShuffleWord.lean](../ShuffleWord.lean) and four modules in [ShuffleWord/](../ShuffleWord/). [CheckShuffle.lean](../verification/CheckShuffle.lean) states the finite maximum-error bound with explicit quantifiers over sizes and selfadjoint triples, then audits axiom dependencies. These five modules are replayed by `leanchecker` against their compiled imports, separately from Comparator. After `quick` or `all` you can use both imports in one file.

```lean
import SynchronousBinary.SixMeasurements
import ShuffleWord

#check SynchronousBinary.QuantumCorrelations.six_question_synchronous_quantum_strict_subset
#check SynchronousBinary.Six.not_selfAdjointShuffleConjecture
```

## Recorded checks

The logs cover three stages. The 301 Comparator targets are the sum of the 300 targets checked for the first paper and the one target checked for the second. The runs reused caches. The [log inventory](../evidence/README.md) lists the files for each stage.

| Record | Results in the logs | Comparator |
| --- | --- | --- |
| [Four and eight questions, 2026-11-29](../verification/result.json) | [`four_eight_main`](../verification/main.log#L58) passed. The [recursive audit](../verification/check.log#L3107) covered 20,672 theorem declarations among 39,065 declarations. | The kernel accepted [263](../verification/check.log#L7929), [36](../verification/check.log#L11084) and [1](../verification/check.log#L11302) targets. All three [control tests](../verification/controls.log) behaved as expected. |
| [Combined library, 2026-12-09](../verification/six-result.json) · [Summary](../verification/six-check-summary.txt) | The run rechecked [the first paper’s main theorem](../evidence/six-complete.log#L3798) and audited [25,322 theorem declarations among 45,173 declarations](../evidence/six-complete.log#L3799). It checked [six-question strict inclusion](../evidence/six-complete.log#L7081), audited [6,105 six-question declarations](../evidence/six-complete.log#L7087) and [replayed 257 modules](../evidence/six-complete.log#L7345). | The kernel accepted [`SixVerification.six_binary_separation`](../evidence/six-comparator-final.log#L5027). |
| [Shuffle words](../evidence/quick.log#L4429) | The cached `quick` run checked the [factor counterexample](../evidence/quick.log#L4437), audited [124 declarations](../evidence/quick.log#L4440) and [replayed five modules](../evidence/quick.log#L4446). | No additional target. |

## Matching the records to this checkout

- **Four and eight questions.** Of the 1,991 [original inputs](../verification/verified-inputs-sha256.json), 1,975 match byte for byte, including all 1,878 proof modules. The other 16 entries are the 13 [earlier manuscript files](../verification/source-sha256.json) and three files updated for the combined library, `SynchronousBinary.lean`, `lakefile.toml` and `verification/Audit.lean`. The [earlier inventory](coverage.md) uses 37 source labels. The correspondence table follows the 36 numbered items in the current PDF.
- **Combined library.** All [2,135 proof modules](../evidence/six-all-project-hashes.txt) and all [268 recorded inputs](../evidence/six-proof-inputs.json) match their hashes, including the three updated files. The two lists overlap. The recorded manuscript hash identifies an earlier draft of the six-question paper.
- **Shuffle words.** The five modules match the source archive `six-binary-lean-source-2026-12-14-clean.zip`. The `quick` log records the checks but contains no file hashes for these modules. They are outside both December 9 lists.

[SHA256SUMS](../SHA256SUMS) covers every file in this distribution except itself, including both PDFs and the five supplementary modules. The [first](correspondence.md) and [second](correspondence-six.md) tables compare the numbered statements with the Lean declarations and describe differences in the proofs.
