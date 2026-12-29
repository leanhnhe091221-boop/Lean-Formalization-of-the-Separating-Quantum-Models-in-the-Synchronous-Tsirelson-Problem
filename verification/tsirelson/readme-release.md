# The synchronous Tsirelson problem for binary measurements — Lean 4

[![Source integrity](https://github.com/leanhnhe091221-boop/Lean-Formalization-of-the-Separating-Quantum-Models-in-the-Synchronous-Tsirelson-Problem/actions/workflows/integrity.yml/badge.svg?branch=main)](https://github.com/leanhnhe091221-boop/Lean-Formalization-of-the-Separating-Quantum-Models-in-the-Synchronous-Tsirelson-Problem/actions/workflows/integrity.yml)

English | [中文](README.zh.md)

[Manuscript (61 pages)](docs/paper_tsirelson.pdf) · [Paper–Lean correspondence](docs/correspondence-tsirelson.md) · [中文对照表](docs/correspondence-tsirelson.zh.md)

This repository formalizes the main results of the paper by Minbo Gao, Tianshi Yu and Lihong Zhi. **With at most four questions per player, every synchronous binary correlation in the commuting-operator model has an exact finite-dimensional realization. Five questions suffice to separate all three models.**

**Check the main theorems.** Install [elan](https://github.com/leanprover/elan) and run `bash reproduce.sh quick` in Bash from the repository root. This builds the proof module, checks equality at four and separation at five, and audits the axioms of Theorems 1.1 and 1.2. The first run downloads the mathlib cache and compiles the proofs.

## Theorem 1.1 — equality at four questions and separation at five

The two threshold cases on [page 1 of the paper](docs/paper_tsirelson.pdf#page=1) follow from the two clauses of a single Lean proposition, `Dichotomy`. Start with the following three files.

| What to check | Source | What to look for |
| --- | --- | --- |
| The three synchronous correlation sets | [`SynchronousBinary/Tsirelson/Definitions.lean`, lines 17–27](SynchronousBinary/Tsirelson/Definitions.lean#L17-L27) | `Sync`, `Cq`, `Cqa` and `Cqc` |
| The full theorem statement | [`SynchronousBinary/Tsirelson/Endpoints.lean`, lines 72–74](SynchronousBinary/Tsirelson/Endpoints.lean#L72-L74) | `Dichotomy` spells out both ranges, the equalities and the strict inclusions |
| The proof | [`SynchronousBinary/Tsirelson/MainTheorems.lean`, lines 19–20](SynchronousBinary/Tsirelson/MainTheorems.lean#L19-L20) | `theorem_1_1 : Dichotomy` has no additional hypotheses |

| Threshold case | Conclusion | Specialization of `Dichotomy` |
| --- | --- | --- |
| Equality at four | $C^s_{\mathrm q}(4,2)=C^s_{\mathrm{qa}}(4,2)=C^s_{\mathrm{qc}}(4,2)$ | Take $n=4$ in [line 73](SynchronousBinary/Tsirelson/Endpoints.lean#L73), which covers $1\le n\le4$ |
| Separation at five | $C^s_{\mathrm q}(5,2)\subsetneq C^s_{\mathrm{qa}}(5,2)\subsetneq C^s_{\mathrm{qc}}(5,2)$ | Take $n=5$ in [line 74](SynchronousBinary/Tsirelson/Endpoints.lean#L74), which covers $n\ge5$ |

**Inspect the recorded checks.** The [independent statement](TsirelsonCore.lean#L15-L17) also spells out both clauses. [Line 25 of the core configuration](verification/tsirelson/core.json#L25) lists `TsirelsonCore.theorem_1_1`. The [core replay log](verification/tsirelson/core-replay.log) records the statement comparisons, axiom checks and kernel replay for this group of 30 targets.

### Definitions of the correlation sets

Each player receives one of $n$ questions and gives a binary answer. Lean represents the conditional probability $p(a,b\mid i,j)$ by `p i j a b`, with $a,b\in\{0,1\}$. The type [`Table`](SynchronousBinary/Definitions.lean#L11) alone specifies a real array. [`Sync`](SynchronousBinary/Tsirelson/Definitions.lean#L17) requires $p(a,b\mid i,i)=0$ whenever $a\ne b$, so the players always agree on equal questions. Each binary measurement uses [a projection and its complement](SynchronousBinary/CommutingStrategyDefinitions.lean#L10).

- [`Cq n`](SynchronousBinary/Tsirelson/Definitions.lean#L20) consists of synchronous tables realized exactly by a [finite-dimensional tensor-product strategy](SynchronousBinary/FiniteTensorStrategyDefinitions.lean#L12-L22). The players measure their own finite-dimensional factors and share a unit vector in the tensor product.
- [`Cqa n`](SynchronousBinary/Tsirelson/Definitions.lean#L23) takes the closure of **all** finite-dimensional tensor-product correlations and imposes synchrony on the limit. The approximating tables need not be synchronous.
- [`Cqc n`](SynchronousBinary/Tsirelson/Definitions.lean#L26) consists of synchronous tables realized by a [commuting-operator strategy](SynchronousBinary/CommutingRealizableDefinitions.lean#L7-L11). Both players act on one possibly infinite-dimensional Hilbert space. Each of Alice’s projections commutes with each of Bob’s.

### Check the four- and five-question claims in Lean

Install [elan](https://github.com/leanprover/elan) and run the following in Bash from the repository root. The first build compiles the dependencies of the proof module. If that module is already built, start at `lake env lean`. These commands leave the source files unchanged.

```sh
lake exe cache get
lake build SynchronousBinary.Tsirelson.MainTheorems
lake env lean --stdin <<'LEAN'
import SynchronousBinary.Tsirelson.MainTheorems
open SynchronousBinary.Tsirelson
#print Sync
#print Cq
#print Cqa
#print Cqc
#print Dichotomy
#check (theorem_1_1.1 4 (by decide) (by decide) :
  Cq 4 = Cqa 4 ∧ Cqa 4 = Cqc 4)
#check (theorem_1_1.2 5 (by decide) :
  Cq 5 ⊂ Cqa 5 ∧ Cqa 5 ⊂ Cqc 5)
#print axioms theorem_1_1
LEAN
```

**Reading the output.** The commands should finish without errors. The two `#check` commands require Lean to verify the types `Cq 4 = Cqa 4 ∧ Cqa 4 = Cqc 4` and `Cq 5 ⊂ Cqa 5 ∧ Cqa 5 ⊂ Cqc 5`. Here `⊂` means strict inclusion. Every name reported by `#print axioms` should appear in the three-axiom list below. To enforce the list automatically, run `bash verification/tsirelson/check.sh --audit-only`.

### Axiom dependencies

The [audit](verification/tsirelson/Audit.lean) and [Comparator configuration](verification/tsirelson/core.json) allow only **`propext`** (propositional extensionality), **`Classical.choice`** (classical choice) and **`Quot.sound`** (soundness of quotients). The [recorded audit](verification/tsirelson/audit.log) passed for both main theorems and the other targets. Their proofs have no dependencies on `sorryAx`, project-specific axioms or compiler trust axioms. For each of the [five v3 additions](verification/tsirelson/v3-audit.log), the log lists exactly these three axioms.

The [core challenge](TsirelsonCoreChallenge.lean#L146) uses `sorry` to mark the statements to be proved. The [solution](TsirelsonCoreSolution.lean#L154) imports the shared [definitions](TsirelsonCore.lean#L15) and the proofs. It never imports the challenge. Run `#print axioms` on the proofs or the solution, since the challenge contains placeholders.

### Independent statement check and kernel replay

To compare the proofs against the separately stated goals, run the following after the cache step on Linux or WSL. This is the smallest bundled replay that includes **both main theorems**.

```sh
lake build TsirelsonCoreChallenge TsirelsonCoreSolution
bash verification/tsirelson/replay.sh --core
```

[`Replay.lean`](verification/tsirelson/Replay.lean) loads the two sides separately, compares their statements with Comparator, checks the solution axioms and replays the paper proofs in Lean’s kernel over the earlier project and mathlib. The [recorded core run](verification/tsirelson/core-replay.log) covers 30 targets and replays 18,143 declarations in 974 modules. The five v3 targets form a subset of those 30. **`check.sh --v3` alone omits Theorems 1.1 and 1.2.**

## From the paper to the proofs

[Theorem 1.2](docs/paper_tsirelson.pdf#page=2) characterizes Connes embeddability for a finite von Neumann algebra with separable predual and a faithful normal tracial state. In **every** matrix amplification $M_k(\mathcal N)$, $k \ge 1$, the pairwise moments of any five projections must be simultaneously approximable by projections in a single matrix algebra with normalized trace. This [five-projection test](TsirelsonCore.lean#L119) is also sufficient. To check Theorem 1.2 in the same session, insert `#print PairwiseAmplificationTest`, `#check theorem_1_2` and `#print axioms theorem_1_2` on separate lines before the closing `LEAN` above.

| Paper | Independent statement | Solution | Proof in the library |
| --- | --- | --- | --- |
| [Theorem 1.1](docs/paper_tsirelson.pdf#page=1) | [Dichotomy](TsirelsonCoreChallenge.lean#L146) | [`TsirelsonCore.theorem_1_1`](TsirelsonCoreSolution.lean#L154) | [`theorem_1_1`](SynchronousBinary/Tsirelson/MainTheorems.lean#L19) |
| [Theorem 1.2](docs/paper_tsirelson.pdf#page=2) | [Embedding criterion](TsirelsonCoreChallenge.lean#L150) | [`TsirelsonCore.theorem_1_2`](TsirelsonCoreSolution.lean#L158) | [`theorem_1_2`](SynchronousBinary/Tsirelson/MainTheorems.lean#L22) |

1. **Four questions.** [`exact_four`](SynchronousBinary/Tsirelson/Four.lean#L11) realizes every four-projection moment table in a finite-dimensional tracial algebra. Together with [nonclosure from five questions onward](SynchronousBinary/Tsirelson/Endpoints.lean#L28), this [reduces the classification](SynchronousBinary/Tsirelson/Four.lean#L30) to proving `¬ E 5`. Here [`E n`](SynchronousBinary/Tsirelson/Definitions.lean#L14) means that every tracial moment table of $n$ projections admits matrix approximation.
2. **Five questions.** Lean proves [`factor_five_tests`](SynchronousBinary/Tsirelson/MainTheorems.lean#L13). It follows that `E 5` would imply [`E n` for every $n$](SynchronousBinary/Tsirelson/FactorImplications.lean#L44), contradicting [`not_E_six`](SynchronousBinary/Tsirelson/Endpoints.lean#L35). The [six-projection obstruction](SynchronousBinary/SixQuestionSeparation.lean#L53) has its own proof in the library. The same argument gives the [embedding criterion](SynchronousBinary/Tsirelson/EmbeddingFactor.lean#L67).
3. **Four questions with partial synchrony.** [Proposition 7.5](SynchronousBinary/Tsirelson/AffineRecovery.lean#L97) recovers a missing measurement. [Corollary 7.6](SynchronousBinary/Tsirelson/SevenApplications.lean#L21) proves $C_{\mathrm q}\subsetneq C_{\mathrm{qs}}\subsetneq C_{\mathrm{qa}}\subsetneq C_{\mathrm{qc}}$ for the [unrestricted models](SynchronousBinary/Tsirelson/BinaryModels.lean#L32). The witnesses for the last two inclusions [agree on the first three questions and can disagree on the fourth](SynchronousBinary/Tsirelson/BinaryModels.lean#L74). This explains why the separation is compatible with Theorem 1.1.

The [correspondence table](docs/correspondence-tsirelson.md) follows the PDF dated December 29, 2026. It covers 2 numbered definitions, 58 numbered results and 2 remarks. It flags differences in hypotheses, scope or individual conclusions for 14 results. For instance, [Theorem 6.1](docs/correspondence-tsirelson.md#sec-6) assumes equality of threshold infima. The corresponding Lean proofs start from approximation hypotheses. Some Lean names retain earlier numbering, including [`theorem_5_1_v2`](SynchronousBinary/Tsirelson/SplitAssembly.lean#L17) for Theorem 4.5.

## Verification options and recorded results

### Reproduce the checks locally or on GitHub

[`reproduce.sh`](reproduce.sh) uses the pinned Lean toolchain and mathlib revision in all four modes. Set `SKIP_CACHE=1` if the mathlib cache is already available.

| Command | Scope |
| --- | --- |
| `bash reproduce.sh quick` | Default. Print the definitions, check Theorem 1.1 at four and five questions and the type of Theorem 1.2, and enforce the axiom whitelist for both theorems. |
| `bash reproduce.sh core` | Compare the 30 independent core statements, check their axioms and replay the proof modules over the existing dependencies. |
| `bash reproduce.sh audit` | Check public types, imports, axioms and key dependencies of the five additions. |
| `bash reproduce.sh all` | Run the audit, compare the core and extended targets, and replay the paper layer in the Lean kernel. See below for the separate standalone export checks. |

Every push triggers [source integrity checks](https://github.com/leanhnhe091221-boop/Lean-Formalization-of-the-Separating-Quantum-Models-in-the-Synchronous-Tsirelson-Problem/actions/workflows/integrity.yml) for the file hashes, Lean and mathlib pins, theorem statement and verification settings. These checks do not compile Lean. For a fresh build, select **Run workflow** and a mode under [Lean verification](https://github.com/leanhnhe091221-boop/Lean-Formalization-of-the-Separating-Quantum-Models-in-the-Synchronous-Tsirelson-Problem/actions/workflows/lean.yml), or run the corresponding command locally. The two workflows report their results separately.

### Underlying verification scripts

Run `bash verification/tsirelson/check.sh` with one of the following options from the project root. [The script](verification/tsirelson/check.sh) uses Bash and the inventory checks use Python 3. **On Windows, run the scripts in WSL.** Native Windows Python sorts paths case-insensitively, so [the import check](verification/tsirelson/validate.py#L87-L89) can report `Incomplete imports` even when every file is present.

For standalone Comparator runs on Linux, install [Landrun](https://github.com/Zouuup/landrun/releases/tag/v0.2.0) on `PATH` or set `COMPARATOR_LANDRUN` to its path.

| Option | Scope |
| --- | --- |
| `--audit-only` | Build the core and extended interfaces. Check imports, public types and axioms, including private declarations, and [trace key dependencies](verification/tsirelson/V3Audit.lean) of the five additions. |
| `--replay` | Run the audit, compare the core and extended targets and replay the paper layer over the earlier project and mathlib. |
| `--core` | Run standalone Comparator on [all 30 core statements](verification/tsirelson/core.json), including Theorems 1.1 and 1.2. |
| `--v3` | Run standalone Comparator on [five additions](verification/tsirelson/v3.json) only, covering [Theorem 5.1](SynchronousBinary/Tsirelson/FiveThreshold.lean#L29), [Corollary 7.2](SynchronousBinary/Tsirelson/SevenApplications.lean#L15), [Proposition 7.5](SynchronousBinary/Tsirelson/AffineRecovery.lean#L97) and [Corollaries 7.6](SynchronousBinary/Tsirelson/SevenApplications.lean#L21) and [7.7](SynchronousBinary/Tsirelson/SevenApplications.lean#L33). |
| No option | Run the audit, then standalone Comparator on the core and [extended configurations](verification/tsirelson/comparator.json) in turn. |

The [v3 verification record](verification/tsirelson/result.json) reports 18,708 audited declarations. The [full module replay](verification/tsirelson/replay.log) compared 30 core and 6,660 extended targets (113 interfaces and 6,547 public theorems), then replayed 18,915 declarations in 1,031 modules.

The [standalone log](verification/tsirelson/v3.log) records **five** targets checked by exporting their dependencies with lean4export and replaying them from an empty Lean kernel environment. Nanoda was disabled. These logs refer to the [v3 source archive](verification/tsirelson/manuscript.json). Use the correspondence tables for page numbers in the bundled PDF.

## Pinned environment and repository map

- [Lean 4.33.1](lean-toolchain) and [mathlib](lake-manifest.json) at `0df444a360eaa60ab8c11dca51a86af692955474`.
- [Comparator](tools/comparator) at `3927ad383f208ae977c340a91c48ac9b497d2097` and [lean4export](tools/lean4export) at `15f6055e299ad5b89345e533cc2192f4cc00f659`. Both tools are vendored with [local changes documented](tools/PROVENANCE.md).

| Path | Contents |
| --- | --- |
| [`docs/`](docs) | Manuscript and both correspondence tables |
| [`SynchronousBinary/`](SynchronousBinary) | Foundational proofs, including the six-question separation |
| [`SynchronousBinary/Tsirelson/`](SynchronousBinary/Tsirelson) | 1,027 paper modules and their [import list](SynchronousBinary/Tsirelson.lean) |
| [`verification/tsirelson/`](verification/tsirelson) | [Statement index](verification/tsirelson/INDEX.md), checks, configurations and logs |
| [`MANIFEST.sha256`](MANIFEST.sha256) | File hashes for this distribution, including the PDF and both tables |

## Earlier versions

The first paper proved approximation at four questions and separation at eight. The next paper lowered the separation bound to six. The present manuscript proves exact realization at four and separation at five, completing the classification for binary synchronous correlations.

- [`legacy-four-six-eight`](https://github.com/leanhnhe091221-boop/Lean-Formalization-of-the-Separating-Quantum-Models-in-the-Synchronous-Tsirelson-Problem/tree/legacy-four-six-eight) preserves [both earlier papers and the revision for four questions](https://github.com/leanhnhe091221-boop/Lean-Formalization-of-the-Separating-Quantum-Models-in-the-Synchronous-Tsirelson-Problem/tree/legacy-four-six-eight/docs), their Lean proofs, the ShuffleWord counterexample and the original verification records.
- [`unified-2026-12-22`](https://github.com/leanhnhe091221-boop/Lean-Formalization-of-the-Separating-Quantum-Models-in-the-Synchronous-Tsirelson-Problem/tree/unified-2026-12-22/unified) preserves the [unified Lean project](https://github.com/leanhnhe091221-boop/Lean-Formalization-of-the-Separating-Quantum-Models-in-the-Synchronous-Tsirelson-Problem/tree/unified-2026-12-22/unified/Lean) and [verification records](https://github.com/leanhnhe091221-boop/Lean-Formalization-of-the-Separating-Quantum-Models-in-the-Synchronous-Tsirelson-Problem/tree/unified-2026-12-22/unified/Verification) from December 22, 2026.

## License

The project’s original code and accompanying documentation are available under the [MIT License](LICENSE). The MIT license does not cover the manuscript PDF. Imported proofs and bundled tools remain subject to their respective terms. See the [source provenance](verification/reference-port.json) and [third-party notices](THIRD_PARTY_NOTICES.md).
