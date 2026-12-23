# Synchronous binary correlations — Lean formalization

English | [中文](README.zh.md)

This repository formalizes two papers on synchronous binary correlations. The first proves equality at four questions and strict inclusion at eight. The second lowers the upper bound for separation from eight questions to six. The only open case for synchronous binary correlations is now five questions.

## Papers and Lean declarations

| Paper | Results | Paper–Lean correspondence |
| --- | --- | --- |
| [Separating Quantum Models in the Synchronous Tsirelson Problem](docs/paper_four_eight.pdf) (32 pages) | $C^s_{qa}(4,2)=C^s_{qc}(4,2)$ and $C^s_{qa}(8,2)\subsetneq C^s_{qc}(8,2)$ | [English](docs/correspondence.md) · [中文](docs/correspondence.zh.md) |
| [Six Binary Measurements Separate Synchronous Quantum Models](docs/paper_six.pdf) (36 pages) | $C^s_{qa}(6,2)\subsetneq C^s_{qc}(6,2)$ and a counterexample to the selfadjoint matrix formulation of the shuffle-word-embedding conjecture in three variables | [English](docs/correspondence-six.md) · [中文](docs/correspondence-six.zh.md) |

Each table follows its own PDF. The first covers 4 numbered definitions and 32 numbered results, including the lemmas in Appendices A and B. The second covers 9 numbered definitions and 34 numbered results. Page numbers link to the paper and declaration names link to source lines. The tables indicate where Lean combines steps or uses a different statement.

## Start with the main theorems

Both papers first take the closure of all finite-dimensional tensor-product correlations, then impose synchrony on the limit table, as in [`qa`](SynchronousBinary/SixMomentCriterion.lean#L11). For each of the three models, [`physical_synchrony_iff`](SynchronousBinary/NormalCommutingMomentCorrespondence.lean#L71) identifies Lean’s synchrony condition with agreement of the answers whenever the questions coincide.

- For Theorem 1.1 of the first paper, see [`four_eight_main`](SynchronousBinary/EightQuestionSeparation.lean#L78). The eight projections in (4.14) are [`cycleEight`](SynchronousBinary/IntervalWordEightDefinitions.lean#L14).
- For Theorem 1.1 of the second paper, see [`six_question_synchronous_quantum_strict_subset`](SynchronousBinary/SixQuestionSeparation.lean#L58). The witness theorem [`exists_six_synchronous_separation`](SynchronousBinary/SixQuestionSeparation.lean#L49) gives a synchronous commuting correlation outside the closure.
- For the factor counterexample obtained from Theorems 3.3 and 3.4 of the second paper, see [`exists_factor_pencil_with_bmv_gap`](ShuffleWord.lean#L29). The statement [`not_selfAdjointShuffleConjecture`](ShuffleWord.lean#L50) allows approximating matrices of arbitrary size and norm.

| Read | Purpose |
| --- | --- |
| [Definitions.lean](SynchronousBinary/Definitions.lean) | Binary tables, synchrony, projection moments and matrix approximation |
| [FiniteTensorStrategyDefinitions.lean](SynchronousBinary/FiniteTensorStrategyDefinitions.lean) | Finite-dimensional tensor-product correlations |
| [CommutingRealizableDefinitions.lean](SynchronousBinary/CommutingRealizableDefinitions.lean) | Commuting-operator correlations |
| [FourProjectionApproximation.lean](SynchronousBinary/FourProjectionApproximation.lean) | Every four-projection tracial moment table is matrix approximable |
| [EightQuestionSeparation.lean](SynchronousBinary/EightQuestionSeparation.lean) | Eight-question separation and the combined main theorem |
| [SixMomentCriterion.lean](SynchronousBinary/SixMomentCriterion.lean) | Equivalence between six-question separation and a nonapproximable six-projection moment table |
| [SixQuestionSeparation.lean](SynchronousBinary/SixQuestionSeparation.lean) | Six-question strict inclusion, inequality and existence of a witness |
| [ShuffleWord.lean](ShuffleWord.lean) | Trace approximation for BMV polynomials in three variables and the selfadjoint matrix counterexample |

## Paper coverage and proof structure

For four projections, stationarity and algebraically independent weights give relations that bound the growth of the word spaces. A faithful tracial realization, tensor norm estimates and spectral rounding then give matrix projections approximating all pairwise moments. The theorem requires no growth assumption.

The eight-question proof starts with a finite family of projection moments separated from all matrix models by a uniform positive gap. It encodes that gap using eight projections. To rule out an approximation, Lean realizes the putative moment table in a tracial ultraproduct of matrices and compares the seven- and eight-projection realizations using the same replacement projection. The library also characterizes matrix approximability by realizability in the ultrapower of the hyperfinite factor and proves that POVM moments in a nonzero corner admit matrix approximation.

For six questions, the spectral distributions of real linear combinations of three operators yield a functional $J$ whose value in a tracial model exceeds the supremum over matrices. If the two correlation sets were equal, the sixth projection would allow us to compare the positive-part traces of affine combinations of the first five. Under this assumption, Section 5 gives equality of the suprema of $W_{\mathbf d}$ at fixed distances. The uniform limit $\pi T W_{\mathbf d(T)}\to J$ in (4.24) would then give equality for $J$ as well. See [`clock_transfer`](SynchronousBinary/SixQuestionSeparation.lean#L16) and [`six_strict`](SynchronousBinary/SixQuestionSeparation.lean#L38).

The same spectral obstruction gives the counterexample in Theorem 3.4. A finite family of BMV polynomials forces a uniform positive lower bound on the maximum trace error for all selfadjoint matrix triples. The six-question separation proof is independent of this additional result.

## Verification

After installing [Lean via elan](https://github.com/leanprover/elan), run the following commands from the repository root to check the first paper's main theorem.

```sh
lake exe cache get
lake build SynchronousBinary.EightQuestionSeparation
lake env lean verification/CheckMain.lean
```

On Linux or WSL, run `bash reproduce.sh quick` for the six-question endpoints and the shuffle-word counterexample. Run `bash reproduce.sh all` for both papers, including all four Comparator configurations and the control tests.

`SynchronousBinary/` contains the original 1,878 modules and 257 six-question modules. A separate script builds and checks the five `ShuffleWord` modules. The four Comparator configurations have 301 targets in total. See the [verification guide](docs/verification.md) for the scope of each check, the allowed axioms and the recorded runs.

## Pinned environment

- [lean-toolchain](lean-toolchain) selects Lean **4.33.1**.
- [lake-manifest.json](lake-manifest.json) pins mathlib to **`0df444a360eaa60ab8c11dca51a86af692955474`**.
- Comparator is pinned to **`3927ad383f208ae977c340a91c48ac9b497d2097`**.
- lean4export is pinned to **`15f6055e299ad5b89345e533cc2192f4cc00f659`**.

The repository includes both verification tools, their licenses and a [record of local changes](tools/PROVENANCE.md). Reproduction uses the pinned versions above.

## Repository map

```text
SynchronousBinary/                Proofs for four, eight and six questions
SynchronousBinary.lean            Lake library entry point
ShuffleWord/ and ShuffleWord.lean Supplement for Theorems 3.3 and 3.4
*Challenge.lean / *Solution.lean  Four Comparator interfaces
verification/                     Checks, configurations and verification records
evidence/                         Build logs and source hashes from earlier runs
tools/                            Check scripts and vendored verification tools
docs/                             Both PDFs, bilingual correspondence and guides
SHA256SUMS                        Integrity manifest for the current files
```

The [earlier source inventory](docs/coverage.md) and [coverage.json](verification/coverage.json) use 37 historical labels from the first paper. See also [source provenance and notices](THIRD_PARTY_NOTICES.md).

[SHA256SUMS](SHA256SUMS) lists the file hashes for this checkout, including both papers.

The organization follows
[explicit-linear-system-game-formalization](https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization).
Reused proof sources are attributed at their exact pinned revision in
[reference-port.json](verification/reference-port.json).

## Revised manuscript and exact realization for four questions

We have added a [revised manuscript](docs/paper_four_eight_new.pdf) to `main` alongside the [original version](docs/paper_four_eight.pdf). Theorem 4.1 (p. 12) strengthens the approximation result for four questions. Every synchronous commuting-operator correlation with four questions and two answers per question admits an **exact realization** by a finite-dimensional tensor product strategy. Thus $C^s_q(4,2)=C^s_{qa}(4,2)=C^s_{qc}(4,2)$.

The [`unified` branch](https://github.com/leanhnhe091221-boop/Lean-Formalization-of-the-Separating-Quantum-Models-in-the-Synchronous-Tsirelson-Problem/tree/unified) contains the [Lean source](https://github.com/leanhnhe091221-boop/Lean-Formalization-of-the-Separating-Quantum-Models-in-the-Synchronous-Tsirelson-Problem/tree/unified/unified/Lean) and [verification records](https://github.com/leanhnhe091221-boop/Lean-Formalization-of-the-Separating-Quantum-Models-in-the-Synchronous-Tsirelson-Problem/tree/unified/unified/Verification). We are still aligning the Lean formalization with the revised manuscript, so the full documentation and the paper–Lean correspondence table for this revision are not yet available. We will complete the alignment and merge `unified` into `main` as soon as possible.
