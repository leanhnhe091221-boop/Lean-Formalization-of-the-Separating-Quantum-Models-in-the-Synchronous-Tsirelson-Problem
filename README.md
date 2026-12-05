# Synchronous binary correlations — Lean formalization

English | [中文](README.zh.md)

Lean formalization of *Separating Quantum Models in the Synchronous Tsirelson Problem*
by Minbo Gao, Tianshi Yu and Lihong Zhi. For synchronous correlations with two
answers per question, the quantum closure and commuting-operator sets coincide
at four questions. At eight questions the former is a proper subset of the latter.

## Paper and Lean declarations

- [Paper (PDF, 32 pages)](docs/paper.pdf)
- [Paper–Lean correspondence in English](docs/correspondence.md)
- [论文与 Lean 声明中文对照表](docs/correspondence.zh.md)

Both tables follow the PDF numbering. They link all **4 numbered definitions**
and **32 numbered results** to Lean source lines, including the lemmas in
Appendices A and B. For the eight projections in (4.14), see
[`cycleEight`](SynchronousBinary/IntervalWordEightDefinitions.lean#L14).

The verified release contains **1,878 Lean modules** and **300 Comparator
targets**, including the four-projection approximation theorem and the
combined four/eight theorem.

## Start with the main theorem

The endpoint is
`SynchronousBinary.QuantumCorrelations.four_eight_main` in
[EightQuestionSeparation.lean](SynchronousBinary/EightQuestionSeparation.lean).
Here “quantum closure” means the closure of finite-dimensional tensor-product
correlations, with the synchronous condition imposed on the resulting table.

| Read | Purpose |
| --- | --- |
| [Definitions.lean](SynchronousBinary/Definitions.lean) | Binary tables, synchrony, projection moments and matrix approximation |
| [FiniteTensorStrategyDefinitions.lean](SynchronousBinary/FiniteTensorStrategyDefinitions.lean) | Finite-dimensional tensor-product correlations |
| [CommutingRealizableDefinitions.lean](SynchronousBinary/CommutingRealizableDefinitions.lean) | Commuting-operator correlations |
| [FourProjectionApproximation.lean](SynchronousBinary/FourProjectionApproximation.lean) | Every four-projection tracial moment table is matrix approximable |
| [EightQuestionSeparation.lean](SynchronousBinary/EightQuestionSeparation.lean) | Eight-question separation and the combined main theorem |
| [FourChallenge.lean](FourChallenge.lean), [FourSolution.lean](FourSolution.lean) | Independently stated four-projection interface and its proof |

After installing [Lean via elan](https://github.com/leanprover/elan), run from
this directory:

```sh
lake exe cache get
lake build SynchronousBinary.EightQuestionSeparation
lake env lean verification/CheckMain.lean
```

The focused check prints the definitions and endpoint statements and recursively
checks their axiom dependencies. Read the definitions as well as the theorem:
Lean verifies formal statements, while their correspondence with the paper
requires mathematical review.

## Reproduce the full verification

```sh
sh tools/check.sh
python3 tools/comparator_controls.py
```

The full check builds the library, audits all project declarations, and runs
all three Comparator configurations. Comparator checks the challenge/solution
statements and proof dependencies and replays exported proofs through Lean's
default kernel. The controls accept a correct proof and reject both a changed
statement and a proof using `sorry`.

Only `propext`, `Classical.choice` and `Quot.sound` are permitted. Intentional
`sorry` placeholders occur in **challenge specifications**, not in the production
proofs or solution files. Challenge modules are checked separately from solutions.

This release uses the upstream **development runner without Landrun isolation**.
**Nanoda is disabled**; Lean's default kernel replay is enabled. See
[verification details](docs/verification.md) for scope, trust assumptions, cache
reuse and exact commands. A full first build is substantial; the archive contains
no compiled library or dependency cache.

## Paper coverage and proof structure

The four-projection chain goes from stationarity and generic weights through
word-space growth, tracial realization, tensor estimates and spectral rounding
to actual finite matrix projections. The final theorem has no extra growth or
matrix-approximability hypothesis.

The eight-question chain constructs a finite nonapproximable family and a
uniform positive gap, then compresses it to eight projections. The coverage
also includes the fixed hyperfinite ultrapower, corner POVM approximation
sequences, and seven/eight-projection replacement and comparison with the same
chosen replacement projection.

- [Earlier source inventory (37 labels)](docs/coverage.md)
- [Machine-readable inventory for the earlier sources](verification/coverage.json)
- [Original LaTeX sources used for verification](Synchronous_Binary_Correlations_Source/main.tex)
- [Verification receipt](verification/result.json)
- [Source provenance and notices](THIRD_PARTY_NOTICES.md)

## Pinned environment

- Lean: **4.33.1**, selected by [lean-toolchain](lean-toolchain).
- mathlib: **`0df444a360eaa60ab8c11dca51a86af692955474`**, locked in
  [lake-manifest.json](lake-manifest.json).
- Comparator: **`3927ad383f208ae977c340a91c48ac9b497d2097`**.
- lean4export: **`15f6055e299ad5b89345e533cc2192f4cc00f659`**.

The two verification tools are vendored as source with their licenses and
[recorded local adjustments](tools/PROVENANCE.md). No moving dependency update
is needed to reproduce this release.

## Repository map

```text
SynchronousBinary/                    Production proofs
SynchronousBinary.lean               Library entry point
*Challenge.lean / *Solution.lean      Three independent checking interfaces
Synchronous_Binary_Correlations_Source/  Original paper sources
verification/                        Check configurations, audit and release receipts
tools/                               Check scripts and vendored verification tools
docs/                                Paper, bilingual correspondence and verification guides
SHA256SUMS                           Release file integrity manifest
```

The organization follows
[explicit-linear-system-game-formalization](https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization).
Reused proof sources are attributed at their exact pinned revision in
[reference-port.json](verification/reference-port.json).
