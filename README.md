# Synchronous binary correlations — Lean formalization

English | [中文](README.zh.md)

Lean formalization of *Four and eight binary measurements in the synchronous
Tsirelson problem*. The main theorem proves equality of the synchronous binary
quantum closure and commuting correlation sets for four questions, and strict
inclusion for eight questions.

The release covers all **37 numbered statements** in the supplied paper sources.
Its **300 Comparator targets** include the complete four-projection approximation
theorem and the combined four/eight theorem. The production library contains
**1,878 Lean modules**. Proof sources are unchanged from the verified working
version; development logs, scratch files and compiled artifacts are omitted.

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

- [37-statement coverage index](docs/coverage.md)
- [Machine-readable correspondence](verification/coverage.json)
- [Paper source](Synchronous_Binary_Correlations_Source/main.tex)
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
docs/                                Verification guide and paper coverage index
SHA256SUMS                           Release file integrity manifest
```

The organization follows
[explicit-linear-system-game-formalization](https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization).
Reused proof sources are attributed at their exact pinned revision in
[reference-port.json](verification/reference-port.json).
