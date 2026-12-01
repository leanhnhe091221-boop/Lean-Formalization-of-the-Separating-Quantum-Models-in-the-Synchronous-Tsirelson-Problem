# Verification guide

[中文](verification.zh.md) · [Project overview](../README.md)

## Environment and first build

Install elan and Python 3. Run all commands below at the repository root.
`lean-toolchain` selects Lean 4.33.1; `lake-manifest.json` locks mathlib and its
transitive dependencies. Keep these files unchanged when reproducing this release.

```sh
lake exe cache get
lake build
```

The first command downloads mathlib artifacts. It does not supply the project's
1,878 compiled modules. A first source build requires substantial time, memory
and disk space. Existing Lake artifacts are reused when their inputs match.

## Focused main-theorem check

```sh
lake build SynchronousBinary.EightQuestionSeparation
lake env lean verification/CheckMain.lean
```

The check prints the definitions of tables, synchrony, matrix approximation,
finite tensor realizability and commuting realizability. It checks the complete
four-projection and four/eight endpoints, recursively traversing their axiom
dependencies. Only `propext`, `Classical.choice` and `Quot.sound` are accepted.

## Complete audit and Comparator run

```sh
sh tools/check.sh
python3 tools/comparator_controls.py
```

`check.sh` stops on a failing command. To save output without losing its exit
status, use `sh tools/check.sh > verification/check.local.log 2>&1`.
The script performs these checks in order:

1. `lake build` builds the production library.
2. `lake env lean verification/Audit.lean` recursively audits all declarations in
   the production namespace, including private and generated declarations.
3. The pinned Comparator and lean4export tools are built from their vendored source.
4. The three configurations below compare independently loaded challenge and
   solution environments and replay exported proofs through Lean's default kernel.

| Configuration | Interface | Targets |
| --- | --- | ---: |
| [comparator.json](../verification/comparator.json) | `Challenge` / `Solution` | 263 |
| [four-chain-comparator.json](../verification/four-chain-comparator.json) | `FourChainChallenge` / `FourChainSolution` | 36 |
| [four-comparator.json](../verification/four-comparator.json) | `FourChallenge` / `FourSolution` | 1 |
| Total | | 300 |

Do not use `--supporting-only` to certify the release: it deliberately skips the
separate four-projection main theorem. A complete run has three occurrences each
of `Your solution is okay!` and `Lean default kernel accepts the solution`, and exits successfully.

Challenge files use intentional `sorry` placeholders for expected statements.
They are not production proofs. The actual solution dependency graphs must not
contain `sorryAx` or any axiom outside the three permitted standard axioms.

The controls build tiny separate projects and require a correct proof to pass,
a changed statement to fail, and an unproved solution to fail. Their generated
files go in the ignored `verification/controls/` directory.

## Scope and trust

Comparator checks the configured formal statements, their dependencies and
kernel acceptance. It does not read the LaTeX paper or establish that a formal
definition expresses the intended mathematics. Review the
[coverage index](coverage.md), definitions and challenge statements for that step.
The full-library axiom audit covers more declarations than the 300 selected
Comparator interfaces.

`check.sh` uses upstream's `fake-landrun.sh` development runner: it executes local
source without Landrun isolation. Nanoda is disabled in all three configurations.
The release claims Lean's default kernel replay, not verification by a second
independent kernel or sandbox isolation. Tool source revisions and local changes
are recorded in [tools/PROVENANCE.md](../tools/PROVENANCE.md).

## Release receipts and integrity

The release preparation copied the production proofs, challenge/solution files,
tool sources and dependency pins without changing their contents. Temporary
copies of matching project and tool build artifacts, together with the existing
pinned dependency cache, were used for validation in the new release directory.
This was a relocated cached build and a fresh audit/Comparator run, **not a full
recompilation of every module from an empty cache**. No cache is distributed.

[result.json](../verification/result.json) records the actual run outcomes.
The corresponding logs are [check.log](../verification/check.log),
[main.log](../verification/main.log) and [controls.log](../verification/controls.log).
Historical progress reports are not part of the release. Absolute local paths
in the distributed logs are replaced with portable placeholders; proof output
and acceptance messages are preserved.

```sh
shasum -a 256 -c SHA256SUMS
```

This checks every distributed file except the checksum manifest itself.
[source-sha256.json](../verification/source-sha256.json) separately preserves
the 13 supplied paper-source hashes. The supplied source collection includes
`sections/matrix-limits.tex`, which is listed in the coverage inventory but is
not included by the supplied `main.tex`; the original files are preserved exactly.
