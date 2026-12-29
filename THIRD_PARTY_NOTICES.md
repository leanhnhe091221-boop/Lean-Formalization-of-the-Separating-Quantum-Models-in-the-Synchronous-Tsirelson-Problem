# Sources and third-party notices

## Scope of the MIT license

The [MIT license](LICENSE) covers this project's original software and
accompanying documentation. It does not grant rights in the manuscript PDF,
the upstream material identified below or the bundled verification tools.

## Referenced formalization

This project includes proof code adapted from
[explicit-linear-system-game-formalization](https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization)
at commit `216c052eafb48cc89ef2c7d7061800b18962d72c`.
[verification/reference-port.json](verification/reference-port.json) records the
upstream paths, original hashes, exact source URLs and local target paths.
Adaptations include namespace/import changes and integration with this project's
Lean environment and proof interfaces. The manifest retains the original import
records, including a repeated record; it is provenance rather than a file count.

No LICENSE, COPYING or NOTICE file was found in the referenced revision's
repository tree. This release does not assign a new blanket license to those
sources or imply a license grant from their authors. Existing source notices
are retained.

## Verification tools

- Comparator: [leanprover/comparator](https://github.com/leanprover/comparator),
  commit `3927ad383f208ae977c340a91c48ac9b497d2097`;
  [Apache 2.0 license](tools/comparator/LICENSE).
- lean4export: [leanprover/lean4export](https://github.com/leanprover/lean4export),
  commit `15f6055e299ad5b89345e533cc2192f4cc00f659`;
  [Apache 2.0 license](tools/lean4export/LICENSE).

The toolchain and local dependency adjustments are documented in
[tools/PROVENANCE.md](tools/PROVENANCE.md). Upstream files and notices are preserved.

## Paper and dependencies

The [manuscript PDF](docs/paper_tsirelson.pdf) accompanies the
[English](docs/correspondence-tsirelson.md) and [Chinese](docs/correspondence-tsirelson.zh.md)
correspondence tables. The [coverage report](verification/tsirelson/INDEX.md)
identifies the separate v3 TeX source archive by its SHA-256. That archive is
not bundled.

The first strict inclusion in Corollary 7.6 uses the two-test construction
of Salman Beigi, [Separation of quantum, spatial quantum, and approximate quantum correlations](https://doi.org/10.22331/q-2021-01-28-389),
Quantum 5 (2021), 389, §3. The Lean proof develops its own state-vector
identities and finite-dimensional obstruction.

Lean, mathlib and its transitive dependencies are obtained separately at the
pinned revisions. They retain their respective upstream licenses and are not
bundled as source or compiled dependencies in this release archive.
