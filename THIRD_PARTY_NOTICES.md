# Sources and third-party notices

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

## Papers and dependencies

The [four/eight paper](docs/paper_four_eight.pdf) and the [six-question paper](docs/paper_six.pdf)
are included as PDFs. No new license is assigned to either paper.
[verification/source-sha256.json](verification/source-sha256.json) records the
historical source hashes for the first paper. Its [source inventory](docs/coverage.md)
links to the corresponding revision.

Lean, mathlib and its transitive dependencies are obtained separately at the
pinned revisions. They retain their respective upstream licenses and are not
bundled as source or compiled dependencies in this release archive.
