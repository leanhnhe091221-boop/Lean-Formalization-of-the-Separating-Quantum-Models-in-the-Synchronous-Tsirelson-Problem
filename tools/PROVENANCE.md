# Verification tool sources

The vendored verification code retains its original Apache 2.0 notices and licenses.

- `comparator/`: [leanprover/comparator](https://github.com/leanprover/comparator),
  commit `3927ad383f208ae977c340a91c48ac9b497d2097`.
- `lean4export/`: [leanprover/lean4export](https://github.com/leanprover/lean4export),
  commit `15f6055e299ad5b89345e533cc2192f4cc00f659`.

Sources were copied from the corresponding local checkouts. The Comparator
checkout was clean when inspected. The toolchain pins were changed to Lean
4.33.1; Comparator's Lake dependency was changed from a moving branch to the
vendored `../lean4export` directory. No comparison, axiom traversal, export,
or kernel replay logic was changed.

The Linux standalone checks use the external [Landrun binary](https://github.com/Zouuup/landrun/releases/tag/v0.2.0).
The v3 verification machine reported Landlock ABI 3. The vendored Comparator
requests best-effort restrictions. The newer network and IPC restrictions
are unavailable at ABI 3. The upstream development runner selected on macOS
does not provide Landrun isolation.

[Standalone controls](../verification/tsirelson/controls.py) exercise a valid
proof, a changed statement, a missing proof and a new axiom. The controls
are separate from [the statement map](../verification/tsirelson/INDEX.md).
The [manuscript PDF](../docs/paper_tsirelson.pdf) is included. The v3 TeX
source archive and the standalone Linux Landrun binary are not bundled.
