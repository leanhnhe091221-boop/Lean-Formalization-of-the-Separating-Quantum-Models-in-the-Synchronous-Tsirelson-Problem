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

`check.sh` uses upstream's macOS development runner. This runner executes the
reviewed local source without Landrun isolation. `comparator_controls.py`
checks acceptance of a correct proof and rejection of a statement mismatch
and an unproved solution. These controls do not establish mathematical
coverage of the paper; see `verification/coverage.json`.
