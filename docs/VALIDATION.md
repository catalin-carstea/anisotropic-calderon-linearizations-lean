# Verification

Leanflow release 2497 covers Theorems 1.1, 1.3 and 1.5 and their frozen applications. The released proof files and `Consumer.lean` retain their checked bytes. The [provenance record](provenance/leanflow-release.json) gives the contract, check and original source hashes.

The [verification receipt](provenance/verification.json) records the isolated Lean 4.37.0 rebuild, comparison with the frozen declarations, and fresh kernel replay. The independent proof reading passed, and the commissioner ratified the checked proofs. The package adds a Lake dependency lock, a manuscript PDF, documentation, and a small axiom-checking entry point.

[`Check.lean`](../Check.lean) prints the axioms of the three results and their three consumers. Each reports `propext`, `Classical.choice`, and `Quot.sound`. The packaging check recompiled `Solution.lean` and `Consumer.lean` through the package's Lake environment with prebuilt proof modules and pinned dependencies. It then ran `Check.lean` against the rebuilt entry points. The [build instructions](../README.md#build-and-check) cover rebuilding the package from source.

To verify the initial package files on Linux, run `sha256sum --quiet -c SHA256SUMS` at the repository root.
