# Verification

## Inspect the theorem types with Mathlib alone

The standalone interface comprises `MathlibOnly.Geometry`, `MathlibOnly.Magnetic`, `MathlibOnly.Tensor`, and `MathlibOnly.Statements`. To compile the exact published files without the proof libraries, use a separate checkout of Mathlib at the revision recorded in `lake-manifest.json`, with its Lean 4.37.0 dependencies installed and its build cache available. Run this from the root of this repository, substituting your Mathlib checkout path.

```sh
package_root="$PWD"
statement_objects=$(mktemp -d)
mkdir "$statement_objects/MathlibOnly"

(
  cd /path/to/mathlib4
  lake env bash -e -c '
    export LEAN_PATH="$2:$LEAN_PATH"
    for module in Geometry Magnetic Tensor Statements; do
      lean --root="$1" -o "$2/MathlibOnly/$module.olean" "$1/MathlibOnly/$module.lean"
    done
  ' _ "$package_root" "$statement_objects"
)
```

The independent readers checked this interface against the manuscript and the original mathematical definitions. [Semantic review record](STATEMENT_REVIEW.md)

## Check the proofs

From this repository, `lake env lean Check.lean` after `lake build` prints the axioms of the original results and consumers and the Mathlib-only results, consumers and selected equivalences. Each uses only the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`. Tau Ceti is needed for the original proofs and for proving equivalence of the two weak derivative definitions. [Axiom audit](../Check.lean) · [Equivalence proofs](../MathlibOnly/Equivalence.lean)

## Original Leanflow release

Leanflow release 2497 covers Theorems 1.1, 1.3 and 1.5 and their frozen applications. The released proof files and `Consumer.lean` retain their checked bytes. The provenance record gives the contract, check and original source hashes. [Provenance](provenance/leanflow-release.json)

The verification receipt records the isolated Lean 4.37.0 rebuild, comparison with the frozen declarations, and fresh kernel replay. The independent proof reading passed, and the commissioner ratified the checked proofs. [Verification receipt](provenance/verification.json)

To verify the packaged files on Linux, run `sha256sum --quiet -c SHA256SUMS` at the repository root.
