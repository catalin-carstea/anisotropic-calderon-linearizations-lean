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

## Check the proofs

From the repository root, run `lake build` and `lake env lean Check.lean`.
The check requires each of the three theorem proofs to use only
`propext`, `Classical.choice`, and `Quot.sound`. The examples compile in the
default build. The theorem statements were independently read against the
manuscript. [Axiom check](../Check.lean) · [Examples](../MathlibOnly/Consumer.lean)

Use `sha256sum --quiet -c SHA256SUMS` to verify the packaged files.
