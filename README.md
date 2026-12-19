# The anisotropic Calderón problem and its linearizations in Lean

**Manuscript authors** · Cătălin I. Cârstea, Ali Feizmohammadi, Katya Krupchyk and Gunther Uhlmann

This repository formalizes Theorems 1.1, 1.3 and 1.5 of [*The anisotropic Calderón problem and its linearizations from local boundary measurements*](manuscript/Anisotropic_Calderon_Problem_and_Its_Linearization_12_17_2026.pdf).

| Result | Lean declaration | Downstream application |
| --- | --- | --- |
| Theorem 1.1 · Nonlinear uniqueness up to gauge | [`LocalCalderon.MathlibOnly.nonlinear`](MathlibOnly/Results.lean#L22) | [Extend the measured patch map](MathlibOnly/Consumer.lean#L18) |
| Theorem 1.3 · Kernel of the metric linearization | [`LocalCalderon.MathlibOnly.metricKernel`](MathlibOnly/Results.lean#L28) | [Detect a tensor outside the gauge kernel](MathlibOnly/Consumer.lean#L31) |
| Theorem 1.5 · Density of products of solutions | [`LocalCalderon.MathlibOnly.productDensity`](MathlibOnly/Results.lean#L34) | [Electric linearized injectivity](MathlibOnly/Consumer.lean#L38) |

**Theorem 1.1.** In dimension at least three, inclusion of the partial Cauchy data determines the manifold and smooth complex magnetic and electric potentials up to the diffeomorphism, conformal, and magnetic gauges in the theorem.

**Theorem 1.3.** In dimension at least three, an invisible symmetric $L^2$ metric perturbation is the weak Lie derivative of the metric by an $H^1$ field tangent to the boundary and vanishing on the measured patch. Every such Lie derivative is invisible.

**Theorem 1.5.** In dimension at least two, products of solutions for two possibly different magnetic Schrödinger operators with traces supported on the measured patch span a dense subspace of $L^2$. The result allows zero to be a Dirichlet eigenvalue of either operator.

## Statements and definitions

Import `MathlibOnly.Statements` to inspect the three theorem types. The statement modules depend on Mathlib alone. The repository defines `WeakPartial` directly through an integration-by-parts identity using Mathlib's smooth test functions, directional derivative, and Bochner integral. The local square-integrability condition applies up to the chart boundary. The other paper-specific definitions are also in the repository. [Theorem types](MathlibOnly/Statements.lean) · [Weak partial derivative](MathlibOnly/Geometry.lean#L86) · [Magnetic Cauchy data](MathlibOnly/Magnetic.lean) · [Weak metric gauge](MathlibOnly/Tensor.lean)

Import `MathlibOnly.Results` to use the proved theorems. The proof wrappers use the pinned Tau Ceti dependency and Lean-checked equivalences to apply the original proofs. The review record documents the independent comparison of the new definitions with the manuscript and the original statements. [Proof wrappers](MathlibOnly/Results.lean) · [Equivalence proofs](MathlibOnly/Equivalence.lean) · [Semantic reviews](docs/STATEMENT_REVIEW.md)

## Manuscript and proofs

The [LaTeX source](manuscript/Anisotropic_Calderon_Problem_and_Its_Linearization_12_17_2026.tex) and [PDF](manuscript/Anisotropic_Calderon_Problem_and_Its_Linearization_12_17_2026.pdf) preserve the 17 December 2026 manuscript. The [proof guide](docs/PROOF_GUIDE.md) gives entry points for the three arguments and their common local analysis.

## Build and check

Install [elan](https://github.com/leanprover/elan) and Git. From the repository root run

```sh
lake exe cache get
LEAN_NUM_THREADS=1 lake build
lake env lean Check.lean
```

The [Lake manifest](lake-manifest.json) pins Lean's Mathlib and Tau Ceti dependencies. The [toolchain file](lean-toolchain) selects Lean 4.37.0. The first build compiles the statement and proof modules and any dependency objects missing from the local cache.

Run `lake build +MathlibOnly.Statements` to build the theorem types. The verification notes also give a way to check those files in a standalone Mathlib checkout. [Verification notes](docs/VALIDATION.md)

## License and citation

Original Lean code and packaging documentation use the [BSD 3-Clause License](LICENSE). The [citation file](CITATION.cff) credits the manuscript authors. The [third-party notices](THIRD_PARTY_NOTICES.md) identify upstream code and its licenses.
