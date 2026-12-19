# Independent semantic reviews of the Mathlib-only statements

All three readers returned **pass** for Theorems 1.1, 1.3, and 1.5. Each reviewed the candidate against the selected manuscript of 17 December 2026 and the frozen definition and statement files for contract `2d27144f4e6fba243a9ee6d4c8a1b8f950c5c450d6d55647a233e2aa42331c4e`. [Selected manuscript](../manuscript/Anisotropic_Calderon_Problem_and_Its_Linearization_12_17_2026.tex) · [Released theorem interface](../Solution.lean) · [Candidate statement types](../MathlibOnly/Statements.lean)

## Independence and evidence

The integrator materialized the frozen inputs with `lf view` and added a byte-identical copy of the candidate source and the pinned Tau Ceti weak derivative characterization. The review packet's checksum manifest has SHA-256 `cfb9370c5e64114a6fbed281eda6237dca38bde4acc50bb589ad4969f479b236`. Each reader verified its file checksums. The readers worked in fresh sessions, read the same input packet, and did not consult author notes or one another's findings.

| Reader | Verdict | Additional focus |
| --- | --- | --- |
| `/root/calderon_definitions_reader_a` | Pass | Cauchy relation, paired boundary densities, trace support, and nonlinear gauges |
| `/root/calderon_definitions_reader_b` | Pass | Weak differentiation, regularity up to the relative face, traces, and the weak Lie derivative |
| `/root/calderon_definitions_reader_c` | Pass | Two-operator product pairing, transpose sign, potential classes, and spectral assumptions |

## Findings

- **Weak partial derivatives.** The Mathlib-only definition specializes the same test identity to Euclidean volume, the open chart interior, and the same coordinate direction. It retains completeness of the codomain, local integrability of both functions, the real compactly supported smooth test functions, and the sign in integration by parts. The separate chartwise $L^2$ condition on the derivative still includes compact sets meeting the boundary. The equivalence propagates to the trace and solution predicates, both magnetic data predicates, and the weak metric gauge. [Geometry.lean](../MathlibOnly/Geometry.lean#L86) · [Equivalence.lean](../MathlibOnly/Equivalence.lean#L17)
- **Theorem 1.1.** Each source solution has a single matching target solution whose boundary data agree against every matched test trace. Pairing against test functions implements the pullback of the Neumann density. The conclusion uses one global diffeomorphism, one positive conformal factor, and one nonvanishing complex magnetic gauge. The exponents, signs, and normalization on the observed patch agree with the manuscript. Zero normal flux encodes the zero normal derivative condition. [Magnetic.lean](../MathlibOnly/Magnetic.lean#L67) · [Statements.lean](../MathlibOnly/Statements.lean#L20)
- **Theorem 1.3.** The metric perturbation is a real symmetric $L^2$ tensor and the variation uses the half-trace term minus the tensor contraction. The weak gauge uses one $H^1$ field with normal trace zero on the entire boundary and full trace zero on the measured patch. The coordinate Lie derivative equality holds almost everywhere. Real harmonic tests suffice by bilinearity, and the smooth harmonic test formulation uses regularity for smooth trace data. [Tensor.lean](../MathlibOnly/Tensor.lean#L16) · [Statements.lean](../MathlibOnly/Statements.lean#L32)
- **Theorem 1.5.** The two operators have independent smooth complex magnetic coefficients and essentially bounded complex electric potentials. Both solutions have $H^2$ regularity and smooth compactly supported measured traces. The first operator uses the transpose magnetic sign, the pairing is the ordinary bilinear product, and the conclusion is almost-everywhere zero. Neither spectral nor unique-solvability assumptions enter the statement. [Magnetic.lean](../MathlibOnly/Magnetic.lean#L25) · [Statements.lean](../MathlibOnly/Statements.lean#L39)

## Scope of the verdict

The readers performed a mathematical source review. The interpretations involving trace lifts, coordinate and metric volume, and the Green and regularity identities use the analytic bridges in the frozen expansion. [Frozen mathematical expansion](EXPANSION.md)

Separately, the integrator reran the candidate's Lean check. The three statement types compiled with Tau Ceti absent from the search path. The equivalences, theorem wrappers, and consumers compiled with the pinned proof libraries, and all ten audited declarations used only the standard Lean axioms. The review covers the Mathlib-only interface added to this package. The original checked proof artifacts are documented in the Leanflow release record. [Verification instructions](VALIDATION.md)
