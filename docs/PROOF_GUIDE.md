# Proof guide

The three theorem types use the Mathlib-only definitions. The proved theorems follow from the original proofs by the checked equivalences. [Theorem types](../MathlibOnly/Statements.lean) · [Proof wrappers](../MathlibOnly/Results.lean) · [Equivalence proofs](../MathlibOnly/Equivalence.lean)

[`Solution.lean`](../Solution.lean) contains the original Leanflow theorem statements and proofs. The definitions of the geometry, magnetic Cauchy data, and weak metric gauge are in [Geometry](../Proof/LocalCalderon/Geometry.lean), [Magnetic](../Proof/LocalCalderon/Magnetic.lean), and [Tensor](../Proof/LocalCalderon/Tensor.lean). The [mathematical expansion](EXPANSION.md) describes the selected statements and their conventions.

## Theorem 1.1 · From local Cauchy data to a global gauge

[GlobalNonlinearCaller](../Proof/LocalCalderon/GlobalNonlinearCaller.lean) assembles the nonlinear proof. The [measured collar moment](../Proof/LocalCalderon/GlobalN1MeasuredMoment.lean) uses opposing tangential frequencies, the Cauchy-data identity, and full trial wave residual bounds. [MomentCaller](../Proof/LocalCalderon/GlobalN1MomentCaller.lean) recovers the normalized boundary jets.

[GlobalN2SubpatchCaller](../Proof/LocalCalderon/GlobalN2SubpatchCaller.lean) attaches a common cap on a nonempty measured subpatch. [GlobalN3CapKernel](../Proof/LocalCalderon/GlobalN3CapKernel.lean) proves agreement of the cap Green kernels. [GlobalN4MaximalMatch](../Proof/LocalCalderon/GlobalN4MaximalMatch.lean) assembles their maximal matching region, and [GlobalN6Contact](../Proof/LocalCalderon/GlobalN6Contact.lean) rules out an interior frontier by continuation at a touching ball. [GlobalN10MeasuredGauge](../Proof/LocalCalderon/GlobalN10MeasuredGauge.lean) recovers the original measured patch map and gauge conditions.

## Theorem 1.3 · Weak metric gauges

[GlobalT11ContactCaller](../Proof/LocalCalderon/GlobalT11ContactCaller.lean) supplies the harmonic contact argument to the global metric proof. [GlobalMetricCapPullback](../Proof/LocalCalderon/GlobalMetricCapPullback.lean) supplies the cap pullback of the vector field. [GlobalT12MetricCaller](../Proof/LocalCalderon/GlobalT12MetricCaller.lean) connects the boundary regularity argument to the metric theorem, and [GlobalT14ObservedTrace](../Proof/LocalCalderon/GlobalT14ObservedTrace.lean) establishes vanishing of the field on the measured patch.

## Theorem 1.5 · Products of solutions

[GlobalCases](../Proof/LocalCalderon/GlobalCases.lean) combines the local density estimate with the global cap argument. [GlobalElectricCapPair](../Proof/LocalCalderon/GlobalElectricCapPair.lean) passes the annihilator identity to the extended operators using approximants compatible with the Dirichlet kernels. [GlobalAssembly](../Proof/LocalCalderon/GlobalAssembly.lean) extends the product identity, uses the local result at an essential-support contact, and transfers almost-everywhere vanishing back to the original manifold.

## Common local analysis

[CollarD5Spheres](../Proof/LocalCalderon/CollarD5Spheres.lean) supplies moving-sphere continuation. [CollarF1PrincipalProof](../Proof/LocalCalderon/CollarF1PrincipalProof.lean) and [CollarF1ConjugateCaller](../Proof/LocalCalderon/CollarF1ConjugateCaller.lean) supply the principal and weak product estimates. [CollarF2CaseIII](../Proof/LocalCalderon/CollarF2CaseIII.lean) contains the annular estimate used by the product-density branch.
