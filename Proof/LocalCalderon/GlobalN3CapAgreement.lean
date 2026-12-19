module

public import Proof.LocalCalderon.GlobalDefs
import Proof.LocalCalderon.GlobalN3CapKernel

public section

namespace LocalCalderon.Global
open scoped Manifold

variable {n : ℕ} [NeZero n] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace n) N]

/-- N3. Matching boundary Cauchy data give equality of the enlarged Green kernels on
the common cap. -/
theorem capGreenAgreement : capGreenAgreementStmt n M N := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ hn g g' Γ Δ hΓ hΔ ι hι A A' q q' S hD G₁ G₂ h₁ h₂
  exact N3.kernel_on_cap S hn hΓ hΔ hι hD h₁ h₂

end LocalCalderon.Global

#print axioms LocalCalderon.Global.capGreenAgreement
