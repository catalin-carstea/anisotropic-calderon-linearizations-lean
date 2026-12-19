module

public import Proof.LocalCalderon.GlobalN1MeasuredMoment

public section

namespace LocalCalderon.GlobalN1

open scoped Manifold

theorem measured_collar_moment {m : ℕ} {M N : Type*}
    [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) M]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) N] :
    measured_collar_momentStmt m M N := by
  apply measured_collar_moment_of_aligned
  intro _ _ _ _ _ _ _ _ _ _ _ _ hn g g' μ ν hμ hν Γ Δ ι hΓ hΔ hι A A' hA hA' q q' hq hq' hD
    x D S T V hV hVT r hr hjets
  exact D.leadingMoment_eq_zero_of_data hn hμ hν hΓ hΔ hι hA hA' hq hq' hD
    S T hV hVT r hr hjets

end LocalCalderon.GlobalN1
