module

public import Proof.LocalCalderon.CollarBGUInverse
public import Mathlib.Analysis.ODE.Gronwall

@[expose] public section
open Set
open scoped NNReal
namespace LocalCalderon.Thm21.Geom.BG

/-- Gronwall turns a difference estimate for deviations from free motion into the
linear-approximation hypothesis used by the quantitative inverse-function step. -/
theorem approximation_of_deviation_gronwall
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (u du : X → X → ℝ → X) (s : Set X) (K ε : ℝ) (c : ℝ≥0)
    (hcont : ∀ v ∈ s, ∀ w ∈ s, ContinuousOn (u v w) (Icc (0 : ℝ) 1))
    (hderiv : ∀ v ∈ s, ∀ w ∈ s, ∀ t ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt (u v w) (du v w t) (Ici t) t)
    (hzero : ∀ v ∈ s, ∀ w ∈ s, u v w 0 = 0)
    (hbound : ∀ v ∈ s, ∀ w ∈ s, ∀ t ∈ Ico (0 : ℝ) 1,
      ‖du v w t‖ ≤ K * ‖u v w t‖ + ε * ‖v - w‖)
    (hfinal : ∀ v ∈ s, ∀ w ∈ s,
      gronwallBound 0 K (ε * ‖v - w‖) 1 ≤ c * ‖v - w‖)
    (f : X → X) (hend : ∀ v ∈ s, ∀ w ∈ s, u v w 1 = f v - f w - (v - w)) :
    ApproximatesLinearOn f (ContinuousLinearMap.id ℝ X) s c := by
  intro v hv w hw
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) (K := K) (ε := ε * ‖v - w‖)
    (hcont v hv w hw) (hderiv v hv w hw) (by simp [hzero v hv w hw])
    (hbound v hv w hw) 1 (by norm_num)
  simp only [sub_zero] at h
  rw [hend v hv w hw] at h
  simpa only [ContinuousLinearMap.id_apply] using h.trans (hfinal v hv w hw)

end LocalCalderon.Thm21.Geom.BG
