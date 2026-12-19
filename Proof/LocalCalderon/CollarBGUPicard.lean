module

public import Mathlib.Analysis.ODE.ExistUnique

@[expose] public section
open Set Metric
open scoped NNReal
namespace LocalCalderon.Thm21.Geom.BG

/-- The Picard solution remains inside the closed ball on which the vector field is controlled. -/
-- Adapted from Mathlib/Analysis/ODE/ExistUnique.lean (Mathlib b19a33d)
theorem picard_exists_stays_in_ball
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {f : ℝ → X → X} {tmin tmax : ℝ} {t₀ : Icc tmin tmax} {x₀ x : X}
    {a r L K : ℝ≥0} (hf : IsPicardLindelof f t₀ x₀ a r L K)
    (hx : x ∈ closedBall x₀ r) :
    ∃ α : ℝ → X, α t₀ = x ∧ (∀ t ∈ Icc tmin tmax,
      HasDerivWithinAt α (f t (α t)) (Icc tmin tmax) t) ∧
      ∀ t, α t ∈ closedBall x₀ a := by
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hf hx
  refine ⟨α.compProj, ?_, ?_, fun _ => α.compProj_mem_closedBall hf.mul_max_le⟩
  · rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀]
  · intro t ht
    apply ODE.hasDerivWithinAt_picard_Icc t₀.property hf.continuousOn_uncurry
      α.continuous_compProj.continuousOn (fun _ _ => α.compProj_mem_closedBall hf.mul_max_le)
      x ht |>.congr_of_mem _ ht
    intro t' ht'
    nth_rw 1 [← hα]
    rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]

end LocalCalderon.Thm21.Geom.BG
