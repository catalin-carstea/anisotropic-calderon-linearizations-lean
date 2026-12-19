module

public import Proof.LocalCalderon.CollarBG
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

@[expose] public section

open Set Metric
open scoped NNReal

namespace LocalCalderon.Thm21.Geom.BG

/-- Quantitative inverse-function step: an approximation by a linear equivalence on an open
set gives an injective restriction, and an explicit closed ball in its image. The estimate is
suitable for an exponential map once its ODE supplies the approximation bound. -/
theorem quantitative_inverse_step
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : X → Y) (L : X ≃L[ℝ] Y) (s : Set X) (c : ℝ≥0)
    (hf : ApproximatesLinearOn f (L : X →L[ℝ] Y) s c)
    (hc : Subsingleton X ∨ c < ‖(L.symm : Y →L[ℝ] X)‖₊⁻¹) (hs : IsOpen s)
    {x : X} {r : ℝ} (hr : 0 ≤ r) (hball : closedBall x r ⊆ s) :
    InjOn f s ∧
      closedBall (f x) (((‖(L.symm : Y →L[ℝ] X)‖₊⁻¹ : ℝ) - (c : ℝ)) * r) ⊆ f '' s := by
  refine ⟨hf.injOn hc, ?_⟩
  simpa using hf.closedBall_subset_target hc hs hr hball

end LocalCalderon.Thm21.Geom.BG
