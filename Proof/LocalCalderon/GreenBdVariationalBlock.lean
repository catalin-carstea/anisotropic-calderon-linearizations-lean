module

public import Proof.LocalCalderon.GreenBdH10Projection
public import Proof.LocalCalderon.GreenBdVariational
public import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open MeasureTheory Set Metric Filter TopologicalSpace TauCeti
open LocalCalderon.Thm21.Inhom
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {n : ℕ}

private theorem inner_extendByZero_right {A B : Set (E n)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B)
    (g : Lp ℂ 2 (volume.restrict B)) (f : Lp ℂ 2 (volume.restrict A)) :
    inner ℂ g (extendByZeroLpₗᵢ ℂ volume hA.nullMeasurableSet hAB f) =
      inner ℂ (Lp.restrictOfSubsetL (μ := (volume : Measure (E n))) hAB g) f := by
  rw [L2.inner_def, L2.inner_def]
  let z := extendByZeroLpₗᵢ ℂ volume hA.nullMeasurableSet hAB f
  have hz : (z : E n → ℂ) =ᵐ[volume.restrict B] A.indicator (f : E n → ℂ) :=
    coeFn_extendByZeroLpₗᵢ ℂ hA.nullMeasurableSet hAB f
  calc
    _ = ∫ y in B, ⟪g y, A.indicator (f : E n → ℂ) y⟫_ℂ :=
      integral_congr_ae (hz.mono fun _ hy => congrArg (fun t => inner ℂ _ t) hy)
    _ = ∫ y in A, ⟪g y, A.indicator (f : E n → ℂ) y⟫_ℂ :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hB hAB fun y hy => by
        rw [indicator_of_notMem hy.2, inner_zero_right]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_restrictOfSubsetL (μ := (volume : Measure (E n))) hAB g,
        ae_restrict_mem hA] with y hy hyA
      rw [indicator_of_mem hyA, hy]

set_option maxHeartbeats 1000000 in
/-- A small input ball contributes one Sobolev power to the forcing of the
coercive equation, before applying the inverse on the full Dirichlet space. -/
theorem euclidH10_adjoint_ball_bound (hn : 2 ≤ n) {Ω : Opens (E n)}
    (hΩ : (volume : Measure (E n)) (Ω : Set (E n)) ≠ ⊤)
    {S : Set (E n)} (hS : IsCompact S) (hSΩ : S ⊆ Ω) :
    ∃ C ≥ (0 : ℝ), ∀ x : E n, ∀ {r : ℝ}, 0 < r → ∀ hB : Metric.ball x r ⊆ S,
      ∀ f : Lp ℂ 2 (volume.restrict (Metric.ball x r)),
        ‖(euclidCoord (B := (Ω : Set (E n))) hΩ none).adjoint
          (extendByZeroLpₗᵢ ℂ volume measurableSet_ball.nullMeasurableSet (hB.trans hSΩ) f)‖ ≤
            C * r ^ alpha n * ‖f‖ := by
  obtain ⟨C, hC, hproj⟩ := euclidH10_ball_restriction hn hΩ hS hSΩ
  refine ⟨C, hC, ?_⟩
  intro x r hr hB f
  let V := euclidCoord (B := (Ω : Set (E n))) hΩ none
  let u := V.adjoint (extendByZeroLpₗᵢ ℂ volume measurableSet_ball.nullMeasurableSet (hB.trans hSΩ) f)
  have he : ‖u‖ ^ 2 ≤ (C * r ^ alpha n * ‖f‖) * ‖u‖ := by
    calc
      _ = ‖⟪u, u⟫_ℂ‖ := by
        rw [inner_self_eq_norm_sq_to_K]
        change ‖u‖ ^ 2 = ‖((‖u‖ : ℝ) : ℂ) ^ 2‖
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg u)]
      _ = ‖inner ℂ (Lp.restrictOfSubsetL (μ := (volume : Measure (E n))) (hB.trans hSΩ) (V u)) f‖ := by
        change ‖inner ℂ u (V.adjoint _)‖ = _
        rw [ContinuousLinearMap.adjoint_inner_right, inner_extendByZero_right measurableSet_ball Ω.isOpen.measurableSet]
      _ ≤ ‖Lp.restrictOfSubsetL (μ := (volume : Measure (E n))) (hB.trans hSΩ) (V u)‖ * ‖f‖ :=
        norm_inner_le_norm _ _
      _ ≤ _ := (mul_le_mul_of_nonneg_right (hproj x hr hB u) (norm_nonneg f)).trans_eq (by ring)
  change ‖u‖ ≤ _
  by_cases hu : ‖u‖ = 0
  · rw [hu]; positivity
  · have hu' := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
    apply (mul_le_mul_iff_left₀ hu').mp
    simpa only [pow_two] using he

end LocalCalderon.Thm21.GB
