module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import Mathlib

/-! # T12: integrability from a vertical weak derivative and an interior band -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.T12

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

private theorem interval_abs_integral_sq_le {r : ℝ} (hr : 0 < r) {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioo 0 r))) :
    (∫ t in Ioo 0 r, |g t|)^2 ≤ r * ∫ t in Ioo 0 r, (g t)^2 := by
  let μ := volume.restrict (Ioo 0 r)
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (volume.restrict (Ioo 0 r)))
  let A : ℝ := ∫ t in Ioo 0 r, |g t|
  have hint : Integrable (fun t => |g t|) μ := by
    simpa [Real.norm_eq_abs] using (hg.integrable (by norm_num)).norm
  have hi2 : Integrable (fun t => (g t)^2) μ := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).1 hg
  have hnonneg : 0 ≤ ∫ t, (|g t| - A / r)^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  rw [show (fun t => (|g t| - A / r)^2) =
      (fun t => (g t)^2 - (2 * (A / r)) * |g t| + (A / r)^2) from funext fun t => by
        rw [← sq_abs (g t)]
        ring,
    show (∫ t, (g t)^2 - (2 * (A / r)) * |g t| + (A / r)^2 ∂μ) =
        (∫ t, (g t)^2 - (2 * (A / r)) * |g t| ∂μ) + ∫ _ : ℝ, (A / r)^2 ∂μ from by
      simpa only [Pi.sub_apply, Pi.add_apply] using
        integral_add (hi2.sub (hint.const_mul (2 * (A / r)))) (integrable_const ((A / r)^2)),
    integral_sub hi2 (hint.const_mul _), integral_const_mul, integral_const] at hnonneg
  have hμ : μ.real univ = r := by
    change (volume.restrict (Ioo (0 : ℝ) r)).real univ = r
    rw [Measure.real_def, Measure.restrict_apply_univ, ← Measure.real_def,
      Real.volume_real_Ioo_of_le hr.le, sub_zero]
  rw [hμ, smul_eq_mul] at hnonneg
  change 0 ≤ (∫ t in Ioo 0 r, (g t)^2) - (2 * (A / r)) * A + r * (A / r)^2 at hnonneg
  have h := mul_nonneg hr.le hnonneg
  have hEq : r * ((∫ t in Ioo 0 r, (g t)^2) - (2 * (A / r)) * A + r * (A / r)^2) =
      r * (∫ t in Ioo 0 r, (g t)^2) - A^2 := by
    field_simp
    ring
  rw [hEq] at h
  exact sub_nonneg.mp h

/-- Along a vertical interval, a weak derivative in `L²` and `L²` values on the upper half
control the `L²` values up to the lower endpoint. The estimate is uniform across slices. -/
theorem normal_interval_integrable_sq {r : ℝ} (hr : 0 < r) {u g : ℝ → ℝ}
    (h : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 r, isOpen_Ioo⟩ u g 1)
    (hg : MemLp g 2 (volume.restrict (Ioo 0 r)))
    (hu : IntegrableOn (fun t => (u t)^2) (Ioo (r / 2) r)) :
    IntegrableOn (fun t => (u t)^2) (Ioo 0 r) ∧
      (∫ t in Ioo 0 r, (u t)^2) ≤
        4 * (∫ t in Ioo (r / 2) r, (u t)^2) +
          8 * r^2 * (∫ t in Ioo 0 r, (g t)^2) := by
  let I := Ioo (0 : ℝ) r
  let B := Ioo (r / 2) r
  let : IsFiniteMeasure (volume.restrict I) :=
    inferInstanceAs (IsFiniteMeasure (volume.restrict (Ioo 0 r)))
  let : IsFiniteMeasure (volume.restrict B) :=
    inferInstanceAs (IsFiniteMeasure (volume.restrict (Ioo (r / 2) r)))
  have hBI : B ⊆ I := fun _ hx => ⟨by linarith [hx.1], hx.2⟩
  have hgi : IntegrableOn g I := hg.integrable (by norm_num)
  obtain ⟨c, hc⟩ := h.exists_ae_eq_add_intervalIntegral_left hgi
  let F : ℝ → ℝ := fun t => ∫ s in 0..t, g s
  let A : ℝ := ∫ s in I, |g s|
  let Q : ℝ := r * ∫ s in I, (g s)^2
  have hA : 0 ≤ A := integral_nonneg fun _ => abs_nonneg _
  have hA2 : A^2 ≤ Q := interval_abs_integral_sq_le hr hg
  have hF (t : ℝ) (ht : t ∈ I) : |F t| ≤ A := by
    have hsub : Ioc 0 t ⊆ I := fun _ hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
    exact (intervalIntegral.abs_integral_le_integral_abs ht.1.le).trans (by
      rw [intervalIntegral.integral_of_le ht.1.le]
      exact setIntegral_mono_set hgi.abs (Eventually.of_forall fun _ => abs_nonneg _)
        (Eventually.of_forall hsub))
  have hbound : ∀ᵐ t ∂volume.restrict I,
      (u t)^2 ≤ 4 / r * (∫ s in B, (u s)^2) + 8 * Q := by
    filter_upwards [hc, ae_restrict_mem measurableSet_Ioo] with t ht htI
    have hpoint : ∀ᵐ s ∂volume.restrict B, (u t)^2 ≤ 2 * (u s)^2 + 8 * Q := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hBI hc,
        ae_restrict_mem measurableSet_Ioo] with s hs hsB
      have hδ : |u t - u s| ≤ 2 * A := by
        rw [ht, hs, show c + F t - (c + F s) = F t - F s by ring]
        exact (abs_sub _ _).trans (by linarith [hF t htI, hF s (hBI hsB)])
      have hδ2 : (u t - u s)^2 ≤ (2 * A)^2 := by
        have hh := (sq_le_sq₀ (abs_nonneg (u t - u s)) (by positivity : 0 ≤ 2 * A)).2 hδ
        simpa only [sq_abs] using hh
      nlinarith [sq_nonneg (u t - 2 * u s)]
    have hInt := integral_mono_ae (integrable_const ((u t)^2))
      ((hu.const_mul 2).add (integrable_const (8 * Q))) hpoint
    simp only [Pi.add_apply] at hInt
    rw [integral_const, integral_add (hu.const_mul 2) (integrable_const (8 * Q)),
      integral_const_mul, integral_const, smul_eq_mul, smul_eq_mul] at hInt
    have hBμ : (volume.restrict B).real univ = r / 2 := by
      change (volume.restrict (Ioo (r / 2) r)).real univ = r / 2
      rw [Measure.real_def, Measure.restrict_apply_univ, ← Measure.real_def,
        Real.volume_real_Ioo_of_le (by linarith)]
      ring
    change (volume.restrict B).real univ * (u t)^2 ≤
      2 * (∫ s in B, (u s)^2) + (volume.restrict B).real univ * (8 * Q) at hInt
    rw [hBμ] at hInt
    rw [show 4 / r * (∫ s in B, (u s)^2) = (4 * ∫ s in B, (u s)^2) / r by ring]
    have h' : ((u t)^2 - 8 * Q) * r ≤ 4 * ∫ s in B, (u s)^2 := by linarith
    exact sub_le_iff_le_add.mp ((le_div_iff₀ hr).2 h')
  have hm : AEStronglyMeasurable u (volume.restrict I) :=
    h.locallyIntegrableOn.aestronglyMeasurable
  let D := 4 / r * (∫ s in B, (u s)^2) + 8 * Q
  have hInt : IntegrableOn (fun t => (u t)^2) I :=
    (integrable_const D).mono' (hm.pow 2) (hbound.mono fun t ht => by
      simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (u t)), D] using ht)
  refine ⟨hInt, ?_⟩
  have hle := integral_mono_ae hInt (integrable_const D) hbound
  change (∫ t in Ioo 0 r, (u t)^2) ≤ ∫ _ in Ioo 0 r, D at hle
  rw [integral_const, smul_eq_mul, Measure.real_def, Measure.restrict_apply_univ,
    ← Measure.real_def, Real.volume_real_Ioo_of_le hr.le, sub_zero] at hle
  calc
    _ ≤ r * D := hle
    _ = _ := by
      dsimp [D, B, Q, I]
      field_simp

end LocalCalderon.Global.T12
