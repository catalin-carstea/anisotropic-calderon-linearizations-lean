module

public import Proof.LocalCalderon.GlobalN1HighOrderPair

public section
noncomputable section

namespace LocalCalderon.GlobalN1

open Set MeasureTheory Filter
open scoped Topology ContDiff ENNReal
open CalderonPatch.BoundaryLayer

variable {d : ℕ}

theorem integral_collar_stretch {K : Set (E d)} (hK : MeasurableSet K)
    (f : E (d + 1) → ℂ) (hf : Continuous f) (hfc : HasCompactSupport f)
    (hz : ∀ z : E d, z ∉ K → ∀ t > 0, f (euclideanCollar d (z, t)) = 0)
    {h : ℝ} (hh : 0 < h) :
    (∫ y in G9.up, f y) = (h : ℂ) *
      ∫ p : E d × ℝ, f (euclideanCollar d (p.1, h * p.2))
        ∂((volume.restrict K).prod (volume.restrict (Ioi 0))) := by
  let e := (euclideanCollar d).toHomeomorph.toMeasurableEquiv
  let g := f ∘ euclideanCollar d
  let μ := (volume : Measure (E d)).restrict K
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let τ := (Homeomorph.refl (E d)).prodCongr (Homeomorph.mulLeft₀ h hh.ne')
  have he : e ⁻¹' G9.up = (univ : Set (E d)) ×ˢ Ioi (0 : ℝ) := by
    ext p
    change 0 < euclideanCollar d p 0 ↔ p.1 ∈ (univ : Set (E d)) ∧ 0 < p.2
    simp
  have hs : (∫ y in G9.up, f y) = ∫ p in (univ : Set (E d)) ×ˢ Ioi (0 : ℝ), g p := by
    have hm := (measurePreserving_euclideanCollar d).restrict_preimage G9.isOpen_up.measurableSet
    change MeasurePreserving (euclideanCollar d)
      (volume.restrict (e ⁻¹' G9.up)) (volume.restrict G9.up) at hm
    rw [← hm.integral_comp e.measurableEmbedding f, he]
    rfl
  rw [hs, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (f := g) ((MeasurableSet.univ : MeasurableSet (univ : Set (E d))).prod measurableSet_Ioi) (prod_mono (subset_univ K) Subset.rfl)]
  swap
  · rintro ⟨z,t⟩ hp
    exact hz z (fun hk => hp.2 ⟨hk, hp.1.2⟩) t hp.1.2
  have hg : Integrable g (μ.prod ν) := by
    simp only [μ, ν, Measure.prod_restrict]
    exact ((hf.comp (euclideanCollar d).continuous).integrable_of_hasCompactSupport
      (hfc.comp_homeomorph (euclideanCollar d).toHomeomorph)).integrableOn
  have hτ : Integrable (g ∘ τ) (μ.prod ν) := by
    simp only [μ, ν, Measure.prod_restrict]
    exact ((hf.comp ((euclideanCollar d).continuous.comp τ.continuous)).integrable_of_hasCompactSupport
      ((hfc.comp_homeomorph (euclideanCollar d).toHomeomorph).comp_homeomorph τ)).integrableOn
  have hprod : μ.prod ν = (volume : Measure (E d × ℝ)).restrict (K ×ˢ Ioi (0 : ℝ)) := by
    simp only [μ, ν, Measure.prod_restrict]
    rfl
  rw [← hprod, integral_prod g hg]
  change (∫ z, ∫ t, g (z, t) ∂ν ∂μ) =
    (h : ℂ) * ∫ p, (g ∘ τ) p ∂μ.prod ν
  rw [integral_prod (g ∘ τ) hτ, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  change (∫ t in Ioi (0 : ℝ), g (z, t)) = (h : ℂ) * ∫ t in Ioi (0 : ℝ), g (z, h * t)
  simpa only [mul_zero, Complex.real_smul] using
    (integral_comp_mul_left_Ioi' (g := fun t => g (z, t)) 0 hh).symm

/-- Integrate a Taylor-scaled coefficient against an exponentially decaying
stretched layer product. -/
theorem tendsto_integral_layer_component {K : Set (E d)} (hK : IsCompact K)
    (F P : ℕ → E d × ℝ → ℂ) (F₀ P₀ : E d × ℝ → ℂ) (r : ℕ)
    {R C J c : ℝ} (hC : 0 ≤ C) (hJ : 0 ≤ J) (hc : 0 < c)
    (hF : ∀ k, Measurable (F k)) (hP : ∀ k, Measurable (P k))
    (hFb : ∀ k z, z ∈ K → ∀ s > 0, reciprocalFrequency k * s ≤ R →
      ‖F k (z, s)‖ ≤ C * s ^ r)
    (hPb : ∀ k z, z ∈ K → ∀ s > 0, s ^ r * ‖P k (z, s)‖ ≤ J * Real.exp (-c * s))
    (hPz : ∀ k z, z ∈ K → ∀ s > 0, R < reciprocalFrequency k * s → P k (z, s) = 0)
    (hFl : ∀ z ∈ K, ∀ s > 0, Tendsto (fun k => F k (z, s)) atTop (𝓝 (F₀ (z, s))))
    (hPl : ∀ z ∈ K, ∀ s > 0, Tendsto (fun k => P k (z, s)) atTop (𝓝 (P₀ (z, s)))) :
    (∀ k, Integrable (fun p => F k p * P k p) ((volume.restrict K).prod (volume.restrict (Ioi 0)))) ∧
    Integrable (fun p => F₀ p * P₀ p) ((volume.restrict K).prod (volume.restrict (Ioi 0))) ∧
    Tendsto (fun k => ∫ p, F k p * P k p ∂((volume.restrict K).prod (volume.restrict (Ioi 0))))
      atTop (𝓝 (∫ p, F₀ p * P₀ p ∂((volume.restrict K).prod (volume.restrict (Ioi 0))))) := by
  let μ := (volume : Measure (E d)).restrict K
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  letI : IsFiniteMeasure μ := ⟨by simpa [μ] using hK.measure_lt_top⟩
  have hS : ∀ᵐ p : E d × ℝ ∂μ.prod ν, p.1 ∈ K ∧ 0 < p.2 := by
    apply Measure.ae_prod_iff_ae_ae ((measurable_fst hK.measurableSet).inter
      (measurable_snd measurableSet_Ioi)) |>.2
    filter_upwards [ae_restrict_mem (μ := (volume : Measure (E d))) hK.measurableSet] with z hz
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with s hs
    exact ⟨hz, hs⟩
  have hi : Integrable (fun p : E d × ℝ => (C * J) * Real.exp (-c * p.2)) (μ.prod ν) :=
    (integrable_const (C * J)).mul_prod (integrableOn_exp_mul_Ioi (neg_neg_of_pos hc) 0)
  have hmeas (k : ℕ) : AEStronglyMeasurable (fun p => F k p * P k p) (μ.prod ν) :=
    ((hF k).mul (hP k)).aestronglyMeasurable
  have hbound (k : ℕ) : ∀ᵐ p ∂μ.prod ν, ‖F k p * P k p‖ ≤ (C * J) * Real.exp (-c * p.2) := by
    filter_upwards [hS] with p hp
    change ‖F k (p.1, p.2) * P k (p.1, p.2)‖ ≤ C * J * Real.exp (-c * p.2)
    by_cases ht : reciprocalFrequency k * p.2 ≤ R
    · rw [norm_mul]
      calc
        _ ≤ (C * p.2 ^ r) * ‖P k p‖ :=
          mul_le_mul_of_nonneg_right (hFb k p.1 hp.1 p.2 hp.2 ht) (norm_nonneg _)
        _ = C * (p.2 ^ r * ‖P k p‖) := mul_assoc _ _ _
        _ ≤ C * (J * Real.exp (-c * p.2)) :=
          mul_le_mul_of_nonneg_left (hPb k p.1 hp.1 p.2 hp.2) hC
        _ = _ := (mul_assoc _ _ _).symm
    · rw [hPz k p.1 hp.1 p.2 hp.2 (lt_of_not_ge ht), mul_zero, norm_zero]
      positivity
  have hlim : ∀ᵐ p ∂μ.prod ν,
      Tendsto (fun k => F k p * P k p) atTop (𝓝 (F₀ p * P₀ p)) := by
    filter_upwards [hS] with p hp
    exact (hFl p.1 hp.1 p.2 hp.2).mul (hPl p.1 hp.1 p.2 hp.2)
  refine ⟨fun k => hi.mono' (hmeas k) (hbound k), ?_,
    tendsto_integral_of_dominated_convergence _ hmeas hi hbound hlim⟩
  apply hi.mono' (aestronglyMeasurable_of_tendsto_ae atTop hmeas hlim)
  filter_upwards [ae_all_iff.mpr hbound, hlim] with p hb hl
  exact le_of_tendsto hl.norm (Eventually.of_forall hb)

end LocalCalderon.GlobalN1
