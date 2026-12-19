module
public import Proof.LocalCalderon.ENodeE3Green
import Mathlib

/-! Green-term bounds and `L²` pairing limits (E3). -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal
variable {n : ℕ}

theorem e3_lint_indicator_sq {K K₂ : Set (E n)} (hK₂m : MeasurableSet K₂) (h2 : K₂ ⊆ K)
    (h : E n → ℝ≥0∞) :
    ∫⁻ y in K, K₂.indicator h y ^ 2 = ∫⁻ y in K₂, h y ^ 2 := by
  have : (fun y => K₂.indicator h y ^ 2) = K₂.indicator (fun y => h y ^ 2) := by
    ext y; by_cases hy : y ∈ K₂ <;> simp [hy]
  rw [this, lintegral_indicator hK₂m, Measure.restrict_restrict hK₂m, inter_eq_left.2 h2]

theorem e3_aem_indicator {K K₂ : Set (E n)} (hK₂m : MeasurableSet K₂) {h : E n → ℝ≥0∞}
    (hh : AEMeasurable h (volume.restrict K₂)) :
    AEMeasurable (K₂.indicator h) (volume.restrict K) := by
  refine (aemeasurable_indicator_iff hK₂m).2 ?_
  rw [Measure.restrict_restrict hK₂m]
  exact hh.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)

/-- Green term, bilinear bound. -/
theorem e3_gt_bilin {G : P n → ℂ} {A : ℝ≥0∞} {K K₁ K₂ : Set (E n)} (hKm : MeasurableSet K)
    (hK₁m : MeasurableSet K₁) (hK₂m : MeasurableSet K₂) (h1 : K₁ ⊆ K) (h2 : K₂ ⊆ K)
    (hbil : ∀ f g : E n → ℝ≥0∞, AEMeasurable f (volume.restrict K) →
        AEMeasurable g (volume.restrict K) →
        (∫⁻ p in K ×ˢ K, ‖G p‖ₑ * f p.1 * g p.2) ^ 2 ≤
          A * A * (∫⁻ x in K, f x ^ 2) * ∫⁻ y in K, g y ^ 2)
    {β : P n → ℂ} {M : ℝ} {cn : E n → ℝ} (hcn : AEMeasurable cn (volume.restrict K₂))
    (hβ0 : ∀ p, β p ≠ 0 → p.1 ∈ K₁ ∧ p.2 ∈ K₂) (hβM : ∀ p, ‖β p‖ ≤ M * cn p.2)
    {a : E n → ℂ} (ha : AEStronglyMeasurable a (volume.restrict K₁)) :
    (∫⁻ p, ‖G p‖ₑ * ‖a p.1‖ₑ * ‖β p‖ₑ) ^ 2 ≤
      A * A * (∫⁻ x in K₁, ‖a x‖ₑ ^ 2) * ∫⁻ y in K₂, ENNReal.ofReal (M * cn y) ^ 2 := by
  set f := K₁.indicator fun x => ‖a x‖ₑ
  set g := K₂.indicator fun y => ENNReal.ofReal (M * cn y)
  have hf : AEMeasurable f (volume.restrict K) := e3_aem_indicator hK₁m ha.enorm
  have hg : AEMeasurable g (volume.restrict K) :=
    e3_aem_indicator hK₂m (ENNReal.measurable_ofReal.comp_aemeasurable (hcn.const_mul M))
  have hle : ∫⁻ p, ‖G p‖ₑ * ‖a p.1‖ₑ * ‖β p‖ₑ ≤ ∫⁻ p in K ×ˢ K, ‖G p‖ₑ * f p.1 * g p.2 := by
    rw [← lintegral_indicator (hKm.prod hKm)]
    refine lintegral_mono fun p => ?_
    by_cases hb : β p = 0
    · simp [hb]
    obtain ⟨hp1, hp2⟩ := hβ0 p hb
    have hpK : p ∈ K ×ˢ K := ⟨h1 hp1, h2 hp2⟩
    simp only [indicator_of_mem hpK, f, g, indicator_of_mem hp1, indicator_of_mem hp2]
    gcongr
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hβM p)
  calc _ ≤ (∫⁻ p in K ×ˢ K, ‖G p‖ₑ * f p.1 * g p.2) ^ 2 := by gcongr
    _ ≤ A * A * (∫⁻ x in K, f x ^ 2) * ∫⁻ y in K, g y ^ 2 := hbil f g hf hg
    _ = _ := by rw [e3_lint_indicator_sq hK₁m h1, e3_lint_indicator_sq hK₂m h2]

/-- Green term, operator bound. -/
theorem e3_gt_op {G : P n → ℂ} {A : ℝ≥0∞} {K K₁ K₂ : Set (E n)}
    (hK₁m : MeasurableSet K₁) (hK₂m : MeasurableSet K₂) (h1 : K₁ ⊆ K) (h2 : K₂ ⊆ K)
    (hop : ∀ g : E n → ℝ≥0∞, AEMeasurable g (volume.restrict K) →
        ∫⁻ x in K, (∫⁻ y in K, ‖G (x, y)‖ₑ * g y) ^ 2 ≤ A * A * ∫⁻ y in K, g y ^ 2)
    {β : P n → ℂ} {M : ℝ} {cn : E n → ℝ} (hcn : AEMeasurable cn (volume.restrict K₂))
    (hβ0 : ∀ p, β p ≠ 0 → p.1 ∈ K₁ ∧ p.2 ∈ K₂) (hβM : ∀ p, ‖β p‖ ≤ M * cn p.2) :
    ∫⁻ x, (∫⁻ y, ‖G (x, y)‖ₑ * ‖β (x, y)‖ₑ) ^ 2 ≤
      A * A * ∫⁻ y in K₂, ENNReal.ofReal (M * cn y) ^ 2 := by
  set g := K₂.indicator fun y => ENNReal.ofReal (M * cn y)
  have hg : AEMeasurable g (volume.restrict K) :=
    e3_aem_indicator hK₂m (ENNReal.measurable_ofReal.comp_aemeasurable (hcn.const_mul M))
  have hsupp : (fun x => (∫⁻ y, ‖G (x, y)‖ₑ * ‖β (x, y)‖ₑ) ^ 2).support ⊆ K := by
    intro x hx
    by_contra hxK
    apply hx
    have : ∀ y, ‖G (x, y)‖ₑ * ‖β (x, y)‖ₑ = 0 := fun y => by
      by_cases hb : β (x, y) = 0
      · simp [hb]
      · exact absurd (h1 (hβ0 _ hb).1) hxK
    simp [this]
  rw [← setLIntegral_eq_of_support_subset hsupp]
  calc ∫⁻ x in K, (∫⁻ y, ‖G (x, y)‖ₑ * ‖β (x, y)‖ₑ) ^ 2
      ≤ ∫⁻ x in K, (∫⁻ y in K, ‖G (x, y)‖ₑ * g y) ^ 2 := by
        refine lintegral_mono fun x => ?_
        gcongr ?_ ^ 2
        have hs : (fun y => ‖G (x, y)‖ₑ * ‖β (x, y)‖ₑ).support ⊆ K := by
          intro y hy
          by_contra hyK
          apply hy
          by_cases hb : β (x, y) = 0
          · simp [hb]
          · exact absurd (h2 (hβ0 _ hb).2) hyK
        rw [← setLIntegral_eq_of_support_subset hs]
        refine lintegral_mono fun y => ?_
        by_cases hb : β (x, y) = 0
        · simp [hb]
        have hy2 := (hβ0 _ hb).2
        simp only [g, indicator_of_mem hy2]
        gcongr
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hβM _)
    _ ≤ A * A * ∫⁻ y in K, g y ^ 2 := hop g hg
    _ = _ := by rw [e3_lint_indicator_sq hK₂m h2]

theorem e3_holder2 {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℂ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ ≤ eLpNorm f 2 μ * eLpNorm g 2 μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf.enorm hg.enorm
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hg]
  simpa using h

theorem e3_tendsto_of_enorm_le {a : ℕ → ℂ} {a₀ : ℂ} {e : ℕ → ℝ≥0∞} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hle : ∀ k, ‖a k - a₀‖ₑ ≤ C * e k) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 a₀) := by
  rw [tendsto_iff_edist_tendsto_0]
  have h2 : Tendsto (fun k => C * e k) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul he (Or.inr hC)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => bot_le) ?_
  intro k; simp only; rw [eDist_eq_eNorm_sub]; exact hle k

/-- Pairing with a fixed `L²` function is continuous along `L²` convergence. -/
theorem e3_tendsto_pair {X : Type*} [MeasurableSpace X] {μ : Measure X} {R : X → ℂ}
    (hR : MemLp R 2 μ) {h : ℕ → X → ℂ} {h0 : X → ℂ} (hh : ∀ k, MemLp (h k) 2 μ)
    (hh0 : MemLp h0 2 μ)
    (hlim : Tendsto (fun k => eLpNorm (fun x => h k x - h0 x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, R x * h k x ∂μ) atTop (𝓝 (∫ x, R x * h0 x ∂μ)) := by
  refine e3_tendsto_of_enorm_le hR.eLpNorm_ne_top (fun k => ?_) hlim
  have i1 : Integrable (fun x => R x * h k x) μ := hR.integrable_mul (hh k)
  have i2 : Integrable (fun x => R x * h0 x) μ := hR.integrable_mul hh0
  rw [← integral_sub i1 i2]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have e : ∀ x, ‖R x * h k x - R x * h0 x‖ₑ = ‖R x‖ₑ * ‖h k x - h0 x‖ₑ := fun x => by
    rw [← mul_sub, eNorm_mul]
  simp only [e]
  exact e3_holder2 hR.aestronglyMeasurable
    ((hh k).aestronglyMeasurable.sub hh0.aestronglyMeasurable)

theorem e3_lint_sq {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ}
    (hf : AEStronglyMeasurable f μ) : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ = eLpNorm f 2 μ ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

theorem e3_tendsto_sq {e : ℕ → ℝ≥0∞} (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun k => e k ^ 2) atTop (𝓝 0) := by
  have := ((ENNReal.continuous_pow 2).tendsto 0).comp he
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
  exact this

theorem e3_tendsto_of_sq {e : ℕ → ℝ≥0∞} (he : Tendsto (fun k => e k ^ 2) atTop (𝓝 0)) :
    Tendsto e atTop (𝓝 0) := by
  have h := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp he
  have e1 : ∀ k, ((fun t : ℝ≥0∞ => t ^ (1 / 2 : ℝ)) ∘ fun k => e k ^ 2) k = e k := fun k => by
    simp only [Function.comp_apply]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have e2 : ((fun t : ℝ≥0∞ => t ^ (1 / 2 : ℝ)) ∘ fun k => e k ^ 2) = e := funext e1
  rw [e2] at h
  simpa using h

theorem e3_tendsto_of_enorm_sq_le {a : ℕ → ℂ} {a₀ : ℂ} {e : ℕ → ℝ≥0∞} {C : ℝ≥0∞}
    (hC : C ≠ ⊤) (hle : ∀ k, ‖a k - a₀‖ₑ ^ 2 ≤ C * e k) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 a₀) := by
  rw [tendsto_iff_edist_tendsto_0]
  refine e3_tendsto_of_sq ?_
  have h2 : Tendsto (fun k => C * e k) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul he (Or.inr hC)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => bot_le) ?_
  intro k; simp only; rw [eDist_eq_eNorm_sub]; exact hle k

/-- Pairing version with squared lintegral convergence. -/
theorem e3_tendsto_pair' {X : Type*} [MeasurableSpace X] {μ : Measure X} {R : X → ℂ}
    (hR : MemLp R 2 μ) {h : ℕ → X → ℂ} {h0 : X → ℂ} (hh : ∀ k, MemLp (h k) 2 μ)
    (hh0 : MemLp h0 2 μ)
    (hlim : Tendsto (fun k => ∫⁻ x, ‖h k x - h0 x‖ₑ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, R x * h k x ∂μ) atTop (𝓝 (∫ x, R x * h0 x ∂μ)) := by
  refine e3_tendsto_pair hR hh hh0 (e3_tendsto_of_sq ?_)
  refine hlim.congr fun k => ?_
  exact e3_lint_sq ((hh k).aestronglyMeasurable.sub hh0.aestronglyMeasurable)

end LocalCalderon.Thm21.Geom
