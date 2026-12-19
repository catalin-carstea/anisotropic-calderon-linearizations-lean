module

public import Proof.LocalCalderon.Thm21Defs
public import Proof.LocalCalderon.Thm21CrossHolder
public import Proof.LocalCalderon.Thm21CrossAlg

/-! Energy form of `Interp` and the two-variable interpolation chain of `crossExtension`
(TeX 2513–2530). -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Cross
open MeasureTheory Set
open scoped ENNReal
variable {n : ℕ}

/-- Squared `L²` energy. -/
def en {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℂ) : ℝ≥0∞ :=
  ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ

theorem eLpNorm_rpow_two {α : Type*} [MeasurableSpace α] (μ : Measure α) {f : α → ℂ}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ (2 : ℝ) = en μ f := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
  simp only [ENNReal.toReal_ofNat, en]
  rw [← ENNReal.rpow_mul]; norm_num

/-- Energy interpolation retaining the value of the underlying constant. -/
theorem interp_en_with_bound {T : (E n → ℂ) → E n → ℂ} {Ω S O : Set (E n)} {σ : ℝ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    {C : ℝ}
    (hI : ∀ w, L2Sol T Ω w →
      (eLpNorm w 2 (volume.restrict O)).toReal ≤
        C * (eLpNorm w 2 (volume.restrict S)).toReal ^ σ *
          (eLpNorm w 2 (volume.restrict Ω)).toReal ^ (1 - σ)) (hS : S ⊆ Ω) (hO : O ⊆ Ω) :
    let K := ENNReal.ofReal C ^ (2 : ℝ)
    ∀ w, L2Sol T Ω w →
      en (volume.restrict O) w ≤
        K * (en (volume.restrict S) w ^ σ * en (volume.restrict Ω) w ^ (1 - σ)) := by
  dsimp only []
  intro w hw
  have hfin : eLpNorm w 2 (volume.restrict Ω) ≠ ⊤ := hw.1.eLpNorm_ne_top
  have hmΩ : AEStronglyMeasurable w (volume.restrict Ω) := hw.1.aestronglyMeasurable
  have hmS : AEStronglyMeasurable w (volume.restrict S) := hmΩ.mono_measure
    (Measure.restrict_mono hS le_rfl)
  have hmO : AEStronglyMeasurable w (volume.restrict O) := hmΩ.mono_measure
    (Measure.restrict_mono hO le_rfl)
  have hfS : eLpNorm w 2 (volume.restrict S) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (eLpNorm_mono_measure _ (Measure.restrict_mono hS le_rfl))
  have hfO : eLpNorm w 2 (volume.restrict O) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (eLpNorm_mono_measure _ (Measure.restrict_mono hO le_rfl))
  have h := hI w hw
  have h' : eLpNorm w 2 (volume.restrict O) ≤ ENNReal.ofReal C *
      (eLpNorm w 2 (volume.restrict S) ^ σ * eLpNorm w 2 (volume.restrict Ω) ^ (1 - σ)) := by
    have := ENNReal.ofReal_le_ofReal h
    rw [ENNReal.ofReal_toReal hfO, mul_assoc,
      ENNReal.ofReal_mul' (by positivity), ENNReal.ofReal_mul (by positivity)] at this
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hσ0,
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by linarith : 0 ≤ 1 - σ),
      ENNReal.ofReal_toReal hfS, ENNReal.ofReal_toReal hfin] at this
    exact this
  have h2 := ENNReal.rpow_le_rpow h' (by norm_num : (0 : ℝ) ≤ 2)
  rw [eLpNorm_rpow_two _ hmO] at h2
  refine h2.trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_comm σ, mul_comm (1 - σ), ENNReal.rpow_mul,
    ENNReal.rpow_mul, eLpNorm_rpow_two _ hmS, eLpNorm_rpow_two _ hmΩ]


theorem interp_en {T : (E n → ℂ) → E n → ℂ} {Ω S O : Set (E n)} {σ : ℝ}
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hI : Interp T Ω S O σ) (hS : S ⊆ Ω) (hO : O ⊆ Ω) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ w, L2Sol T Ω w →
      en (volume.restrict O) w ≤
        K * (en (volume.restrict S) w ^ σ * en (volume.restrict Ω) w ^ (1 - σ)) := by
  obtain ⟨C, hC⟩ := hI
  exact ⟨_, ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top, interp_en_with_bound hσ0 hσ1 hC hS hO⟩

/-- Energy on a rectangle. -/
def rect (D : P n → ℂ) (A B : Set (E n)) : ℝ≥0∞ := en (volume.restrict (A ×ˢ B)) D

theorem volume_restrict_rect (A B : Set (E n)) :
    (volume : Measure (P n)).restrict (A ×ˢ B) = (volume.restrict A).prod (volume.restrict B) := by
  rw [Measure.volume_eq_prod, Measure.prod_restrict]

theorem aemeas_sq {D : P n → ℂ} (hD : AEStronglyMeasurable D volume) (A B : Set (E n)) :
    AEMeasurable (fun p : P n => ‖D p‖ₑ ^ (2 : ℝ))
      ((volume.restrict A).prod (volume.restrict B)) := by
  rw [← volume_restrict_rect]
  exact (hD.mono_measure Measure.restrict_le_self).enorm.pow_const _

/-- Fibres in `x` (integrating over `y`). -/
theorem rect_eq_y {D : P n → ℂ} (hD : AEStronglyMeasurable D volume) (A B : Set (E n)) :
    rect D A B = ∫⁻ y in B, en (volume.restrict A) (fun x => D (x, y)) := by
  unfold rect en
  rw [volume_restrict_rect]
  exact lintegral_prod_symm _ (aemeas_sq hD A B)

theorem rect_eq_x {D : P n → ℂ} (hD : AEStronglyMeasurable D volume) (A B : Set (E n)) :
    rect D A B = ∫⁻ x in A, en (volume.restrict B) (fun y => D (x, y)) := by
  unfold rect en
  rw [volume_restrict_rect]
  exact lintegral_prod _ (aemeas_sq hD A B)

theorem aemeas_fibre_y {D : P n → ℂ} (hD : AEStronglyMeasurable D volume) (A B : Set (E n)) :
    AEMeasurable (fun y => en (volume.restrict A) (fun x => D (x, y))) (volume.restrict B) := by
  have := (aemeas_sq hD A B).lintegral_prod_left'
  exact this

theorem aemeas_fibre_x {D : P n → ℂ} (hD : AEStronglyMeasurable D volume) (A B : Set (E n)) :
    AEMeasurable (fun x => en (volume.restrict B) (fun y => D (x, y))) (volume.restrict A) := by
  have := (aemeas_sq hD A B).lintegral_prod_right'
  exact this


/-- Integrate the explicit factor constant in the x variable. -/
theorem rect_interp_x_with_bound {T : (E n → ℂ) → E n → ℂ} {Ω S O : Set (E n)} {σ : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ < 1) {C : ℝ}
    (hI : ∀ w, L2Sol T Ω w →
      (eLpNorm w 2 (volume.restrict O)).toReal ≤
        C * (eLpNorm w 2 (volume.restrict S)).toReal ^ σ *
          (eLpNorm w 2 (volume.restrict Ω)).toReal ^ (1 - σ)) (hS : S ⊆ Ω) (hO : O ⊆ Ω) :
    let K := ENNReal.ofReal C ^ (2 : ℝ)
    ∀ (D : P n → ℂ), AEStronglyMeasurable D volume → ∀ B : Set (E n),
      (∀ᵐ y ∂(volume.restrict B), L2Sol T Ω (fun x => D (x, y))) →
      rect D O B ≤ K * (rect D S B ^ σ * rect D Ω B ^ (1 - σ)) := by
  let h := interp_en_with_bound hσ0.le hσ1.le hI hS hO
  dsimp only []
  intro D hD B hx
  rw [rect_eq_y hD, rect_eq_y hD, rect_eq_y hD]
  exact lintegral_interp_le _ hσ0 hσ1 (aemeas_fibre_y hD S B) (aemeas_fibre_y hD Ω B)
    (hx.mono fun y hy => h _ hy)

theorem rect_interp_x {T : (E n → ℂ) → E n → ℂ} {Ω S O : Set (E n)} {σ : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hI : Interp T Ω S O σ) (hS : S ⊆ Ω) (hO : O ⊆ Ω) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (D : P n → ℂ), AEStronglyMeasurable D volume → ∀ B : Set (E n),
      (∀ᵐ y ∂(volume.restrict B), L2Sol T Ω (fun x => D (x, y))) →
      rect D O B ≤ K * (rect D S B ^ σ * rect D Ω B ^ (1 - σ)) := by
  obtain ⟨C, hC⟩ := hI
  exact ⟨_, ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top, rect_interp_x_with_bound hσ0 hσ1 hC hS hO⟩

/-- Integrate the explicit factor constant in the y variable. -/
theorem rect_interp_y_with_bound {T : (E n → ℂ) → E n → ℂ} {Ω S O : Set (E n)} {σ : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ < 1) {C : ℝ}
    (hI : ∀ w, L2Sol T Ω w →
      (eLpNorm w 2 (volume.restrict O)).toReal ≤
        C * (eLpNorm w 2 (volume.restrict S)).toReal ^ σ *
          (eLpNorm w 2 (volume.restrict Ω)).toReal ^ (1 - σ)) (hS : S ⊆ Ω) (hO : O ⊆ Ω) :
    let K := ENNReal.ofReal C ^ (2 : ℝ)
    ∀ (D : P n → ℂ), AEStronglyMeasurable D volume → ∀ A : Set (E n),
      (∀ᵐ x ∂(volume.restrict A), L2Sol T Ω (fun y => D (x, y))) →
      rect D A O ≤ K * (rect D A S ^ σ * rect D A Ω ^ (1 - σ)) := by
  let h := interp_en_with_bound hσ0.le hσ1.le hI hS hO
  dsimp only []
  intro D hD A hx
  rw [rect_eq_x hD, rect_eq_x hD, rect_eq_x hD]
  exact lintegral_interp_le _ hσ0 hσ1 (aemeas_fibre_x hD A S) (aemeas_fibre_x hD A Ω)
    (hx.mono fun y hy => h _ hy)


theorem rect_interp_y {T : (E n → ℂ) → E n → ℂ} {Ω S O : Set (E n)} {σ : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hI : Interp T Ω S O σ) (hS : S ⊆ Ω) (hO : O ⊆ Ω) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (D : P n → ℂ), AEStronglyMeasurable D volume → ∀ A : Set (E n),
      (∀ᵐ x ∂(volume.restrict A), L2Sol T Ω (fun y => D (x, y))) →
      rect D A O ≤ K * (rect D A S ^ σ * rect D A Ω ^ (1 - σ)) := by
  obtain ⟨C, hC⟩ := hI
  exact ⟨_, ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top, rect_interp_y_with_bound hσ0 hσ1 hC hS hO⟩

/-- The two-variable chain with the same two supplied factor constants. -/
theorem rect_chain_with_bounds {T₁ T₂ : (E n → ℂ) → E n → ℂ} {Ω₁ Ω₂ S₁ S₂ O₁ O₂ : Set (E n)} {σ₁ σ₂ : ℝ}
    (h₁0 : 0 < σ₁) (h₁1 : σ₁ < 1) (h₂0 : 0 < σ₂) (h₂1 : σ₂ < 1)
    {C₁ : ℝ}
    (hI₁ : ∀ w, L2Sol T₁ Ω₁ w →
      (eLpNorm w 2 (volume.restrict O₁)).toReal ≤
        C₁ * (eLpNorm w 2 (volume.restrict S₁)).toReal ^ σ₁ *
          (eLpNorm w 2 (volume.restrict Ω₁)).toReal ^ (1 - σ₁))
    {C₂ : ℝ}
    (hI₂ : ∀ w, L2Sol T₂ Ω₂ w →
      (eLpNorm w 2 (volume.restrict O₂)).toReal ≤
        C₂ * (eLpNorm w 2 (volume.restrict S₂)).toReal ^ σ₂ *
          (eLpNorm w 2 (volume.restrict Ω₂)).toReal ^ (1 - σ₂))
    (hS₁ : S₁ ⊆ Ω₁) (hS₂ : S₂ ⊆ Ω₂) (hO₁ : O₁ ⊆ Ω₁) (hO₂ : O₂ ⊆ Ω₂) :
    let K := ENNReal.ofReal C₁ ^ (2 : ℝ) * ENNReal.ofReal C₂ ^ (2 : ℝ)
    ∀ (D : P n → ℂ), AEStronglyMeasurable D volume →
      (∀ᵐ y ∂(volume.restrict Ω₂), L2Sol T₁ Ω₁ (fun x => D (x, y))) →
      (∀ᵐ x ∂(volume.restrict Ω₁), L2Sol T₂ Ω₂ (fun y => D (x, y))) →
      ∀ e q : ℝ≥0∞, e ≠ 0 → e ≠ ⊤ → q ≠ ⊤ →
        rect D S₁ S₂ ≤ e * q → rect D S₁ Ω₂ ≤ q → rect D Ω₁ S₂ ≤ q → rect D Ω₁ Ω₂ ≤ e⁻¹ * q →
        rect D O₁ O₂ ≤ K * (e ^ (σ₁ + σ₂ - 1) * q) := by
  let h1 := rect_interp_x_with_bound h₁0 h₁1 hI₁ hS₁ hO₁
  let h2 := rect_interp_y_with_bound h₂0 h₂1 hI₂ hS₂ hO₂
  dsimp only []
  intro D hD hx hy e q he0 heT hq hss hsw hws hww
  have hxO : ∀ᵐ y ∂(volume.restrict O₂), L2Sol T₁ Ω₁ (fun x => D (x, y)) :=
    ae_restrict_of_ae_restrict_of_subset hO₂ hx
  have hyS : ∀ᵐ x ∂(volume.restrict S₁), L2Sol T₂ Ω₂ (fun y => D (x, y)) :=
    ae_restrict_of_ae_restrict_of_subset hS₁ hy
  exact chain_alg h₁0 h₁1 h₂0 h₂1 he0 heT hq hss hsw hws hww (h2 D hD S₁ hyS)
    (h2 D hD Ω₁ hy) (h1 D hD O₂ hxO)

theorem rect_chain {T₁ T₂ : (E n → ℂ) → E n → ℂ} {Ω₁ Ω₂ S₁ S₂ O₁ O₂ : Set (E n)} {σ₁ σ₂ : ℝ}
    (h₁0 : 0 < σ₁) (h₁1 : σ₁ < 1) (h₂0 : 0 < σ₂) (h₂1 : σ₂ < 1)
    (hI₁ : Interp T₁ Ω₁ S₁ O₁ σ₁) (hI₂ : Interp T₂ Ω₂ S₂ O₂ σ₂)
    (hS₁ : S₁ ⊆ Ω₁) (hS₂ : S₂ ⊆ Ω₂) (hO₁ : O₁ ⊆ Ω₁) (hO₂ : O₂ ⊆ Ω₂) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (D : P n → ℂ), AEStronglyMeasurable D volume →
      (∀ᵐ y ∂(volume.restrict Ω₂), L2Sol T₁ Ω₁ (fun x => D (x, y))) →
      (∀ᵐ x ∂(volume.restrict Ω₁), L2Sol T₂ Ω₂ (fun y => D (x, y))) →
      ∀ e q : ℝ≥0∞, e ≠ 0 → e ≠ ⊤ → q ≠ ⊤ →
        rect D S₁ S₂ ≤ e * q → rect D S₁ Ω₂ ≤ q → rect D Ω₁ S₂ ≤ q → rect D Ω₁ Ω₂ ≤ e⁻¹ * q →
        rect D O₁ O₂ ≤ K * (e ^ (σ₁ + σ₂ - 1) * q) := by
  obtain ⟨C₁,hC₁⟩ := hI₁
  obtain ⟨C₂,hC₂⟩ := hI₂
  have hfin (C : ℝ) : ENNReal.ofReal C ^ (2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  exact ⟨_, ENNReal.mul_ne_top (hfin C₁) (hfin C₂),
    rect_chain_with_bounds h₁0 h₁1 h₂0 h₂1 hC₁ hC₂ hS₁ hS₂ hO₁ hO₂⟩

end LocalCalderon.Thm21.Cross
