module

public import Proof.LocalCalderon.Thm21Defs
public import Proof.LocalCalderon.Thm21CrossStep
public import Proof.LocalCalderon.Thm21CrossNum
public import Proof.LocalCalderon.Thm21CrossLimit
import Mathlib

/-! Lemma A.2 (extension from a cross), TeX 2486–2541, `L²` part. -/

@[expose] public section
noncomputable section

namespace LocalCalderon.Thm21.Cross
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

variable {n : ℕ}

theorem weakJoint_congr {T₁ T₂ : (E n → ℂ) → E n → ℂ} {A B : Set (E n)} (hT₁ : GoodX T₁ A)
    (hT₂ : GoodY T₂ B) {X : Set (P n)} (hXA : X ⊆ A ×ˢ B) {F F₀ : P n → ℂ}
    (hW : WeakJoint T₁ T₂ X F) (he : F =ᵐ[volume.restrict X] F₀) : WeakJoint T₁ T₂ X F₀ := by
  refine ⟨fun K hK hKc => (hW.1 K hK hKc).ae_eq (ae_restrict_of_ae_restrict_of_subset hK he),
    fun φ hφ => ?_⟩
  obtain ⟨h1, h2⟩ := hW.2 φ hφ
  have hXA' : X ⊆ A ×ˢ univ := hXA.trans (prod_mono le_rfl (subset_univ _))
  have hXB' : X ⊆ univ ×ˢ B := hXA.trans (prod_mono (subset_univ _) le_rfl)
  constructor
  · rw [integral_inX_eq hT₁ hXA' hφ] at h1 ⊢
    rw [← h1]
    refine integral_congr_ae ?_
    filter_upwards [he] with p hp
    rw [hp]
  · rw [integral_inY_eq hT₂ hXB' hφ] at h2 ⊢
    rw [← h2]
    refine integral_congr_ae ?_
    filter_upwards [he] with p hp
    rw [hp]

/-- The data on the cross, in the form used by the minimization step. -/
theorem cross_data {T₁ T₂ : (E n → ℂ) → E n → ℂ} {A B S₁ S₂ : Set (E n)} (hT₁ : GoodX T₁ A)
    (hT₂ : GoodY T₂ B) (hT₂o : GoodOp T₂ B) (hS₁ : IsOpen S₁) (hS₁f : volume S₁ ≠ ⊤)
    (hBf : volume B ≠ ⊤) {F : P n → ℂ} (hW : WeakJoint T₁ T₂ ((A ×ˢ S₂) ∪ (S₁ ×ˢ B)) F)
    (hF1 : MemLp F 2 (volume.restrict (S₁ ×ˢ B))) :
    XEq T₁ A S₂ F ∧ ∀ᵐ x ∂(volume.restrict S₁), L2Sol T₂ B (fun y => F (x, y)) := by
  refine ⟨fun φ hφ => ?_, ae_fibre_y hT₂o hS₁ hS₁f hBf hF1 fun ψ χ hψ hχ => ?_⟩
  · have h1 := (hW.2 φ ⟨hφ.1, hφ.2.1, hφ.2.2.trans subset_union_left⟩).1
    rwa [integral_inX_eq hT₁ (prod_mono le_rfl (subset_univ _)) hφ] at h1
  · have ht := testOn_tensor hψ hχ
    have h2 := (hW.2 _ ⟨ht.1, ht.2.1, ht.2.2.trans subset_union_right⟩).2
    rw [integral_inY_eq hT₂ (prod_mono (subset_univ _) le_rfl) ht] at h2
    rw [← h2]
    congr 1; funext p; rw [inY_tensor hT₂o.cmul]

theorem eLpNorm_le_div {a : ℝ≥0∞} {ε M : ℝ} (hε : 0 < ε)
    (h : ENNReal.ofReal ε * a ≤ ENNReal.ofReal M) : a ≤ ENNReal.ofReal (M / ε) := by
  rw [ENNReal.ofReal_div_of_pos hε]
  refine (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hε).ne')
    (Or.inl ENNReal.ofReal_ne_top)).mpr ?_
  rwa [mul_comm]

end LocalCalderon.Thm21.Cross

namespace LocalCalderon.Thm21
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Topology ENNReal
open LocalCalderon.Thm21.Cross

variable {n : ℕ}

/-- C3. Lemma A.2 (extension from a cross), TeX 2486–2541, `L²` part.  Stated for the
operators of the callers (`L₁.appT` in `x`, `L₂.app` in `y`), whose linearity, locality and
measurability the fibre reduction uses (thm21-cross, 2026-12-18). -/
theorem crossExtension_with_bounds {L₁ L₂ : Op n} (Ω₁ Ω₂ S₁ S₂ O₁ O₂ : Set (E n))
    (h₁ : L₁.Admissible Ω₁) (h₂ : L₂.Admissible Ω₂)
    (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂) (hb₁ : Bornology.IsBounded Ω₁)
    (hb₂ : Bornology.IsBounded Ω₂)
    (hS₁ : IsOpen S₁) (hS₂ : IsOpen S₂)
    (hS₁Ω : S₁ ⊆ Ω₁) (hS₂Ω : S₂ ⊆ Ω₂) (hO₁Ω : O₁ ⊆ Ω₁) (hO₂Ω : O₂ ⊆ Ω₂)
    (σ₁ σ₂ : ℝ) (hσ₁ : σ₁ ∈ Ioo (0 : ℝ) 1) (hσ₂ : σ₂ ∈ Ioo (0 : ℝ) 1) (hσ : 1 < σ₁ + σ₂)
    {C₁ : ℝ}
    (hI₁ : ∀ w, L2Sol L₁.appT Ω₁ w →
      (eLpNorm w 2 (volume.restrict O₁)).toReal ≤
        C₁ * (eLpNorm w 2 (volume.restrict S₁)).toReal ^ σ₁ *
          (eLpNorm w 2 (volume.restrict Ω₁)).toReal ^ (1 - σ₁))
    {C₂ : ℝ}
    (hI₂ : ∀ w, L2Sol L₂.app Ω₂ w →
      (eLpNorm w 2 (volume.restrict O₂)).toReal ≤
        C₂ * (eLpNorm w 2 (volume.restrict S₂)).toReal ^ σ₂ *
          (eLpNorm w 2 (volume.restrict Ω₂)).toReal ^ (1 - σ₂)) :
    let Kc := ENNReal.ofReal C₁ ^ (2 : ℝ) * ENNReal.ofReal C₂ ^ (2 : ℝ)
    let C := 1 + 3 * Real.sqrt Kc.toReal / (1 - (1 / 2 : ℝ) ^ (σ₁ + σ₂ - 1))
    ∀ F : P n → ℂ, ∀ M : ℝ, 0 ≤ M →
      WeakJoint L₁.appT L₂.app ((Ω₁ ×ˢ S₂) ∪ (S₁ ×ˢ Ω₂)) F →
      eLpNorm F 2 (volume.restrict ((Ω₁ ×ˢ S₂) ∪ (S₁ ×ˢ Ω₂))) ≤ ENNReal.ofReal M →
      ∃ F' : P n → ℂ, WeakJoint L₁.appT L₂.app (O₁ ×ˢ O₂) F' ∧
        eLpNorm F' 2 (volume.restrict (O₁ ×ˢ O₂)) ≤ ENNReal.ofReal (C * M) ∧
        F' =ᵐ[volume.restrict ((O₁ ×ˢ O₂) ∩ ((Ω₁ ×ˢ S₂) ∪ (S₁ ×ˢ Ω₂)))] F := by
  -- operator facts and finiteness
  have g1 := goodX_appT h₁ hΩ₁
  have g1o := goodOp_appT h₁ hΩ₁
  have g2 := goodY_app h₂ hΩ₂
  have g2o := goodOp_app h₂ hΩ₂
  have hf₁ : volume Ω₁ ≠ ⊤ := hb₁.measure_lt_top.ne
  have hf₂ : volume Ω₂ ≠ ⊤ := hb₂.measure_lt_top.ne
  have hS₁f : volume S₁ ≠ ⊤ := ne_top_of_le_ne_top hf₁ (measure_mono hS₁Ω)
  have hS₂f : volume S₂ ≠ ⊤ := ne_top_of_le_ne_top hf₂ (measure_mono hS₂Ω)
  have hO₁f : volume O₁ ≠ ⊤ := ne_top_of_le_ne_top hf₁ (measure_mono hO₁Ω)
  have hO₂f : volume O₂ ≠ ⊤ := ne_top_of_le_ne_top hf₂ (measure_mono hO₂Ω)
  let Kx := ENNReal.ofReal C₁ ^ (2 : ℝ)
  let Ky := ENNReal.ofReal C₂ ^ (2 : ℝ)
  let Kc := Kx * Ky
  have hfin (C : ℝ) : ENNReal.ofReal C ^ (2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  have hKx : Kx ≠ ⊤ := hfin C₁
  have hKy : Ky ≠ ⊤ := hfin C₂
  have hKc : Kc ≠ ⊤ := ENNReal.mul_ne_top hKx hKy
  have hchain :=
    rect_chain_with_bounds hσ₁.1 hσ₁.2 hσ₂.1 hσ₂.2 hI₁ hI₂ hS₁Ω hS₂Ω hO₁Ω hO₂Ω
  have hix := rect_interp_x_with_bound hσ₁.1 hσ₁.2 hI₁ hS₁Ω hO₁Ω
  have hiy := rect_interp_y_with_bound hσ₂.1 hσ₂.2 hI₂ hS₂Ω hO₂Ω
  set s := σ₁ + σ₂ - 1 with hs_def
  have hs : 0 < s := by rw [hs_def]; linarith
  set r : ℝ := (1 / 2 : ℝ) ^ s with hr_def
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hs
  set κ : ℝ := Real.sqrt Kc.toReal
  dsimp only []
  intro F M hM hW hFM
  set X : Set (P n) := (Ω₁ ×ˢ S₂) ∪ (S₁ ×ˢ Ω₂) with hX_def
  have hXA : X ⊆ Ω₁ ×ˢ Ω₂ := union_subset (prod_mono le_rfl hS₂Ω) (prod_mono hS₁Ω le_rfl)
  have hFX : MemLp F 2 (volume.restrict X) :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr (hFM.trans_lt ENNReal.ofReal_lt_top)
  -- a globally measurable representative of the data
  set F₀ := hFX.aestronglyMeasurable.mk F
  have hF₀s : StronglyMeasurable F₀ := hFX.aestronglyMeasurable.stronglyMeasurable_mk
  have hFF₀ : F =ᵐ[volume.restrict X] F₀ := hFX.aestronglyMeasurable.ae_eq_mk
  have hW₀ := weakJoint_congr g1 g2 hXA hW hFF₀
  have hF₀X : MemLp F₀ 2 (volume.restrict X) := hFX.ae_eq hFF₀
  have hF₀M : eLpNorm F₀ 2 (volume.restrict X) ≤ ENNReal.ofReal M := by
    rwa [← eLpNorm_congr_ae hFF₀]
  have hX1 : S₁ ×ˢ Ω₂ ⊆ X := subset_union_right
  have hX2 : Ω₁ ×ˢ S₂ ⊆ X := subset_union_left
  have hF1 : MemLp F₀ 2 (volume.restrict (S₁ ×ˢ Ω₂)) :=
    hF₀X.mono_measure (Measure.restrict_mono hX1 le_rfl)
  have hF2 : MemLp F₀ 2 (volume.restrict (Ω₁ ×ˢ S₂)) :=
    hF₀X.mono_measure (Measure.restrict_mono hX2 le_rfl)
  have hF1M : eLpNorm F₀ 2 (volume.restrict (S₁ ×ˢ Ω₂)) ≤ ENNReal.ofReal M :=
    (eLpNorm_mono_measure _ (Measure.restrict_mono hX1 le_rfl)).trans hF₀M
  have hF2M : eLpNorm F₀ 2 (volume.restrict (Ω₁ ×ˢ S₂)) ≤ ENNReal.ofReal M :=
    (eLpNorm_mono_measure _ (Measure.restrict_mono hX2 le_rfl)).trans hF₀M
  obtain ⟨hFx, hFy⟩ := cross_data g1 g2 g2o hS₁ hS₁f hf₂ hW₀ hF1
  have hFxfib : ∀ᵐ y ∂(volume.restrict S₂), L2Sol L₁.appT Ω₁ (fun x => F₀ (x, y)) :=
    ae_fibre_x g1o hS₂ hf₁ hS₂f hF2 (hFx.tensor g1o)
  -- the regularized minimizers
  set ε : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ k with hε_def
  have hε : ∀ k, 0 < ε k := fun k => by positivity
  have hεs : ∀ k, ε (k + 1) = ε k / 2 := fun k => by simp only [hε_def, pow_succ]; ring
  have hεr : ∀ k, ε k ^ s = r ^ k := fun k => by
    simp only [hε_def, hr_def]; exact (Real.rpow_pow_comm (by norm_num) s k).symm
  choose G hGs hG hGx hGy b1 b2 b3 b4 using fun k =>
    step g1 g1o g2o hΩ₁ hΩ₂ hS₁ hS₂ hf₁ hf₂ hS₁Ω hS₂Ω hF1 hF2 hFx hFy (hε k)
  have c1 : ∀ k, eLpNorm (G k) 2 (volume.restrict (S₁ ×ˢ Ω₂)) ≤ ENNReal.ofReal M :=
    fun k => (b1 k).trans hF1M
  have c2 : ∀ k, eLpNorm (G k) 2 (volume.restrict (Ω₁ ×ˢ Ω₂)) ≤ ENNReal.ofReal (M / ε k) :=
    fun k => eLpNorm_le_div (hε k) ((b2 k).trans hF1M)
  have c3 : ∀ k, eLpNorm (G k - F₀) 2 (volume.restrict (Ω₁ ×ˢ S₂)) ≤ ENNReal.ofReal M :=
    fun k => (b3 k).trans hF2M
  have c4 : ∀ k, eLpNorm (G k - F₀) 2 (volume.restrict (S₁ ×ˢ S₂)) ≤
      ENNReal.ofReal (ε k * M) := fun k => (b4 k).trans (by
        rw [ENNReal.ofReal_mul (hε k).le]; gcongr)
  have hGm : ∀ k, AEStronglyMeasurable (G k) volume := fun k => (hGs k).aestronglyMeasurable
  have hF₀m : AEStronglyMeasurable F₀ volume := hF₀s.aestronglyMeasurable
  have rect_eq : ∀ D : P n → ℂ, AEStronglyMeasurable D volume → ∀ A B : Set (E n),
      rect D A B = eLpNorm D 2 (volume.restrict (A ×ˢ B)) ^ (2 : ℝ) :=
    fun D hD A B => (eLpNorm_rpow_two _ hD.restrict).symm
  -- the geometric decay of the differences on `O₁ × O₂`
  have hstepO : ∀ k, eLpNorm (G k - G (k + 1)) 2 (volume.restrict (O₁ ×ˢ O₂)) ≤
      ENNReal.ofReal (3 * κ * M * r ^ k) := by
    intro k
    set D := G k - G (k + 1) with hD_def
    have hD : AEStronglyMeasurable D volume := (hGm k).sub (hGm (k + 1))
    have fx : ∀ᵐ y ∂(volume.restrict Ω₂), L2Sol L₁.appT Ω₁ (fun x => D (x, y)) := by
      filter_upwards [hGx k, hGx (k + 1)] with y h1 h2
      exact L2Sol.sub h1 h2 g1o hf₁
    have fy : ∀ᵐ x ∂(volume.restrict Ω₁), L2Sol L₂.app Ω₂ (fun y => D (x, y)) := by
      filter_upwards [hGy k, hGy (k + 1)] with x h1 h2
      exact L2Sol.sub h1 h2 g2o hf₂
    have eD : D = (G k - F₀) - (G (k + 1) - F₀) := by funext p; simp [hD_def]
    have eSS : eLpNorm D 2 (volume.restrict (S₁ ×ˢ S₂)) ≤ ENNReal.ofReal (3 / 2 * ε k * M) := by
      rw [eD]
      refine (eLpNorm_sub_le one_le_two).trans ((add_le_add (c4 k) (c4 (k + 1))).trans
        (le_of_eq ?_))
      rw [← ENNReal.ofReal_add (by have := hε k; positivity) (by have := hε (k + 1); positivity),
        hεs k]
      congr 1; ring
    have eSΩ : eLpNorm D 2 (volume.restrict (S₁ ×ˢ Ω₂)) ≤ ENNReal.ofReal (2 * M) := by
      refine (eLpNorm_sub_le one_le_two).trans ((add_le_add (c1 k) (c1 (k + 1))).trans
        (le_of_eq ?_))
      rw [← ENNReal.ofReal_add hM hM]; congr 1; ring
    have eΩS : eLpNorm D 2 (volume.restrict (Ω₁ ×ˢ S₂)) ≤ ENNReal.ofReal (2 * M) := by
      rw [eD]
      refine (eLpNorm_sub_le one_le_two).trans ((add_le_add (c3 k) (c3 (k + 1))).trans
        (le_of_eq ?_))
      rw [← ENNReal.ofReal_add hM hM]; congr 1; ring
    have eΩΩ : eLpNorm D 2 (volume.restrict (Ω₁ ×ˢ Ω₂)) ≤ ENNReal.ofReal (3 * M / ε k) := by
      refine (eLpNorm_sub_le one_le_two).trans ((add_le_add (c2 k) (c2 (k + 1))).trans
        (le_of_eq ?_))
      have := hε k
      rw [← ENNReal.ofReal_add (by positivity) (by have := hε (k + 1); positivity), hεs k]
      congr 1; field_simp; ring
    have hεk := hε k
    have hq : ∀ {a : ℝ≥0∞} {Y : ℝ}, 0 ≤ Y → a ≤ ENNReal.ofReal Y → Y ^ 2 ≤ 9 * M ^ 2 →
        a ^ (2 : ℝ) ≤ ENNReal.ofReal (9 * M ^ 2) := fun hY ha hY2 =>
      (sq_le_ofReal hY ha).trans (ENNReal.ofReal_le_ofReal hY2)
    have hch := hchain D hD fx fy (ENNReal.ofReal (ε k ^ 2)) (ENNReal.ofReal (9 * M ^ 2))
      (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      (by
        rw [rect_eq D hD]
        refine (sq_le_ofReal (by positivity) eSS).trans ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [mul_nonneg (sq_nonneg (ε k)) (sq_nonneg M)])
      (by rw [rect_eq D hD]; exact hq (by positivity) eSΩ (by nlinarith))
      (by rw [rect_eq D hD]; exact hq (by positivity) eΩS (by nlinarith))
      (by
        rw [rect_eq D hD]
        refine (sq_le_ofReal (by positivity) eΩΩ).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp; ring)
    rw [rect_eq D hD] at hch
    have := chain_num hKc hεk hM hs.le hch
    rwa [hεr k] at this
  -- the limit
  have hOΩ : O₁ ×ˢ O₂ ⊆ Ω₁ ×ˢ Ω₂ := prod_mono hO₁Ω hO₂Ω
  have hGO : ∀ k, MemLp (G k) 2 (volume.restrict (O₁ ×ˢ O₂)) :=
    fun k => (hG k).mono_measure (Measure.restrict_mono hOΩ le_rfl)
  obtain ⟨F', hF'O, hconv⟩ :=
    geom_limit G hGO (B := 3 * κ * M) (by positivity) hr0 hr1 hstepO
  set δ : ℕ → ℝ := fun k => 3 * κ * M * r ^ k / (1 - r) with hδ_def
  have hr1' : 0 < 1 - r := by linarith
  have hδ0 : ∀ k, 0 ≤ δ k := fun k => by positivity
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (3 * κ * M)).div_const
      (1 - r)
    simpa using this
  have hεt : Tendsto ε atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    (by norm_num)
  have hrate : ∀ {σ γ K' : ℝ}, 0 < σ → Tendsto (fun k => δ k + K' * ((ε k * M) ^ σ * γ ^ (1 - σ)))
      atTop (𝓝 0) := fun {σ γ K'} hσ0 => by
    have h1 : Tendsto (fun k => (ε k * M) ^ σ) atTop (𝓝 0) := by
      have := (hεt.mul_const M).rpow_const (p := σ) (Or.inr hσ0.le)
      simpa [Real.zero_rpow hσ0.ne'] using this
    have := hδ.add ((h1.mul_const (γ ^ (1 - σ))).const_mul K')
    simpa using this
  have hφO : ∀ φ, TestOn (O₁ ×ˢ O₂) φ → TestOn (Ω₁ ×ˢ Ω₂) φ :=
    fun φ hφ => ⟨hφ.1, hφ.2.1, hφ.2.2.trans hOΩ⟩
  have hOfin := finite_rect hO₁f hO₂f
  refine ⟨F', ⟨fun K hK _ => hF'O.mono_measure (Measure.restrict_mono hK le_rfl),
    fun φ hφ => ⟨?_, ?_⟩⟩, ?_, ?_⟩
  · -- the `x`-equation passes to the limit
    rw [integral_inX_eq g1 (prod_mono hO₁Ω (subset_univ _)) hφ]
    obtain ⟨hm, ⟨C, hC⟩, -⟩ := g1 φ hφ.1 hφ.2.1 (hφ.2.2.trans (prod_mono hO₁Ω (subset_univ _)))
    refine integral_limit_eq_zero hGO hF'O (MemLp.of_bound hm.restrict C (ae_restrict_of_ae hC))
      hδ hδ0 hconv fun k => ?_
    rw [← integral_inX_eq g1 (prod_mono hO₁Ω (subset_univ _)) hφ,
      integral_inX_eq g1 (prod_mono le_rfl (subset_univ _)) (hφO φ hφ)]
    exact prod_of_fibre_x g1 hf₁ hf₂ (hG k) (hGx k) (hφO φ hφ)
  · -- the `y`-equation passes to the limit
    rw [integral_inY_eq g2 (prod_mono (subset_univ _) hO₂Ω) hφ]
    obtain ⟨hm, ⟨C, hC⟩, -⟩ := g2 φ hφ.1 hφ.2.1 (hφ.2.2.trans (prod_mono (subset_univ _) hO₂Ω))
    refine integral_limit_eq_zero hGO hF'O (MemLp.of_bound hm.restrict C (ae_restrict_of_ae hC))
      hδ hδ0 hconv fun k => ?_
    rw [← integral_inY_eq g2 (prod_mono (subset_univ _) hO₂Ω) hφ,
      integral_inY_eq g2 (prod_mono (subset_univ _) le_rfl) (hφO φ hφ)]
    exact prod_of_fibre_y g2 hf₁ hf₂ (hG k) (hGy k) (hφO φ hφ)
  · -- the norm bound
    have e : F' = G 0 - (G 0 - F') := by funext p; simp
    rw [e]
    refine (eLpNorm_sub_le one_le_two).trans ?_
    have h0 : eLpNorm (G 0) 2 (volume.restrict (O₁ ×ˢ O₂)) ≤ ENNReal.ofReal M := by
      refine (eLpNorm_mono_measure _ (Measure.restrict_mono hOΩ le_rfl)).trans ((c2 0).trans ?_)
      simp [hε_def]
    refine (add_le_add h0 (hconv 0)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add hM (by have := hδ0 0; simpa [hδ_def] using this)]
    change ENNReal.ofReal (M + 3 * κ * M * r ^ 0 / (1 - r)) =
      ENNReal.ofReal ((1 + 3 * κ / (1 - r)) * M)
    congr 1; field_simp
  · -- agreement with the data on the overlap
    have hFF₀' : F =ᵐ[volume.restrict ((O₁ ×ˢ O₂) ∩ X)] F₀ :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right hFF₀
    suffices h : F' =ᵐ[volume.restrict ((O₁ ×ˢ O₂) ∩ X)] F₀ from h.trans hFF₀'.symm
    rw [hX_def, inter_union_distrib_left]
    refine (ae_restrict_union_iff _ _ _).mpr ⟨?_, ?_⟩
    · -- the arm `Ω₁ × S₂`, by interpolation in `x`
      have hY : (O₁ ×ˢ O₂) ∩ (Ω₁ ×ˢ S₂) ⊆ O₁ ×ˢ S₂ := fun p hp => ⟨hp.1.1, hp.2.2⟩
      refine ae_eq_of_approx (G := G) hδ (hrate (K' := Real.sqrt Kx.toReal) (γ := M) hσ₁.1)
        hδ0 (fun k => by have := hδ0 k; have := hε k; positivity)
        (fun k => (eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_left le_rfl)).trans
          (hconv k)) fun k => ?_
      refine (eLpNorm_mono_measure _ (Measure.restrict_mono hY le_rfl)).trans ?_
      have hD : AEStronglyMeasurable (G k - F₀) volume := (hGm k).sub hF₀m
      have fx : ∀ᵐ y ∂(volume.restrict S₂), L2Sol L₁.appT Ω₁ (fun x => (G k - F₀) (x, y)) := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hS₂Ω (hGx k), hFxfib] with y h1 h2
        exact L2Sol.sub h1 h2 g1o hf₁
      have hi := hix _ hD S₂ fx
      rw [rect_eq _ hD, rect_eq _ hD, rect_eq _ hD] at hi
      refine (interp_num hKx hσ₁.1 hσ₁.2 hi (by have := hε k; positivity) hM (c4 k)
        (c3 k)).trans (ENNReal.ofReal_le_ofReal ?_)
      have := hδ0 k
      linarith
    · -- the arm `S₁ × Ω₂`, by interpolation in `y`
      have hY : (O₁ ×ˢ O₂) ∩ (S₁ ×ˢ Ω₂) ⊆ S₁ ×ˢ O₂ := fun p hp => ⟨hp.2.1, hp.1.2⟩
      refine ae_eq_of_approx (G := G) hδ
        (hrate (K' := Real.sqrt Ky.toReal) (γ := 2 * M) hσ₂.1)
        hδ0 (fun k => by have := hδ0 k; have := hε k; positivity)
        (fun k => (eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_left le_rfl)).trans
          (hconv k)) fun k => ?_
      refine (eLpNorm_mono_measure _ (Measure.restrict_mono hY le_rfl)).trans ?_
      have hD : AEStronglyMeasurable (G k - F₀) volume := (hGm k).sub hF₀m
      have fy : ∀ᵐ x ∂(volume.restrict S₁), L2Sol L₂.app Ω₂ (fun y => (G k - F₀) (x, y)) := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hS₁Ω (hGy k), hFy] with x h1 h2
        exact L2Sol.sub h1 h2 g2o hf₂
      have hi := hiy _ hD S₁ fy
      rw [rect_eq _ hD, rect_eq _ hD, rect_eq _ hD] at hi
      have hSΩ : eLpNorm (G k - F₀) 2 (volume.restrict (S₁ ×ˢ Ω₂)) ≤ ENNReal.ofReal (2 * M) := by
        refine (eLpNorm_sub_le one_le_two).trans ((add_le_add (c1 k) hF1M).trans (le_of_eq ?_))
        rw [← ENNReal.ofReal_add hM hM]; congr 1; ring
      refine (interp_num hKy hσ₂.1 hσ₂.2 hi (by have := hε k; positivity) (by positivity) (c4 k)
        hSΩ).trans (ENNReal.ofReal_le_ofReal ?_)
      have := hδ0 k
      linarith

/-- Extension from a cross with its L² norm bound and agreement. -/
theorem crossExtension {L₁ L₂ : Op n} (Ω₁ Ω₂ S₁ S₂ O₁ O₂ : Set (E n))
    (h₁ : L₁.Admissible Ω₁) (h₂ : L₂.Admissible Ω₂)
    (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂) (hb₁ : Bornology.IsBounded Ω₁)
    (hb₂ : Bornology.IsBounded Ω₂) (hc₁ : IsConnected Ω₁) (hc₂ : IsConnected Ω₂)
    (hS₁ : IsOpen S₁) (hS₂ : IsOpen S₂) (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂)
    (hS₁Ω : S₁ ⊆ Ω₁) (hS₂Ω : S₂ ⊆ Ω₂) (hO₁Ω : O₁ ⊆ Ω₁) (hO₂Ω : O₂ ⊆ Ω₂)
    (σ₁ σ₂ : ℝ) (hσ₁ : σ₁ ∈ Ioo (0 : ℝ) 1) (hσ₂ : σ₂ ∈ Ioo (0 : ℝ) 1) (hσ : 1 < σ₁ + σ₂)
    (hI₁ : Interp L₁.appT Ω₁ S₁ O₁ σ₁) (hI₂ : Interp L₂.app Ω₂ S₂ O₂ σ₂) :
    ∃ C : ℝ, ∀ F : P n → ℂ, ∀ M : ℝ, 0 ≤ M →
      WeakJoint L₁.appT L₂.app ((Ω₁ ×ˢ S₂) ∪ (S₁ ×ˢ Ω₂)) F →
      eLpNorm F 2 (volume.restrict ((Ω₁ ×ˢ S₂) ∪ (S₁ ×ˢ Ω₂))) ≤ ENNReal.ofReal M →
      ∃ F' : P n → ℂ, WeakJoint L₁.appT L₂.app (O₁ ×ˢ O₂) F' ∧
        eLpNorm F' 2 (volume.restrict (O₁ ×ˢ O₂)) ≤ ENNReal.ofReal (C * M) ∧
        F' =ᵐ[volume.restrict ((O₁ ×ˢ O₂) ∩ ((Ω₁ ×ˢ S₂) ∪ (S₁ ×ˢ Ω₂)))] F := by
  obtain ⟨C₁,hC₁⟩ := hI₁
  obtain ⟨C₂,hC₂⟩ := hI₂
  exact ⟨_, crossExtension_with_bounds Ω₁ Ω₂ S₁ S₂ O₁ O₂ h₁ h₂ hΩ₁ hΩ₂ hb₁ hb₂
    hS₁ hS₂ hS₁Ω hS₂Ω hO₁Ω hO₂Ω σ₁ σ₂ hσ₁ hσ₂ hσ hC₁ hC₂⟩

end LocalCalderon.Thm21
