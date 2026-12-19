module

public import Proof.LocalCalderon.Thm21CrossSpace
import Mathlib

/-! One regularized minimization step of `crossExtension` (TeX 2489–2512): the minimizer
solves both fibre equations on `Ω₁ × Ω₂`, and is compared with the data on both arms. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Cross
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

variable {n : ℕ}

/-! ### Solutions -/

theorem L2Sol.mul_const {T : (E n → ℂ) → E n → ℂ} {Ω : Set (E n)} {w : E n → ℂ}
    (hw : L2Sol T Ω w) (c : ℂ) : L2Sol T Ω (fun x => w x * c) := by
  refine ⟨hw.1.mul_const c, fun φ h1 h2 h3 => ?_⟩
  have := hw.2 φ h1 h2 h3
  calc ∫ x in Ω, w x * c * T φ x = ∫ x in Ω, c * (w x * T φ x) := by
        congr 1; funext x; ring
    _ = 0 := by rw [integral_const_mul, this, mul_zero]

theorem L2Sol.zero (T : (E n → ℂ) → E n → ℂ) (Ω : Set (E n)) : L2Sol T Ω (fun _ => 0) :=
  ⟨MemLp.zero' , fun φ _ _ _ => by simp⟩

theorem L2Sol.sub {T : (E n → ℂ) → E n → ℂ} {Ω : Set (E n)} {w v : E n → ℂ}
    (hw : L2Sol T Ω w) (hv : L2Sol T Ω v) (hT : GoodOp T Ω) (hΩf : volume Ω ≠ ⊤) : L2Sol T Ω (fun x => w x - v x) := by
  refine ⟨hw.1.sub hv.1, fun φ h1 h2 h3 => ?_⟩
  have := isFiniteMeasure_restrict.mpr hΩf
  have hm := hT.memLp ⟨h1, h2, h3⟩ hΩf
  have i1 : Integrable (fun x => w x * T φ x) (volume.restrict Ω) := hw.1.integrable_mul hm
  have i2 : Integrable (fun x => v x * T φ x) (volume.restrict Ω) := hv.1.integrable_mul hm
  simp only [sub_mul]
  rw [integral_sub i1 i2, hw.2 φ h1 h2 h3, hv.2 φ h1 h2 h3, sub_zero]

/-! ### Integrals over fibres -/

theorem memLp_mul_snd {X : Set (P n)} {H : P n → ℂ} (hH : MemLp H 2 (volume.restrict X))
    {g : E n → ℂ} (hg : AEStronglyMeasurable g volume) {C : ℝ}
    (hgC : ∀ᵐ y ∂(volume : Measure (E n)), ‖g y‖ ≤ C) :
    MemLp (fun p => H p * g p.2) 2 (volume.restrict X) := by
  obtain ⟨hm, hb⟩ := bdd_snd hg hgC
  refine hH.of_le_mul (c := C) (hH.aestronglyMeasurable.mul hm.restrict) ((ae_restrict_of_ae hb).mono
    fun p hp => ?_)
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)

theorem memLp_fibre_integral {A B : Set (E n)} (hBf : volume B ≠ ⊤) {h : P n → ℂ}
    (hh : MemLp h 2 (volume.restrict (A ×ˢ B))) :
    MemLp (fun x => ∫ y in B, h (x, y)) 2 (volume.restrict A) := by
  rw [volume_restrict_rect] at hh
  have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hBf
  have hm : AEStronglyMeasurable (fun x => ∫ y in B, h (x, y)) (volume.restrict A) :=
    hh.aestronglyMeasurable.integral_prod_right'
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num)]
  set c : ℝ≥0∞ := volume.restrict B univ
  have hc : c ≠ ⊤ := measure_ne_top _ _
  have hpt : ∀ᵐ x ∂(volume.restrict A), ‖∫ y in B, h (x, y)‖ₑ ^ (2 : ℝ) ≤
      c * en (volume.restrict B) (fun y => h (x, y)) := by
    filter_upwards [hh.aestronglyMeasurable.prodMk_left] with x hx
    have h1 : ‖∫ y in B, h (x, y)‖ₑ ≤ eLpNorm (fun y => h (x, y)) 2 (volume.restrict B) *
        c ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      rw [← eLpNorm_one_eq_lintegral_eNorm]
      · exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) hx
      · exact hx
    have h2 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 2)
    refine h2.trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), eLpNorm_rpow_two _ hx, ← ENNReal.rpow_mul]
    norm_num
    ring
  have hlt : ∫⁻ x in A, c * en (volume.restrict B) (fun y => h (x, y)) < ⊤ := by
    rw [lintegral_const_mul' _ _ hc]
    refine ENNReal.mul_lt_top hc.lt_top ?_
    have e := lintegral_prod _ (hh.aestronglyMeasurable.eNorm.pow_const (2 : ℝ))
    simp only [en] at e ⊢
    rw [← e, ← en, ← eLpNorm_rpow_two _ hh.aestronglyMeasurable]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hh.eLpNorm_ne_top
  have hen : en (volume.restrict A) (fun x => ∫ y in B, h (x, y)) < ⊤ :=
    (lintegral_mono_ae hpt).trans_lt hlt
  rw [← eLpNorm_rpow_two _ hm] at hen
  exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mp hen

/-- Fubini for a factor depending on `x` times a bounded factor depending on `y`. -/
theorem integral_fac {A B : Set (E n)} (hBf : volume B ≠ ⊤) {H : P n → ℂ}
    (hH : MemLp H 2 (volume.restrict (A ×ˢ B))) {a g : E n → ℂ}
    (ha : MemLp a 2 (volume.restrict A)) (hg : AEStronglyMeasurable g volume) {C : ℝ}
    (hgC : ∀ᵐ y ∂(volume : Measure (E n)), ‖g y‖ ≤ C) :
    Integrable (fun p => H p * (a p.1 * g p.2)) (volume.restrict (A ×ˢ B)) ∧
      ∫ p in A ×ˢ B, H p * (a p.1 * g p.2) = ∫ x in A, a x * ∫ y in B, H (x, y) * g y := by
  have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hBf
  have hHg := memLp_mul_snd hH hg hgC
  have ha' : MemLp (fun p : P n => a p.1) 2 (volume.restrict (A ×ˢ B)) := by
    rw [volume_restrict_rect]; exact ha.comp_fst _
  have hi : Integrable (fun p => a p.1 * (H p * g p.2)) (volume.restrict (A ×ˢ B)) :=
    ha'.integrable_mul hHg
  have e : (fun p : P n => H p * (a p.1 * g p.2)) = fun p => a p.1 * (H p * g p.2) := by
    funext p; ring
  rw [e]
  refine ⟨hi, ?_⟩
  rw [volume_restrict_rect] at hi ⊢
  rw [integral_prod _ hi]
  congr 1; funext x
  exact integral_const_mul (a x) (fun y => H (x, y) * g y)

theorem memLp_of_testFn {Ω : Set (E n)} {ψ : E n → ℂ} (hψ : TestFn Ω ψ) {A : Set (E n)}
    (hAf : volume A ≠ ⊤) : MemLp ψ 2 (volume.restrict A) := by
  have := isFiniteMeasure_restrict.mpr hAf
  obtain ⟨C, hC⟩ := hψ.1.continuous.bounded_above_of_compact_support hψ.2.1
  exact MemLp.of_bound hψ.1.continuous.aestronglyMeasurable C (Eventually.of_forall hC)

theorem XEq.tensor {T : (E n → ℂ) → E n → ℂ} {A B : Set (E n)} (hT : GoodOp T A) {G : P n → ℂ}
    (hG : XEq T A B G) (ψ χ : E n → ℂ) (hψ : TestFn A ψ) (hχ : TestFn B χ) :
    ∫ p in A ×ˢ B, G p * (χ p.2 * T ψ p.1) = 0 := by
  rw [← hG _ (testOn_tensor hψ hχ)]
  congr 1; funext p; rw [inX_tensor hT.cmul]

/-! ### The `y`-equation of the minimizer -/

theorem yEq {T₁ T₂ : (E n → ℂ) → E n → ℂ} {A B S₁ : Set (E n)} (hT₁ : GoodX T₁ A)
    (hT₁o : GoodOp T₁ A) (hT₂ : GoodOp T₂ B) (hA : IsOpen A) (hB : IsOpen B)
    (hAf : volume A ≠ ⊤) (hBf : volume B ≠ ⊤) (hS₁ : S₁ ⊆ A) {ε : ℝ} (hε : 0 < ε)
    {F G : P n → ℂ} (hG : MemLp G 2 (volume.restrict (A ×ˢ B))) (hGx : XEq T₁ A B G)
    (hEL : EL T₁ A B S₁ ε F G) (hF : MemLp F 2 (volume.restrict (S₁ ×ˢ B)))
    (hFy : ∀ᵐ x ∂(volume.restrict S₁), L2Sol T₂ B (fun y => F (x, y))) :
    ∀ᵐ x ∂(volume.restrict A), L2Sol T₂ B (fun y => G (x, y)) := by
  refine ae_fibre_y hT₂ hA hAf hBf hG fun ψ χ hψ hχ => ?_
  have hgm := hT₂.meas χ hχ
  obtain ⟨Cg, hgC⟩ := hT₂.bdd χ hχ
  set g := T₂ χ
  set w : E n → ℂ := fun x => ∫ y in B, G (x, y) * g y
  have hw : MemLp w 2 (volume.restrict A) := memLp_fibre_integral hBf (memLp_mul_snd hG hgm hgC)
  have hGfib : ∀ᵐ y ∂(volume.restrict B), L2Sol T₁ A (fun x => G (x, y)) :=
    ae_fibre_x hT₁o hB hAf hBf hG (hGx.tensor hT₁o)
  -- `w` solves the `x`-equation
  have hwsol : L2Sol T₁ A w := by
    refine ⟨hw, fun ψ' h1 h2 h3 => ?_⟩
    have hψ' : TestFn A ψ' := ⟨h1, h2, h3⟩
    obtain ⟨hi, he⟩ := integral_fac hBf hG (hT₁o.memLp hψ' hAf) hgm hgC
    have e1 : ∫ x in A, w x * T₁ ψ' x = ∫ x in A, T₁ ψ' x * w x := by
      congr 1; funext x; ring
    rw [e1, ← he, volume_restrict_rect]
    rw [volume_restrict_rect] at hi
    rw [integral_prod_symm _ hi]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hGfib] with y hy
    have e2 : (fun x => G (x, y) * (T₁ ψ' (x, y).1 * g (x, y).2)) =
        fun x => g y * (G (x, y) * T₁ ψ' x) := by funext x; simp only; ring
    rw [e2, integral_const_mul, hy.2 ψ' h1 h2 h3, mul_zero, Pi.zero_apply]
  -- the test function `v = w ⊗ conj g`
  set v : P n → ℂ := fun p => w p.1 * conj (g p.2)
  have hv : MemLp v 2 (volume.restrict (A ×ˢ B)) := by
    have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hBf
    have hw' : MemLp (fun p : P n => w p.1) 2 (volume.restrict (A ×ˢ B)) := by
      rw [volume_restrict_rect]; exact hw.comp_fst _
    have hc := memLp_mul_snd hw' (Complex.continuous_conj.comp_aestronglyMeasurable hgm)
      (C := Cg) (hgC.mono fun y hy => by simpa using hy)
    exact hc
  have hvx : XEq T₁ A B v := fun φ hφ =>
    prod_of_fibre_x hT₁ hAf hBf hv (Eventually.of_forall fun y =>
      show L2Sol T₁ A (fun x => w x * conj (g y)) from L2Sol.mul_const hwsol _) hφ
  have h0 := hEL v hv hvx
  have hcv : ∀ p : P n, conj (v p) = conj (w p.1) * g p.2 := fun p => by
    simp only [v, map_mul, Complex.conj_conj]
  simp only [hcv] at h0
  have hwS : MemLp (fun x => conj (w x)) 2 (volume.restrict S₁) :=
    memLp_conj (hw.mono_measure (Measure.restrict_mono hS₁ le_rfl))
  have hGS : MemLp G 2 (volume.restrict (S₁ ×ˢ B)) :=
    hG.mono_measure (Measure.restrict_mono (prod_mono hS₁ le_rfl) le_rfl)
  obtain ⟨iGS, eGS⟩ := integral_fac hBf hGS hwS hgm hgC
  obtain ⟨iFS, eFS⟩ := integral_fac hBf hF hwS hgm hgC
  obtain ⟨-, eGA⟩ := integral_fac hBf hG (memLp_conj hw) hgm hgC
  have eF0 : ∫ x in S₁, conj (w x) * ∫ y in B, F (x, y) * g y = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hFy] with x hx
    rw [hx.2 χ hχ.1 hχ.2.1 hχ.2.2, mul_zero, Pi.zero_apply]
  have hsq : ∀ x, conj (w x) * w x = ((‖w x‖ ^ 2 : ℝ) : ℂ) := fun x => by
    rw [Complex.conj_mul']; push_cast; ring
  have e1 : ∫ p in S₁ ×ˢ B, (G p - F p) * (conj (w p.1) * g p.2) =
      ((∫ x in S₁, ‖w x‖ ^ 2 : ℝ) : ℂ) := by
    simp only [sub_mul]
    rw [integral_sub iGS iFS, eGS, eFS, eF0, sub_zero]
    simp only [w] at hsq ⊢
    simp only [hsq]
    exact integral_complex_ofReal
  have e2 : ∫ p in A ×ˢ B, G p * (conj (w p.1) * g p.2) = ((∫ x in A, ‖w x‖ ^ 2 : ℝ) : ℂ) := by
    rw [eGA]
    simp only [w] at hsq ⊢
    simp only [hsq]
    exact integral_complex_ofReal
  rw [e1, e2] at h0
  have h0re := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.zero_re] at h0re
  have hpos1 : 0 ≤ ∫ x in S₁, ‖w x‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
  have hpos2 : 0 ≤ ∫ x in A, ‖w x‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
  have hz : ∫ x in A, ‖w x‖ ^ 2 = 0 := by
    have : 0 < ε ^ 2 := by positivity
    nlinarith
  have hint : Integrable (fun x => ‖w x‖ ^ 2) (volume.restrict A) :=
    (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).mp hw
  have hw0 := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hint).mp hz
  obtain ⟨-, eψ⟩ := integral_fac hBf hG (memLp_of_testFn hψ hAf) hgm hgC
  rw [eψ]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hw0] with x hx
  have : w x = 0 := by simpa using hx
  simp only [w] at this
  simp only [this, mul_zero, Pi.zero_apply]

/-! ### Restriction to `A × B'` -/

theorem XEq.mono {T : (E n → ℂ) → E n → ℂ} {A B B' : Set (E n)} (hT : GoodX T A)
    (hB : B' ⊆ B) {G : P n → ℂ} (hG : XEq T A B G) : XEq T A B' G := fun φ hφ => by
  have hφ' : TestOn (A ×ˢ B) φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans (prod_mono le_rfl hB)⟩
  rw [← integral_inX_eq hT (prod_mono le_rfl (subset_univ _)) hφ,
    integral_inX_eq hT (prod_mono le_rfl (subset_univ _)) hφ', hG φ hφ']

theorem rect_inter {A B B' : Set (E n)} (hB : B' ⊆ B) :
    (univ ×ˢ B') ∩ (A ×ˢ B) = A ×ˢ B' := by
  rw [prod_inter_prod, univ_inter, inter_eq_left.mpr hB]

theorem EL.restrict {T : (E n → ℂ) → E n → ℂ} {A B B' S₁ : Set (E n)} (hT : GoodX T A)
    (hTo : GoodOp T A) (hB' : IsOpen B') (hB'B : B' ⊆ B) (hAf : volume A ≠ ⊤)
    (hBf : volume B ≠ ⊤) {ε : ℝ} {F G : P n → ℂ} (hEL : EL T A B S₁ ε F G) :
    EL T A B' S₁ ε F G := by
  intro v hv hvx
  have hB'f : volume B' ≠ ⊤ := ne_top_of_le_ne_top hBf (measure_mono hB'B)
  have hm : MeasurableSet (univ ×ˢ B' : Set (P n)) := MeasurableSet.univ.prod hB'.measurableSet
  set v' := (univ ×ˢ B').indicator v
  have hv' : MemLp v' 2 (volume.restrict (A ×ˢ B)) := by
    rw [memLp_indicator_iff_restrict hm.nullMeasurableSet, Measure.restrict_restrict hm, rect_inter hB'B]
    exact hv
  have hfib := ae_fibre_x hTo hB' hAf hB'f hv (hvx.tensor hTo)
  have hfib' : ∀ᵐ y ∂(volume.restrict B), L2Sol T A (fun x => v' (x, y)) := by
    have := (ae_restrict_iff' hB'.measurableSet).mp hfib
    filter_upwards [ae_restrict_of_ae this] with y hy
    by_cases h : y ∈ B'
    · have e : (fun x => v' (x, y)) = fun x => v (x, y) := by
        funext x; simp [v', indicator_of_mem (show (x, y) ∈ (univ ×ˢ B' : Set (P n)) from ⟨trivial, h⟩)]
      rw [e]; exact hy h
    · have e : (fun x => v' (x, y)) = fun _ => 0 := by
        funext x; simp [v', indicator_of_notMem (show (x, y) ∉ (univ ×ˢ B' : Set (P n)) from fun h' => h h'.2)]
      rw [e]; exact L2Sol.zero T A
  have hv'x : XEq T A B v' := fun φ hφ => prod_of_fibre_x hT hAf hBf hv' hfib' hφ
  have h := hEL v' hv' hv'x
  have c1 : (fun p => (G p - F p) * conj (v' p)) =
      (univ ×ˢ B').indicator (fun p => (G p - F p) * conj (v p)) := by
    funext p; by_cases hp : p ∈ (univ ×ˢ B' : Set (P n)) <;> simp [v', hp]
  have c2 : (fun p => G p * conj (v' p)) = (univ ×ˢ B').indicator (fun p => G p * conj (v p)) := by
    funext p; by_cases hp : p ∈ (univ ×ˢ B' : Set (P n)) <;> simp [v', hp]
  rw [c1, c2, integral_indicator hm, integral_indicator hm, Measure.restrict_restrict hm,
    Measure.restrict_restrict hm, rect_inter hB'B, rect_inter hB'B] at h
  exact h

/-! ### The step -/

theorem step {T₁ T₂ : (E n → ℂ) → E n → ℂ} {A B S₁ S₂ : Set (E n)} (hT₁ : GoodX T₁ A)
    (hT₁o : GoodOp T₁ A) (hT₂ : GoodOp T₂ B) (hA : IsOpen A) (hB : IsOpen B)
    (hS₁ : IsOpen S₁) (hS₂ : IsOpen S₂) (hAf : volume A ≠ ⊤) (hBf : volume B ≠ ⊤)
    (hS₁A : S₁ ⊆ A) (hS₂B : S₂ ⊆ B) {F : P n → ℂ}
    (hF1 : MemLp F 2 (volume.restrict (S₁ ×ˢ B))) (hF2 : MemLp F 2 (volume.restrict (A ×ˢ S₂)))
    (hFx : XEq T₁ A S₂ F) (hFy : ∀ᵐ x ∂(volume.restrict S₁), L2Sol T₂ B (fun y => F (x, y)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ G : P n → ℂ, StronglyMeasurable G ∧ MemLp G 2 (volume.restrict (A ×ˢ B)) ∧
      (∀ᵐ y ∂(volume.restrict B), L2Sol T₁ A (fun x => G (x, y))) ∧
      (∀ᵐ x ∂(volume.restrict A), L2Sol T₂ B (fun y => G (x, y))) ∧
      eLpNorm G 2 (volume.restrict (S₁ ×ˢ B)) ≤ eLpNorm F 2 (volume.restrict (S₁ ×ˢ B)) ∧
      ENNReal.ofReal ε * eLpNorm G 2 (volume.restrict (A ×ˢ B)) ≤
        eLpNorm F 2 (volume.restrict (S₁ ×ˢ B)) ∧
      eLpNorm (G - F) 2 (volume.restrict (A ×ˢ S₂)) ≤ eLpNorm F 2 (volume.restrict (A ×ˢ S₂)) ∧
      eLpNorm (G - F) 2 (volume.restrict (S₁ ×ˢ S₂)) ≤
        ENNReal.ofReal ε * eLpNorm F 2 (volume.restrict (A ×ˢ S₂)) := by
  obtain ⟨G, hGs, hG, hGx, hEL, b1, b2⟩ :=
    exists_reg hT₁ hAf hBf hS₁.measurableSet hB.measurableSet hS₁A hε hF1
  have hS₂f : volume S₂ ≠ ⊤ := ne_top_of_le_ne_top hBf (measure_mono hS₂B)
  have hG2 : MemLp G 2 (volume.restrict (A ×ˢ S₂)) :=
    hG.mono_measure (Measure.restrict_mono (prod_mono le_rfl hS₂B) le_rfl)
  obtain ⟨c1, c2⟩ := compare_reg hT₁ hAf hS₂f hS₁.measurableSet hS₂.measurableSet hS₁A hε hG2
    (hGx.mono hT₁ hS₂B) hF2 hFx (hEL.restrict hT₁ hT₁o hS₂ hS₂B hAf hBf)
  exact ⟨G, hGs, hG, ae_fibre_x hT₁o hB hAf hBf hG (hGx.tensor hT₁o),
    yEq hT₁ hT₁o hT₂ hA hB hAf hBf hS₁A hε hG hGx hEL hF1 hFy, b1, b2, c1, c2⟩

end LocalCalderon.Thm21.Cross
