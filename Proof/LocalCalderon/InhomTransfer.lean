module

public import Proof.LocalCalderon.InhomProduct
import Proof.LocalCalderon.InhomCurry
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Inhom
open MeasureTheory Set Filter LocalCalderon.Thm21.Cross
open scoped ContDiff InnerProductSpace ENNReal

/-- A bounded right inverse on the second factor lifts to a right inverse on the rectangle
and preserves the weak equation on the first factor. -/
theorem solve_product_of_fibre_solver {n : ℕ} {L₁ L₂ : Op n} {A B : Set (E n)}
    (hA : IsOpen A) (hB : IsOpen B) (hAf : volume A ≠ ⊤) (hBf : volume B ≠ ⊤)
    (h₁ : L₁.Admissible A) (h₂ : L₂.Admissible B)
    (R : Lp ℂ 2 (volume.restrict B) →L[ℂ] Lp ℂ 2 (volume.restrict B))
    (hR : ∀ f : Lp ℂ 2 (volume.restrict B), ∀ χ, TestFn B χ →
      (∫ y in B, R f y * L₂.app χ y) = ∫ y in B, f y * χ y)
    {s : P n → ℂ} (hs : MemLp s 2 (volume.restrict (A ×ˢ B)))
    (hsx : ∀ φ, TestOn (A ×ˢ B) φ → ∫ p, s p * inX L₁.appT φ p = 0) :
    ∃ u : P n → ℂ, MemLp u 2 (volume.restrict (A ×ˢ B)) ∧
      ∀ φ, TestOn (A ×ˢ B) φ →
        (∫ p, u p * inX L₁.appT φ p = 0) ∧ (∫ p, u p * inY L₂.app φ p = ∫ p, s p * φ p) := by
  let μ := (volume : Measure (E n)).restrict (s := A)
  let ν := (volume : Measure (E n)).restrict B
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hAf
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hBf
  have := finite_rect hAf hBf
  have hrect : (volume : Measure (P n)).restrict (A ×ˢ B) = μ.prod ν := volume_restrict_rect A B
  have hs' : MemLp s 2 (μ.prod ν) := hrect ▸ hs
  let e := Lp.inhomCurryEquiv ℂ ℂ μ ν (p := 2) (by norm_num)
  let F := e (hs'.toLp s)
  let G := R.compLp F
  let u := e.symm G
  have hF : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, F x y = s (x, y) := by
    have h := Lp.ae_ae_inhomCurryEquiv_symm_apply ℂ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) F
    change ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, F x y = e.symm (e (hs'.toLp s)) (x, y) at h
    rw [LinearIsometryEquiv.symm_apply_apply] at h
    filter_upwards [h, Measure.ae_ae_of_ae_prod hs'.coeFn_toLp] with x hx hx'
    exact Filter.EventuallyEq.trans hx hx'
  have hG : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, G x y = u (x, y) :=
    Lp.ae_ae_inhomCurryEquiv_symm_apply ℂ (by norm_num) G
  have hu : MemLp (⇑u) 2 (volume.restrict (A ×ˢ B)) := by rw [hrect]; exact Lp.memLp u
  have hx := goodX_appT h₁ hA
  have hy := goodY_app h₂ hB
  have hsfib : ∀ᵐ y ∂ν, L2Sol L₁.appT A (fun x => s (x, y)) := by
    refine ae_fibre_x (goodOp_appT h₁ hA) hB hAf hBf hs ?_
    intro ψ χ hψ hχ
    have ht := testOn_tensor hψ hχ
    have he := integral_inX_eq hx (prod_mono le_rfl (subset_univ _)) ht s
    simpa only [inX_tensor (appT_cmul L₁)] using he.symm.trans (hsx _ ht)
  have hufib : ∀ᵐ y ∂ν, L2Sol L₁.appT A (fun x => u (x, y)) := by
    refine ae_fibre_x (goodOp_appT h₁ hA) hB hAf hBf hu ?_
    intro ψ χ hψ hχ
    let a := L₁.appT ψ
    have ha := ((goodOp_appT h₁ hA).meas ψ hψ).restrict (s := A)
    obtain ⟨C, hC⟩ := (goodOp_appT h₁ hA).bdd ψ hψ
    have haC := ae_restrict_of_ae (μ := volume) (s := A) hC
    have hzero : (∫ x, a x • F x ∂μ) = 0 := by
      apply ext_inner_left ℂ
      intro g
      rw [inner_fibre_integral hs' F hF ha haC g, inner_zero_right]
      apply integral_eq_zero_of_ae
      filter_upwards [hsfib] with y hys
      change star (g y) * (∫ x, s (x, y) * a x ∂μ) = 0
      rw [hys.2 ψ hψ.1 hψ.2.1 hψ.2.2, mul_zero]
    have hzeroG : (∫ x, a x • G x ∂μ) = 0 := by
      calc
        (∫ x, a x • G x ∂μ) = ∫ x, R (a x • F x) ∂μ := by
          apply integral_congr_ae
          filter_upwards [R.coeFn_compLp F] with x hx
          rw [show G x = R (F x) from hx, map_smul]
        _ = 0 := by
          change (∫ x, R ((a • ⇑F) x) ∂μ) = 0
          rw [R.integral_comp_comm (((Lp.memLp F).integrable (by norm_num)).bdd_smul C ha haC),
            show (∫ x, (a • ⇑F) x ∂μ) = 0 from hzero, map_zero]
    have hχLp : MemLp χ 2 ν := (hχ.1.continuous.memLp_of_hasCompactSupport hχ.2.1).restrict B
    let g := (memLp_conj hχLp).toLp _
    have hpair := inner_fibre_integral (Lp.memLp u) G hG ha haC g
    rw [hzeroG, inner_zero_right] at hpair
    rw [hrect]
    have htest := testOn_tensor hψ hχ
    obtain ⟨hm, ⟨D, hD⟩, -⟩ := hx _ htest.1 htest.2.1
      (htest.2.2.trans (prod_mono le_rfl (subset_univ _)))
    have hi := integrable_mul_bdd hu hm.restrict (ae_restrict_of_ae hD)
    simp only [inX_tensor (appT_cmul L₁)] at hi
    rw [hrect] at hi
    rw [integral_prod_symm _ hi]
    refine Eq.trans ?_ hpair.symm
    refine integral_congr_ae ?_
    filter_upwards [(memLp_conj hχLp).coeFn_toLp] with y hy
    have hgy : star (g y) = χ y := by
      change g y = (starRingEnd ℂ) (χ y) at hy
      rw [hy, starRingEnd_apply, star_star]
    rw [hgy, ← integral_const_mul]
    congr 1; funext x; ring
  refine ⟨u, hu, fun φ hφ => ⟨?_, ?_⟩⟩
  · rw [integral_inX_eq hx (prod_mono le_rfl (subset_univ _)) hφ u]
    exact prod_of_fibre_x hx hAf hBf hu hufib hφ
  · have hsrhs : (∫ p in A ×ˢ B, s p * φ p) = ∫ p, s p * φ p :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp =>
        mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (fun h => hp (hφ.2.2 h))))
    rw [integral_inY_eq hy (prod_mono (subset_univ _) le_rfl) hφ u, ← hsrhs]
    obtain ⟨hm, ⟨M, hM⟩, -⟩ := hy φ hφ.1 hφ.2.1
      (hφ.2.2.trans (prod_mono (subset_univ _) le_rfl))
    have hi := integrable_mul_bdd hu hm.restrict (ae_restrict_of_ae hM)
    have hj := integrable_mul_bdd hs hφ.1.continuous.aestronglyMeasurable.restrict
      (ae_restrict_of_ae (Eventually.of_forall
        (hφ.1.continuous.bounded_above_of_compact_support hφ.2.1).choose_spec))
    rw [hrect] at hi hj ⊢
    rw [integral_prod _ hi, integral_prod _ hj]
    refine integral_congr_ae ?_
    filter_upwards [hG, hF, R.coeFn_compLp F] with x hg hf hr
    have h := hR (F x) (fun y => φ (x, y)) (testFn_slice_y hφ x)
    change G x = R (F x) at hr
    rw [← hr] at h
    exact (integral_congr_ae (hg.mono fun y hy => by rw [← hy]; rfl)).trans
      (h.trans (integral_congr_ae (hf.mono fun y hy => congrArg (fun z => z * φ (x, y)) hy)))

end LocalCalderon.Thm21.Inhom
