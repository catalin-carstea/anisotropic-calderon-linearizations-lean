module
public import Proof.LocalCalderon.ENodeDefs
import Proof.LocalCalderon.CollarBG
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.E5
open LocalCalderon.Thm21 LocalCalderon.Thm21.Geom Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal
variable {n : ℕ}

theorem norm_slice_iter {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {b : P n → F} {U : Set (P n)} (hU : IsOpen U) (hb : ContDiffOn ℝ ∞ b U)
    {x y : E n} (hxy : (x,y) ∈ U) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun z => b (x,z)) y‖ ≤ ‖iteratedFDeriv ℝ k b (x,y)‖ := by
  let i := ContinuousLinearMap.inr ℝ (E n) (E n)
  let c : P n := (x,0)
  let U' := (c + ·) ⁻¹' U
  have hop : IsOpen U' := hU.preimage (continuous_const.add continuous_id)
  have hpre : IsOpen (i ⁻¹' U') := hop.preimage i.continuous
  have hi : i y ∈ U' := by simpa [U', c, i] using hxy
  have hcd : ContDiffOn ℝ ∞ (fun p => b (c + p)) U' :=
    hb.comp ((contDiff_const.add contDiff_id).contDiffOn) (mapsTo_preimage _ _)
  have h := i.iteratedFDerivWithin_comp_right hcd hop.uniqueDiffOn hpre.uniqueDiffOn hi
    (i := k) (by simp)
  rw [iteratedFDerivWithin_of_isOpen _ hpre hi, iteratedFDerivWithin_of_isOpen _ hop hi] at h
  have hleft : (fun z => b (x,z)) = (fun p => b (c + p)) ∘ i := by
    funext z
    simp [c, i]
  rw [hleft, h, iteratedFDeriv_comp_add_left]
  have hpt : c + i y = (x,y) := by simp [c, i]
  rw [hpt]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hi' : ‖i‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ (E n) (E n)
  exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hi'))

theorem cut_slice_bounds (C : Collar n) (θ₀ : ℝ → ℝ) (m : ℕ) (s : ℝ) (hs : 0 < s)
    (hcut : ContDiffOn ℝ ∞ (C.cut θ₀ m s) {p : P n | p.2 ∈ interior C.Y})
    (Cj : ℕ → ℝ) (hbd : ∀ k : ℕ, ∀ p : P n, p.2 ∈ interior C.Y →
      ‖iteratedFDeriv ℝ k (C.cut θ₀ m s) p‖ ≤ Cj k * C.r m s p.2 ^ (-(k : ℝ)))
    {x y : E n} (hy : y ∈ interior C.Y) :
    let b := fun z => 1 - (C.cut θ₀ m s (x,z) : ℂ)
    ‖b y‖ ≤ 1 + |Cj 0| ∧
    ‖fderiv ℝ b y‖ ≤ |Cj 1| * (C.r m s y)⁻¹ ∧
    ‖iteratedFDeriv ℝ 2 b y‖ ≤ |Cj 2| * (C.r m s y ^ 2)⁻¹ := by
  let u := fun p : P n => Complex.ofRealCLM (C.cut θ₀ m s p)
  let U := {p : P n | p.2 ∈ interior C.Y}
  have ho : IsOpen U := isOpen_interior.preimage continuous_snd
  have hu : ContDiffOn ℝ ∞ u U := Complex.ofRealCLM.contDiff.comp_contDiffOn hcut
  let v := fun z => u (x,z)
  have hv : ContDiffOn ℝ ∞ v (interior C.Y) :=
    hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hz => hz)
  have hn (k : ℕ) : ‖iteratedFDeriv ℝ k v y‖ ≤ |Cj k| * C.r m s y ^ (-(k : ℝ)) := by
    refine (norm_slice_iter ho hu (x := x) (y := y) hy k).trans ?_
    have h := (Complex.ofRealCLM.norm_iteratedFDeriv_comp_left
      (f := C.cut θ₀ m s) (x := (x,y)) ((hcut.contDiffAt (ho.mem_nhds hy))) (n := k) (by simp))
    refine h.trans ?_
    have hm : ‖Complex.ofRealCLM‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z => by simp)
    calc
      _ ≤ ‖iteratedFDeriv ℝ k (C.cut θ₀ m s) (x,y)‖ :=
        mul_le_of_le_one_left (norm_nonneg _) hm
      _ ≤ Cj k * C.r m s y ^ (-(k : ℝ)) := hbd k (x,y) hy
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (show 0 ≤ _ from
        ((BG.Collar_r_pos C (m := m) hs y).le)) _)
  have h0 := hn 0
  have h1 := hn 1
  have h2 := hn 2
  have hdc : ContDiffAt ℝ 2 v y := (hv.contDiffAt (isOpen_interior.mem_nhds hy)).of_le (by simp)
  change ‖1 - v y‖ ≤ _ ∧ ‖fderiv ℝ ((fun _ => (1 : ℂ)) - v) y‖ ≤ _ ∧
    ‖iteratedFDeriv ℝ 2 ((fun _ => (1 : ℂ)) - v) y‖ ≤ _
  refine ⟨(norm_sub_le _ _).trans ?_, ?_, ?_⟩
  · simpa using add_le_add (le_refl (1 : ℝ)) (by simpa using h0)
  · rw [fderiv_sub (differentiableAt_const _) (hdc.differentiableAt (by norm_num)),
      fderiv_fun_const, zero_sub, norm_neg]
    simpa [norm_iteratedFDeriv_one, Real.rpow_neg ((BG.Collar_r_pos C (m := m) hs y).le)] using h1
  · rw [iteratedFDeriv_sub_apply contDiffAt_const hdc, iteratedFDeriv_succ_const,
      Pi.zero_apply, zero_sub, norm_neg]
    simpa [Real.rpow_neg ((BG.Collar_r_pos C (m := m) hs y).le), Real.rpow_natCast] using h2

end LocalCalderon.Thm21.Geom.E5
