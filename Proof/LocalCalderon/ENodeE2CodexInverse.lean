module

public import Proof.LocalCalderon.ENodeE2CodexAction
import Mathlib

@[expose] public section
noncomputable section

namespace LocalCalderon.Thm21.E2Codex

open Set MeasureTheory Filter
open LocalCalderon.Thm21.E12 LocalCalderon.Thm21.Geom
open scoped ENNReal ContDiff

variable {n : ℕ}

def sourceAction (S : Setting n) (R₁ : P n → ℂ) (φ : E n → ℂ) (x : E n) : ℂ :=
  (∫ y, R₁ (x, y) * S.L₂.app φ y) - S.B φ x

theorem sourceAction_pair (S : Setting n) {θ₀ : ℝ → ℝ} {m : ℕ} {s Cc : ℝ}
    {H R₁ R₂ : P n → ℂ} (hE : S.Errors θ₀ m s Cc H R₁ R₂)
    {Kbd : ℕ → ℝ} {Kc : ℝ} (hstd : S.Std Kbd Kc)
    (hsmall : ∀ y ∈ S.C.Y, 3 * S.C.r m s y < S.C.R)
    {φ : E n → ℂ} (hφ : Cross.TestFn (interior S.C.Y) φ) :
    MemLp (sourceAction S R₁ φ) 2 volume ∧
    ∀ ψ : E n → ℂ, Cross.TestFn (S.C.Ω : Set (E n)) ψ →
      (∫ x, sourceAction S R₁ φ x * ψ x) =
        (∫ p, R₁ p * (ψ p.1 * S.L₂.app φ p.2)) - ∫ x, ψ x * S.B φ x := by
  obtain ⟨c2, c1, c0, hB⟩ := hstd.bform
  let Q := tsupport φ
  let Z := filledBand S.C m s Q
  let a := S.L₂.app φ
  have hQΩ : Q ⊆ S.C.Ω := hφ.2.2.trans (interior_subset.trans S.C.Y_sub_Ω)
  have hφΩ : Cross.TestFn (S.C.Ω : Set (E n)) φ := ⟨hφ.1, hφ.2.1, hQΩ⟩
  have hZc : IsCompact Z := filledBand_compact S.C hsmall hφ.2.1
    (hφ.2.2.trans interior_subset)
  have hZT : Z ⊆ S.C.innerTube := filledBand_subset S.C hsmall hφ.2.2
  have hR0 : ∀ p : P n, p.2 ∈ Q → R₁ p ≠ 0 → p ∈ Z := fun p hp hne =>
    ⟨hp, (hE.1 p hne).2.2.2⟩
  have hR : MemLp R₁ 2 (volume.restrict (univ ×ˢ Q)) :=
    e3_memLp_of_support hZc.measurableSet (hE.2.2.1 Z hZT hZc)
      (fun p hp hne => hR0 p hp.2 hne) (MeasurableSet.univ.prod hφ.2.1.measurableSet)
  rw [Cross.volume_restrict_rect, Measure.restrict_univ] at hR
  have good := Cross.goodOp_app S.adm₂ S.C.Ω.isOpen
  have ha0 : ∀ y ∉ Q, a y = 0 := good.zero φ hφΩ
  have haL : MemLp a 2 (volume.restrict Q) := e3_memLp_cpt good hφΩ hφ.2.1
  have hRφ : MemLp (fun x => ∫ y, R₁ (x, y) * a y) 2 volume := by
    apply (e3_slice_pair hR haL).ae_eq
    exact Eventually.of_forall fun x => setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => by simp [ha0 y hy])
  obtain ⟨hB0, hBL⟩ := e3_Bphi S hB hφ.1 hφ.2.1 hQΩ
  have hBfull : MemLp (S.B φ) 2 volume := by
    apply ((memLp_indicator_iff_restrict hφ.2.1.measurableSet.nullMeasurableSet).2 hBL).ae_eq
    exact ae_of_all _ fun x => by
      change Q.indicator (S.B φ) x = S.B φ x
      by_cases hx : x ∈ Q
      · exact indicator_of_mem hx _
      · rw [indicator_of_notMem hx, hB0 x hx]
  refine ⟨hRφ.sub hBfull, fun ψ hψ => ?_⟩
  obtain ⟨C, hC⟩ := good.bdd φ hφΩ
  have hI : Integrable (fun p => R₁ p * (ψ p.1 * a p.2)) :=
    e3_integrable_prod hφ.2.1 (W := Z) (fun p hp => ⟨mem_univ _, hp.1⟩)
      (hE.2.2.1 Z hZT hZc) (good.meas φ hφΩ) hC
      (fun p hp hne => hR0 p (by by_contra hout; exact hne (ha0 p.2 hout)) hp)
      (by
        rw [Measure.restrict_univ]
        have hm := e3_memLp_contOn hψ.1.continuous.continuousOn hψ.2.1 (subset_univ (tsupport ψ))
        apply ((memLp_indicator_iff_restrict hψ.2.1.measurableSet.nullMeasurableSet).2 hm).ae_eq
        exact ae_of_all _ fun x => by
          by_cases hx : x ∈ tsupport ψ <;> simp [hx, image_eq_zero_of_notMem_tsupport])
  have hIe : ∀ x, (∫ y, R₁ (x, y) * (ψ x * a y)) = (∫ y, R₁ (x, y) * a y) * ψ x := by
    intro x
    rw [← integral_mul_const]
    congr 1
    funext y
    ring
  have hIprod : (∫ p, R₁ p * (ψ p.1 * a p.2)) = ∫ x, (∫ y, R₁ (x, y) * a y) * ψ x :=
    (integral_prod _ hI).trans (congrArg _ (funext hIe))
  have hI' := hI.integral_prod_left.congr (ae_of_all _ hIe)
  have hJ : Integrable (fun x => S.B φ x * ψ x) := by
    obtain ⟨M, hM⟩ := hψ.1.continuous.bounded_above_of_compact_support hψ.2.1
    have hBc : Integrable (Q.indicator (S.B φ)) := (integrable_indicator_iff hφ.2.1.measurableSet).2
      (by
        let : IsFiniteMeasure ((volume : Measure (E n)).restrict Q) :=
          isFiniteMeasure_restrict.2 hφ.2.1.measure_lt_top.ne
        exact hBL.integrable (by norm_num))
    refine (hBc.mul_bdd hψ.1.continuous.aestronglyMeasurable (ae_of_all _ hM)).congr ?_
    exact ae_of_all _ fun x => by
      by_cases hx : x ∈ Q
      · simp [hx]
      · simp [hx, hB0 x hx]
  change (∫ x, ((∫ y, R₁ (x, y) * a y) - S.B φ x) * ψ x) = _
  simp only [sub_mul]
  rw [integral_sub hI' hJ, ← hIprod]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)

/-- Applying the left Green inverse to the second error uses precisely the commutation identity. -/
theorem invert_error_of_commutation (hn : 2 ≤ n) (S : Setting n) {θ₀ : ℝ → ℝ} {m : ℕ} {s Cc : ℝ}
    {H R₁ R₂ : P n → ℂ} (hE : S.Errors θ₀ m s Cc H R₁ R₂)
    {Kbd : ℕ → ℝ} {Kc : ℝ} (hstd : S.Std Kbd Kc)
    (hsmall : ∀ y ∈ S.C.Y, 3 * S.C.r m s y < S.C.R)
    (hcut : ContDiffOn ℝ ∞ (S.C.cut θ₀ m s) {p : P n | p.2 ∈ interior S.C.Y})
    {φ : E n → ℂ} (hφ : Cross.TestFn (interior S.C.Y) φ)
    (hcomm : ∀ ψ : E n → ℂ, Cross.TestFn (S.C.Ω : Set (E n)) ψ →
      S.R2pair θ₀ m s R₂ (fun p => S.L₁.appT ψ p.1 * φ p.2) -
        (∫ p, R₁ p * (ψ p.1 * S.L₂.app φ p.2)) = -∫ x, ψ x * S.B φ x) :
    kernelOp S.C.Ω S.G (sourceAction S R₁ φ) =ᵐ[volume.restrict (S.C.Ω : Set (E n))]
      errorAction S θ₀ m s R₂ φ := by
  obtain ⟨hL, hc, ht⟩ := errorAction_l2 hn S hE hstd hsmall hcut hφ.1 hφ.2.1 hφ.2.2
  obtain ⟨hf, hfp⟩ := sourceAction_pair S hE hstd hsmall hφ
  have hLoc : L2Loc (S.C.Ω : Set (E n)) (sourceAction S R₁ φ) :=
    fun Q _ _ => hf.restrict Q
  have hweak : VeryWeakSol S.L₁ S.C.Ω (errorAction S θ₀ m s R₂ φ) (sourceAction S R₁ φ) := by
    refine ⟨fun Q _ _ => hL.restrict Q, fun ψ hs hcp hsub => ?_⟩
    have hψ : Cross.TestFn (S.C.Ω : Set (E n)) ψ := ⟨hs, hcp, hsub⟩
    rw [errorAction_pair hn S hE hstd hsmall hcut hφ.1 hφ.2.1 hφ.2.2 hψ, hfp ψ hψ]
    linear_combination hcomm ψ hψ
  obtain ⟨D, D2, hH, hjet⟩ := interiorH2 n S.L₁ S.C.Ω S.adm₁ _ _ hLoc hweak
  have heq : kernelOp S.C.Ω S.G (sourceAction S R₁ φ) =
      kernelOp S.C.Ω S.G (S.L₁.jet (errorAction S θ₀ m s R₂ φ) D D2) := by
    funext x
    apply integral_congr_ae
    filter_upwards [hjet] with y hy
    rw [hy]
  rw [heq]
  exact S.green.left_inv _ D D2 hH hc ht

#print axioms sourceAction_pair
#print axioms invert_error_of_commutation

end LocalCalderon.Thm21.E2Codex
