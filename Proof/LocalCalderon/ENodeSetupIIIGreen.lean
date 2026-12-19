module

public import Proof.LocalCalderon.ENodeDefs
public import Proof.LocalCalderon.ENodeC8WeakScale
import Proof.LocalCalderon.Thm21Carleman
import Proof.LocalCalderon.GlobalPatchBasic
import Mathlib

@[expose] public section
noncomputable section

namespace LocalCalderon.Thm21.Geom
open Set TopologicalSpace MeasureTheory Filter
open scoped ContDiff Topology
open C8

variable {n : ℕ}

/-- Transport the compact product estimate for the Green representative to the
second-variable estimate on the rescaled collar. -/
theorem Collar.greenBd_atScale (C : Collar n) {U : Opens (E n)}
    {G : P n → ℂ} (hG : ContDiffOn ℝ 1 G (((U : Set (E n)) ×ˢ U) ∩ offDiag))
    {Q : Set (E n)} {M : ℝ}
    (hb : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y →
      ‖G (x,y)‖ + ‖x-y‖ * ‖fderiv ℝ G (x,y)‖ ≤ M * ‖x-y‖ ^ (2 * alphaN n - n))
    (hQU : Q ⊆ U) (a : E n) {r : ℝ} (hr : 0 < r) (c : ℂ)
    (hmap : ∀ x ∈ C.Ω, GB.affine a r x ∈ Q) :
    C.GreenBd (‖c‖ * M * r ^ (2 * alphaN n - n)) (fun p => c * G (pairAffine a r p)) := by
  let F := GB.affine a r
  have hF : ContDiff ℝ ∞ F := GB.affine_contDiff a r
  have hFinj := (GB.affine_measurableEmbedding a hr.ne').injective
  have hO : IsOpen (((U : Set (E n)) ×ˢ U) ∩ offDiag) :=
    (U.isOpen.prod U.isOpen).inter isClosed_diagonal.isOpen_compl
  have hsep {x y : E n} (hx : x ∈ C.Ω) (hy : y ∈ C.Ω) (hxy : x ≠ y) :
      (F x, F y) ∈ (((U : Set (E n)) ×ˢ U) ∩ offDiag) :=
    ⟨⟨hQU (hmap x hx), hQU (hmap y hy)⟩, fun he => hxy (hFinj he)⟩
  constructor
  · intro x hx y hy hxy
    let J : E n →L[ℝ] P n :=
      (0 : E n →L[ℝ] E n).prod (r • ContinuousLinearMap.id ℝ (E n))
    have hj (v : E n) : J v = (0, r • v) := rfl
    have hJ : ‖J‖ ≤ r := by
      apply J.opNorm_le_bound hr.le
      intro v
      rw [hj, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), norm_smul,
        Real.norm_of_nonneg hr.le]
    have hJs : HasFDerivAt (fun w => (F x, F w)) J y := by
      have h : HasFDerivAt F (r • ContinuousLinearMap.id ℝ (E n)) y :=
        ((hasFDerivAt_id y).const_smul r).add_const a
      exact (hasFDerivAt_const (F x) y).prodMk h
    have hd := ((hG.contDiffAt (hO.mem_nhds (hsep hx hy hxy))).differentiableAt (by norm_num)).hasFDerivAt
    have he := (hd.comp y hJs).const_smul c
    change HasFDerivAt (fun w => c * G (pairAffine a r (x,w)))
      (c • ((fderiv ℝ G (F x,F y)).comp J)) y at he
    refine ⟨he.differentiableAt, ?_⟩
    rw [he.fderiv, norm_smul]
    change ‖c * G (F x,F y)‖ + ‖x-y‖ * (‖c‖ * ‖(fderiv ℝ G (F x,F y)).comp J‖) ≤ _
    have hnrm : ‖F x - F y‖ = r * ‖x-y‖ := by
      rw [show F x - F y = r • (x-y) by simp [F, GB.affine, smul_sub]]
      rw [norm_smul, Real.norm_of_nonneg hr.le]
    have hop : ‖(fderiv ℝ G (F x,F y)).comp J‖ ≤ r * ‖fderiv ℝ G (F x,F y)‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
        rw [mul_comm r]
        exact mul_le_mul_of_nonneg_left hJ (norm_nonneg _))
    calc
      _ ≤ ‖c‖ * (‖G (F x,F y)‖ + ‖F x - F y‖ * ‖fderiv ℝ G (F x,F y)‖) := by
        rw [norm_mul, hnrm]
        calc
          _ ≤ ‖c‖ * ‖G (F x,F y)‖ + ‖x-y‖ * (‖c‖ * (r * ‖fderiv ℝ G (F x,F y)‖)) :=
            add_le_add_right (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hop (norm_nonneg _)) (norm_nonneg _)) _
          _ = _ := by ring
      _ ≤ ‖c‖ * (M * ‖F x-F y‖ ^ (2 * alphaN n - n)) :=
        mul_le_mul_of_nonneg_left (hb _ (hmap x hx) _ (hmap y hy) (hFinj.ne hxy)) (norm_nonneg _)
      _ = _ := by rw [hnrm, Real.mul_rpow hr.le (norm_nonneg _)]; ring
  · intro x hx
    have hargs : ContDiff ℝ 1 (fun w => (F x, F w)) := contDiff_const.prodMk (hF.of_le (by simp))
    refine contDiffOn_const.mul (hG.comp hargs.contDiffOn ?_)
    intro y hy
    exact hsep hx hy.1 (fun h => hy.2 (by simpa using h.symm))

/-- Restrict a Green kernel to a smaller open chart. Compactly supported input
and weak jets extend by zero before applying the original inverse properties. -/
theorem greenKernel_restrict_open {U V : Opens (E n)} (hVU : V ≤ U)
    {L : Op n} {G : P n → ℂ} (hG : GreenKernel L U G) : GreenKernel L V G := by
  have kernel_agree (f : E n → ℂ) (hf : ∀ y ∉ V, f y = 0) :
      kernelOp V G f = kernelOp U G f := by
    funext x
    change (∫ y in (V : Set (E n)), G (x,y) * f y) =
      ∫ y in (U : Set (E n)), G (x,y) * f y
    rw [← integral_indicator V.isOpen.measurableSet, ← integral_indicator U.isOpen.measurableSet]
    congr 1
    funext y
    by_cases h : y ∈ V
    · rw [indicator_of_mem h, indicator_of_mem (hVU h)]
    · by_cases hu : y ∈ U <;> simp [indicator_of_notMem h, hu, hf y h]
  refine ⟨?_, ?_, ?_, fun Q hQ hQc => hG.offDiag_l2 Q
    (hQ.trans (inter_subset_inter (prod_mono hVU hVU) subset_rfl)) hQc⟩
  · intro Q hQ hQc
    obtain ⟨C, hC⟩ := hG.bounded Q (hQ.trans hVU) hQc
    refine ⟨C, fun f hf hfQ => ?_⟩
    obtain ⟨hi, hb⟩ := hC f hf hfQ
    have hfV : ∀ y ∉ V, f y = 0 := fun y hy => hfQ y (fun hyQ => hy (hQ hyQ))
    exact ⟨hi.mono fun x hx => IntegrableOn.mono_set hx hVU, (kernel_agree f hfV).symm ▸ hb⟩
  · intro f hf hfc hfs φ hφ hφc hφs
    have hfV : ∀ y ∉ V, f y = 0 := fun y hy =>
      image_eq_zero_of_notMem_tsupport (fun h => hy (hfs h))
    rw [kernel_agree f hfV]
    exact hG.right_inv f hf hfc (hfs.trans hVU) φ hφ hφc (hφs.trans hVU)
  · intro w Dw D2w hw hwc hws
    let K := tsupport w
    have hK : IsCompact K := hwc
    have hKm : MeasurableSet K := hK.measurableSet
    have hw0 : ∀ x ∉ K, w x = 0 := fun _ hx => image_eq_zero_of_notMem_tsupport hx
    have hDw0 : ∀ᵐ x ∂volume.restrict (V : Set (E n)), x ∉ K → Dw x = 0 :=
      hw.1.2.2.ae_eq_zero_of_notMem_tsupport
    have hD2w0 : ∀ᵐ x ∂volume.restrict (V : Set (E n)), x ∉ K → D2w x = 0 := by
      let b := Module.finBasis ℝ (E n)
      have h : ∀ i, ∀ᵐ x ∂volume.restrict (V : Set (E n)), x ∈ Kᶜ → D2w x (b i) = 0 :=
        fun i => (TauCeti.hasWeakFDerivOn_iff.mp hw.2.2 (b i)).ae_eq_zero_of_isOpen
          hK.isClosed.isOpen_compl (by filter_upwards [hDw0] with x hx hxK using hx hxK)
      filter_upwards [ae_all_iff.mpr h] with y hy hyK
      exact ContinuousLinearMap.coe_injective (b.ext fun i => by simp [hy i hyK])
    let D := (V : Set (E n)).indicator Dw
    let D2 := (V : Set (E n)).indicator D2w
    have e1 := hw.1.2.2.indicator_of_isCompact hK hws (.of_forall hw0) hDw0
    have e2 := hw.2.2.indicator_of_isCompact hK hws hDw0 hD2w0
    have hwV : (V : Set (E n)).indicator w = w :=
      indicator_eq_self.mpr (Function.support_subset_iff'.mpr (fun x hx => hw0 x (fun h => hx (hws h))))
    rw [hwV] at e1
    have ext_mem {F : Type} [NormedAddCommGroup F] {v : E n → F}
        (hv : L2Loc (V : Set (E n)) v)
        (hv0 : ∀ᵐ x ∂volume.restrict (V : Set (E n)), x ∉ K → v x = 0) :
        L2Loc (U : Set (E n)) ((V : Set (E n)).indicator v) := by
      have hae : (V : Set (E n)).indicator v =ᵐ[volume] K.indicator v := by
        filter_upwards [(ae_restrict_iff' V.isOpen.measurableSet).mp hv0] with x hx
        by_cases hxK : x ∈ K
        · rw [indicator_of_mem hxK, indicator_of_mem (hws hxK)]
        · by_cases hxV : x ∈ V
          · rw [indicator_of_notMem hxK, indicator_of_mem hxV, hx hxV hxK]
          · rw [indicator_of_notMem hxK, indicator_of_notMem hxV]
      have hLp : MemLp (K.indicator v) 2 volume :=
        (memLp_indicator_iff_restrict hKm.nullMeasurableSet).mpr (hv K hws hK)
      intro S _ _
      exact (hLp.ae_eq hae.symm).restrict S
    have hwU : H2Loc U w D D2 := by
      refine ⟨⟨?_, ext_mem hw.1.2.1 hDw0, e1.mono le_top⟩,
        ext_mem hw.2.1 hD2w0, e2.mono le_top⟩
      rw [← hwV]
      exact ext_mem hw.1.1 (.of_forall hw0)
    have hjet : (V : Set (E n)).indicator (L.jet w Dw D2w) = L.jet w D D2 := by
      funext x
      by_cases hx : x ∈ V
      · simp [D, D2, hx, Op.jet]
      · have h0 := hw0 x (fun h => hx (hws h))
        simp [D, D2, hx, h0, Op.jet]
    have hjet_agree :
        kernelOp V G (L.jet w Dw D2w) = kernelOp U G (L.jet w D D2) := by
      rw [← hjet, ← kernel_agree ((V : Set (E n)).indicator (L.jet w Dw D2w))
        (fun y hy => indicator_of_notMem hy _)]
      funext x
      exact setIntegral_congr_fun V.isOpen.measurableSet fun y hy => by rw [indicator_of_mem hy]
    rw [hjet_agree]
    exact ae_restrict_of_ae_restrict_of_subset hVU (hG.left_inv w D D2 hwU hwc (hws.trans hVU))

/-- A Green inverse depends only on the coefficients in its open chart. -/
theorem greenKernel_congr_coeff_on {U : Opens (E n)} {L L' : Op n} {G : P n → ℂ}
    (hG : GreenKernel L U G)
    (hcoeff : ∀ x ∈ U, L.a x = L'.a x ∧ L.b x = L'.b x ∧ L.c x = L'.c x) :
    GreenKernel L' U G := by
  refine ⟨hG.bounded, ?_, ?_, hG.offDiag_l2⟩
  · intro f hf hfc hfs φ hφ hφc hφs
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
      (hG.right_inv f hf hfc hfs φ hφ hφc hφs)
    dsimp only
    apply congrArg (kernelOp U G f x * ·)
    by_cases hx : x ∈ U
    · have he : ∀ᶠ y in 𝓝 x, y ∈ U := U.isOpen.mem_nhds hx
      symm
      apply Global.Thm21.appT_congr_eventually
      · intro i k
        exact he.mono fun y hy =>
          congrArg (fun D : Matrix (Fin n) (Fin n) ℂ => D i k) (hcoeff y hy).1
      · intro i
        exact he.mono fun y hy => congrFun (hcoeff y hy).2.1 i
      · exact (hcoeff x hx).2.2
    · have hφ0 := notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hφs h))
      rw [Cross.appT_local L hφ0, Cross.appT_local L' hφ0]
  · intro u Du D2u hu huc hus
    have hj : EqOn (L.jet u Du D2u) (L'.jet u Du D2u) U := by
      intro x hx
      obtain ⟨ha, hb, hc⟩ := hcoeff x hx
      simp only [Op.jet, ha, hb, hc]
    have hk : kernelOp U G (L.jet u Du D2u) = kernelOp U G (L'.jet u Du D2u) := by
      funext x
      exact setIntegral_congr_fun U.isOpen.measurableSet fun y hy => congrArg (G (x,y) * ·) (hj hy)
    rw [← hk]
    exact hG.left_inv u Du D2u hu huc hus

end LocalCalderon.Thm21.Geom
