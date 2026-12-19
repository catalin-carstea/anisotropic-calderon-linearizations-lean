module

public import Proof.LocalCalderon.ENodeSetupISequence
public import Proof.LocalCalderon.CollarF2CaseI
import Proof.LocalCalderon.ENodeSetupIIIFactorJets
import Proof.LocalCalderon.ENodeGlueTubeGeometry
public import Proof.LocalCalderon.ENodeC8Src
public import Proof.LocalCalderon.ENodeC8WeakScale
import Proof.LocalCalderon.ENodeE3MomentsI
import Proof.LocalCalderon.ENodeE3Moments
import Proof.LocalCalderon.ENodeSetupIISource
import Proof.LocalCalderon.Thm21CrossOps
import Proof.LocalCalderon.Thm21CrossFibre
import Proof.LocalCalderon.GreenJoint
import Proof.LocalCalderon.GreenBdSmoothBounds
import Proof.LocalCalderon.GlobalG11Readout
import Proof.LocalCalderon.ENodeC8Prep
public import Proof.LocalCalderon.ENodeC8Cross
public import Proof.LocalCalderon.ENodeC8LayerStep
import Proof.LocalCalderon.ENodeC8CrossRunScale
import Proof.LocalCalderon.ENodeC8AnchoredPlan
public import Proof.LocalCalderon.ENodeC8SwapCross
import Proof.LocalCalderon.ENodeC8StartAnchor
import Proof.LocalCalderon.ENodeC8Prep
public import Proof.LocalCalderon.ENodeC8StartPlan
public import Proof.LocalCalderon.ENodeC8ScaledInterp
import Proof.LocalCalderon.ENodeSetupIIISetting
import Proof.LocalCalderon.ENodeSetupIIIGreen
import Proof.LocalCalderon.CollarD1Std
import Proof.LocalCalderon.ENodeSetupIIICoeff
import Proof.LocalCalderon.ENodeSetupIIIConeScale
import Proof.LocalCalderon.ENodeGlueMetric
public import Proof.LocalCalderon.ENodeSetupIIITransition
import Proof.LocalCalderon.ENodeSetupIIINormalize
import Proof.LocalCalderon.ENodeE1Reg
import Proof.LocalCalderon.CollarD5Seed
import Proof.LocalCalderon.CollarF2Preparation
import Proof.LocalCalderon.CollarD4Elliptic
import Proof.LocalCalderon.CollarF2bGeom
import Proof.LocalCalderon.CollarF2Density
import Proof.LocalCalderon.GreenBdDirichletBlock
import Proof.LocalCalderon.InhomTransfer
import Proof.LocalCalderon.InhomCurry
import Proof.LocalCalderon.InhomProduct
import Proof.LocalCalderon.ENodeE1Product
import Proof.LocalCalderon.ProductUCP
import Proof.LocalCalderon.Thm21CarlemanSmooth
import Proof.LocalCalderon.Thm21Carleman
import Proof.LocalCalderon.PropGermInterp
import Proof.LocalCalderon.InteriorH2Reg
import Proof.LocalCalderon.InteriorH2Loc1
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving
import Mathlib

public section

namespace LocalCalderon.Thm21.Geom

open Set MeasureTheory Filter TopologicalSpace LocalCalderon.Thm21 LocalCalderon.Thm21.PU
open scoped ContDiff Topology ENNReal
open _root_.LocalCalderon.Thm21.Cross C8.Src

variable {n : ℕ}

/-- Once the normalized trace preparation is available with the genuine normalized source,
its jets satisfy the weak equations used by the ordered uniform estimate. -/
theorem CaseI.weak_jets_of_trace_rest (F : CaseI n)
    {m : ℕ} {s CF Cprep Kc : ℝ} {N : Set (P n)} {H' : P n → ℂ}
    (hExt : F.S.ExtAt m s N H') {κ : E n → ℂ}
    (hκ : ContDiffOn ℝ ∞ κ F.S.C.Ω) (hκ0 : ∀ x ∈ F.S.C.Ω, κ x ≠ 0)
    {L₁ L₂ : Op n} (hN₁ : F.S.C.NormOp 0 Kc L₁) (hN₂ : F.S.C.NormOp 1 Kc L₂)
    (ha₁ : L₁.Admissible F.S.C.Ω) (ha₂ : L₂.Admissible F.S.C.Ω)
    (hm : ∀ j : Fin 2, SmoothElliptic F.S.C.Ω (fun x => (F.S.C.gm j x)⁻¹))
    {DH : P n → P n →L[ℝ] ℂ} {D2H : P n → P n →L[ℝ] P n →L[ℝ] ℂ}
    (hRest : F.S.C.TraceRest m s n CF Cprep L₁ L₂ H'
      (fun p => F.S.src p * (κ p.2)⁻¹) DH D2H F.Jc) :
    Trace.TraceKernelJets F.S.C m s L₁ L₂ H'
      (fun p => F.S.src p * (κ p.2)⁻¹) DH D2H := by
  have hT : F.S.C.Tube m s ⊆ C8.Src.UU F.S.C.Ω := by
    intro p hp
    exact ⟨⟨hp.2.1, F.S.C.Y_sub_Ω (interior_subset hp.1)⟩, hExt.2.2.1 (hExt.2.1 hp)⟩
  have hFL : L2LocOn (F.S.C.Tube m s) (fun p => F.S.src p * (κ p.2)⁻¹) := by
    intro Q hQT hQ
    have hQΩ : ∀ p ∈ Q, p.2 ∈ F.S.C.Ω := fun p hp => (hT (hQT hp)).1.2
    have hsrc := F.S.src_l2 Q (hQT.trans hT) hQ
    have hcont : ContinuousOn (fun p : P n => (κ p.2)⁻¹) Q :=
      (hκ.inv hκ0).continuousOn.comp continuous_snd.continuousOn hQΩ
    obtain ⟨B, hB⟩ := hQ.exists_bound_of_continuousOn hcont
    refine MemLp.of_le_mul (g := F.S.src) (c := B) hsrc
      (hsrc.aestronglyMeasurable.mul (hcont.aestronglyMeasurable hQ.measurableSet)) ?_
    filter_upwards [ae_restrict_mem hQ.measurableSet] with p hp
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hB p hp) (norm_nonneg _)
  obtain ⟨O, hTO, hLp, hDH, hD2H⟩ := hRest.1
  let T : Opens (P n) := ⟨F.S.C.Tube m s, F.S.C.enode_tube_open m s⟩
  exact ⟨hFL, genuine_factor_jets (O := T) ha₁ ha₂ (hm 0) (hm 1)
    (fun x hx => (hN₁ x hx).1) (fun x hx => (hN₂ x hx).1)
    (fun p hp => (hT hp).1) (fun Q hQT hQ => hLp Q (hQT.trans hTO) hQ)
    (hDH.mono hTO) (hD2H.mono hTO) hFL hRest.2.1⟩

private theorem caseI_snd_d1_eq {D : Set (P n)} (hD : IsOpen D)
    {G : P n → ℂ} (hG : ContDiffOn ℝ ∞ G D) {p : P n} (hp : p ∈ D) (i : Fin n) :
    d1 (fun z => G (p.1, z)) i p.2 = fderiv ℝ G p (0, axis i) := by
  have hG' := ((hG.contDiffAt (hD.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have ha := (hasFDerivAt_const (𝕜 := ℝ) p.1 p.2 : HasFDerivAt (fun _ : E n => p.1) 0 p.2).prodMk
    (hasFDerivAt_id p.2)
  exact congrArg (fun L : E n →L[ℝ] ℂ => L (axis i)) (hG'.comp p.2 ha).fderiv

private theorem caseI_continuousOn_app_snd {U : Opens (E n)} {L : Op n}
    (hL : L.Admissible U) (hc : ContinuousOn L.c U)
    {D : Set (P n)} (hD : IsOpen D) (hDU : ∀ p ∈ D, p.2 ∈ U)
    {G : P n → ℂ} (hG : ContDiffOn ℝ ∞ G D) :
    ContinuousOn (fun p : P n => L.app (fun z => G (p.1,z)) p.2) D := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ G) D := hG.fderiv_of_isOpen hD (by simp)
  have hd₂ : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ G)) D := hd.fderiv_of_isOpen hD (by simp)
  have ha (i k : Fin n) : ContinuousOn (fun p : P n => L.a p.2 i k) D :=
    (hL.1 i k).continuousOn.comp continuous_snd.continuousOn hDU
  have hb (i : Fin n) : ContinuousOn (fun p : P n => L.b p.2 i) D :=
    (hL.2.1 i).continuousOn.comp continuous_snd.continuousOn hDU
  have h₂ : ContinuousOn (fun p : P n =>
      -(∑ i, ∑ k, L.a p.2 i k * fderiv ℝ (fderiv ℝ G) p (0, axis i) (0, axis k))) D :=
    (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun k _ =>
      (ha i k).mul ((hd₂.clm_apply contDiffOn_const).clm_apply contDiffOn_const).continuousOn).neg
  have h₁ : ContinuousOn (fun p : P n =>
      ∑ i, L.b p.2 i * fderiv ℝ G p (0, axis i)) D :=
    continuousOn_finsetSum _ fun i _ => (hb i).mul (hd.clm_apply contDiffOn_const).continuousOn
  refine ((h₂.add h₁).add ((hc.comp continuous_snd.continuousOn hDU).mul hG.continuousOn)).congr
    fun p hp => ?_
  have hsl : ContDiffAt ℝ 2 (fun z => G (p.1,z)) p.2 :=
    ((hG.contDiffAt (hD.mem_nhds hp)).of_le (by simp)).comp p.2
      ((contDiff_const.prodMk contDiff_id).contDiffAt)
  rw [PU.Op.app_eq_d _ hsl]
  simp only [caseII_snd_hessian_eq hD hG hp, caseI_snd_d1_eq hD hG hp]
  rfl

private theorem caseI_continuousOn_appT_snd {U : Opens (E n)} {L : Op n}
    (hL : L.Admissible U) (hc : ContinuousOn (PU.Lt L).c U)
    {D : Set (P n)} (hD : IsOpen D) (hDU : ∀ p ∈ D, p.2 ∈ U)
    {G : P n → ℂ} (hG : ContDiffOn ℝ ∞ G D) :
    ContinuousOn (fun p : P n => L.appT (fun z => G (p.1,z)) p.2) D := by
  refine (caseI_continuousOn_app_snd (PU.Lt_admissible U.isOpen hL) hc hD hDU hG).congr
    fun p hp => ?_
  have hsl : ContDiffAt ℝ 2 (fun z => G (p.1,z)) p.2 :=
    ((hG.contDiffAt (hD.mem_nhds hp)).of_le (by simp)).comp p.2
      ((contDiff_const.prodMk contDiff_id).contDiffAt)
  exact PU.Op.appT_eq L U.isOpen hL.1 hL.2.1 hsl (hDU p hp)

set_option maxHeartbeats 500000 in
/-- Transfer the balanced operator to the smooth Green representative in its second variable. -/
theorem caseI_source_pairing_one {U : Opens (E n)} {L : Op n}
    (hL : L.Admissible U) (hc : ContinuousOn L.c U) (hcT : ContinuousOn (PU.Lt L).c U)
    {G φ : P n → ℂ} (hG : ContDiffOn ℝ ∞ G (C8.Src.UU U))
    (hφ : TestOn (C8.Src.UU U) φ) :
    Integrable (fun p => G p * inY L.app φ p) ∧
    Integrable (fun p => inY L.appT G p * φ p) ∧
    (∫ p, G p * inY L.app φ p) = ∫ p, inY L.appT G p * φ p := by
  let D := C8.Src.UU U
  have hD : IsOpen D := C8.Src.UU_open U
  have hDU (p) (hp : p ∈ D) : p.2 ∈ U := (C8.Src.UU_sub U hp).2
  let K := tsupport φ
  have hK : IsCompact K := hφ.2.1
  have hKD : K ⊆ D := hφ.2.2
  have hLeft : Integrable (fun p => G p * inY L.app φ p) := by
    have hcont : ContinuousOn (fun p => G p * inY L.app φ p) D :=
      hG.continuousOn.mul (caseI_continuousOn_app_snd hL hc hD hDU hφ.1.contDiffOn)
    apply ((hcont.mono hKD).integrableOn_compact hK).integrable_of_forall_notMem_eq_zero
    intro p hp
    have hzero : p.2 ∉ tsupport (fun y => φ (p.1,y)) :=
      fun h => hp (tsupport_slice_snd_subset p.1 h)
    exact mul_eq_zero_of_right _ (Thm21.Cross.app_local L (Thm21.Cross.ev_zero_of_notMem hzero))
  have hRight : Integrable (fun p => inY L.appT G p * φ p) := by
    have hcont : ContinuousOn (fun p => inY L.appT G p * φ p) D :=
      (caseI_continuousOn_appT_snd hL hcT hD hDU hG).mul hφ.1.continuous.continuousOn
    apply ((hcont.mono hKD).integrableOn_compact hK).integrable_of_forall_notMem_eq_zero
    intro p hp
    exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hp)
  refine ⟨hLeft, hRight, ?_⟩
  refine (integral_prod _ hLeft).trans (Eq.trans ?_ (integral_prod _ hRight).symm)
  apply integral_congr_ae
  filter_upwards with x
  let V := {y | (x,y) ∈ D}
  have hV : IsOpen V := hD.preimage (continuous_const.prodMk continuous_id)
  have hVU : V ⊆ U := fun y hy => hDU (x,y) hy
  let ψ : E n → ℂ := fun y => φ (x,y)
  have hs := tsupport_slice_snd_subset (φ := φ) x
  have ht : tsupport ψ ⊆ V := fun _ hy => hKD (hs hy)
  have hψ : ContDiff ℝ ∞ ψ := hφ.1.comp (contDiff_const.prodMk contDiff_id)
  have hψc : HasCompactSupport ψ :=
    (hK.image continuous_snd).of_isClosed_subset (isClosed_tsupport _)
      (fun y hy => ⟨(x,y), hs hy, rfl⟩)
  have hw : ContDiffOn ℝ ∞ (fun y => G (x,y)) V :=
    hG.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hy => hy)
  change (∫ y, G (x,y) * L.app ψ y) = ∫ y, L.appT (fun z => G (x,z)) y * ψ y
  exact e3_ibpT_on L hV (e3_admissible_mono hL hVU) hw hψ hψc ht

/-- The source in the mixed equation, expressed on the smooth off-diagonal representative. -/
@[expose] noncomputable def caseI_src (L₁ L₂ : Op n) (G : P n → ℂ) : P n → ℂ :=
  fun p => inY L₂.appT G p - inY L₁.appT G p

theorem caseI_source_pairing {U : Opens (E n)} {L₁ L₂ : Op n}
    (hL₁ : L₁.Admissible U) (hc₁ : ContinuousOn L₁.c U) (hc₁T : ContinuousOn (PU.Lt L₁).c U)
    (hL₂ : L₂.Admissible U) (hc₂ : ContinuousOn L₂.c U) (hc₂T : ContinuousOn (PU.Lt L₂).c U)
    {G φ : P n → ℂ} (hG : ContDiffOn ℝ ∞ G (C8.Src.UU U))
    (hφ : TestOn (C8.Src.UU U) φ) :
    (∫ p, G p * inY (fun ψ => L₂.app ψ - L₁.app ψ) φ p) =
      ∫ p, caseI_src L₁ L₂ G p * φ p := by
  obtain ⟨hI₁, hJ₁, h₁⟩ := caseI_source_pairing_one hL₁ hc₁ hc₁T hG hφ
  obtain ⟨hI₂, hJ₂, h₂⟩ := caseI_source_pairing_one hL₂ hc₂ hc₂T hG hφ
  change (∫ p, G p * (inY L₂.app φ p - inY L₁.app φ p)) =
    ∫ p, (inY L₂.appT G p - inY L₁.appT G p) * φ p
  simp only [mul_sub, sub_mul]
  rw [integral_sub hI₂ hI₁, integral_sub hJ₂ hJ₁, h₂, h₁]

theorem caseI_source_l2 {U : Opens (E n)} {L₁ L₂ : Op n}
    (hL₁ : L₁.Admissible U) (hc₁T : ContinuousOn (PU.Lt L₁).c U)
    (hL₂ : L₂.Admissible U) (hc₂T : ContinuousOn (PU.Lt L₂).c U)
    {G : P n → ℂ} (hG : ContDiffOn ℝ ∞ G (C8.Src.UU U)) :
    L2LocOn (C8.Src.UU U) (caseI_src L₁ L₂ G) := by
  intro Q hQU hQ
  have hDU (p) (hp : p ∈ C8.Src.UU U) : p.2 ∈ U := (C8.Src.UU_sub U hp).2
  have hcont : ContinuousOn (caseI_src L₁ L₂ G) Q :=
    ((caseI_continuousOn_appT_snd hL₂ hc₂T (C8.Src.UU_open U) hDU hG).sub
      (caseI_continuousOn_appT_snd hL₁ hc₁T (C8.Src.UU_open U) hDU hG)).mono hQU
  obtain ⟨B, hB⟩ := hQ.exists_bound_of_continuousOn hcont
  let : IsFiniteMeasure (volume.restrict Q) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hQ.measure_lt_top⟩
  exact MemLp.of_bound (hcont.aestronglyMeasurable hQ.measurableSet) B
    ((ae_restrict_mem hQ.measurableSet).mono hB)

theorem CaseI.normalized_source_bound (F : CaseI n) {M D B : ℝ}
    (hD : 0 ≤ D)
    {κ : E n → ℂ} {p : P n} (hy : p.2 ∈ F.S.C.Y)
    (hκ : ‖(κ p.2)⁻¹‖ ≤ B)
    (hM : (∑ i, ‖caseIDrift F.D F.bb p.2 i‖) ≤ M * F.Jr p.2)
    (hG : ContDiffAt ℝ 2 (fun z => F.S.G (p.1,z)) p.2)
    (h₁ : ∀ i, ‖d1 (fun z => F.S.G (p.1,z)) i p.2‖ ≤
      D * F.S.C.d p.1 p.2 ^ (-(n : ℝ)))
    (h₂ : ∀ i k, ‖d2 (fun z => F.S.G (p.1,z)) i k p.2‖ ≤
      D * F.S.C.d p.1 p.2 ^ (-(n : ℝ))) :
    ‖caseI_src F.S.L₁ F.S.L₂ F.S.G p * (κ p.2)⁻¹‖ ≤
      ((3 + M) * D * B) * F.S.C.d p.1 p.2 ^ (-(n : ℝ)) * ‖F.Jc p.2‖ := by
  have hx : 0 ≤ F.S.C.d p.1 p.2 ^ (-(n : ℝ)) :=
    Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hF := F.transpose_source_norm_le (F.S.C.Y_sub_Ω hy) hG (mul_nonneg hD hx) hM h₁
    (fun i k => by rw [← PU.d2_eq_fderiv hG]; exact h₂ i k)
  have hJ : 0 ≤ F.Jr p.2 := (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg
    (fun _ _ => norm_nonneg _))).trans (F.tensor_norm_sum_le p.2)
  rw [norm_mul, CaseI.Jc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hJ]
  change ‖caseI_src F.S.L₁ F.S.L₂ F.S.G p‖ ≤ _ at hF
  calc
    _ ≤ ((3 + M) * F.Jr p.2 * (D * F.S.C.d p.1 p.2 ^ (-(n : ℝ)))) * B :=
      mul_le_mul hF hκ (norm_nonneg _) ((norm_nonneg _).trans hF)
    _ = _ := by ring

theorem caseI_source_atScale {U : Opens (E n)} {L₁ L₂ : Op n}
    (hL₁ : L₁.Admissible U) (hL₂ : L₂.Admissible U)
    {G : P n → ℂ} (hG : ContDiffOn ℝ ∞ G (C8.Src.UU U))
    (a : E n) (r : ℝ) (c : ℂ) {p : P n} (hp : C8.pairAffine a r p ∈ C8.Src.UU U) :
    caseI_src (C8.opAtScale L₁ a r) (C8.opAtScale L₂ a r)
      (fun q => c * G (C8.pairAffine a r q)) p =
      c * (r : ℂ)^2 * caseI_src L₁ L₂ G (C8.pairAffine a r p) := by
  let q := C8.pairAffine a r p
  let v := fun z => G (q.1,z)
  have hv : ContDiffAt ℝ 2 v q.2 :=
    ((hG.contDiffAt ((C8.Src.UU_open U).mem_nhds hp)).of_le (by simp)).comp q.2
      (contDiff_const.prodMk contDiff_id).contDiffAt
  have hs (L : Op n) (hL : L.Admissible U) :
      inY (C8.opAtScale L a r).appT (fun q => c * G (C8.pairAffine a r q)) p =
        c * (r : ℂ)^2 * inY L.appT G q := by
    change (C8.opAtScale L a r).appT (fun z => c * v (GB.affine a r z)) p.2 =
      c * (r : ℂ)^2 * L.appT v q.2
    rw [Thm21.Cross.appT_cmul]
    change c * (C8.opAtScale L a r).appT (v ∘ GB.affine a r) p.2 =
      c * (r : ℂ)^2 * L.appT v q.2
    rw [C8.opAtScale_appT
      (fun i k => ((hL.1 i k).contDiffAt (U.isOpen.mem_nhds hp.1.2)).of_le (by simp))
      (fun i => ((hL.2.1 i).contDiffAt (U.isOpen.mem_nhds hp.1.2)).differentiableAt (by simp)) hv]
    change c * ((r : ℂ)^2 * L.appT v q.2) = _
    ring
  simp only [caseI_src, hs L₁ hL₁, hs L₂ hL₂, q]
  ring

set_option maxHeartbeats 600000 in
theorem caseI_mixed_atScale {U : Opens (E n)} {L : Fin 2 → Op n}
    (hL : ∀ j, (L j).Admissible U)
    (hc : ∀ j, ContinuousOn (L j).c U) (hcT : ∀ j, ContinuousOn (PU.Lt (L j)).c U)
    {X : Set (P n)} (hX : IsOpen X) (hXU : X ⊆ C8.Src.UU U)
    {G H : P n → ℂ} (hG : ContDiffOn ℝ ∞ G (C8.Src.UU U))
    (hH : WeakMixed (L 0) (L 1) (fun φ => (L 1).app φ - (L 0).app φ) X G H)
    (a : E n) {r : ℝ} (hr : 0 < r) (c : ℂ)
    (hcTa : ∀ j, ContinuousOn (PU.Lt (C8.opAtScale (L j) a r)).c
      (GB.affine a r ⁻¹' (U : Set (E n)))) :
    let La := fun j => C8.opAtScale (L j) a r
    WeakMixed (La 0) (La 1) (fun φ => (La 1).app φ - (La 0).app φ)
      (C8.pairAffine a r ⁻¹' X) (fun p => c * G (C8.pairAffine a r p))
      (fun p => c * H (C8.pairAffine a r p)) := by
  let V : Opens (E n) := ⟨GB.affine a r ⁻¹' (U : Set (E n)),
    U.isOpen.preimage (GB.affine_contDiff a r).continuous⟩
  let La := fun j => C8.opAtScale (L j) a r
  let A := C8.pairAffine a r
  have hva : A ⁻¹' X ⊆ C8.Src.UU V := by
    intro p hp
    have h : p ∈ C8.pairAffine a r ⁻¹' C8.Src.UU U := hXU hp
    rwa [C8.pairAffine_preimage_UU a hr.ne'] at h
  have hGa : ContDiffOn ℝ ∞ (fun p => c * G (A p)) (C8.Src.UU V) :=
    contDiffOn_const.mul (hG.comp (C8.pairAffine_smooth a r).contDiffOn fun p hp =>
      show p ∈ C8.pairAffine a r ⁻¹' C8.Src.UU U by rwa [C8.pairAffine_preimage_UU a hr.ne'])
  have hLa (j : Fin 2) : (La j).Admissible V := C8.admissible_opAtScale (hL j) a hr
  have hca (j : Fin 2) : ContinuousOn (La j).c V :=
    continuousOn_const.mul ((hc j).comp (GB.affine_contDiff a r).continuous.continuousOn
      (fun _ hx => hx))
  have hsrc : WeakSrc (L 0) (L 1) (caseI_src (L 0) (L 1) G) X H := by
    refine ⟨hH.1, fun φ hφ => ⟨(hH.2 φ hφ).1, (hH.2 φ hφ).2.trans ?_⟩⟩
    exact caseI_source_pairing (hL 0) (hc 0) (hcT 0) (hL 1) (hc 1) (hcT 1)
      hG (testOn_mono hφ hXU)
  have hw := C8.weakSrc_scale (hL 0) (hXU.trans (UU_sub U)) hX hsrc a hr
  refine ⟨fun Q hQ hQc => (hw.1 Q hQ hQc).const_mul c, fun φ hφ => ?_⟩
  obtain ⟨h₁, h₂⟩ := hw.2 φ hφ
  constructor
  · simp only [mul_assoc, integral_const_mul]
    change c * (∫ p, (H ∘ A) p * inX (La 0).appT φ p) = 0
    rw [h₁, mul_zero]
  · rw [caseI_source_pairing (hLa 0) (hca 0) (hcTa 0) (hLa 1) (hca 1) (hcTa 1)
      hGa (testOn_mono hφ hva)]
    simp only [mul_assoc, integral_const_mul]
    change c * (∫ p, (H ∘ A) p * inY (La 1).app φ p) =
      ∫ p, caseI_src (La 0) (La 1) (fun q => c * G (A q)) p * φ p
    rw [h₂, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with p
    by_cases hp : p ∈ tsupport φ
    · rw [caseI_source_atScale (hL 0) (hL 1) hG a r c (hXU (hφ.2.2 hp))]
      ring
    · rw [image_eq_zero_of_notMem_tsupport hp, mul_zero, mul_zero, mul_zero]

private theorem caseI_app_test {U : Opens (E n)} {L : Op n} (hL : L.Admissible U)
    (hc : ContDiffOn ℝ ∞ L.c U) {A : Set (E n)} (hAU : A ⊆ U)
    {ψ : E n → ℂ} (hψ : TestFn A ψ) : TestFn A (L.app ψ) := by
  have hψU := hψ.2.2.trans hAU
  have hs : tsupport (L.app ψ) ⊆ tsupport ψ := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra hy
    exact hx (Cross.app_local L (Cross.ev_zero_of_notMem hy))
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_, hψ.2.1.of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans hψ.2.2⟩
  have hOn : ContDiffOn ℝ ∞ (L.app ψ) U := by
    unfold Op.app Op.jet
    have h₁ : ContDiffOn ℝ ∞ (fderiv ℝ ψ) U := hψ.1.contDiffOn.fderiv_of_isOpen U.isOpen (by simp)
    have h₂ : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ ψ)) U :=
      h₁.fderiv_of_isOpen U.isOpen (by simp)
    exact ((ContDiffOn.sum fun i _ => ContDiffOn.sum fun k _ =>
      (hL.1 i k).mul ((h₂.clm_apply contDiffOn_const).clm_apply contDiffOn_const)).neg.add
      (ContDiffOn.sum fun i _ => (hL.2.1 i).mul (h₁.clm_apply contDiffOn_const))).add
      (hc.mul hψ.1.contDiffOn)
  by_cases hx : x ∈ U
  · exact hOn.contDiffAt (U.isOpen.mem_nhds hx)
  ·
    have hnear : ∀ᶠ z in 𝓝 x, z ∈ (tsupport ψ)ᶜ :=
      (isClosed_tsupport (f := ψ)).isOpen_compl.mem_nhds (show x ∉ tsupport ψ from fun hz => hx (hψU hz))
    exact contDiffAt_const.congr_of_eventuallyEq
      (hnear.mono fun z hz => Cross.app_local L (Cross.ev_zero_of_notMem hz))

private theorem caseI_appT_test {U : Opens (E n)} {L : Op n} (hL : L.Admissible U)
    (hc : ContDiffOn ℝ ∞ (PU.Lt L).c U) {A : Set (E n)} (hAU : A ⊆ U)
    {ψ : E n → ℂ} (hψ : TestFn A ψ) : TestFn A (L.appT ψ) := by
  have he : L.appT ψ = (PU.Lt L).app ψ := by
    funext x
    by_cases hx : x ∈ U
    · exact PU.Op.appT_eq L U.isOpen hL.1 hL.2.1 (hψ.1.contDiffAt.of_le (by simp)) hx
    · have hz : x ∉ tsupport ψ := fun h => hx (hAU (hψ.2.2 h))
      rw [Cross.appT_local L (Cross.ev_zero_of_notMem hz),
        Cross.app_local (PU.Lt L) (Cross.ev_zero_of_notMem hz)]
  rw [he]
  exact caseI_app_test (PU.Lt_admissible U.isOpen hL) hc hAU hψ

private theorem caseI_difference_test {U : Opens (E n)} {L₁ L₂ : Op n}
    (hL₁ : L₁.Admissible U) (hc₁ : ContDiffOn ℝ ∞ L₁.c U)
    (hL₂ : L₂.Admissible U) (hc₂ : ContDiffOn ℝ ∞ L₂.c U)
    {A : Set (E n)} (hAU : A ⊆ U) {ψ : E n → ℂ} (hψ : TestFn A ψ) :
    TestFn A (L₂.app ψ - L₁.app ψ) := by
  obtain ⟨h₁, h₁c, h₁A⟩ := caseI_app_test hL₁ hc₁ hAU hψ
  obtain ⟨h₂, h₂c, h₂A⟩ := caseI_app_test hL₂ hc₂ hAU hψ
  exact ⟨h₂.sub h₁, h₂c.sub h₁c, (tsupport_sub _ _).trans (union_subset h₂A h₁A)⟩

set_option maxHeartbeats 1200000 in
/-- The transposed source preserves the left weak equation. Test on product
functions and transfer the two second-variable operators to the test. -/
theorem caseI_source_weak_x {U : Opens (E n)} {L₁ L₂ : Op n}
    (hL₁ : L₁.Admissible U) (hc₁ : ContDiffOn ℝ ∞ L₁.c U)
    (hc₁T : ContDiffOn ℝ ∞ (PU.Lt L₁).c U)
    (hL₂ : L₂.Admissible U) (hc₂ : ContDiffOn ℝ ∞ L₂.c U)
    (hc₂T : ContinuousOn (PU.Lt L₂).c U)
    {G : P n → ℂ} (hG : ContDiffOn ℝ ∞ G (C8.Src.UU U))
    (hGweak : WeakJoint L₁.appT L₁.app (C8.Src.UU U) G) :
    ∀ φ, TestOn (C8.Src.UU U) φ → ∫ p, caseI_src L₁ L₂ G p * inX L₁.appT φ p = 0 := by
  let F := caseI_src L₁ L₂ G
  have hF : L2LocOn (C8.Src.UU U) F := caseI_source_l2 hL₁ hc₁T.continuousOn hL₂ hc₂T hG
  intro φ hφ
  refine GK.patch (fun φ => ∫ p, F p * inX L₁.appT φ p) ?_ ?_ hφ
  · intro ι s v hv
    have hv' : ∀ i ∈ s, TestOn ((U : Set (E n)) ×ˢ (U : Set (E n))) (v i) :=
      fun i hi => testOn_mono (hv i hi) (UU_sub U)
    simp only [GK.inX_finsum hL₁ s hv', Finset.mul_sum]
    exact integral_finsetSum s fun i hi => int_X hL₁ subset_rfl hF (hv i hi)
  · intro p hp
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (UU_open U) p hp
    let A := Metric.ball p.1 (ε / 2)
    let B := Metric.ball p.2 (ε / 2)
    have hK : Metric.closedBall p.1 (ε / 2) ×ˢ Metric.closedBall p.2 (ε / 2) ⊆ UU U := by
      rw [_root_.closedBall_prod_same]
      exact (Metric.closedBall_subset_ball (by linarith)).trans hball
    have hAB : A ×ˢ B ⊆ Metric.closedBall p.1 (ε / 2) ×ˢ Metric.closedBall p.2 (ε / 2) :=
      prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall
    have hBc : p.2 ∈ B := Metric.mem_ball_self (by linarith)
    have hAc : p.1 ∈ A := Metric.mem_ball_self (by linarith)
    have hAU : A ⊆ U := fun x hx => (hK (hAB (show (x,p.2) ∈ A ×ˢ B from ⟨hx,hBc⟩))).1.1
    have hBU : B ⊆ U := fun y hy => (hK (hAB (show (p.1,y) ∈ A ×ˢ B from ⟨hAc,hy⟩))).1.2
    have hF2 : MemLp F 2 (volume.restrict (A ×ˢ B)) :=
      (hF _ hK (isCompact_closedBall _ _ |>.prod (isCompact_closedBall _ _))).mono_measure
        (Measure.restrict_mono hAB le_rfl)
    have hAf : volume A ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
    have hBf : volume B ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
    have g := GK.goodOp_mono (goodOp_appT hL₁ U.isOpen) hAU
    have gx := GK.goodX_mono (goodX_appT hL₁ U.isOpen) hAU
    have hfib := ae_fibre_x g Metric.isOpen_ball hAf hBf hF2 (fun ψ χ hψ hχ => by
      let w := L₁.appT ψ
      let z := L₂.app χ - L₁.app χ
      have hw : TestFn A w := caseI_appT_test hL₁ hc₁T hAU hψ
      have hz : TestFn B z := caseI_difference_test hL₁ hc₁ hL₂ hc₂ hBU hχ
      let T : P n → ℂ := fun q => ψ q.1 * χ q.2
      have hT : TestOn (A ×ˢ B) T := testOn_tensor hψ hχ
      have hpt (q : P n) : inX L₁.appT T q = χ q.2 * w q.1 := by
        change L₁.appT (fun x => ψ x * χ q.2) q.1 = _
        simp_rw [mul_comm (ψ _) (χ q.2)]
        exact Cross.appT_cmul _ _ _ _
      change (∫ q in A ×ˢ B, F q * (χ q.2 * w q.1)) = 0
      simp_rw [← hpt]
      rw [← integral_inX_eq gx (X := A ×ˢ B) (prod_mono le_rfl (subset_univ _)) hT]
      let T₁ : P n → ℂ := fun q => w q.1 * χ q.2
      let T₂ : P n → ℂ := fun q => ψ q.1 * z q.2
      have hT₁ : TestOn (UU U) T₁ := testOn_mono (testOn_tensor hw hχ) (hAB.trans hK)
      have hT₂ : TestOn (UU U) T₂ := testOn_mono (testOn_tensor hψ hz) (hAB.trans hK)
      have he₁ (q : P n) : F q * inX L₁.appT T q = F q * T₁ q := by
        rw [hpt, mul_comm (χ q.2)]
      have he₂ (q : P n) :
          inY (fun a => L₂.app a - L₁.app a) T₁ q = inX L₁.appT T₂ q := by
        change L₂.app (fun y => w q.1 * χ y) q.2 -
          L₁.app (fun y => w q.1 * χ y) q.2 = L₁.appT (fun x => ψ x * z q.2) q.1
        simp_rw [mul_comm (ψ _) (z q.2)]
        rw [Cross.app_cmul, Cross.app_cmul, Cross.appT_cmul]
        change w q.1 * L₂.app χ q.2 - w q.1 * L₁.app χ q.2 =
          (L₂.app χ q.2 - L₁.app χ q.2) * w q.1
        ring
      simp_rw [he₁]
      rw [← caseI_source_pairing hL₁ hc₁.continuousOn hc₁T.continuousOn
        hL₂ hc₂.continuousOn hc₂T hG hT₁]
      simp_rw [he₂]
      exact (hGweak.2 T₂ hT₂).1)
    refine ⟨ε / 2, by linarith, hAB.trans hK, fun v hv => ?_⟩
    rw [integral_inX_eq gx (X := A ×ˢ B) (prod_mono le_rfl (subset_univ _)) hv]
    exact prod_of_fibre_x gx hAf hBf hF2 hfib hv

set_option maxHeartbeats 900000 in
/-- Continue the genuine balanced mixed kernel to each prescribed cone. -/
theorem caseI_cone_preparation (hn : 3 ≤ n) (I : Interface n)
    {g : Fin 2 → MetricField n} (hg : ∀ j, SmoothElliptic I.U (g j))
    (hge : g 0 0 = g 1 0)
    {om : Fin 2 → E n → ℂ} (hω : ∀ j, ContDiffOn ℝ ∞ (om j) I.U)
    (hω₀ : ∀ j x, x ∈ I.U → om j x ≠ 0)
    {b : Fin 2 → E n → Fin n → ℂ} (hb : ∀ j i, ContDiffOn ℝ ∞ (fun x => b j x i) I.U)
    (hdiv : ∀ j x, x ∈ I.U → ∑ i, d1 (fun z => b j z i) i x = 0)
    {G H : P n → ℂ} :
    let L := fun j => balancedOp (Dbal (om j) (g j)) (b j)
    let B := fun φ => (L 1).app φ - (L 0).app φ
    GreenKernel (L 0) I.U G → WeakMixed (L 0) (L 1) B I.X G H →
    ∃ G' : P n → ℂ,
      G' =ᵐ[volume.restrict ((I.U : Set (E n)) ×ˢ (I.U : Set (E n)))] G ∧
      ContDiffOn ℝ ∞ G' (C8.Src.UU I.U) ∧ GreenKernel (L 0) I.U G' ∧
      WeakMixed (L 0) (L 1) B I.X G' H ∧
      (∀ Q ⊆ (I.U : Set (E n)), IsCompact Q → ∀ k : ℕ, ∃ D : ℝ,
        ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y →
          ‖iteratedFDeriv ℝ k G' (x,y)‖ ≤ D * ‖x-y‖ ^ ((2 : ℝ) - n - k)) ∧
      ∀ a : ℝ, 1 < a → ∃ UA ∈ 𝓝 (0 : E n), UA ⊆ I.U ∧ ∃ O : Set (P n), IsOpen O ∧
        coneSet I.U I.W (g 0) UA a ⊆ O ∧ O ⊆ offDiag ∧
        ∃ H' : P n → ℂ, WeakMixed (L 0) (L 1) B (I.X ∪ O) G' H' ∧
          H' =ᵐ[volume.restrict I.X] H := by
  dsimp only
  intro hG hH
  let L := fun j => balancedOp (Dbal (om j) (g j)) (b j)
  let B := fun φ => (L 1).app φ - (L 0).app φ
  let : NeZero n := ⟨by omega⟩
  have hL (j : Fin 2) : (L j).Admissible I.U := caseI_balanced_admissible (hg j) (hω j) (hω₀ j) (hb j)
  have hc (j : Fin 2) : ContDiffOn ℝ ∞ (L j).c I.U := contDiffOn_const
  have hcT (j : Fin 2) : ContDiffOn ℝ ∞ (PU.Lt (L j)).c I.U := by
    exact caseI_balanced_cT_smooth (caseI_tensor_smooth (hg j) (hω j))
      (fun _ hx => caseI_tensor_symm (hg j) (om j) hx) (hb j) (hdiv j)
  obtain ⟨G', hGe, hGsm, hGb⟩ := greenBounds_smooth hn (hL 0) (hc 0) hG
  have hG' : GreenKernel (L 0) I.U G' := Global.G11.greenKernel_congr_ae hG hGe.symm
  have hH' : WeakMixed (L 0) (L 1) B I.X G' H := by
    refine ⟨hH.1, fun φ hφ => ⟨(hH.2 φ hφ).1, (hH.2 φ hφ).2.trans ?_⟩⟩
    have hproj : tsupport φ ⊆ (I.U : Set (E n)) ×ˢ (I.U : Set (E n)) :=
      hφ.2.2.trans ((C8.cross_sub_UU I).trans (UU_sub I.U))
    have he := (ae_restrict_iff' (isClosed_tsupport φ).measurableSet).mp
      (ae_restrict_of_ae_restrict_of_subset hproj hGe)
    apply integral_congr_ae
    filter_upwards [he] with p hp
    by_cases h : p ∈ tsupport φ
    · rw [hp h]
    · simp only [B, inY, Pi.sub_apply, Cross.app_local _ (Cross.ev_slice_y h), sub_self, mul_zero]
  let κ := fun j x => om j x * (Jg (g j) x : ℂ)
  have hpr (j : Fin 2) (x : E n) : (L j).a x = κ j x • cplx (g j x)⁻¹ := by
    ext i k
    simp [L, κ, balancedOp, Dbal, Dg, cplx, mul_assoc]
  refine ⟨G', hGe, hGsm, hG', hH', hGb, ?_⟩
  exact C8.lem_preparation (by omega) I (L 0) (L 1) (hL 0) (hL 1) (g 0) (g 1)
    (hg 0) (hg 1) hge (κ 0) (κ 1) (fun x _ => hpr 0 x) (fun x _ => hpr 1 x)
    B G' H (caseI_src (L 0) (L 1) G') hG'
    (caseI_source_l2 (hL 0) (hcT 0).continuousOn (hL 1) (hcT 1).continuousOn hGsm)
    (fun φ hφ => caseI_source_pairing (hL 0) (hc 0).continuousOn (hcT 0).continuousOn
      (hL 1) (hc 1).continuousOn (hcT 1).continuousOn hGsm hφ)
    (caseI_source_weak_x (hL 0) (hc 0) (hcT 0) (hL 1) (hc 1) (hcT 1).continuousOn
      hGsm (green_joint (hL 0) hG')) hH'

set_option maxHeartbeats 950000 in
/-- Concrete Case I data on a scalar-dilated collar, with the genuine mixed source. -/
noncomputable def caseI_setting_of_dilation [NeZero n] (I : Interface n) (C : Collar n)
    {r : ℝ} (hr : 0 < r) {g : Fin 2 → MetricField n} (hg : ∀ j, SmoothElliptic I.U (g j))
    {om : Fin 2 → E n → ℂ} (hω : ∀ j, ContDiffOn ℝ ∞ (om j) I.U)
    (hω₀ : ∀ j x, x ∈ I.U → om j x ≠ 0)
    {b : Fin 2 → E n → Fin n → ℂ} (hb : ∀ j i, ContDiffOn ℝ ∞ (fun x => b j x i) I.U)
    (hdiv : ∀ j x, x ∈ I.U → ∑ i, d1 (fun z => b j z i) i x = 0)
    {G H : P n → ℂ} (hGc : ContDiffOn ℝ ∞ G (C8.Src.UU I.U))
    (hmap : ∀ x ∈ C.Ω, r • x ∈ I.U)
    (hgm : ∀ j x, x ∈ C.Ω → C.gm j x = g j (r • x))
    (hW : C.W = {x | x ∈ C.Ω ∧ r • x ∈ I.W}) :
    let L := fun j => balancedOp (Dbal (om j) (g j)) (b j)
    GreenKernel (L 0) I.U G →
    WeakMixed (L 0) (L 1) (fun φ => (L 1).app φ - (L 0).app φ) I.X G H →
    Setting n := by
  dsimp only
  intro hG hH
  let L := fun j => balancedOp (Dbal (om j) (g j)) (b j)
  let A := C8.pairAffine (0 : E n) r
  let S := GB.affine (0 : E n) r
  let La := fun j => C8.opAtScale (L j) (0 : E n) r
  let V : Opens (E n) := ⟨S ⁻¹' (I.U : Set (E n)),
    I.U.isOpen.preimage (GB.affine_contDiff 0 r).continuous⟩
  let c : ℂ := ((r ^ n * (r ^ 2)⁻¹ : ℝ) : ℂ)
  let Gd := fun p => c * G (A p)
  let Hd := fun p => c * H (A p)
  have hm : (C.Ω : Set (E n)) ⊆ V := fun x hx => by
    change S x ∈ I.U
    simpa [S, GB.affine] using hmap x hx
  have hL (j : Fin 2) : (L j).Admissible I.U := caseI_balanced_admissible (hg j) (hω j) (hω₀ j) (hb j)
  have hD (j : Fin 2) (i k : Fin n) :
      ContDiffOn ℝ ∞ (fun x => Dbal (om j) (g j) x i k) I.U := caseI_tensor_smooth (hg j) (hω j) i k
  have hs (j : Fin 2) (x : E n) (hx : x ∈ I.U) (i k : Fin n) :
      Dbal (om j) (g j) x i k = Dbal (om j) (g j) x k i :=
    caseI_tensor_symm (hg j) (om j) hx i k
  have hc (j : Fin 2) : ContinuousOn (L j).c I.U := continuousOn_const
  have hcT (j : Fin 2) : ContDiffOn ℝ ∞ (PU.Lt (L j)).c I.U :=
    caseI_balanced_cT_smooth (hD j) (hs j) (hb j) (hdiv j)
  have hLa (j : Fin 2) : (La j).Admissible V := C8.admissible_opAtScale (hL j) 0 hr
  have hLa' (j : Fin 2) : (La j).Admissible C.Ω := e3_admissible_mono (hLa j) hm
  have hca (j : Fin 2) : ContDiffOn ℝ ∞ (La j).c V := by
    change ContDiffOn ℝ ∞ (fun _ : E n => (r : ℂ)^2 * 0) (V : Set (E n))
    exact contDiffOn_const
  have hcTa (j : Fin 2) : ContDiffOn ℝ ∞ (PU.Lt (La j)).c V := by
    change ContDiffOn ℝ ∞ (PU.Lt (C8.opAtScale (balancedOp (Dbal (om j) (g j)) (b j)) 0 r)).c (V : Set (E n))
    rw [← caseI_balanced_eq_atScale (Dbal (om j) (g j)) (b j) 0 hr.ne']
    exact caseI_balanced_cT_smooth
      (fun i k => (hD j i k).comp (GB.affine_contDiff 0 r).contDiffOn (fun _ hx => hx))
      (fun x hx => hs j (S x) hx)
      (fun i => contDiffOn_const.mul ((hb j i).comp (GB.affine_contDiff 0 r).contDiffOn (fun _ hx => hx)))
      (fun x hx => caseI_div_free_atScale (hb j) (hdiv j) 0 r hx)
  have hGc' : ContDiffOn ℝ ∞ Gd (C8.Src.UU C.Ω) :=
    contDiffOn_const.mul (hGc.comp (C8.pairAffine_smooth 0 r).contDiffOn
      (fun p hp => by
        change p ∈ C8.pairAffine 0 r ⁻¹' C8.Src.UU I.U
        rw [C8.pairAffine_preimage_UU 0 hr.ne' (U := I.U)]
        exact ⟨⟨hm hp.1.1, hm hp.1.2⟩, hp.2⟩))
  have hGreen : GreenKernel (La 0) C.Ω Gd :=
    greenKernel_restrict_open hm (greenKernel_atScale (hL 0) hG 0 hr)
  have hX : IsOpen I.X :=
    (((C8.W_isOpen I).prod I.U.isOpen).union (I.U.isOpen.prod (C8.W_isOpen I))).inter
      isClosed_diagonal.isOpen_compl
  have hMixed : WeakMixed (La 0) (La 1) (fun φ => (La 1).app φ - (La 0).app φ)
      (cross (C.Ω : Set (E n)) C.W) Gd Hd :=
    weakMixed_mono_atScale (caseI_mixed_atScale hL hc (fun j => (hcT j).continuousOn)
      hX (C8.cross_sub_UU I) hGc hH 0 hr c (fun j => (hcTa j).continuousOn))
      (cross_atScale I C hr hmap hW)
  let κ := fun j x => om j (S x) * (Jg (g j) (S x) : ℂ)
  have hpr (j : Fin 2) (x : E n) (hx : x ∈ C.Ω) :
      (La j).a x = κ j x • cplx (C.gm j x)⁻¹ := by
    have he : C.gm j x = g j (S x) := by simpa [S, GB.affine] using hgm j x hx
    rw [he]
    ext i k
    simp [La, L, κ, S, balancedOp, C8.opAtScale, Dbal, Dg, cplx, mul_assoc]
  exact {
    C := C
    L₁ := La 0
    L₂ := La 1
    κ := κ
    B := fun φ => (La 1).app φ - (La 0).app φ
    G := Gd
    H := Hd
    src := caseI_src (La 0) (La 1) Gd
    adm₁ := hLa' 0
    adm₂ := hLa' 1
    pr₁ := hpr 0
    pr₂ := hpr 1
    green := hGreen
    src_l2 := caseI_source_l2 (hLa' 0) ((hcTa 0).continuousOn.mono hm)
      (hLa' 1) ((hcTa 1).continuousOn.mono hm) hGc'
    src_eq := fun φ hφ => caseI_source_pairing (hLa' 0) ((hca 0).continuousOn.mono hm)
      ((hcTa 0).continuousOn.mono hm) (hLa' 1) ((hca 1).continuousOn.mono hm)
      ((hcTa 1).continuousOn.mono hm) hGc' hφ
    src_joint := caseI_source_weak_x (hLa' 0) ((hca 0).mono hm) ((hcTa 0).mono hm)
      (hLa' 1) ((hca 1).mono hm) ((hcTa 1).continuousOn.mono hm) hGc'
      (green_joint (hLa' 0) hGreen)
    mixed := hMixed }

set_option maxHeartbeats 1100000 in
/-- Transport the cone extension to the scaled collar on any selected subset. -/
theorem caseI_setting_cone_model_atScale [NeZero n] (I : Interface n) (C : Collar n)
    {r : ℝ} (hr : 0 < r) {g : Fin 2 → MetricField n} (hg : ∀ j, SmoothElliptic I.U (g j))
    {om : Fin 2 → E n → ℂ} (hω : ∀ j, ContDiffOn ℝ ∞ (om j) I.U)
    (hω₀ : ∀ j x, x ∈ I.U → om j x ≠ 0)
    {b : Fin 2 → E n → Fin n → ℂ} (hb : ∀ j i, ContDiffOn ℝ ∞ (fun x => b j x i) I.U)
    (hdiv : ∀ j x, x ∈ I.U → ∑ i, d1 (fun z => b j z i) i x = 0)
    {G H : P n → ℂ} (hGc : ContDiffOn ℝ ∞ G (C8.Src.UU I.U))
    (hmap : ∀ x ∈ C.Ω, r • x ∈ I.U)
    (hgm : ∀ j x, x ∈ C.Ω → C.gm j x = g j (r • x))
    (hW : C.W = {x | x ∈ C.Ω ∧ r • x ∈ I.W})
    {O : Set (P n)} (hO : IsOpen O) (hOdiag : O ⊆ offDiag)
    {H' : P n → ℂ} (hagree : H' =ᵐ[volume.restrict I.X] H)
    :
    let L := fun j => balancedOp (Dbal (om j) (g j)) (b j)
    let B := fun φ => (L 1).app φ - (L 0).app φ
    ∀ (hG : GreenKernel (L 0) I.U G) (hH : WeakMixed (L 0) (L 1) B I.X G H),
      WeakMixed (L 0) (L 1) B (I.X ∪ O) G H' →
      let S := caseI_setting_of_dilation I C hr hg hω hω₀ hb hdiv hGc hmap hgm hW hG hH
      let N := C8.pairAffine 0 r ⁻¹' O ∩ ((C.Ω : Set (E n)) ×ˢ C.Ω)
      let Hd := fun p => (↑(r ^ n * (r ^ 2)⁻¹) : ℂ) * H' (C8.pairAffine 0 r p)
      IsOpen N ∧ N ⊆ offDiag ∧
        WeakMixed S.L₁ S.L₂ S.B (cross (C.Ω : Set (E n)) C.W ∪ N) S.G Hd ∧
        Hd =ᵐ[volume.restrict (cross (C.Ω : Set (E n)) C.W)] S.H := by
  dsimp only
  intro hG hH hH'
  let L := fun j => balancedOp (Dbal (om j) (g j)) (b j)
  let B := fun φ => (L 1).app φ - (L 0).app φ
  let Pmap := C8.pairAffine (0 : E n) r
  let N := Pmap ⁻¹' O ∩ ((C.Ω : Set (E n)) ×ˢ C.Ω)
  let D := (I.X ∪ O) ∩ ((I.U : Set (E n)) ×ˢ I.U)
  let c : ℂ := ((r ^ n * (r ^ 2)⁻¹ : ℝ) : ℂ)
  have hN : IsOpen N := (hO.preimage (C8.pairAffine_smooth 0 r).continuous).inter
    (C.Ω.isOpen.prod C.Ω.isOpen)
  have hD : IsOpen D := ((((C8.W_isOpen I).prod I.U.isOpen).union
    (I.U.isOpen.prod (C8.W_isOpen I))).inter isClosed_diagonal.isOpen_compl).union hO |>.inter
    (I.U.isOpen.prod I.U.isOpen)
  have hDU : D ⊆ C8.Src.UU I.U := by
    rintro p ⟨hp | hp, hU⟩
    · exact ⟨hU, hp.2⟩
    · exact ⟨hU, hOdiag hp⟩
  have hPair : ∀ p ∈ ((C.Ω : Set (E n)) ×ˢ C.Ω), Pmap p ∈ ((I.U : Set (E n)) ×ˢ I.U) := by
    intro p hp
    exact ⟨by simpa [Pmap, C8.pairAffine, GB.affine] using hmap p.1 hp.1,
      by simpa [Pmap, C8.pairAffine, GB.affine] using hmap p.2 hp.2⟩
  have hCross := cross_atScale I C hr hmap hW
  have hPre : cross (C.Ω : Set (E n)) C.W ∪ N ⊆ Pmap ⁻¹' D := by
    rintro p (hp | hp)
    · have hpΩ : p ∈ ((C.Ω : Set (E n)) ×ˢ C.Ω) := by
        rcases hp.1 with h | h
        · exact ⟨C.W_sub h.1, h.2⟩
        · exact ⟨h.1, C.W_sub h.2⟩
      exact ⟨Or.inl (hCross hp), hPair p hpΩ⟩
    · exact ⟨Or.inr hp.1, hPair p hp.2⟩
  have hL (j : Fin 2) : (L j).Admissible I.U := caseI_balanced_admissible (hg j) (hω j) (hω₀ j) (hb j)
  have hc (j : Fin 2) : ContinuousOn (L j).c I.U := continuousOn_const
  have hcT (j : Fin 2) : ContDiffOn ℝ ∞ (PU.Lt (L j)).c I.U :=
    caseI_balanced_cT_smooth (caseI_tensor_smooth (hg j) (hω j))
      (fun _ hx => caseI_tensor_symm (hg j) (om j) hx) (hb j) (hdiv j)
  let V : Opens (E n) := ⟨GB.affine 0 r ⁻¹' (I.U : Set (E n)),
    I.U.isOpen.preimage (GB.affine_contDiff 0 r).continuous⟩
  have hcTa (j : Fin 2) : ContDiffOn ℝ ∞ (PU.Lt (C8.opAtScale (L j) 0 r)).c V := by
    dsimp only [L]
    rw [← caseI_balanced_eq_atScale (Dbal (om j) (g j)) (b j) 0 hr.ne']
    exact caseI_balanced_cT_smooth
      (fun i k => (caseI_tensor_smooth (hg j) (hω j) i k).comp
        (GB.affine_contDiff 0 r).contDiffOn (fun _ hx => hx))
      (fun _ hx => caseI_tensor_symm (hg j) (om j) hx)
      (fun i => contDiffOn_const.mul ((hb j i).comp (GB.affine_contDiff 0 r).contDiffOn (fun _ hx => hx)))
      (fun _ hx => caseI_div_free_atScale (hb j) (hdiv j) 0 r hx)
  refine ⟨hN, ?_, ?_, ?_⟩
  · intro p hp h
    exact hOdiag hp.1 (show (Pmap p).1 = (Pmap p).2 from congrArg (GB.affine 0 r) h)
  · have hH'D : WeakMixed (L 0) (L 1) B D G H' := weakMixed_mono_atScale hH' inter_subset_left
    exact weakMixed_mono_atScale (caseI_mixed_atScale hL hc (fun j => (hcT j).continuousOn)
      hD hDU hGc hH'D 0 hr c (fun j => (hcTa j).continuousOn)) hPre
  · have h := (C8.pairAffine_ae_iff (a := (0 : E n)) hr (D := I.X)).mpr hagree
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hCross h] with p hp
    exact congrArg (c * ·) hp

set_option maxHeartbeats 1000000 in
/-- Case I frames and balanced operators on the scaled collar. -/
noncomputable def caseI_data_atScale [NeZero n] (I : Interface n) (C : Collar n)
    {r : ℝ} (hr : 0 < r) {g : Fin 2 → MetricField n} (hg : ∀ j, SmoothElliptic I.U (g j))
    {om : Fin 2 → E n → ℂ} (hω : ∀ j, ContDiffOn ℝ ∞ (om j) I.U)
    (hω₀ : ∀ j x, x ∈ I.U → om j x ≠ 0)
    {b : Fin 2 → E n → Fin n → ℂ} (hb : ∀ j i, ContDiffOn ℝ ∞ (fun x => b j x i) I.U)
    (hdiv : ∀ j x, x ∈ I.U → ∑ i, d1 (fun z => b j z i) i x = 0)
    (hab : ∀ x ∈ I.W, Dbal (om 0) (g 0) x = Dbal (om 1) (g 1) x ∧ b 0 x = b 1 x)
    {G H : P n → ℂ} (hGc : ContDiffOn ℝ ∞ G (C8.Src.UU I.U))
    (hmap : ∀ x ∈ C.Ω, r • x ∈ I.U)
    (hgm : ∀ j x, x ∈ C.Ω → C.gm j x = g j (r • x))
    (hW : C.W = {x | x ∈ C.Ω ∧ r • x ∈ I.W})
    {Uf Vf : Fin 2 → Fin n → E n → ℂ}
    (hUs : ∀ j l, ContDiffOn ℝ ∞ (Uf j l) I.U) (hVs : ∀ j l, ContDiffOn ℝ ∞ (Vf j l) I.U)
    (hUW : ∀ l, ∀ x ∈ I.W, Uf 0 l x = Uf 1 l x)
    (hVW : ∀ l, ∀ x ∈ I.W, Vf 0 l x = Vf 1 l x)
    (hRe : ∀ j l, ∀ x ∈ I.U, (Uf j l x).re = x l)
    (hdetU : ∀ x ∈ C.Ω, (caseI_frameMatrix (Uf 1) (r • x)).det ≠ 0)
    (hdetV : ∀ x ∈ C.Ω, (caseI_frameMatrix (Vf 0) (r • x)).det ≠ 0) :
    let L := fun j => balancedOp (Dbal (om j) (g j)) (b j)
    GreenKernel (L 0) I.U G →
    WeakMixed (L 0) (L 1) (fun φ => (L 1).app φ - (L 0).app φ) I.X G H →
    (∀ j l, ∀ x ∈ I.U, (L j).app (Uf j l) x = 0) →
    (∀ j l, ∀ x ∈ I.U, (L j).appT (Vf j l) x = 0) →
    CaseI n := by
  dsimp only
  intro hG hH hUeq hVeq
  let S := caseI_setting_of_dilation I C hr hg hω hω₀ hb hdiv hGc hmap hgm hW hG hH
  let A := GB.affine (0 : E n) r
  let D := fun j => Dbal (om j) (g j) ∘ A
  let bd := fun j x i => (r : ℂ) * b j (A x) i
  let Ud := fun j l x => (r : ℂ)⁻¹ * Uf j l (A x)
  let Vd := fun j l x => (r : ℂ)⁻¹ * Vf j l (A x)
  have hMap (x) (hx : x ∈ C.Ω) : A x ∈ I.U := by simpa [A, GB.affine] using hmap x hx
  have hMapW (x) (hx : x ∈ C.W) : A x ∈ I.W := by
    have h := (show x ∈ {x | x ∈ C.Ω ∧ r • x ∈ I.W} from hW ▸ hx).2
    simpa [A, GB.affine] using h
  have hUd (j l) : ContDiffOn ℝ ∞ (Ud j l) C.Ω :=
    contDiffOn_const.mul ((hUs j l).comp (GB.affine_contDiff 0 r).contDiffOn hMap)
  have hVd (j l) : ContDiffOn ℝ ∞ (Vd j l) C.Ω :=
    contDiffOn_const.mul ((hVs j l).comp (GB.affine_contDiff 0 r).contDiffOn hMap)
  have hDU (x) (hx : x ∈ C.Ω) : (caseI_frameMatrix (Ud 1) x).det ≠ 0 := by
    change (caseI_frameMatrix (fun l y => (r : ℂ)⁻¹ * Uf 1 l (GB.affine 0 r y)) x).det ≠ 0
    rw [caseI_frameMatrix_atScale _ 0 hr.ne']
    simpa [GB.affine] using hdetU x hx
  have hDV (x) (hx : x ∈ C.Ω) : (caseI_frameMatrix (Vd 0) x).det ≠ 0 := by
    change (caseI_frameMatrix (fun l y => (r : ℂ)⁻¹ * Vf 0 l (GB.affine 0 r y)) x).det ≠ 0
    rw [caseI_frameMatrix_atScale _ 0 hr.ne']
    simpa [GB.affine] using hdetV x hx
  have hOp (j : Fin 2) :=
    (caseI_balanced_eq_atScale (Dbal (om j) (g j)) (b j) 0 hr.ne').symm
  let X := caseI_frameField (Ud 1) (fun y l => Ud 1 l y - Ud 0 l y)
  let Yv := caseI_frameField (Vd 0) (fun y l => Vd 1 l y - Vd 0 l y)
  refine {
    S := S
    D := D
    bb := bd
    U := Ud
    V := Vd
    X := X
    Yv := Yv
    L₁_eq := hOp 0
    L₂_eq := hOp 1
    B_eq := fun _ _ => rfl
    real := fun j => ⟨om j ∘ A, Dg (g j) ∘ A, fun _ _ => rfl⟩
    symm := fun j x hx => caseI_tensor_symm (hg j) (om j) (hMap x hx)
    smooth := ⟨fun j i k => (caseI_tensor_smooth (hg j) (hω j) i k).comp
      (GB.affine_contDiff 0 r).contDiffOn hMap, fun j i =>
        contDiffOn_const.mul ((hb j i).comp (GB.affine_contDiff 0 r).contDiffOn hMap),
      hUd, hVd, caseI_frameField_smooth (hUd 1) hDU (fun l => (hUd 1 l).sub (hUd 0 l)),
      caseI_frameField_smooth (hVd 0) hDV (fun l => (hVd 1 l).sub (hVd 0 l))⟩
    divb := fun j _ hx => caseI_div_free_atScale (hb j) (hdiv j) 0 r (hMap _ hx)
    agreeW := fun x hx => ⟨(hab _ (hMapW x hx)).1, funext fun i =>
      congrArg ((r : ℂ) * ·) (congrFun (hab _ (hMapW x hx)).2 i)⟩
    Ueq := fun j l x hx => (caseI_balanced_frames_atScale
      (caseI_tensor_smooth (hg j) (hω j)) (hb j) (hUs j l) (hVs j l) (hUeq j l) (hVeq j l)
      0 r (hMap x hx)).1
    Veq := fun j l x hx => (caseI_balanced_frames_atScale
      (caseI_tensor_smooth (hg j) (hω j)) (hb j) (hUs j l) (hVs j l) (hUeq j l) (hVeq j l)
      0 r (hMap x hx)).2
    UW := fun l x hx => congrArg ((r : ℂ)⁻¹ * ·) (hUW l _ (hMapW x hx))
    VW := fun l x hx => congrArg ((r : ℂ)⁻¹ * ·) (hVW l _ (hMapW x hx))
    re := ?_
    Xdef := fun l x hx => caseI_frameField_spec _ _ (hDU x hx) l
    Ydef := fun l x hx => caseI_frameField_spec _ _ (hDV x hx) l }
  intro j l x hx
  change ((r : ℂ)⁻¹ * Uf j l (A x)).re = x l
  rw [← Complex.ofReal_inv, Complex.re_ofReal_mul, hRe j l _ (hMap x hx)]
  rw [show A x = r • x by simp [A, GB.affine]]
  change r⁻¹ * (r • x) l = x l
  rw [show (r • x) l = r * x l from rfl, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]

private theorem caseI_scale_power_cancel {r : ℝ} (hr : 0 < r) (k : ℕ) :
    (r ^ n * (r ^ 2)⁻¹) * r ^ k * r ^ ((2 : ℝ) - n - k) = 1 := by
  simp only [← Real.rpow_natCast, ← Real.rpow_neg hr.le, ← Real.rpow_add hr]
  rw [show (n : ℝ) + -(2 : ℕ) + (k : ℝ) + (2 - n - k) = 0 by push_cast; ring, Real.rpow_zero]


theorem caseI_green_jet_atScale {U : Opens (E n)} {G : P n → ℂ}
    (hG : ContDiffOn ℝ ∞ G (C8.Src.UU U)) {Q : Set (E n)} (hQU : Q ⊆ U)
    (k : ℕ) {B : ℝ}
    (h : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y →
      ‖iteratedFDeriv ℝ k G (x,y)‖ ≤ B * ‖x-y‖ ^ ((2 : ℝ) - n - k))
    {r : ℝ} (hr : 0 < r) {p : P n} (hx : r • p.1 ∈ Q) (hy : r • p.2 ∈ Q) (hp : p ∈ offDiag) :
    ‖iteratedFDeriv ℝ k (fun p => (↑(r^n * (r^2)⁻¹) : ℂ) * G (C8.pairAffine 0 r p)) p‖ ≤
      B * ‖p.1 - p.2‖ ^ ((2 : ℝ) - n - k) := by
  have hxy : r • p.1 ≠ r • p.2 := (smul_right_injective _ hr.ne').ne hp
  let O : Opens (P n) := ⟨C8.Src.UU U, C8.Src.UU_open U⟩
  have hq : r • p ∈ O := ⟨⟨hQU hx, hQU hy⟩, hxy⟩
  let c : ℂ := ((r^n * (r^2)⁻¹ : ℝ) : ℂ)
  have hs : ∀ p : P n, C8.pairAffine 0 r p = r • p := by
    intro z
    simp [C8.pairAffine, GB.affine]
    rfl
  simp_rw [hs]
  refine (caseI_scaled_jet_le (U := O) hG k hr.le c hq).trans ?_
  have hnorm : ‖r • p.1 - r • p.2‖ = r * ‖p.1 - p.2‖ := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hr.le]
  calc
    _ ≤ ‖c‖ * (r ^ k * (B * ‖r • p.1 - r • p.2‖ ^ ((2 : ℝ) - n - k))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h _ hx _ hy hxy) (by positivity)) (norm_nonneg _)
    _ = B * ‖p.1 - p.2‖ ^ ((2 : ℝ) - n - k) := by
      rw [show ‖c‖ = r^n * (r^2)⁻¹ by
          dsimp [c]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)],
        hnorm, Real.mul_rpow hr.le (norm_nonneg _)]
      conv_lhs =>
        rw [show (r ^ n * (r ^ 2)⁻¹) * (r ^ k * (B *
          (r ^ ((2 : ℝ) - n - k) * ‖p.1 - p.2‖ ^ ((2 : ℝ) - n - k)))) =
          ((r ^ n * (r ^ 2)⁻¹) * r ^ k * r ^ ((2 : ℝ) - n - k)) *
            (B * ‖p.1 - p.2‖ ^ ((2 : ℝ) - n - k)) by ring]
      rw [caseI_scale_power_cancel hr, one_mul]

/-- Newtonian scaling preserves the uniform Green bound for the Case I sequence. -/
theorem caseI_green_atScale (hn : 3 ≤ n) (C : Collar n) {U : Opens (E n)}
    {G : P n → ℂ} (hG : ContDiffOn ℝ ∞ G (C8.Src.UU U))
    {Q : Set (E n)} (hQU : Q ⊆ U) {M₀ M₁ : ℝ}
    (h₀ : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → ‖G (x,y)‖ ≤ M₀ * ‖x-y‖ ^ ((2 : ℝ) - n))
    (h₁ : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y →
      ‖fderiv ℝ G (x,y)‖ ≤ M₁ * ‖x-y‖ ^ ((2 : ℝ) - n - 1))
    {r : ℝ} (hr : 0 < r) (hmap : ∀ x ∈ C.Ω, r • x ∈ Q) :
    C.GreenBd (M₀ + M₁) (fun p => (↑(r^n * (r^2)⁻¹) : ℂ) * G (C8.pairAffine 0 r p)) := by
  let c : ℂ := ((r^n * (r^2)⁻¹ : ℝ) : ℂ)
  change C.GreenBd (M₀ + M₁) (fun p => c * G (C8.pairAffine 0 r p))
  have hG' : ContDiffOn ℝ 1 G (((U : Set (E n)) ×ˢ U) ∩ offDiag) := hG.of_le (by simp)
  have hpow (x y : E n) (hxy : x ≠ y) :
      ‖x-y‖ * ‖x-y‖ ^ ((2 : ℝ) - n - 1) = ‖x-y‖ ^ ((2 : ℝ) - n) := by
    nth_rw 1 [← Real.rpow_one ‖x-y‖]
    rw [← Real.rpow_add (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))]
    congr 1
    ring
  have hroot (x) (hx : x ∈ Q) (y) (hy : y ∈ Q) (hxy : x ≠ y) :
      ‖G (x,y)‖ + ‖x-y‖ * ‖fderiv ℝ G (x,y)‖ ≤ (M₀ + M₁) * ‖x-y‖ ^ (2 * alphaN n - n) := by
    simp only [alphaN, hn, ↓reduceIte, mul_one, add_mul]
    refine add_le_add (h₀ x hx y hy hxy) ?_
    calc
      _ ≤ ‖x-y‖ * (M₁ * ‖x-y‖ ^ ((2 : ℝ) - n - 1)) :=
        mul_le_mul_of_nonneg_left (h₁ x hx y hy hxy) (norm_nonneg _)
      _ = M₁ * ‖x-y‖ ^ ((2 : ℝ) - n) := by rw [mul_left_comm, hpow x y hxy]
  have hscale := C.greenBd_atScale hG' hroot hQU 0 hr c (fun x hx => by simpa [GB.affine] using hmap x hx)
  suffices h : ‖c‖ * (M₀ + M₁) * r ^ (2 * alphaN n - n) = M₀ + M₁ by rwa [h] at hscale
  rw [show ‖c‖ = r^n * (r^2)⁻¹ by
    dsimp [c]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)],
    show alphaN n = 1 by simp [alphaN, hn], mul_one]
  rw [mul_right_comm, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_neg hr.le,
    ← Real.rpow_add hr, ← Real.rpow_add hr]
  rw [show (n : ℝ) + -((2 : ℕ) : ℝ) + (2 - n) = 0 by ring, Real.rpow_zero, one_mul]


/-- Uniform Green and multiplier data retained from the chosen scalar dilation. -/
structure CaseIScaledBounds (F : CaseI n) (DG : ℝ) : Prop where
  greenSmooth : ContDiffOn ℝ ∞ F.S.G (C8.Src.UU F.S.C.Ω)
  greenJet : ∀ k ∈ ({1, 2} : Set ℕ), ∀ p ∈ C8.Src.UU F.S.C.Ω,
    ‖iteratedFDeriv ℝ k F.S.G p‖ ≤ DG * ‖p.1-p.2‖ ^ ((2 : ℝ) - n - k)
  source : F.S.src = caseI_src F.S.L₁ F.S.L₂ F.S.G
  κsmooth : ∀ a, ContDiffOn ℝ ∞ (F.S.κ a) F.S.C.Ω
  κnorm : ∀ a x, x ∈ F.S.C.Ω → ‖F.S.κ a x‖ = Jg (F.S.C.gm a) x

@[expose] def caseI_transition (C : Collar n) (m : ℕ) (s : ℝ) : Set (P n) :=
  {p | p ∈ C.Tube m s ∧ p.2 ∈ tsupport (fderiv ℝ C.χ) ∧ p.2 ∉ C.W}


theorem caseI_transition_sub_initial (C : Collar n) {m : ℕ} {s : ℝ} (hs : 0 < s) :
    caseI_transition C m s ⊆ C.Tube m 1 := by
  intro p hp
  have hy : p.2 ∈ C.Y := interior_subset hp.1.1
  have ht := Trace.cutoff_support_depth C hy hp.2.1 hp.2.2
  have hpow : (C.t₀ / 2) ^ m ≤ C.r m s p.2 := by
    rw [BG.Collar_r_eq C hs]
    exact pow_le_pow_left₀ (half_pos C.t₀_pos).le (ht.le.trans (RadiusAux.le_wS s _ hs)) _
  have hl : C.dstar m ≤ 2 * C.r m s p.2 / 3 := by
    change (C.t₀ / 2) ^ m / 4 ≤ _
    linarith [pow_nonneg (half_pos C.t₀_pos).le m]
  have hlo := hp.1.2.2.1
  rw [min_eq_left hl] at hlo
  refine ⟨hp.1.1, hp.1.2.1, ?_, hp.1.2.2.2⟩
  rwa [C.initial_tube_lower m hy]

theorem caseI_initial_sub_cone (S : Setting n) {m : ℕ} {A : ℝ}
    (hA : 2 * S.C.Cdepth / (S.C.c₀ * S.C.dstar m) < A) :
    S.C.Tube m 1 ⊆ cross (S.C.Ω : Set (E n)) S.C.W ∪ S.cone A := by
  intro p hp
  have hd : 0 < S.C.dstar m := div_pos (pow_pos (half_pos S.C.t₀_pos) _) (by norm_num)
  have hlow := hp.2.2.1
  rw [S.C.initial_tube_lower m (interior_subset hp.1)] at hlow
  have hgap : ENNReal.ofReal (S.C.dstar m / 2) < S.C.ed p.1 p.2 :=
    ((ENNReal.ofReal_lt_ofReal_iff hd).mpr (half_lt_self hd)).trans hlow
  exact separated_seed S m hA (interior_subset hp.1) hgap hp.2.2.2.le

theorem caseI_transition_sub_ball (C : Collar n) {K : ℕ → ℝ} (hC : C.Bounded K)
    (m : ℕ) (s : ℝ) :
    caseI_transition C m s ⊆ Metric.ball (0 : P n) (K 0) := by
  intro p hp
  have h₁ := hC.2.2.2.2.2.1 hp.1.2.1
  have h₂ := hC.2.2.2.2.2.1 (C.Y_sub_Ω (interior_subset hp.1.1))
  rw [_root_.Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
  exact ⟨mem_ball_zero_iff.mp h₁, mem_ball_zero_iff.mp h₂⟩

theorem caseI_transition_separation [NeZero n] (K : ℕ → ℝ) (hK : 0 < K 0) (m : ℕ) :
    ∃ δ > (0 : ℝ), ∀ (C : Collar n), C.Bounded K → Convex ℝ (C.Ω : Set (E n)) →
      ∀ s ∈ Ioc (0 : ℝ) 1, ∀ p ∈ caseI_transition C m s, δ ≤ ‖p.1 - p.2‖ := by
  let Λ := (n : ℝ)^2 * K 0 * Real.exp (2 * K 0^2)
  let d₀ := ((K 0)⁻¹ / 2)^m / 4
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hΛ : 0 < Λ := by positivity
  have hd₀ : 0 < d₀ := by positivity
  refine ⟨d₀ / Real.sqrt Λ, div_pos hd₀ (Real.sqrt_pos.mpr hΛ), fun C hC hconv s hs p hp => ?_⟩
  have hy := interior_subset hp.1.1
  have hx := hp.1.2.1
  have ht := Trace.cutoff_support_depth C hy hp.2.1 hp.2.2
  have hpow : (C.t₀ / 2)^m ≤ C.r m s p.2 := by
    rw [BG.Collar_r_eq C hs.1]
    exact pow_le_pow_left₀ (half_pos C.t₀_pos).le (ht.le.trans (RadiusAux.le_wS s _ hs.1)) _
  have hlo : C.dstar m ≤ 2 * C.r m s p.2 / 3 := by
    change (C.t₀ / 2)^m / 4 ≤ _
    linarith [pow_nonneg (half_pos C.t₀_pos).le m]
  have hlow := hp.1.2.2.1
  rw [min_eq_left hlo] at hlow
  have hdlo : d₀ ≤ C.dstar m := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right hC.2.2.2.2.2.2.2.2.2.2.2.1 (by norm_num)) _
  have hseg (t) (ht : t ∈ Icc (0 : ℝ) 1) : p.1 + t • (p.2 - p.1) ∈ C.Ω := by
    have hh := hconv hx (C.Y_sub_Ω hy) (sub_nonneg.mpr ht.2) ht.1 (by ring : 1 - t + t = 1)
    have hEq : p.1 + t • (p.2 - p.1) = (1 - t) • p.1 + t • p.2 := by
      rw [smul_sub, sub_smul, one_smul]
      abel
    rw [hEq]
    exact hh
  have hu (x) (hx : x ∈ C.Ω) (v : E n) :
      gIn C.g x v v ≤ Λ * ‖v‖^2 := (D4Local.collar_metric_elliptic K hK C hC hx v).2
  have he := F2b.ed_le_euc_of_segment C hΛ.le hu hseg
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ Real.sqrt Λ * ‖p.1 - p.2‖)).mp
    ((ENNReal.ofReal_le_ofReal hdlo).trans (hlow.le.trans he))
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hΛ)]
  simpa only [mul_comm] using hreal

/-- The physical-root Green-order bounds of a single cone kernel yield a
uniform transition constant on all of its scaled convex collars. -/
theorem caseI_transition_mass_of_root_majorant (hn : 3 ≤ n)
    (K : ℕ → ℝ) (hK : 0 < K 0) (m : ℕ) {Q : Set (P n)} {F : P n → ℂ}
    {DF : P n → P n →L[ℝ] ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ᵐ p ∂volume.restrict Q, ‖F p‖ ≤ B * ‖p.1 - p.2‖ ^ ((2 : ℝ) - n) ∧
      ‖DF p‖ ≤ B * ‖p.1 - p.2‖ ^ ((1 : ℝ) - n)) :
    ∃ Cprep ≥ (0 : ℝ), ∀ (C : Collar n), C.Bounded K → Convex ℝ (C.Ω : Set (E n)) →
      ∀ s ∈ Ioc (0 : ℝ) 1, ∀ r : ℝ, 0 < r →
        caseI_transition C m s ⊆ C8.pairAffine 0 r ⁻¹' Q →
        let c : ℂ := ((r ^ n * (r ^ 2)⁻¹ : ℝ) : ℂ)
        (∫⁻ p in caseI_transition C m s,
          ‖c * F (C8.pairAffine 0 r p)‖ₑ ^ 2 + ‖c • (r • DF (C8.pairAffine 0 r p))‖ₑ ^ 2) ≤
          ENNReal.ofReal Cprep := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨δ, hδ, hSep⟩ := caseI_transition_separation (n := n) K hK m
  let W := Metric.ball (0 : P n) (K 0)
  have hW : volume W ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  let B₀ := B * δ ^ ((2 : ℝ) - n)
  let B₁ := B * δ ^ ((1 : ℝ) - n)
  have hB₀ : 0 ≤ B₀ := by positivity
  have hB₁ : 0 ≤ B₁ := by positivity
  let M := B₀ ^ 2 + B₁ ^ 2
  have hM : 0 ≤ M := by positivity
  refine ⟨M * (volume W).toReal, by positivity, fun C hC hConv s hs r hr hMap => ?_⟩
  let T := caseI_transition C m s
  let A := C8.pairAffine (0 : E n) r
  let c : ℂ := ((r ^ n * (r ^ 2)⁻¹ : ℝ) : ℂ)
  have hnormc : ‖c‖ = r ^ n * (r ^ 2)⁻¹ := by dsimp [c]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hT : MeasurableSet T := by
    change MeasurableSet (C.Tube m s ∩ (Prod.snd ⁻¹' (tsupport (fderiv ℝ C.χ) ∩ C.Wᶜ)))
    exact (C.enode_tube_open m s).measurableSet.inter
      (measurable_snd ((isClosed_tsupport _).measurableSet.inter C.W_open.measurableSet.compl))
  have hpull : ∀ᵐ p ∂volume.restrict (A ⁻¹' Q),
      ‖F (A p)‖ ≤ B * ‖(A p).1 - (A p).2‖ ^ ((2 : ℝ) - n) ∧
      ‖DF (A p)‖ ≤ B * ‖(A p).1 - (A p).2‖ ^ ((1 : ℝ) - n) :=
    (C8.pairAffine_ae_iff (a := (0 : E n)) hr).mpr hF
  have hpt : ∀ᵐ p ∂volume.restrict T,
    ‖c * F (A p)‖ ≤ B₀ ∧ ‖c • (r • DF (A p))‖ ≤ B₁ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hMap hpull, ae_restrict_mem hT] with p hp ht
    have hsep := hSep C hC hConv s hs p ht
    have hdist : ‖(A p).1 - (A p).2‖ = r * ‖p.1 - p.2‖ := by
      rw [C8.pairAffine_diff, norm_smul, Real.norm_of_nonneg hr.le]
    rw [hdist, Real.mul_rpow hr.le (norm_nonneg _), Real.mul_rpow hr.le (norm_nonneg _)] at hp
    have hk₀ : (2 : ℝ) - n ≤ 0 := by exact sub_nonpos.mpr (by exact_mod_cast (show 2 ≤ n by omega))
    have hk₁ : (1 : ℝ) - n ≤ 0 := by exact sub_nonpos.mpr (by exact_mod_cast (show 1 ≤ n by omega))
    have hP₀ := Real.rpow_le_rpow_of_nonpos hδ hsep hk₀
    have hP₁ := Real.rpow_le_rpow_of_nonpos hδ hsep hk₁
    have hscale₀ : ‖c‖ * r ^ ((2 : ℝ) - n) = 1 := by
      simpa only [hnormc, pow_zero, mul_one, Nat.cast_zero, sub_zero] using
        (caseI_scale_power_cancel (n := n) hr 0)
    have hscale₁ : ‖c‖ * r * r ^ ((1 : ℝ) - n) = 1 := by
      have he : (2 : ℝ) - n - 1 = 1 - n := by ring
      simpa only [hnormc, pow_one, Nat.cast_one, he] using (caseI_scale_power_cancel (n := n) hr 1)
    constructor
    · rw [norm_mul]
      calc
        _ ≤ ‖c‖ * (B * (r ^ ((2 : ℝ) - n) * ‖p.1-p.2‖ ^ ((2 : ℝ) - n))) :=
          mul_le_mul_of_nonneg_left hp.1 (norm_nonneg _)
        _ = B * ‖p.1-p.2‖ ^ ((2 : ℝ) - n) := by
          rw [show ‖c‖ * (B * (r ^ ((2 : ℝ) - n) * ‖p.1-p.2‖ ^ ((2 : ℝ) - n))) =
            (‖c‖ * r ^ ((2 : ℝ) - n)) * (B * ‖p.1-p.2‖ ^ ((2 : ℝ) - n)) by ring,
            hscale₀, one_mul]
        _ ≤ B₀ := mul_le_mul_of_nonneg_left hP₀ hB
    · rw [norm_smul, norm_smul, Real.norm_of_nonneg hr.le, ← mul_assoc]
      calc
        _ ≤ (‖c‖ * r) * (B * (r ^ ((1 : ℝ) - n) * ‖p.1-p.2‖ ^ ((1 : ℝ) - n))) :=
          mul_le_mul_of_nonneg_left hp.2 (by positivity)
        _ = B * ‖p.1-p.2‖ ^ ((1 : ℝ) - n) := by
          rw [show (‖c‖ * r) * (B * (r ^ ((1 : ℝ) - n) * ‖p.1-p.2‖ ^ ((1 : ℝ) - n))) =
            (‖c‖ * r * r ^ ((1 : ℝ) - n)) * (B * ‖p.1-p.2‖ ^ ((1 : ℝ) - n)) by ring,
            hscale₁, one_mul]
        _ ≤ B₁ := mul_le_mul_of_nonneg_left hP₁ hB
  change (∫⁻ p in T, ‖c * F (A p)‖ₑ ^ 2 + ‖c • (r • DF (A p))‖ₑ ^ 2) ≤ _
  have hle : ∀ᵐ p ∂volume.restrict T,
      ‖c * F (A p)‖ₑ ^ 2 + ‖c • (r • DF (A p))‖ₑ ^ 2 ≤ ENNReal.ofReal M := by
    filter_upwards [hpt] with p hp
    have h₀ : ‖c * F (A p)‖ₑ ≤ ENNReal.ofReal B₀ :=
      (ENNReal.le_ofReal_iff_toReal_le eNorm_ne_top hB₀).mpr (by simpa only [toReal_eNorm] using hp.1)
    have h₁ : ‖c • (r • DF (A p))‖ₑ ≤ ENNReal.ofReal B₁ :=
      (ENNReal.le_ofReal_iff_toReal_le eNorm_ne_top hB₁).mpr (by simpa only [toReal_eNorm] using hp.2)
    dsimp [M]
    rw [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ENNReal.ofReal_pow hB₀, ENNReal.ofReal_pow hB₁]
    gcongr
  calc
    _ ≤ ∫⁻ _ in T, ENNReal.ofReal M := lintegral_mono_ae hle
    _ = ENNReal.ofReal M * volume T := by rw [lintegral_const, Measure.restrict_apply_univ]
    _ ≤ ENNReal.ofReal M * volume W := by
      exact mul_le_mul' le_rfl (measure_mono (caseI_transition_sub_ball C hC m s))
    _ = ENNReal.ofReal (M * (volume W).toReal) := by rw [ENNReal.ofReal_mul hM, ENNReal.ofReal_toReal hW]

private noncomputable def caseI_restrictLp {A B : Set (E n)} (h : A ⊆ B) :
    Lp ℂ 2 (volume.restrict B) →L[ℂ] Lp ℂ 2 (volume.restrict A) := by
  let P : Lp ℂ 2 (volume.restrict B) →L[ℝ] Lp ℂ 2 (volume.restrict A) := Lp.restrictOfSubsetL h
  let Q : Lp ℂ 2 (volume.restrict B) →ₗ[ℂ] Lp ℂ 2 (volume.restrict A) := {
    toFun := P
    map_add' := P.map_add
    map_smul' c f := by
      simp only [RingHom.id_apply]
      apply Lp.ext
      filter_upwards [Lp.coeFn_restrictOfSubsetL h (c • f), Lp.coeFn_smul c (P f),
        Lp.coeFn_restrictOfSubsetL h f,
        (Lp.coeFn_smul c f).filter_mono (ae_mono (Measure.restrict_mono h le_rfl))] with x hx₁ hx₂ hx₃ hx₄
      change P (c • f) x = (c • P f) x
      rw [hx₁, hx₂, hx₄, Pi.smul_apply, Pi.smul_apply, hx₃] }
  exact Q.mkContinuous 1 (fun f => P.le_of_opNorm_le (Lp.norm_restrictOfSubsetL_le h) f)

/-- The uniform bound required of a single genuine cone extension at one
dilation. The extension and its weak derivative are chosen before the scale. -/
@[expose] def CaseITransitionMass (F : CaseI n) (m : ℕ) (Cprep : ℝ) : Prop :=
  ∃ A : ℝ, 2 * F.S.C.Cdepth / (F.S.C.c₀ * F.S.C.dstar m) < A ∧
    ∃ N : Opens (P n), F.S.cone A ⊆ N ∧ (N : Set (P n)) ⊆ offDiag ∧
      (N : Set (P n)) ⊆ (F.S.C.Ω : Set (E n)) ×ˢ F.S.C.Ω ∧
      ∃ (H' : P n → ℂ) (DH : P n → P n →L[ℝ] ℂ),
        WeakMixed F.S.L₁ F.S.L₂ F.S.B (cross (F.S.C.Ω : Set (E n)) F.S.C.W ∪ N) F.S.G H' ∧
        H' =ᵐ[volume.restrict (cross (F.S.C.Ω : Set (E n)) F.S.C.W)] F.S.H ∧
        (∀ V : Opens (P n), (V : Set (P n)) ⊆ cross (F.S.C.Ω : Set (E n)) F.S.C.W ∪ N →
          TauCeti.HasWeakFDerivOn volume V H' DH) ∧
        ∀ s ∈ Ioc (0 : ℝ) 1, (∫⁻ p in caseI_transition F.S.C m s, ‖H' p‖ₑ ^ 2 + ‖DH p‖ₑ ^ 2) ≤
          ENNReal.ofReal Cprep

/-- The first weak product jet of the common cone extension transforms by the
same amplitude as the kernel and one power of the coordinate dilation. -/
theorem caseI_weak_fderiv_atScale {r : ℝ} (hr : 0 < r) {U V : Opens (P n)}
    (hUV : MapsTo (C8.pairAffine (0 : E n) r) (U : Set (P n)) (V : Set (P n)))
    {f : P n → ℂ} {df : P n → P n →L[ℝ] ℂ}
    (hf : TauCeti.HasWeakFDerivOn volume V f df) (c : ℂ) :
    TauCeti.HasWeakFDerivOn volume U (fun p => c * f (C8.pairAffine 0 r p))
      (fun p => c • (r • df (C8.pairAffine 0 r p))) := by
  let := ENodeE1Reg.instAddHaarP (n := n)
  let T : P n ≃L[ℝ] P n :=
    (LinearEquiv.smulOfNeZero ℝ (P n) r hr.ne' : P n ≃ₗ[ℝ] P n).toContinuousLinearEquiv
  have hT (p : P n) : T p = C8.pairAffine 0 r p := by
    change r • p = _
    simp [C8.pairAffine, GB.affine]
    rfl
  have hh := hf.comp_continuousLinearEquiv_add T 0 (U := U)
    (by intro z hz; simpa [hT] using hUV hz)
  let M : ℂ →L[ℝ] ℂ := (c • ContinuousLinearMap.id ℝ ℂ)
  convert hh.clm_comp M using 1
  · funext p
    change c * f (C8.pairAffine 0 r p) = c * f (T p + 0)
    rw [add_zero, hT]
  · funext p
    apply ContinuousLinearMap.ext
    intro v
    change c * (r • df (C8.pairAffine 0 r p) v) = c * df (T p + 0) (T v)
    have hv : T v = r • v := rfl
    rw [add_zero, hT p, hv, map_smul]



/-- Uniform normalized mass on bounded shells separated from the diagonal.
The physical function and weak derivative are fixed before choosing a scale. -/
@[expose] def CaseIUniformRootMass (Q : Set (P n)) (F : P n → ℂ)
    (DF : P n → P n →L[ℝ] ℂ) : Prop :=
  ∀ R > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ Cprep ≥ (0 : ℝ), ∀ r > (0 : ℝ),
    let A := C8.pairAffine (0 : E n) r
    let c : ℂ := ((r^n * (r^2)⁻¹ : ℝ) : ℂ)
    (∫⁻ p in (_root_.Metric.closedBall (0 : P n) R ∩ {p | δ ≤ ‖p.1-p.2‖}) ∩ A ⁻¹' Q,
      ‖c * F (A p)‖ₑ ^ 2 + ‖c • (r • DF (A p))‖ₑ ^ 2) ≤ ENNReal.ofReal Cprep

theorem caseI_transition_mass_of_root_mass (hn : 3 ≤ n)
    (K : ℕ → ℝ) (hK : 0 < K 0) (m : ℕ) {Q : Set (P n)} {F : P n → ℂ}
    {DF : P n → P n →L[ℝ] ℂ} (hF : CaseIUniformRootMass Q F DF) :
    ∃ Cprep ≥ (0 : ℝ), ∀ (C : Collar n), C.Bounded K → Convex ℝ (C.Ω : Set (E n)) →
      ∀ s ∈ Ioc (0 : ℝ) 1, ∀ r : ℝ, 0 < r →
        caseI_transition C m s ⊆ C8.pairAffine 0 r ⁻¹' Q →
        let c : ℂ := ((r ^ n * (r ^ 2)⁻¹ : ℝ) : ℂ)
        (∫⁻ p in caseI_transition C m s,
          ‖c * F (C8.pairAffine 0 r p)‖ₑ ^ 2 + ‖c • (r • DF (C8.pairAffine 0 r p))‖ₑ ^ 2) ≤
          ENNReal.ofReal Cprep := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨δ,hδ,hSep⟩ := caseI_transition_separation (n := n) K hK m
  obtain ⟨Cprep,hCprep,hMass⟩ := hF (K 0) hK δ hδ
  refine ⟨Cprep,hCprep, fun C hC hConv s hs r hr hMap => ?_⟩
  have hSub : caseI_transition C m s ⊆
      (_root_.Metric.closedBall (0 : P n) (K 0) ∩ {p | δ ≤ ‖p.1-p.2‖}) ∩ C8.pairAffine 0 r ⁻¹' Q :=
    fun p hp => ⟨⟨_root_.Metric.ball_subset_closedBall (caseI_transition_sub_ball C hC m s hp),
      hSep C hC hConv s hs p hp⟩,hMap hp⟩
  exact (lintegral_mono_set hSub).trans (hMass r hr)

set_option linter.unusedVariables false in
/-- Quantitative C8 on the normalized undilated chart. The covered region is
one cone and the original cross, with the same representative and first weak
jet on the entire region. The two powers are in the physical Euclidean
separation. -/
@[expose] def CaseIPhysicalConeRate (n : ℕ) : Prop :=
  ∀ (hn : 3 ≤ n) (I : Interface n)
    (g : Fin 2 → MetricField n) (hg : ∀ j, SmoothElliptic I.U (g j)) (hg0 : ∀ j, g j 0 = 1)
    (om : Fin 2 → E n → ℂ) (hω : ∀ j, ContDiffOn ℝ ∞ (om j) I.U)
    (hω₁ : ∀ j x, x ∈ I.U → ‖om j x‖ = 1) (hω0 : ∀ j, om j 0 = 1)
    (b : Fin 2 → E n → Fin n → ℂ) (hb : ∀ j i, ContDiffOn ℝ ∞ (fun x => b j x i) I.U)
    (hdiv : ∀ j x, x ∈ I.U → ∑ i, d1 (fun z => b j z i) i x = 0)
    (hab : ∀ x ∈ I.W, Dbal (om 0) (g 0) x = Dbal (om 1) (g 1) x ∧ b 0 x = b 1 x)
    (G H : P n → ℂ) (hvan : I.Vanishes H)
    (hbound : ∃ B : ℝ, ∃ V ∈ 𝓝 (0 : E n),
      ∀ᵐ p ∂volume.restrict (I.X ∩ V ×ˢ V), ‖H p‖ ≤ B * ‖p.1-p.2‖ ^ ((2 : ℝ) - n)),
    let L := fun j => balancedOp (Dbal (om j) (g j)) (b j)
    let B := fun φ => (L 1).app φ - (L 0).app φ
    GreenKernel (L 0) I.U G → ContDiffOn ℝ ∞ G (C8.Src.UU I.U) →
    (∀ Q ⊆ (I.U : Set (E n)), IsCompact Q → ∀ k : ℕ, ∃ D : ℝ,
      ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y →
        ‖iteratedFDeriv ℝ k G (x,y)‖ ≤ D * ‖x-y‖ ^ ((2 : ℝ) - n - k)) →
    WeakMixed (L 0) (L 1) B I.X G H →
    ∀ A : ℝ, 1 < A → ∃ UA ∈ 𝓝 (0 : E n), UA ⊆ I.U ∧ ∃ O : Opens (P n),
      coneSet I.U I.W (g 0) UA A ⊆ O ∧ (O : Set (P n)) ⊆ offDiag ∧
      ∃ (F : P n → ℂ) (DF : P n → P n →L[ℝ] ℂ),
        WeakMixed (L 0) (L 1) B (I.X ∪ O) G F ∧
        F =ᵐ[volume.restrict I.X] H ∧
        TauCeti.HasWeakFDerivOn volume
          (⟨I.X ∪ (O : Set (P n)), (C8.interface_cross_open I).union O.isOpen⟩ : Opens (P n)) F DF ∧
        CaseIUniformRootMass ((I.X ∪ (O : Set (P n))) ∩ UA ×ˢ UA) F DF

set_option maxHeartbeats 1800000 in
/-- Construct a sequence of genuine Case I collars on a root chart already
normalized at the origin. The sequence has uniform coefficient bounds,
cone extensions and a valid zero-scale implication. -/
theorem caseI_normalized_sequence {q : Prop} (hRate : q → CaseIPhysicalConeRate n) (hn : 3 ≤ n) (I : Interface n)
    {g : Fin 2 → MetricField n} (hg : ∀ j, SmoothElliptic I.U (g j))
    (hg0 : ∀ j, g j 0 = 1)
    (htan : ∃ a > (0 : ℝ), ∀ v : E n, fderiv ℝ I.ρ 0 v = a * v ⟨n - 1, by omega⟩)
    {om : Fin 2 → E n → ℂ} (hω : ∀ j, ContDiffOn ℝ ∞ (om j) I.U)
    (hω₁ : ∀ j x, x ∈ I.U → ‖om j x‖ = 1) (hω0 : ∀ j, om j 0 = 1)
    {b : Fin 2 → E n → Fin n → ℂ} (hb : ∀ j i, ContDiffOn ℝ ∞ (fun x => b j x i) I.U)
    (hdiv : ∀ j x, x ∈ I.U → ∑ i, d1 (fun z => b j z i) i x = 0)
    (hab : ∀ x ∈ I.W, Dbal (om 0) (g 0) x = Dbal (om 1) (g 1) x ∧ b 0 x = b 1 x)
    {Uf Vf : Fin 2 → Fin n → E n → ℂ}
    (hUs : ∀ j l, ContDiffOn ℝ ∞ (Uf j l) I.U) (hVs : ∀ j l, ContDiffOn ℝ ∞ (Vf j l) I.U)
    (hUW : ∀ l, ∀ x ∈ I.W, Uf 0 l x = Uf 1 l x)
    (hVW : ∀ l, ∀ x ∈ I.W, Vf 0 l x = Vf 1 l x)
    (hRe : ∀ j l, ∀ x ∈ I.U, (Uf j l x).re = x l)
    (hU0 : ∀ j l, Uf j l 0 = 0 ∧ ∀ k, d1 (Uf j l) k 0 = if l = k then 1 else 0)
    (hV0 : ∀ j l, Vf j l 0 = 0 ∧ ∀ k, d1 (Vf j l) k 0 = if l = k then 1 else 0)
    {G H : P n → ℂ} (hvan : I.Vanishes H)
    (hbound : q → ∃ B : ℝ, ∃ V ∈ 𝓝 (0 : E n),
      ∀ᵐ p ∂volume.restrict (I.X ∩ V ×ˢ V), ‖H p‖ ≤ B * ‖p.1-p.2‖ ^ ((2 : ℝ) - n)) :
    let L := fun j => balancedOp (Dbal (om j) (g j)) (b j)
    GreenKernel (L 0) I.U G →
    WeakMixed (L 0) (L 1) (fun φ => (L 1).app φ - (L 0).app φ) I.X G H →
    (∀ j l, ∀ x ∈ I.U, (L j).app (Uf j l) x = 0) →
    (∀ j l, ∀ x ∈ I.U, (L j).appT (Vf j l) x = 0) →
    ∃ (K : ℕ → ℝ) (Kc CG DG : ℝ), 0 < K 0 ∧ 0 ≤ Kc ∧ 0 ≤ DG ∧ ∀ m : ℕ, 0 < m →
      ∃ Fs : ℕ → CaseI n, (∀ j, (Fs j).S.Std K Kc ∧ (Fs j).S.CoeffBound2 Kc ∧
        (Fs j).S.DilOf I G H ∧ (Fs j).S.C.GreenBd CG (Fs j).S.G ∧ CaseIScaledBounds (Fs j) DG ∧
        Convex ℝ ((Fs j).S.C.Ω : Set (E n)) ∧
        (∀ x ∈ (Fs j).S.C.Ω, ∀ a, ∃ w : ℂ, ‖w‖ = 1 ∧
          (Fs j).D a x = Dbal (fun _ => w) ((Fs j).S.C.gm a) x) ∧
        ∃ A : ℝ, 2 * (Fs j).S.C.Cdepth / ((Fs j).S.C.c₀ * (Fs j).S.C.dstar m) < A ∧
          (Fs j).S.ExtendsTo ((Fs j).S.cone A)) ∧ CaseI.Conv Fs ∧ (q → ∃ Cprep, ∀ j, CaseITransitionMass (Fs j) m Cprep) ∧
      ((∃ j, ∀ y ∈ (Fs j).S.C.Y, (Fs j).Jr y ≤ rS m 0 ((Fs j).S.C.t y) ^ (((n : ℝ) + 1) / 2)) →
        ∃ V ∈ 𝓝 (0 : E n), ∀ x ∈ V, Dbal (om 0) (g 0) x = Dbal (om 1) (g 1) x ∧ b 0 x = b 1 x) := by
  dsimp only
  intro hG hH hUeq hVeq
  let : NeZero n := ⟨by omega⟩
  have hω₀ (j : Fin 2) (x : E n) (hx : x ∈ I.U) : om j x ≠ 0 := by
    intro hz
    simpa [hz] using hω₁ j x hx
  have hn2 : 2 ≤ n := by omega
  let D := fun j => Dbal (om j) (g j)
  let L := fun j => balancedOp (D j) (b j)
  have hL (j : Fin 2) : (L j).Admissible I.U := caseI_balanced_admissible (hg j) (hω j) (hω₀ j) (hb j)
  have hD0 (j : Fin 2) : D j 0 = 1 := by
    ext i k
    simp [D, Dbal, Dg, Jg, cplx, hg0, hω0, Matrix.one_apply]
  have hN : {x : E n | x ∈ I.U ∧
      (caseI_frameMatrix (Uf 1) x).det ≠ 0 ∧ (caseI_frameMatrix (Vf 0) x).det ≠ 0} ∈ 𝓝 0 := by
    change ((I.U : Set (E n)) ∩ ({x | (caseI_frameMatrix (Uf 1) x).det ≠ 0} ∩ {x | (caseI_frameMatrix (Vf 0) x).det ≠ 0})) ∈ 𝓝 0
    refine Filter.inter_mem (I.U.isOpen.mem_nhds I.zero_mem) (Filter.inter_mem ?_ ?_)
    · exact caseI_frame_det_near_zero I.zero_mem (hUs 1) (fun l => (hU0 1 l).2)
    · exact caseI_frame_det_near_zero I.zero_mem (hVs 0) (fun l => (hV0 0 l).2)
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.mp hN
  let Q := Metric.closedBall (0 : E n) (ρ / 2)
  have hQ : IsCompact Q := isCompact_closedBall _ _
  have hQsub : Q ⊆ Metric.ball (0 : E n) ρ := Metric.closedBall_subset_ball (half_lt_self hρ)
  have hQU : Q ⊆ I.U := fun x hx => (hρU (hQsub hx)).1
  obtain ⟨Kc, hKc, hCoeff⟩ := Setting.coeffBounds_of_scale (hL 0) (hL 1) hQ hQU
  obtain ⟨ε, t₀, R₀, R, lam₀, K, hlam₀, hcollar⟩ :=
    collar_exists_std hn2 I (g 0) (g 1) (hg 0) (hg 1) ⟨hg0 0, hg0 1⟩ htan
  have hK : 0 < K 0 := by
    obtain ⟨C, _, _, _, _, _, hC, _⟩ := hcollar (lam₀/2) ⟨half_pos hlam₀, half_lt_self hlam₀⟩
    exact D4Local.K0_pos C hC
  obtain ⟨G', hGe, hGc, hG', hH', hGb, hRootCone⟩ :=
    caseI_cone_preparation hn I hg ((hg0 0).trans (hg0 1).symm) hω hω₀ hb hdiv hG hH
  obtain ⟨M₀, hM₀⟩ := hGb Q hQU hQ 0
  obtain ⟨M₁, hM₁⟩ := hGb Q hQU hQ 1
  obtain ⟨M₂, hM₂⟩ := hGb Q hQU hQ 2
  let CG := M₀ + M₁
  let DG := max 0 (max M₁ M₂)
  have hDG : 0 ≤ DG := le_max_left _ _
  refine ⟨K, Kc, CG, DG, hK, hKc, hDG, fun m hm => ?_⟩
  let d₀ := ((K 0)⁻¹ / 2) ^ m / 4
  let a₀ := 2 * K 0 / ((K 0)⁻¹ * d₀) + 1
  have hd₀ : 0 < d₀ := by positivity
  have ha₀ : 0 < a₀ := by positivity
  obtain ⟨ρ₁, hρ₁, a₁, ha₁, hConeScale⟩ := caseIII_cone_atScale_uniform I (hg 0) a₀ ha₀
  have hConeChoice : ∃ UA ∈ 𝓝 (0 : E n), UA ⊆ I.U ∧ ∃ ON : Opens (P n),
      coneSet I.U I.W (g 0) UA a₁ ⊆ ON ∧ (ON : Set (P n)) ⊆ offDiag ∧
      ∃ (H' : P n → ℂ) (DF : P n → P n →L[ℝ] ℂ),
        WeakMixed (L 0) (L 1) (fun φ => (L 1).app φ - (L 0).app φ) (I.X ∪ ON) G' H' ∧
        H' =ᵐ[volume.restrict I.X] H ∧
        (q → TauCeti.HasWeakFDerivOn volume
          (⟨I.X ∪ (ON : Set (P n)), (C8.interface_cross_open I).union ON.isOpen⟩ : Opens (P n)) H' DF ∧
          CaseIUniformRootMass ((I.X ∪ (ON : Set (P n))) ∩ UA ×ˢ UA) H' DF) := by
    by_cases hq : q
    · obtain ⟨UA, hUA, hUAI, ON, hCO, hONd, H', DF, hHCO, hHagree, hDF, hBound⟩ :=
        hRate hq hn I g hg hg0 om hω hω₁ hω0 b hb hdiv hab G' H hvan (hbound hq)
          hG' hGc hGb hH' a₁ ha₁
      exact ⟨UA, hUA, hUAI, ON, hCO, hONd, H', DF, hHCO, hHagree, fun _ => ⟨hDF, hBound⟩⟩
    · obtain ⟨UA, hUA, hUAI, ON, hON, hCO, hONd, H', hHCO, hHagree⟩ := hRootCone a₁ ha₁
      exact ⟨UA, hUA, hUAI, ⟨ON, hON⟩, hCO, hONd, H', 0, hHCO, hHagree, fun h => (hq h).elim⟩
  obtain ⟨UA, hUA, _, O₁, hCO, hONdiag, H', DF, hHCO, hHagree, hQBound⟩ := hConeChoice
  let ON : Set (P n) := O₁
  have hON := O₁.isOpen
  let Qcone := (I.X ∪ ON) ∩ UA ×ˢ UA
  have hNormMass : ∃ Cprep, q → ∀ (C : Collar n), C.Bounded K → Convex ℝ (C.Ω : Set (E n)) →
      ∀ s ∈ Ioc (0 : ℝ) 1, ∀ r : ℝ, 0 < r → caseI_transition C m s ⊆ C8.pairAffine 0 r ⁻¹' Qcone →
      let c : ℂ := ((r ^ n * (r ^ 2)⁻¹ : ℝ) : ℂ)
      (∫⁻ p in caseI_transition C m s, ‖c * H' (C8.pairAffine 0 r p)‖ₑ ^ 2 +
        ‖c • (r • DF (C8.pairAffine 0 r p))‖ₑ ^ 2) ≤ ENNReal.ofReal Cprep := by
    by_cases hq : q
    · obtain ⟨_, hbound⟩ := hQBound hq
      obtain ⟨Cprep, _, hM⟩ := caseI_transition_mass_of_root_mass hn K hK m hbound
      exact ⟨Cprep, fun _ => hM⟩
    · exact ⟨0, fun h => (hq h).elim⟩
  obtain ⟨Cprep, hNormMass⟩ := hNormMass
  obtain ⟨e, he, hEUA⟩ := Metric.mem_nhds_iff.mp hUA
  let e₀ := min (ρ/2) (min (ρ₁/4) e)
  have he₀ : 0 < e₀ := lt_min (half_pos hρ) (lt_min (by positivity) he)
  let r₀ := min (lam₀/2) (min 1 (e₀ / (K 0 + 1)))
  have hr₀ : 0 < r₀ := lt_min (half_pos hlam₀) (lt_min one_pos (by positivity))
  let r := fun j : ℕ => r₀ / ((j + 1 : ℕ) : ℝ)
  have hr (j : ℕ) : 0 < r j := by dsimp [r]; positivity
  have hrle (j : ℕ) : r j ≤ r₀ := div_le_self hr₀.le (by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le j)))
  have hr1 (j : ℕ) : r j ≤ 1 := (hrle j).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrlam (j : ℕ) : r j < lam₀ := (hrle j).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hlam₀))
  have hlim : Tendsto r atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hper (j : ℕ) :
      ∃ F : CaseI n, (F.S.Std K Kc ∧ F.S.CoeffBound2 Kc ∧ F.S.DilOf I G H ∧
        ∃ A : ℝ, 2 * F.S.C.Cdepth / (F.S.C.c₀ * F.S.C.dstar m) < A ∧ F.S.ExtendsTo (F.S.cone A)) ∧
      F.S.C.GreenBd CG F.S.G ∧ CaseIScaledBounds F DG ∧ Convex ℝ (F.S.C.Ω : Set (E n)) ∧
      (∀ x ∈ F.S.C.Ω, ∀ a, ∃ w : ℂ, ‖w‖ = 1 ∧ F.D a x = Dbal (fun _ => w) (F.S.C.gm a) x) ∧
      (∀ a, F.D a = fun x => D a (r j • x)) ∧
      (∀ a, F.bb a = fun x i => (r j : ℂ) * b a (r j • x) i) ∧
      (∀ a l, F.U a l = fun x => (r j : ℂ)⁻¹ * Uf a l (r j • x)) ∧
      (∀ a l, F.V a l = fun x => (r j : ℂ)⁻¹ * Vf a l (r j • x)) ∧
      (∀ y ∈ F.S.C.Ω, (caseI_frameMatrix (F.U 1) y).det ≠ 0) ∧
      (q → CaseITransitionMass F m Cprep) := by
    obtain ⟨C, _, _, _, _, _, hC, hMap, hW, hStd, hMarg, hConv⟩ := hcollar (r j) ⟨hr j, hrlam j⟩
    have hsmall (x) (hx : x ∈ C.Ω) : r j • x ∈ Metric.ball (0 : E n) e₀ := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (hr j).le]
      have hxb := mem_ball_zero_iff.mp (hC.2.2.2.2.2.1 hx)
      have hrb : r j * (K 0 + 1) ≤ e₀ :=
        (le_div_iff₀ (by positivity)).mp ((hrle j).trans ((min_le_right _ _).trans (min_le_right _ _)))
      nlinarith [mul_lt_mul_of_pos_left hxb (hr j)]
    have hQmap (x) (hx : x ∈ C.Ω) : r j • x ∈ Q :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_left _ _) (hsmall x hx))
    have hmap (x) (hx : x ∈ C.Ω) : r j • x ∈ I.U := (hMap x hx).1
    have hgm (a) (x) (hx : x ∈ C.Ω) : C.gm a x = g a (r j • x) := by
      fin_cases a
      · exact (hMap x hx).2.1
      · exact (hMap x hx).2.2
    let F := caseI_data_atScale I C (hr j) hg hω hω₀ hb hdiv hab hGc hmap hgm hW
      hUs hVs hUW hVW hRe
      (fun x hx => (hρU (hQsub (hQmap x hx))).2.1)
      (fun x hx => (hρU (hQsub (hQmap x hx))).2.2)
      hG' hH' hUeq hVeq
    let c : ℂ := (((r j)^n * ((r j)^2)⁻¹ : ℝ) : ℂ)
    have hS : F.S.C = C := rfl
    have hDe : F.S.DilOf I G H := by
      refine ⟨r j, c, c, G', hr j, hmap, hW, hGe, hGc.of_le (by simp), ?_, ?_⟩
      · intro p _
        change c * G' (C8.pairAffine 0 (r j) p) = _
        simp [C8.pairAffine, GB.affine]
      · intro p
        change c * H (C8.pairAffine 0 (r j) p) = _
        simp [C8.pairAffine, GB.affine]
    have hCoeff' := hCoeff F.S 0 (r j) (hr j) (hr1 j)
      (fun x hx => by simpa [GB.affine] using hQmap x (show x ∈ C.Ω from hx))
      (fun _ _ => ⟨rfl, rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl, rfl⟩)
    have hStd' : F.S.Std K Kc := ⟨hC, hCoeff'.1, van_of_dilation F.S I G H hDe hvan,
      ⟨_, _, _, F.source_form⟩, hStd, hMarg⟩
    have hDepth : 2 * C.Cdepth / (C.c₀ * C.dstar m) < a₀ := by
      have hdlo : d₀ ≤ C.dstar m := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_right hC.2.2.2.2.2.2.2.2.2.2.2.1 (by norm_num)) _
      have hden : (K 0)⁻¹ * d₀ ≤ C.c₀ * C.dstar m :=
        mul_le_mul hC.2.2.2.2.2.2.2.2.1 hdlo hd₀.le C.c₀_pos.le
      have he' : 2 * C.Cdepth / (C.c₀ * C.dstar m) ≤ 2 * K 0 / ((K 0)⁻¹ * d₀) := by
        calc
          _ ≤ 2 * K 0 / (C.c₀ * C.dstar m) :=
            div_le_div_of_nonneg_right (by linarith [hC.2.2.2.2.2.2.2.2.2.1])
              (le_trans (by positivity) hden)
          _ ≤ _ := by gcongr
      exact he'.trans_lt (lt_add_one _)
    let N := C8.pairAffine 0 (r j) ⁻¹' ON ∩ ((C.Ω : Set (E n)) ×ˢ C.Ω)
    let H₀ := fun p => c * H' (C8.pairAffine 0 (r j) p)
    have hNsub : F.S.cone a₀ ⊆ N := by
      have hinc := hConeScale F.S (hr j) (fun x hx =>
        Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) (hsmall x hx))
        (hgm 0) hW hConv UA (fun x hx =>
          hEUA (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) (hsmall x hx)))
      intro p hp
      refine ⟨?_, hp.1, hp.2.1⟩
      simpa [ON, C8.pairAffine, GB.affine] using hCO (hinc hp)
    obtain ⟨hN, hNd, hH₀, hH₀eq⟩ := caseI_setting_cone_model_atScale I C (hr j) hg hω hω₀ hb hdiv
      hGc hmap hgm hW hON hONdiag hHagree hG' hH' hHCO
    have hCone : F.S.ExtendsTo (F.S.cone a₀) :=
      ⟨N, hN, hNsub, hNd, inter_subset_right, H₀, hH₀, hH₀eq⟩
    have hGreen : F.S.C.GreenBd CG F.S.G :=
      caseI_green_atScale hn C hGc hQU
        (fun x hx y hy hxy => by simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero] using hM₀ x hx y hy hxy)
        (fun x hx y hy hxy => by simpa only [norm_iteratedFDeriv_one, Nat.cast_one] using hM₁ x hx y hy hxy)
        (hr j) hQmap
    have hsmooth : ContDiffOn ℝ ∞ F.S.G (C8.Src.UU C.Ω) := by
      change ContDiffOn ℝ ∞ (fun p => c * G' (C8.pairAffine 0 (r j) p)) (C8.Src.UU C.Ω)
      apply contDiffOn_const.mul (hGc.comp (C8.pairAffine_smooth 0 (r j)).contDiffOn ?_)
      intro p hp
      have he : ∀ z : E n, GB.affine 0 (r j) z = r j • z := by simp [GB.affine]
      exact ⟨⟨by simpa [C8.pairAffine, he] using hmap _ hp.1.1,
        by simpa [C8.pairAffine, he] using hmap _ hp.1.2⟩, by
          simpa [C8.pairAffine, he, offDiag] using (smul_right_injective _ (hr j).ne').ne hp.2⟩
    have hJet (k) (hk : k ∈ ({1, 2} : Set ℕ)) (p) (hp : p ∈ C8.Src.UU C.Ω) :
        ‖iteratedFDeriv ℝ k F.S.G p‖ ≤ DG * ‖p.1-p.2‖ ^ ((2 : ℝ) - n - k) := by
      apply caseI_green_jet_atScale hGc hQU k _ (hr j) (hQmap _ hp.1.1) (hQmap _ hp.1.2) hp.2
      intro x hx y hy hxy
      simp only [mem_insert_iff, mem_singleton_iff] at hk
      rcases hk with rfl | rfl
      · exact (hM₁ x hx y hy hxy).trans (mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_right _ _)) (Real.rpow_nonneg (norm_nonneg _) _))
      · exact (hM₂ x hx y hy hxy).trans (mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right _ _)) (Real.rpow_nonneg (norm_nonneg _) _))
    have hκs (a : Fin 2) : ContDiffOn ℝ ∞ (F.S.κ a) C.Ω := by
      change ContDiffOn ℝ ∞ ((fun x => om a x * (Jg (g a) x : ℂ)) ∘ GB.affine 0 (r j)) C.Ω
      apply ((hω a).mul (Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_Jg (hg a)))).comp
        (GB.affine_contDiff 0 (r j)).contDiffOn
      intro x hx
      simpa [GB.affine] using hmap x hx
    have hκn (a) (x) (hx : x ∈ C.Ω) : ‖F.S.κ a x‖ = Jg (C.gm a) x := by
      change ‖om a (GB.affine 0 (r j) x) * (Jg (g a) (GB.affine 0 (r j) x) : ℂ)‖ = _
      rw [show GB.affine 0 (r j) x = r j • x by simp [GB.affine], norm_mul, hω₁ _ _ (hmap x hx),
        one_mul, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ Jg (g a) (r j • x) from Real.sqrt_nonneg _)]
      simp [Jg, hgm a x hx]
    refine ⟨F, ⟨hStd', hCoeff'.2, hDe, a₀, hDepth, hCone⟩, hGreen, ⟨hsmooth, hJet, rfl, hκs, hκn⟩,
      hConv, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx a
      refine ⟨om a (r j • x), hω₁ a _ (hmap x hx), ?_⟩
      change D a (GB.affine 0 (r j) x) = Dbal (fun _ => om a (r j • x)) (C.gm a) x
      have he : GB.affine 0 (r j) x = r j • x := by simp [GB.affine]
      rw [he]
      simp only [D, Dbal, Dg, Jg, hgm a x hx]
    · intro a
      change (D a ∘ GB.affine 0 (r j)) = _
      funext x
      simp [GB.affine]
    · intro a
      change (fun x i => (r j : ℂ) * b a (GB.affine 0 (r j) x) i) = _
      funext x i
      simp [GB.affine]
    · intro a l
      change (fun x => (r j : ℂ)⁻¹ * Uf a l (GB.affine 0 (r j) x)) = _
      funext x
      simp [GB.affine]
    · intro a l
      change (fun x => (r j : ℂ)⁻¹ * Vf a l (GB.affine 0 (r j) x)) = _
      funext x
      simp [GB.affine]
    · intro y hy
      change (caseI_frameMatrix (fun l x => (r j : ℂ)⁻¹ * Uf 1 l (GB.affine 0 (r j) x)) y).det ≠ 0
      rw [caseI_frameMatrix_atScale _ 0 (hr j).ne']
      simpa [GB.affine] using (hρU (hQsub (hQmap y hy))).2.1
    · intro hq
      have hPair (p : P n) (hp : p ∈ ((C.Ω : Set (E n)) ×ˢ C.Ω)) :
          C8.pairAffine 0 (r j) p ∈ UA ×ˢ UA := by
        have hUAmap (x : E n) (hx : x ∈ C.Ω) : r j • x ∈ UA :=
          hEUA (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) (hsmall x hx))
        exact ⟨by simpa [C8.pairAffine, GB.affine] using hUAmap p.1 hp.1,
          by simpa [C8.pairAffine, GB.affine] using hUAmap p.2 hp.2⟩
      let X := cross (C.Ω : Set (E n)) C.W
      have hX := cross_atScale I C (hr j) hmap hW
      have hD : X ∪ N ⊆ C8.pairAffine 0 (r j) ⁻¹' (I.X ∪ ON) := union_subset
        (fun p hp => Or.inl (hX hp)) (fun p hp => Or.inr hp.1)
      refine ⟨a₀, hDepth, ⟨N, hN⟩, hNsub, hNd, inter_subset_right, H₀,
        (fun p => c • (r j • DF (C8.pairAffine 0 (r j) p))), hH₀, hH₀eq, ?_, ?_⟩
      · intro V hV
        exact caseI_weak_fderiv_atScale (hr j) (U := V)
          (V := ⟨I.X ∪ ON, (C8.interface_cross_open I).union hON⟩)
          (fun p hp => hD (hV hp)) (hQBound hq).1 c
      · intro s hs
        apply hNormMass hq C hC hConv s hs (r j) (hr j)
        intro p hp
        have hTube := caseI_transition_sub_initial C hs.1 hp
        have hCN := caseI_initial_sub_cone F.S hDepth hTube
        exact ⟨hD (hCN.elim Or.inl (fun h => Or.inr (hNsub h))), hPair p ⟨hp.1.2.1,
          C.Y_sub_Ω (interior_subset hp.1.1)⟩⟩
  choose F hF hFG hFS hFC hFP hFD hFb hFU hFV hFdet hFmass using hper
  refine ⟨F, fun j => ⟨(hF j).1, (hF j).2.1, (hF j).2.2.1, hFG j, hFS j, hFC j, hFP j,
    (hF j).2.2.2⟩, ?_, fun hq => ⟨Cprep, fun j => hFmass j hq⟩, ?_⟩
  · exact caseI_conv_atScale F I.zero_mem (fun j i k => caseI_tensor_smooth (hg j) (hω j) i k)
      hD0 hb hUs hVs hU0 hV0 hK.le
      (fun j x hx => (mem_ball_zero_iff.mp ((hF j).1.bounded.2.2.2.2.2.1 hx)).le)
      hr hlim hFD hFb hFU hFV
  · rintro ⟨j, hj⟩
    obtain ⟨V, hV, heq⟩ := (F j).germ_of_scale_zero (hF j).1.cstd hm (hFdet j) hj
    refine caseI_germ_of_affine (D := D) (b := b) (hr j) hV (fun x hx => ?_)
    refine ⟨?_, ?_⟩
    · simpa only [hFD] using (heq x hx).1
    · funext i
      simpa only [hFb, Pi.smul_apply, smul_eq_mul] using congrFun (heq x hx).2 i

set_option maxHeartbeats 1200000 in
/-- The genuine collar sequence and its zero-scale back-map on an arbitrary
root chart. The common linear normalization precedes each scalar dilation. -/
theorem caseI_root_sequence {q : Prop} (hRate : q → CaseIPhysicalConeRate n) (hn : 3 ≤ n) (I : Interface n)
    {g : Fin 2 → MetricField n} (hg : ∀ j, SmoothElliptic I.U (g j))
    {om : Fin 2 → E n → ℂ} (hω : ∀ j, ContDiffOn ℝ ∞ (om j) I.U)
    (hω₁ : ∀ j x, x ∈ I.U → ‖om j x‖ = 1) (hω0 : ∀ j, om j 0 = 1)
    {b : Fin 2 → E n → Fin n → ℂ} (hb : ∀ j i, ContDiffOn ℝ ∞ (fun x => b j x i) I.U)
    (hdiv : ∀ j x, x ∈ I.U → ∑ i, d1 (fun z => b j z i) i x = 0)
    (hab : ∀ x ∈ I.W, Dbal (om 0) (g 0) x = Dbal (om 1) (g 1) x ∧ b 0 x = b 1 x)
    {Uf Vf : Fin 2 → Fin n → E n → ℂ}
    (hUs : ∀ j l, ContDiffOn ℝ ∞ (Uf j l) I.U) (hVs : ∀ j l, ContDiffOn ℝ ∞ (Vf j l) I.U)
    (hUW : ∀ l, ∀ x ∈ I.W, Uf 0 l x = Uf 1 l x)
    (hVW : ∀ l, ∀ x ∈ I.W, Vf 0 l x = Vf 1 l x)
    (hRe : ∀ j l, ∀ x ∈ I.U, (Uf j l x).re = x l)
    (hU0 : ∀ j l, Uf j l 0 = 0 ∧ ∀ k, d1 (Uf j l) k 0 = if l = k then 1 else 0)
    (hV0 : ∀ j l, Vf j l 0 = 0 ∧ ∀ k, d1 (Vf j l) k 0 = if l = k then 1 else 0)
    {G H : P n → ℂ} (hvan : I.Vanishes H)
    (hbound : q → ∃ B : ℝ, ∃ V ∈ 𝓝 (0 : E n),
      ∀ᵐ p ∂volume.restrict (I.X ∩ V ×ˢ V), ‖H p‖ ≤ B * ‖p.1-p.2‖ ^ ((2 : ℝ) - n)) :
    let L := fun j => balancedOp (Dbal (om j) (g j)) (b j)
    GreenKernel (L 0) I.U G →
    WeakMixed (L 0) (L 1) (fun φ => (L 1).app φ - (L 0).app φ) I.X G H →
    (∀ j l, ∀ x ∈ I.U, (L j).app (Uf j l) x = 0) →
    (∀ j l, ∀ x ∈ I.U, (L j).appT (Vf j l) x = 0) →
    ∃ (e : E n ≃L[ℝ] E n) (K : ℕ → ℝ) (Kc CG DG : ℝ), 0 < K 0 ∧ 0 ≤ Kc ∧ 0 ≤ DG ∧ ∀ m : ℕ, 0 < m →
      ∃ Fs : ℕ → CaseI n, (∀ j, (Fs j).S.Std K Kc ∧ (Fs j).S.CoeffBound2 Kc ∧
        (Fs j).S.DilOf (Interface.linearPull I e) (G ∘ pairChart e) (H ∘ pairChart e) ∧
        (Fs j).S.C.GreenBd CG (Fs j).S.G ∧ CaseIScaledBounds (Fs j) DG ∧ Convex ℝ ((Fs j).S.C.Ω : Set (E n)) ∧
        (∀ x ∈ (Fs j).S.C.Ω, ∀ a, ∃ w : ℂ, ‖w‖ = 1 ∧
          (Fs j).D a x = Dbal (fun _ => w) ((Fs j).S.C.gm a) x) ∧
        ∃ A : ℝ, 2 * (Fs j).S.C.Cdepth / ((Fs j).S.C.c₀ * (Fs j).S.C.dstar m) < A ∧
          (Fs j).S.ExtendsTo ((Fs j).S.cone A)) ∧ CaseI.Conv Fs ∧ (q → ∃ Cprep, ∀ j, CaseITransitionMass (Fs j) m Cprep) ∧
      ((∃ j, ∀ y ∈ (Fs j).S.C.Y, (Fs j).Jr y ≤ rS m 0 ((Fs j).S.C.t y) ^ (((n : ℝ) + 1) / 2)) →
        ∃ V ∈ 𝓝 (0 : E n), ∀ x ∈ V, Dbal (om 0) (g 0) x = Dbal (om 1) (g 1) x ∧ b 0 x = b 1 x) := by
  dsimp only
  intro hG hH hUeq hVeq
  let : NeZero n := ⟨by omega⟩
  have hω₀ (j : Fin 2) (x : E n) (hx : x ∈ I.U) : om j x ≠ 0 := by
    intro hz
    simpa [hz] using hω₁ j x hx
  obtain ⟨e, hg', hg0', htan⟩ := caseI_root_geometry hn I hg hω hω0 (fun x hx => (hab x hx).1)
  let I' := Interface.linearPull I e
  let g' := fun j => linearPullMetric e (g j)
  let om' := fun j => om j ∘ e
  let b' := fun j => caseI_linearPullVector e (b j)
  let U' := fun j => caseI_frame_linearPull e (Uf j)
  let V' := fun j => caseI_frame_linearPull e (Vf j)
  let G' := G ∘ pairChart e
  let H' := H ∘ pairChart e
  let L' := fun j => balancedOp (Dbal (om' j) (g' j)) (b' j)
  have hω' (j : Fin 2) : ContDiffOn ℝ ∞ (om' j) I'.U :=
    (hω j).comp e.contDiff.contDiffOn (fun _ hx => hx)
  have hω₀' (j : Fin 2) (x : E n) (hx : x ∈ I'.U) : om' j x ≠ 0 := hω₀ j (e x) hx
  have hω0' (j : Fin 2) : om' j 0 = 1 := by simp [om', hω0]
  have hb' (j : Fin 2) (i : Fin n) : ContDiffOn ℝ ∞ (fun x => b' j x i) I'.U :=
    caseI_linearPullVector_smooth e (hb j) i
  have hdiv' (j : Fin 2) (x : E n) (hx : x ∈ I'.U) : ∑ i, d1 (fun z => b' j z i) i x = 0 := by
    change ∑ i, d1 (fun z => caseI_linearPullVector e (b j) z i) i x = 0
    rw [caseI_linearPullVector_div e (fun i =>
      (((hb j i).contDiffAt (I.U.isOpen.mem_nhds hx)).differentiableAt (by simp))), hdiv _ _ hx, mul_zero]
  have hab' (x : E n) (hx : x ∈ I'.W) :
      Dbal (om' 0) (g' 0) x = Dbal (om' 1) (g' 1) x ∧ b' 0 x = b' 1 x := by
    obtain ⟨hD, hbEq⟩ := hab (e x) hx
    constructor
    · change Dbal (om 0 ∘ e) (linearPullMetric e (g 0)) x =
        Dbal (om 1 ∘ e) (linearPullMetric e (g 1)) x
      rw [caseI_tensor_linearPull, caseI_tensor_linearPull, hD]
    · simp [b', caseI_linearPullVector, hbEq]
  have hUs' (j : Fin 2) (l : Fin n) : ContDiffOn ℝ ∞ (U' j l) I'.U :=
    caseI_frame_linearPull_smooth e (hUs j) l
  have hVs' (j : Fin 2) (l : Fin n) : ContDiffOn ℝ ∞ (V' j l) I'.U :=
    caseI_frame_linearPull_smooth e (hVs j) l
  have hUW' (l : Fin n) (x : E n) (hx : x ∈ I'.W) : U' 0 l x = U' 1 l x := by
    simp [U', caseI_frame_linearPull, hUW _ (e x) hx]
  have hVW' (l : Fin n) (x : E n) (hx : x ∈ I'.W) : V' 0 l x = V' 1 l x := by
    simp [V', caseI_frame_linearPull, hVW _ (e x) hx]
  have hRe' (j : Fin 2) (l : Fin n) (x : E n) (hx : x ∈ I'.U) : (U' j l x).re = x l :=
    caseI_frame_linearPull_re e (hRe j) l hx
  have hU0' (j : Fin 2) (l : Fin n) : U' j l 0 = 0 ∧ ∀ k, d1 (U' j l) k 0 = if l = k then 1 else 0 :=
    caseI_frame_linearPull_jet e
      (fun k => ((hUs j k).contDiffAt (I.U.isOpen.mem_nhds I.zero_mem)).differentiableAt (by simp))
      (hU0 j) l
  have hV0' (j : Fin 2) (l : Fin n) : V' j l 0 = 0 ∧ ∀ k, d1 (V' j l) k 0 = if l = k then 1 else 0 :=
    caseI_frame_linearPull_jet e
      (fun k => ((hVs j k).contDiffAt (I.U.isOpen.mem_nhds I.zero_mem)).differentiableAt (by simp))
      (hV0 j) l
  have hG' : GreenKernel (L' 0) I'.U G' :=
    caseI_greenKernel_linearPull e (caseI_balanced_admissible (hg 0) (hω 0) (hω₀ 0) (hb 0))
      (caseI_balanced_admissible (hg' 0) (hω' 0) (hω₀' 0) (hb' 0))
      (fun hs ht x => caseI_appT_linearPull_test e I.U (hg 0) (hω 0) (hb 0) (hdiv 0) hs ht x) hG
  have hH' : WeakMixed (L' 0) (L' 1) (fun φ => (L' 1).app φ - (L' 0).app φ) I'.X G' H' :=
    caseI_mixed_linearPull I e hg hω hb hdiv hH
  have hUeq' (j : Fin 2) (l : Fin n) (x : E n) (hx : x ∈ I'.U) : (L' j).app (U' j l) x = 0 :=
    caseI_frame_linearPull_app e (hg j) (hω j) (b j) (hUs j) (hUeq j) l hx
  have hVeq' (j : Fin 2) (l : Fin n) (x : E n) (hx : x ∈ I'.U) : (L' j).appT (V' j l) x = 0 :=
    caseI_frame_linearPull_appT e (hg j) (hω j) (hb j) (hdiv j) (hVs j) (hVeq j) l hx
  obtain ⟨K, Kc, CG, DG, hK, hKc, hDG, hseq⟩ := caseI_normalized_sequence hRate hn I' hg' hg0' htan hω'
    (fun j x hx => hω₁ j (e x) hx) hω0' hb' hdiv'
    hab' hUs' hVs' hUW' hVW' hRe' hU0' hV0' (linearPull_vanishes I e hvan)
    (fun hq => by
      obtain ⟨B, _, V, hV, hb⟩ := caseI_cross_bound_linearPull hn I e (hbound hq)
      exact ⟨B, V, hV, hb⟩) hG' hH' hUeq' hVeq'
  refine ⟨e, K, Kc, CG, DG, hK, hKc, hDG, fun m hm => ?_⟩
  obtain ⟨F, hF, hconv, hMass, hback⟩ := hseq m hm
  refine ⟨F, hF, hconv, hMass, fun hx => ?_⟩
  obtain ⟨W, hW, h⟩ := hback hx
  exact caseI_germ_of_linearPull e hW h

set_option maxHeartbeats 700000 in
/-- A fixed separated crossing with its L² bound retained. The constant is
chosen before the input kernel and particular solution. -/
theorem caseI_cross_run_with_bounds (X : C8.CrossPlan n) {L₁ L₂ : Op n} {U : Opens (E n)}
    (h₁ : L₁.Admissible U) (h₂ : L₂.Admissible U)
    (hU₁ : X.Ω₁ ⊆ U) (hU₂ : X.Ω₂ ⊆ U) (hsep : X.Ω₁ ×ˢ X.Ω₂ ⊆ C8.Src.UU U)
    {σ₁ σ₂ : ℝ} (hσ₁ : σ₁ ∈ Ioo (0 : ℝ) 1) (hσ₂ : σ₂ ∈ Ioo (0 : ℝ) 1)
    (hσ : 1 < σ₁ + σ₂) {C₁ : ℝ}
      (hI₁ : ∀ w, L2Sol L₁.appT X.Ω₁ w →
        (eLpNorm w 2 (volume.restrict X.O₁)).toReal ≤
          C₁ * (eLpNorm w 2 (volume.restrict X.S₁)).toReal ^ σ₁ *
            (eLpNorm w 2 (volume.restrict X.Ω₁)).toReal ^ (1 - σ₁))
    {C₂ : ℝ}
      (hI₂ : ∀ w, L2Sol L₂.app X.Ω₂ w →
        (eLpNorm w 2 (volume.restrict X.O₂)).toReal ≤
          C₂ * (eLpNorm w 2 (volume.restrict X.S₂)).toReal ^ σ₂ *
            (eLpNorm w 2 (volume.restrict X.Ω₂)).toReal ^ (1 - σ₂)) :
    let Kc := ENNReal.ofReal C₁ ^ (2 : ℝ) * ENNReal.ofReal C₂ ^ (2 : ℝ)
    let K₀ := 1 + 3 * Real.sqrt Kc.toReal / (1 - (1 / 2 : ℝ) ^ (σ₁ + σ₂ - 1))
    let K := max K₀ 0 + 1
    ∀ {src P₀ F : P n → ℂ}
      (_ : C8.Src.WeakSrc L₁ L₂ src (X.Ω₁ ×ˢ X.Ω₂) P₀)
      (_ : MemLp P₀ 2 (volume.restrict (X.Ω₁ ×ˢ X.Ω₂)))
      {C : Set (P n)}, IsCompact C → X.input ⊆ C →
      ∀ {D : Set (P n)}, C ⊆ D → C8.Src.WeakSrc L₁ L₂ src D F →
      ∃ F' : P n → ℂ, C8.Src.WeakSrc L₁ L₂ src X.output F' ∧
        eLpNorm F' 2 (volume.restrict X.output) ≤ ENNReal.ofReal
          (K * ((eLpNorm F 2 (volume.restrict X.input)).toReal +
            (eLpNorm P₀ 2 (volume.restrict (X.Ω₁ ×ˢ X.Ω₂))).toReal)) ∧
        F' =ᵐ[volume.restrict (X.output ∩ X.input)] F := by
  let hK := crossExtension_with_bounds (L₁ := L₁) (L₂ := L₂) X.Ω₁ X.Ω₂ X.S₁ X.S₂ X.O₁ X.O₂
    (Inhom.admissible_subset h₁ hU₁) (Inhom.admissible_subset h₂ hU₂)
    X.open₁ X.open₂ X.bd₁ X.bd₂
    X.sOpen₁ X.sOpen₂ X.sSub₁ X.sSub₂ X.oSub₁ X.oSub₂
    σ₁ σ₂ hσ₁ hσ₂ hσ hI₁ hI₂
  let K := 1 + 3 * Real.sqrt (ENNReal.ofReal C₁ ^ (2 : ℝ) * ENNReal.ofReal C₂ ^ (2 : ℝ)).toReal /
    (1 - (1 / 2 : ℝ) ^ (σ₁ + σ₂ - 1))
  dsimp only []
  intro src P₀ F hP hPLp C hC hinput D hCD hF
  have hinputSub : X.input ⊆ X.Ω₁ ×ˢ X.Ω₂ :=
    union_subset (prod_mono subset_rfl X.sSub₂) (prod_mono X.sSub₁ subset_rfl)
  have hsub := weakSrc_sub h₁ h₂ (hinputSub.trans hsep)
    (weakSrc_mono hF (hinput.trans hCD)) (weakSrc_mono hP hinputSub)
  have hfLp := (hF.1 C hCD hC).mono_measure (Measure.restrict_mono hinput le_rfl)
  have hpLp := hPLp.mono_measure (Measure.restrict_mono hinputSub le_rfl)
  have hp := hfLp.sub hpLp
  let M := (eLpNorm F 2 (volume.restrict X.input)).toReal +
    (eLpNorm P₀ 2 (volume.restrict (X.Ω₁ ×ˢ X.Ω₂))).toReal
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hbound : eLpNorm (F - P₀) 2 (volume.restrict X.input) ≤ ENNReal.ofReal M := by
    refine (eLpNorm_sub_le one_le_two).trans ?_
    rw [ENNReal.le_ofReal_iff_toReal_le
      (ENNReal.add_ne_top.mpr ⟨hfLp.eLpNorm_ne_top, hpLp.eLpNorm_ne_top⟩) hM,
      ENNReal.toReal_add hfLp.eLpNorm_ne_top hpLp.eLpNorm_ne_top]
    exact add_le_add le_rfl (ENNReal.toReal_mono hPLp.eLpNorm_ne_top
      (eLpNorm_mono_measure _ (Measure.restrict_mono hinputSub le_rfl)))
  obtain ⟨Q, hQ, hQnorm, hQeq⟩ := hK (F - P₀) M hM hsub hbound
  have hOsub : X.output ⊆ X.Ω₁ ×ˢ X.Ω₂ := prod_mono X.oSub₁ X.oSub₂
  refine ⟨P₀ + Q, weakSrc_add h₁ h₂ (hOsub.trans hsep) (weakSrc_mono hP hOsub) hQ, ?_, ?_⟩
  · apply (eLpNorm_add_le one_le_two).trans
    have hp' : eLpNorm P₀ 2 (volume.restrict X.output) ≤ ENNReal.ofReal M := by
      apply (eLpNorm_mono_measure _ (Measure.restrict_mono hOsub le_rfl)).trans
      apply (ENNReal.le_ofReal_iff_toReal_le hPLp.eLpNorm_ne_top hM).mpr
      exact le_add_of_nonneg_left ENNReal.toReal_nonneg
    have hq' := hQnorm.trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left K 0) hM))
    apply (add_le_add hp' hq').trans
    rw [← ENNReal.ofReal_add hM (mul_nonneg (le_max_right _ _) hM)]
    change ENNReal.ofReal (M + max K 0 * M) ≤ ENNReal.ofReal ((max K 0 + 1) * M)
    exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)
  · filter_upwards [hQeq] with p hp
    simp [hp]

set_option maxHeartbeats 700000 in
theorem caseI_cross_run_bound (X : C8.CrossPlan n) {L₁ L₂ : Op n} {U : Opens (E n)}
    (h₁ : L₁.Admissible U) (h₂ : L₂.Admissible U)
    (hU₁ : X.Ω₁ ⊆ U) (hU₂ : X.Ω₂ ⊆ U) (hsep : X.Ω₁ ×ˢ X.Ω₂ ⊆ C8.Src.UU U)
    {σ₁ σ₂ : ℝ} (hσ₁ : σ₁ ∈ Ioo (0 : ℝ) 1) (hσ₂ : σ₂ ∈ Ioo (0 : ℝ) 1)
    (hσ : 1 < σ₁ + σ₂) (hI₁ : Interp L₁.appT X.Ω₁ X.S₁ X.O₁ σ₁)
    (hI₂ : Interp L₂.app X.Ω₂ X.S₂ X.O₂ σ₂) :
    ∃ K ≥ (0 : ℝ), ∀ {src P₀ F : P n → ℂ}
      (_ : C8.Src.WeakSrc L₁ L₂ src (X.Ω₁ ×ˢ X.Ω₂) P₀)
      (_ : MemLp P₀ 2 (volume.restrict (X.Ω₁ ×ˢ X.Ω₂)))
      {C : Set (P n)}, IsCompact C → X.input ⊆ C →
      ∀ {D : Set (P n)}, C ⊆ D → C8.Src.WeakSrc L₁ L₂ src D F →
      ∃ F' : P n → ℂ, C8.Src.WeakSrc L₁ L₂ src X.output F' ∧
        eLpNorm F' 2 (volume.restrict X.output) ≤ ENNReal.ofReal
          (K * ((eLpNorm F 2 (volume.restrict X.input)).toReal +
            (eLpNorm P₀ 2 (volume.restrict (X.Ω₁ ×ˢ X.Ω₂))).toReal)) ∧
        F' =ᵐ[volume.restrict (X.output ∩ X.input)] F := by
  obtain ⟨C₁, hC₁⟩ := hI₁
  obtain ⟨C₂, hC₂⟩ := hI₂
  exact ⟨_, by positivity, caseI_cross_run_with_bounds X h₁ h₂ hU₁ hU₂ hsep hσ₁ hσ₂ hσ hC₁ hC₂⟩

set_option maxHeartbeats 1000000 in
/-- A cone kernel with a bound on its actual transition mass supplies the same
bound for the arbitrary extension at the scale selected by Case I. -/
theorem Setting.caseI_traceRest_of_cone_mass (S : Setting n) (hn : 2 ≤ n) {m : ℕ} {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) (hY : IsConnected (interior S.C.Y))
    {A Cprep : ℝ} (hA : 2 * S.C.Cdepth / (S.C.c₀ * S.C.dstar m) < A)
    {N₀ : Set (P n)} (hcN₀ : S.cone A ⊆ N₀) (hN₀d : N₀ ⊆ offDiag)
    (hN₀U : N₀ ⊆ (S.C.Ω : Set (E n)) ×ˢ S.C.Ω)
    {F : P n → ℂ}
    (hFw : WeakMixed S.L₁ S.L₂ S.B (cross (S.C.Ω : Set (E n)) S.C.W ∪ N₀) S.G F)
    (hFa : F =ᵐ[volume.restrict (cross (S.C.Ω : Set (E n)) S.C.W)] S.H)
    {DF : P n → P n →L[ℝ] ℂ}
    (hDF : ∀ W : Opens (P n), (W : Set (P n)) ⊆ cross (S.C.Ω : Set (E n)) S.C.W ∪ N₀ →
      TauCeti.HasWeakFDerivOn volume W F DF)
    (hmass : (∫⁻ p in {p : P n | p ∈ S.C.Tube m s ∧ p.2 ∈ tsupport (fderiv ℝ S.C.χ) ∧
      p.2 ∉ S.C.W}, ‖F p‖ₑ ^ 2 + ‖DF p‖ₑ ^ 2) ≤ ENNReal.ofReal Cprep)
    (hVan : S.Van) {N : Set (P n)} {H : P n → ℂ} (hExt : S.ExtAt m s N H)
    {κ₁ κ₂ : E n → ℂ}
    (hκ₁ : ContDiffOn ℝ ∞ κ₁ S.C.Ω) (hκ₂ : ContDiffOn ℝ ∞ κ₂ S.C.Ω)
    (hκ₁0 : ∀ x ∈ S.C.Ω, κ₁ x ≠ 0) (hκ₂0 : ∀ x ∈ S.C.Ω, κ₂ x ≠ 0)
    {σ CF : ℝ} {J : E n → ℂ}
    (hF : ∀ᵐ p ∂(volume.restrict (S.C.Tube m s)),
      ‖S.src p * (κ₂ p.2)⁻¹‖ ≤ CF * S.C.d p.1 p.2 ^ (-σ) * ‖J p.2‖) :
    ∃ DH D2H,
      S.C.TraceRest m s σ CF Cprep (PU.Nrm κ₁ S.L₁) (PU.Nrm κ₂ (PU.Lt S.L₂))
        H (fun p => S.src p * (κ₂ p.2)⁻¹) DH D2H J := by
  let C := S.C
  let X := cross (C.Ω : Set (E n)) C.W
  let T := C.Tube m 1
  let O := (X ∪ N) ∩ C8.Src.UU C.Ω
  have hXo : IsOpen X := ((C.W_open.prod C.Ω.isOpen).union (C.Ω.isOpen.prod C.W_open)).inter
    isClosed_diagonal.isOpen_compl
  have hX : X ⊆ C8.Src.UU C.Ω := by
    rintro p ⟨h | h, hp⟩
    · exact ⟨⟨C.W_sub h.1, h.2⟩, hp⟩
    · exact ⟨⟨h.1, C.W_sub h.2⟩, hp⟩
  have hOo : IsOpen O := (hXo.union hExt.1).inter (C8.Src.UU_open C.Ω)
  have hTs : C.Tube m s ⊆ O := by
    intro p hp
    have hpN := hExt.2.1 hp
    exact ⟨Or.inr hpN, ⟨⟨hp.2.1, C.Y_sub_Ω (interior_subset hp.1)⟩, hExt.2.2.1 hpN⟩⟩
  have hTo : IsOpen T := C.enode_tube_open m 1
  have hTsub : T ⊆ C.Tube m s := by
    intro p hp
    have hlow := hp.2.2.1
    rw [C.initial_tube_lower m (interior_subset hp.1)] at hlow
    exact ⟨hp.1, hp.2.1, (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_lt hlow, hp.2.2.2⟩
  have hTO : T ⊆ O := hTsub.trans hTs
  have hOweak := weakMixed_mono_atScale hExt.2.2.2.1
    (inter_subset_left : O ⊆ X ∪ N)
  obtain ⟨DH, D2H, hloc, hDH, hD2H⟩ := ENodeE1Reg.mixed_h2 S hOo inter_subset_right hOweak
  obtain ⟨_, _, heq⟩ := ENodeE1Product.mixed_has_source S inter_subset_right hOweak
  have heqn := normalize_mixed_factors S.adm₂ (fun p hp => (show p ∈ O from hp).2.1)
    hκ₁ hκ₂ hκ₁0 hκ₂0 heq
  let O₀ := X ∪ N₀
  have hO₀ : O₀ ⊆ C8.Src.UU C.Ω := union_subset hX (fun p hp => ⟨hN₀U hp, hN₀d hp⟩)
  have hTO₀ : T ⊆ O₀ :=
    (caseI_initial_sub_cone S hA).trans (union_subset_union_right X hcN₀)
  obtain ⟨hFL2, _, hFeq⟩ := ENodeE1Product.mixed_has_source S hO₀ hFw
  have hsa : H =ᵐ[volume.restrict X] F := hExt.2.2.2.2.trans hFa.symm
  have hTF : H =ᵐ[volume.restrict T] F := by
    have wH : C8.Src.WeakSrc S.L₁ S.L₂ S.src O H := ⟨hOweak.1, heq⟩
    have wF : C8.Src.WeakSrc S.L₁ S.L₂ S.src O₀ F := ⟨hFL2, hFeq⟩
    have hdiff := C8.Src.weakSrc_sub S.adm₁ S.adm₂ (hTO.trans inter_subset_right)
      (C8.Src.weakSrc_mono wH hTO) (C8.Src.weakSrc_mono wF hTO₀)
    have hzero : H - F =ᵐ[volume.restrict T] 0 := by
      apply PG.ae_zero_of_local
      intro p hp
      let W := connectedComponentIn T p
      have hWo : IsOpen W := hTo.connectedComponentIn
      have hWT : W ⊆ T := connectedComponentIn_subset _ _
      have hVz : H - F =ᵐ[volume.restrict (W ∩ X)] 0 :=
        (ae_restrict_of_ae_restrict_of_subset inter_subset_right hsa).mono
          fun _ h => sub_eq_zero.mpr h
      refine ⟨W, hWo, mem_connectedComponentIn hp, hWT, ?_⟩
      exact productUCP S.adm₁ S.adm₂ hWo (isConnected_connectedComponentIn_iff.mpr hp)
        (hWT.trans (hTO.trans (inter_subset_right.trans (C8.Src.UU_sub C.Ω))))
        (PG.weakJoint_mono hdiff hWT) (hWo.inter hXo)
        (C.enode_tube_component_contact hn m one_pos hY hp) inter_subset_left hVz
    exact hzero.mono fun _ h => sub_eq_zero.mp h
  have hTDeriv : DH =ᵐ[volume.restrict T] DF :=
    (hDH.mono (show (⟨T, hTo⟩ : Opens (P n)) ≤ ⟨O, hOo⟩ from hTO)).ae_eq
      ((hDF ⟨T, hTo⟩ hTO₀).congr_ae hTF.symm)
  refine ⟨DH, D2H, ⟨⟨⟨O, hOo⟩, hTs, hloc, hDH, hD2H⟩, ?_, hF, ?_, ?_⟩⟩
  · intro φ hφ
    exact heqn φ ⟨hφ.1, hφ.2.1, hφ.2.2.trans hTs⟩
  · let W := {p : P n | p ∈ C.Tube m s ∧ p.2 ∈ C.W}
    have hx : W ⊆ ((C.Ω : Set (E n)) ×ˢ C.W) ∩ offDiag := fun p hp =>
      ⟨⟨hp.1.2.1, hp.2⟩, hExt.2.2.1 (hExt.2.1 hp.1)⟩
    have hc : W ⊆ X := fun p hp => ⟨Or.inr (hx hp).1, (hx hp).2⟩
    have hWH : H =ᵐ[volume.restrict W] S.H := ae_restrict_of_ae_restrict_of_subset hc hExt.2.2.2.2
    exact hWH.trans
      (ae_restrict_of_ae_restrict_of_subset hx hVan)
  · let D := {p : P n | p ∈ C.Tube m s ∧ p.2 ∈ tsupport (fderiv ℝ C.χ) ∧ p.2 ∉ C.W}
    have hDT : D ⊆ T := caseI_transition_sub_initial C hs.1
    change (∫⁻ p in D, ‖H p‖ₑ ^ 2 + ‖DH p‖ₑ ^ 2) ≤ _
    calc
      _ = ∫⁻ p in D, ‖F p‖ₑ ^ 2 + ‖DF p‖ₑ ^ 2 := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hDT hTF,
          ae_restrict_of_ae_restrict_of_subset hDT hTDeriv] with p hp hd
        rw [hp, hd]
      _ ≤ _ := hmass

private theorem caseI_restrictLp_norm {A B : Set (E n)} (h : A ⊆ B) :
    ‖caseI_restrictLp h‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  change ‖Lp.restrictOfSubsetL h f‖ ≤ _
  exact (Lp.restrictOfSubsetL h).le_of_opNorm_le (Lp.norm_restrictOfSubsetL_le h) f

set_option maxHeartbeats 600000 in
/-- The small-ball right inverse retains its quadratic norm bound after
restriction to any open subdomain, using complex-linear zero extension. -/
theorem caseI_subball_right_inverse_bound (i₀ : Fin n) {L : Op n} {U : Opens (E n)}
    (hL : L.Admissible U) {K : Set (E n)} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C ≥ (0 : ℝ), ∃ r₀ > (0 : ℝ), ∀ y ∈ K, ∀ r ∈ Ioo 0 r₀,
      ∀ {B : Set (E n)}, IsOpen B → B ⊆ Metric.ball y r →
      ∃ R : Lp ℂ 2 (volume.restrict B) →L[ℂ] Lp ℂ 2 (volume.restrict B),
        ‖R‖ ≤ C * r ^ 2 ∧ ∀ f χ, TestFn B χ →
          (∫ x in B, R f x * L.app χ x) = ∫ x in B, f x * χ x := by
  obtain ⟨C, hC, r₀, hr₀, hR⟩ := GB.uniform_ball_right_inverse_norm i₀ hL hK hKU
  refine ⟨C, hC, r₀, hr₀, fun y hy r hr B hB hsub => ?_⟩
  obtain ⟨R, hRn, hR⟩ := hR y hy r hr.1 hr.2
  let Ez := TauCeti.extendByZeroLpₗᵢ (F := ℂ) (p := 2) ℂ volume hB.measurableSet.nullMeasurableSet hsub
  let P := caseI_restrictLp hsub
  let RB := P ∘L R ∘L Ez.toContinuousLinearMap
  have hP : ‖P‖ ≤ 1 := caseI_restrictLp_norm hsub
  refine ⟨RB, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_, fun f χ hχ => ?_⟩
  · change ‖P (R (Ez f))‖ ≤ _
    calc
      _ ≤ 1 * ‖R (Ez f)‖ := P.le_of_opNorm_le hP _
      _ ≤ C * r ^ 2 * ‖f‖ := by rw [one_mul, ← Ez.norm_map f]; exact R.le_of_opNorm_le hRn _
  · have hχ' : TestFn (Metric.ball y r) χ := ⟨hχ.1, hχ.2.1, hχ.2.2.trans hsub⟩
    have hr' := hR (Ez f) χ hχ'
    have hRset :
        (∫ x in Metric.ball y r, R (Ez f) x * L.app χ x) =
          ∫ x in B, R (Ez f) x * L.app χ x :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball hsub
        (fun x hx => mul_eq_zero_of_right _ (Thm21.Cross.app_local L
          (Thm21.Cross.ev_zero_of_notMem (fun ht => hx.2 (hχ.2.2 ht)))))
    have hEset :
        (∫ x in Metric.ball y r, Ez f x * χ x) = ∫ x in B, Ez f x * χ x :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball hsub
        (fun x hx => mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (fun ht => hx.2 (hχ.2.2 ht))))
    rw [hRset, hEset] at hr'
    have hPae : (RB f : E n → ℂ) =ᵐ[volume.restrict B] R (Ez f) :=
      Lp.coeFn_restrictOfSubsetL hsub (R (Ez f))
    have hEae : (Ez f : E n → ℂ) =ᵐ[volume.restrict B] f := by
      have he := TauCeti.coeFn_extendByZeroLpₗᵢ ℂ hB.measurableSet.nullMeasurableSet hsub f
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub he,
        ae_restrict_mem hB.measurableSet] with x hx hxb
      simpa [hxb] using hx
    exact (integral_congr_ae (hPae.mono (fun x hx => congrArg (· * L.app χ x) hx))).trans
      (hr'.trans (integral_congr_ae (hEae.mono (fun x hx => congrArg (· * χ x) hx))))

private theorem caseI_solve_product_bound {n : ℕ} {L₁ L₂ : Op n} {A B : Set (E n)}
    (hA : IsOpen A) (hB : IsOpen B) (hAf : volume A ≠ ⊤) (hBf : volume B ≠ ⊤)
    (h₁ : L₁.Admissible A) (h₂ : L₂.Admissible B)
    (R : Lp ℂ 2 (volume.restrict B) →L[ℂ] Lp ℂ 2 (volume.restrict B))
    (hR : ∀ f : Lp ℂ 2 (volume.restrict B), ∀ χ, TestFn B χ →
      (∫ y in B, R f y * L₂.app χ y) = ∫ y in B, f y * χ y)
    {s : P n → ℂ} (hs : MemLp s 2 (volume.restrict (A ×ˢ B)))
    (hsx : ∀ φ, TestOn (A ×ˢ B) φ → ∫ p, s p * inX L₁.appT φ p = 0) :
    ∃ u : P n → ℂ, MemLp u 2 (volume.restrict (A ×ˢ B)) ∧
      (eLpNorm u 2 (volume.restrict (A ×ˢ B))).toReal ≤
        ‖R‖ * (eLpNorm s 2 (volume.restrict (A ×ˢ B))).toReal ∧
      ∀ φ, TestOn (A ×ˢ B) φ →
        (∫ p, u p * inX L₁.appT φ p = 0) ∧ (∫ p, u p * inY L₂.app φ p = ∫ p, s p * φ p) := by
  let μ := (volume : Measure (E n)).restrict (s := A)
  let ν := (volume : Measure (E n)).restrict B
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hAf
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hBf
  have := Cross.finite_rect hAf hBf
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
      rw [Inhom.inner_fibre_integral hs' F hF ha haC g, inner_zero_right]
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
    have hpair := Inhom.inner_fibre_integral (Lp.memLp u) G hG ha haC g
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
  have hunorm : (eLpNorm (⇑u) 2 (volume.restrict (A ×ˢ B))).toReal ≤
      ‖R‖ * (eLpNorm s 2 (volume.restrict (A ×ˢ B))).toReal := by
    rw [hrect, ← Lp.norm_def, ← Lp.norm_toLp s hs']
    change ‖e.symm G‖ ≤ ‖R‖ * ‖hs'.toLp s‖
    rw [e.symm.norm_map]
    calc
      ‖G‖ ≤ ‖R‖ * ‖F‖ :=
        (R.compLpL 2 μ).le_of_opNorm_le (ContinuousLinearMap.norm_compLpL_le R) F
      _ = _ := by rw [show ‖F‖ = ‖hs'.toLp s‖ from e.norm_map _]
  refine ⟨u, hu, hunorm, fun φ hφ => ⟨?_, ?_⟩⟩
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


set_option maxHeartbeats 550000 in
/-- A particular solution for a separated cross on the physical chart, with
the squared radius gain of the small-domain Dirichlet inverse. -/
theorem caseI_particular_subball_bound (i₀ : Fin n) {L₁ L₂ : Op n} {U : Opens (E n)}
    (h₁ : L₁.Admissible U) (h₂ : L₂.Admissible U) {K : Set (E n)}
    (hK : IsCompact K) (hKU : K ⊆ U) {src : P n → ℂ}
    (hs : L2LocOn (C8.Src.UU U) src)
    (hsA : ∀ φ, TestOn (C8.Src.UU U) φ → ∫ p, src p * inX L₁.appT φ p = 0) :
    ∃ C ≥ (0 : ℝ), ∃ r₀ > 0, ∀ y ∈ K, ∀ r ∈ Ioo 0 r₀, ∀ A B : Set (E n),
      IsOpen A → IsOpen B → closure A ⊆ K → B ⊆ Metric.ball y r →
      closure A ×ˢ closure B ⊆ C8.Src.UU U →
      ∃ F : P n → ℂ, MemLp F 2 (volume.restrict (A ×ˢ B)) ∧
        (eLpNorm F 2 (volume.restrict (A ×ˢ B))).toReal ≤
          C * r ^ 2 * (eLpNorm src 2 (volume.restrict (A ×ˢ B))).toReal ∧
        C8.Src.WeakSrc L₁ L₂ src (A ×ˢ B) F := by
  obtain ⟨C, hC, r₀, hr₀, rightInv⟩ := caseI_subball_right_inverse_bound i₀ h₂ hK hKU
  refine ⟨C, hC, r₀, hr₀, fun y hy r hr A B hA hB hAK hBr hsep => ?_⟩
  have hAB : A ×ˢ B ⊆ closure A ×ˢ closure B := prod_mono subset_closure subset_closure
  have hBF : closure B ⊆ Metric.closedBall y r :=
    (closure_mono hBr).trans _root_.Metric.closure_ball_subset_closedBall
  have hAcomp := hK.of_isClosed_subset isClosed_closure hAK
  have hBcomp := (isCompact_closedBall y r).of_isClosed_subset isClosed_closure hBF
  have hsAB : MemLp src 2 (volume.restrict (A ×ˢ B)) :=
    (hs _ hsep (hAcomp.prod hBcomp)).mono_measure (Measure.restrict_mono hAB le_rfl)
  have hAf : volume A ≠ ⊤ := ne_of_lt ((measure_mono (subset_closure.trans hAK)).trans_lt hK.measure_lt_top)
  have hBf : volume B ≠ ⊤ :=
    ne_of_lt ((measure_mono (subset_closure.trans hBF)).trans_lt (isCompact_closedBall y r).measure_lt_top)
  rcases A.eq_empty_or_nonempty with hAe | hAne
  · refine ⟨0, MemLp.zero, ?_, fun _ _ _ => MemLp.zero, fun φ hφ => ?_⟩
    · simp only [eLpNorm_zero, ENNReal.toReal_zero]
      positivity
    · have hφ0 : φ = 0 := by
        ext p
        by_contra hne
        have h := hφ.2.2 (subset_tsupport φ hne)
        simp [hAe] at h
      simp [hφ0]
  obtain ⟨a, ha⟩ := hAne
  have hBU : B ⊆ U := fun b hb => (hsep (a := (a, b)) ⟨subset_closure ha, subset_closure hb⟩).1.2
  obtain ⟨R, hRn, hR⟩ := rightInv y hy r hr hB hBr
  obtain ⟨F, hF, hFn, heq⟩ := caseI_solve_product_bound hA hB hAf hBf
    (Inhom.admissible_subset h₁ (subset_closure.trans (hAK.trans hKU))) (Inhom.admissible_subset h₂ hBU)
    R hR hsAB (fun φ hφ => hsA φ (testOn_mono hφ (hAB.trans hsep)))
  exact ⟨F, hF, hFn.trans (mul_le_mul_of_nonneg_right hRn ENNReal.toReal_nonneg),
    fun _ hsub _ => hF.mono_measure (Measure.restrict_mono hsub le_rfl), heq⟩



theorem CaseIScaledBounds.κ_inverse_bound {F : CaseI n} {DG : ℝ} (hS : CaseIScaledBounds F DG)
    {K : ℕ → ℝ} (hK : 0 < K 0) (hB : F.S.C.Bounded K) :
    let B := (Real.sqrt ((K 0)⁻¹ ^ n))⁻¹
    0 ≤ B ∧ ∀ a x, x ∈ F.S.C.Ω → F.S.κ a x ≠ 0 ∧ ‖(F.S.κ a x)⁻¹‖ ≤ B := by
  have hpos : 0 < Real.sqrt ((K 0)⁻¹ ^ n) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨(inv_pos.mpr hpos).le, fun a x hx => ?_⟩
  have hJ := (Real.sqrt_le_sqrt ((Trace.metric_determinant_bounds (F.S.C.gm_posDef a x hx) (by positivity)
    (fun v => (Trace.original_metric_bounds F.S.C hB a hx v).1)
    (fun v => (Trace.original_metric_bounds F.S.C hB a hx v).2)).1))
  change Real.sqrt ((K 0)⁻¹ ^ n) ≤ Jg (F.S.C.gm a) x at hJ
  have hκ : 0 < ‖F.S.κ a x‖ := hpos.trans_le ((hS.κnorm a x hx).symm ▸ hJ)
  exact ⟨norm_pos_iff.mp hκ, by rw [norm_inv, hS.κnorm a x hx]; exact inv_anti₀ hpos hJ⟩

theorem CaseI.normOps {F : CaseI n} {DG : ℝ} (hS : CaseIScaledBounds F DG)
    {K : ℕ → ℝ} (hK : 0 < K 0) (hB : F.S.C.Bounded K) {Kc : ℝ}
    (hKc : 0 ≤ Kc) (hCoeff : F.S.CoeffBound Kc) :
    let B := (Real.sqrt ((K 0)⁻¹ ^ n))⁻¹ * ((2 : ℝ) * n + 1)
    F.S.C.NormOp 0 (B * Kc) (PU.Nrm (F.S.κ 0) F.S.L₁) ∧
      F.S.C.NormOp 1 (B * Kc) (PU.Nrm (F.S.κ 1) (PU.Lt F.S.L₂)) := by
  obtain ⟨hB₀, hκ⟩ := hS.κ_inverse_bound hK hB
  have ht (x : E n) (hx : x ∈ F.S.C.Ω) : (PU.Lt F.S.L₂).c x = 0 := by
    rw [F.L₂_eq]
    exact (caseI_balanced_transpose_coeff (F.smooth.1 1) (F.symm 1) (F.smooth.2.1 1) (F.divb 1) hx).2
  let M := (Real.sqrt ((K 0)⁻¹ ^ n))⁻¹
  have hM : 0 ≤ M := hB₀
  have hN : 1 ≤ (2 : ℝ) * n + 1 := le_add_of_nonneg_left (by positivity)
  have hB₁ : M * Kc ≤ M * ((2 : ℝ) * n + 1) * Kc := by
    gcongr
    exact le_mul_of_one_le_right hM hN
  have hz : ∀ x, F.S.L₁.c x = 0 := by rw [F.L₁_eq]; exact fun _ => rfl
  refine ⟨fun x hx => ⟨PG.nrm_a F.S.pr₁ (fun x hx => (hκ 0 x hx).1) x hx, ?_, ?_⟩,
    fun x hx => ⟨PG.nrm_a (L := PU.Lt F.S.L₂) F.S.pr₂ (fun x hx => (hκ 1 x hx).1) x hx, ?_, ?_⟩⟩
  · intro i
    change ‖(F.S.κ 0 x)⁻¹ * F.S.L₁.b x i‖ ≤ _
    rw [norm_mul]
    exact (mul_le_mul (hκ 0 x hx).2 (hCoeff x hx i i).2.2.1 (norm_nonneg _) hB₀).trans hB₁
  · change ‖(F.S.κ 0 x)⁻¹ * F.S.L₁.c x‖ ≤ _
    rw [hz, mul_zero, norm_zero]
    exact (mul_nonneg hB₀ hKc).trans hB₁
  · intro i
    change ‖(F.S.κ 1 x)⁻¹ * (PU.Lt F.S.L₂).b x i‖ ≤ _
    have hd (a b i : Fin n) : ‖d1 (fun z => F.S.L₂.a z a b) i x‖ ≤ Kc := by
      have haxis : ‖(axis i : E n)‖ = 1 := by simp [axis, PiLp.norm_single]
      exact (by simpa only [d1, haxis, mul_one] using
        (fderiv ℝ (fun z => F.S.L₂.a z a b) x).le_opNorm (axis i) :
        ‖d1 (fun z => F.S.L₂.a z a b) i x‖ ≤ ‖fderiv ℝ (fun z => F.S.L₂.a z a b) x‖).trans
        (hCoeff x hx a b).2.2.2.2.1
    let A (k : Fin n) := d1 (fun z => F.S.L₂.a z k i) k x + d1 (fun z => F.S.L₂.a z i k) k x
    have htB : ‖(PU.Lt F.S.L₂).b x i‖ ≤ ((2 : ℝ) * n + 1) * Kc := by
      change ‖-(∑ k, A k) - F.S.L₂.b x i‖ ≤ _
      calc
        _ ≤ ‖∑ k, A k‖ + ‖F.S.L₂.b x i‖ :=
          (norm_sub_le (-(∑ k, A k)) (F.S.L₂.b x i)).trans_eq (by rw [norm_neg])
        _ ≤ (∑ _k : Fin n, (Kc + Kc)) + Kc :=
          add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _ =>
            (norm_add_le _ _).trans (add_le_add (hd k i k) (hd i k k))))) (hCoeff x hx i i).2.2.2.2.2
        _ = _ := by simp; ring
    rw [norm_mul, mul_assoc]
    exact mul_le_mul (hκ 1 x hx).2 htB (norm_nonneg _) hB₀
  · change ‖(F.S.κ 1 x)⁻¹ * (PU.Lt F.S.L₂).c x‖ ≤ _
    rw [ht x hx, mul_zero, norm_zero]
    exact (mul_nonneg hB₀ hKc).trans hB₁


set_option maxHeartbeats 650000 in
theorem CaseIScaledBounds.source_bound (K : ℕ → ℝ) (hK : 0 < K 0) [NeZero n]
    {DG M : ℝ} (hDG : 0 ≤ DG) (hM : 0 ≤ M) :
    ∃ CF ≥ (0 : ℝ), ∀ F : CaseI n, F.S.C.Bounded K → Convex ℝ (F.S.C.Ω : Set (E n)) →
      CaseIScaledBounds F DG →
      (∀ y ∈ F.S.C.Y, ∑ i, ‖caseIDrift F.D F.bb y i‖ ≤ M * F.Jr y) →
      ∀ m s, 0 < s → ∀ p ∈ F.S.C.Tube m s,
        ‖F.S.src p * (F.S.κ 1 p.2)⁻¹‖ ≤ CF * F.S.C.d p.1 p.2 ^ (-(n : ℝ)) * ‖F.Jc p.2‖ := by
  let Λ := (n : ℝ)^2 * K 0 * Real.exp (2 * K 0^2)
  let L := Real.sqrt Λ
  let D := max 1 (2 * K 0) * DG * L ^ (n : ℝ)
  let B := (Real.sqrt ((K 0)⁻¹ ^ n))⁻¹
  have hΛ : 0 < Λ := by
    have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    dsimp [Λ]
    positivity
  have hL : 0 < L := Real.sqrt_pos.mpr hΛ
  have hD : 0 ≤ D := by
    dsimp [D]
    exact mul_nonneg (mul_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)) hDG)
      (Real.rpow_nonneg hL.le _)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨(3 + M) * D * B, by positivity, fun F hC hconv hS hDr m s hs p hp => ?_⟩
  let C := F.S.C
  have hy := interior_subset hp.1
  have hx := hp.2.1
  have hyΩ := C.Y_sub_Ω hy
  have hr := BG.Collar_r_pos C (m := m) hs p.2
  have hds : 0 < C.dstar m := div_pos (pow_pos (half_pos C.t₀_pos) _) (by norm_num)
  have he : 0 < C.ed p.1 p.2 := (ENNReal.ofReal_pos.mpr (lt_min hds (by positivity))).trans hp.2.2.1
  have hfin := hp.2.2.2.trans ENNReal.ofReal_lt_top
  have hd : 0 < C.d p.1 p.2 := ENNReal.toReal_pos he.ne' hfin.ne
  have hxy : p.1 ≠ p.2 := by
    intro h
    rw [h, C.enode_ed_self hyΩ] at he
    exact lt_irrefl _ he
  have ht : p ∈ C8.Src.UU C.Ω := ⟨⟨hx, hyΩ⟩, hxy⟩
  have hseg (t) (ht : t ∈ Icc (0 : ℝ) 1) : p.1 + t • (p.2 - p.1) ∈ C.Ω := by
    have hh := hconv hx hyΩ (sub_nonneg.mpr ht.2) ht.1 (by ring : 1 - t + t = 1)
    have hEq : p.1 + t • (p.2 - p.1) = (1 - t) • p.1 + t • p.2 := by
      rw [smul_sub, sub_smul, one_smul]
      abel
    rw [hEq]
    exact hh
  have hu (x) (hx : x ∈ C.Ω) (v : E n) :
      gIn C.g x v v ≤ Λ * ‖v‖^2 := (D4Local.collar_metric_elliptic K hK C hC hx v).2
  have hed := F2b.ed_le_euc_of_segment C hΛ.le hu hseg
  have hde : C.d p.1 p.2 ≤ L * ‖p.1-p.2‖ :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed).trans_eq (ENNReal.toReal_ofReal (by positivity))
  have hpow : ‖p.1-p.2‖ ^ (-(n : ℝ)) ≤ L ^ (n : ℝ) * C.d p.1 p.2 ^ (-(n : ℝ)) := by
    have hdiv : C.d p.1 p.2 / L ≤ ‖p.1-p.2‖ := (div_le_iff₀ hL).mpr (by simpa [mul_comm] using hde)
    have hm := Real.rpow_le_rpow_of_nonpos (div_pos hd hL) hdiv (neg_nonpos.mpr (Nat.cast_nonneg n))
    rwa [Real.div_rpow hd.le hL.le, div_eq_mul_inv, Real.rpow_neg hL.le, inv_inv, mul_comm] at hm
  have hdiam : ‖p.1 - p.2‖ ≤ 2 * K 0 := (norm_sub_le _ _).trans (by
    have h₁ := mem_ball_zero_iff.mp (hC.2.2.2.2.2.1 hx)
    have h₂ := mem_ball_zero_iff.mp (hC.2.2.2.2.2.1 hyΩ)
    linarith)
  have hg := hS.greenSmooth.contDiffAt ((C8.Src.UU_open C.Ω).mem_nhds ht)
  have hgS : ContDiffAt ℝ 2 (fun z => F.S.G (p.1,z)) p.2 :=
    (hg.of_le (by simp)).comp p.2 (contDiff_const.prodMk contDiff_id).contDiffAt
  obtain ⟨_, hκ⟩ := hS.κ_inverse_bound hK hC
  rw [hS.source]
  apply F.normalized_source_bound hD hy (hκ 1 p.2 hyΩ).2 (hDr p.2 hy) hgS
  · intro i
    have haxis : ‖((0, axis i) : P n)‖ = 1 := by simp [Prod.norm_def, axis, PiLp.norm_single]
    have heq : d1 (fun z => F.S.G (p.1,z)) i p.2 = fderiv ℝ F.S.G p (0,axis i) := by
      have hEmb : HasFDerivAt (fun y : E n => (p.1,y))
          (ContinuousLinearMap.inr ℝ (E n) (E n)) p.2 :=
        (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
      have hh := (hg.differentiableAt (by simp)).hasFDerivAt.comp p.2 hEmb
      change fderiv ℝ (F.S.G ∘ fun y : E n => (p.1,y)) p.2 (axis i) = _
      rw [hh.fderiv]
      rfl
    have hE : (2 : ℝ) - n - (1 : ℕ) = 1 + -(n : ℝ) := by push_cast; ring
    have hPos : 0 < ‖p.1-p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hJet := hS.greenJet 1 (by simp) p ht
    rw [norm_iteratedFDeriv_one, hE, Real.rpow_add hPos, Real.rpow_one] at hJet
    rw [heq]
    calc
      _ ≤ ‖fderiv ℝ F.S.G p‖ := by simpa only [haxis, mul_one] using (fderiv ℝ F.S.G p).le_opNorm (0,axis i)
      _ ≤ _ := hJet.trans <| calc
        _ ≤ DG * (max 1 (2 * K 0) * (L ^ (n : ℝ) * C.d p.1 p.2 ^ (-(n : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hdiam.trans (le_max_right _ _)) hpow
            (Real.rpow_nonneg (norm_nonneg _) _)
            ((by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _))) hDG
        _ = _ := by dsimp [D]; ring
  · intro i k
    have hJet := hS.greenJet 2 (by simp) p ht
    rw [show (2 : ℝ) - n - (2 : ℕ) = -(n : ℝ) by push_cast; ring] at hJet
    have hD' : DG * L ^ (n : ℝ) ≤ D := by
      dsimp [D]
      gcongr
      exact le_mul_of_one_le_left hDG (le_max_left _ _)
    calc
      _ ≤ ‖iteratedFDeriv ℝ 2 F.S.G p‖ := caseII_snd_hessian_le (C8.Src.UU_open C.Ω) hS.greenSmooth ht i k
      _ ≤ DG * ‖p.1-p.2‖ ^ (-(n : ℝ)) := hJet
      _ ≤ DG * (L ^ (n : ℝ) * C.d p.1 p.2 ^ (-(n : ℝ))) := mul_le_mul_of_nonneg_left hpow hDG
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hD' (Real.rpow_nonneg hd.le _)


theorem CaseI.Jr_continuous (F : CaseI n) : ContinuousOn F.Jr F.S.C.Y := by
  have ho := F.S.C.Ω.isOpen
  apply ContinuousOn.mono _ F.S.C.Y_sub_Ω
  unfold CaseI.Jr
  refine (continuousOn_finsetSum _ (fun i _ => continuousOn_finsetSum _ (fun k _ => ?_))).add
    (continuousOn_finsetSum _ (fun l _ => continuousOn_finsetSum _ (fun k _ => ?_)))
  · have h := (F.smooth.1 1 i k).sub (F.smooth.1 0 i k)
    exact h.continuousOn.norm.add (h.fderiv_of_isOpen (m := ∞) ho (by simp)).continuousOn.norm
  · have hU := (F.smooth.2.2.1 1 l).sub (F.smooth.2.2.1 0 l)
    have hV := (F.smooth.2.2.2.1 1 l).sub (F.smooth.2.2.2.1 0 l)
    have hcont {f : E n → ℂ} (hf : ContDiffOn ℝ ∞ f F.S.C.Ω) :
        ContinuousOn (iteratedFDeriv ℝ k f) F.S.C.Ω := by
      intro x hx
      exact (((hf.contDiffAt (ho.mem_nhds hx)).iteratedFDeriv_right
        (m := 0) (i := k) (by simp)).continuousAt).continuousWithinAt
    exact (hcont hU).norm.add (hcont hV).norm

theorem Setting.std_mono_coeff {S : Setting n} {K : ℕ → ℝ} {a b : ℝ}
    (h : S.Std K a) (hab : a ≤ b) : S.Std K b := by
  refine ⟨h.bounded, ?_, h.van, h.bform, h.cstd, h.marg⟩
  intro x hx i k
  obtain ⟨ha₁, hd₁, hb₁, ha₂, hd₂, hb₂⟩ := h.coeff x hx i k
  exact ⟨ha₁.trans hab, hd₁.trans hab, hb₁.trans hab, ha₂.trans hab, hd₂.trans hab, hb₂.trans hab⟩

theorem Setting.coeffBound2_mono_coeff {S : Setting n} {a b : ℝ}
    (h : S.CoeffBound2 a) (hab : a ≤ b) : S.CoeffBound2 b :=
  ⟨h.1.mono fun _ hx => ⟨hx.1.trans hab, hx.2.trans hab⟩, fun x hx i k =>
    ⟨(h.2 x hx i k).1.trans hab, (h.2 x hx i k).2.trans hab⟩⟩

theorem Collar.normOp_mono_coeff (C : Collar n) {a b : ℝ} {j : Fin 2} {L : Op n}
    (h : C.NormOp j a L) (hab : a ≤ b) : C.NormOp j b L := fun x hx =>
  ⟨(h x hx).1, fun i => ((h x hx).2.1 i).trans hab, (h x hx).2.2.trans hab⟩

set_option maxHeartbeats 850000 in
/-- All trace outputs follow from one normalized cone mass bound and the
actual Green, multiplier and drift bounds. -/
theorem CaseI.jetPayload_of_mass (F : CaseI n) (hn : 2 ≤ n) {K : ℕ → ℝ} {DG Kc CF Cprep : ℝ}
    (hK : 0 < K 0) (hStd : F.S.Std K Kc) (hS : CaseIScaledBounds F DG)
    (hN₁ : F.S.C.NormOp 0 Kc (PU.Nrm (F.S.κ 0) F.S.L₁))
    (hN₂ : F.S.C.NormOp 1 Kc (PU.Nrm (F.S.κ 1) (PU.Lt F.S.L₂)))
    {m : ℕ} (hMass : CaseITransitionMass F m Cprep)
    (hsrc : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ p ∈ F.S.C.Tube m s,
      ‖F.S.src p * (F.S.κ 1 p.2)⁻¹‖ ≤ CF * F.S.C.d p.1 p.2 ^ (- (n : ℝ)) * ‖F.Jc p.2‖) :
    CaseIJetPayload F m Kc CF Cprep := by
  intro s hs N H' hext
  obtain ⟨A, hA, N₀, hNc, hNd, hNU, H₀, DH₀, hH₀, ha, hDH₀, hMass⟩ := hMass
  obtain ⟨_, hκ⟩ := hS.κ_inverse_bound hK hStd.bounded
  have hκ₀ (j) (x) (hx : x ∈ F.S.C.Ω) : F.S.κ j x ≠ 0 := (hκ j x hx).1
  have hsrc' : ∀ᵐ p ∂volume.restrict (F.S.C.Tube m s),
      ‖F.S.src p * (F.S.κ 1 p.2)⁻¹‖ ≤ CF * F.S.C.d p.1 p.2 ^ (- (n : ℝ)) * ‖F.Jc p.2‖ :=
    (ae_restrict_mem (F.S.C.enode_tube_open m s).measurableSet).mono (hsrc s hs)
  obtain ⟨DH, D2H, hRest⟩ := F.S.caseI_traceRest_of_cone_mass hn hs hStd.cstd.Yconn hA
    hNc hNd hNU hH₀ ha hDH₀ (hMass s hs) hStd.van hext
    (hS.κsmooth 0) (hS.κsmooth 1) (hκ₀ 0) (hκ₀ 1) hsrc'
  have hA₁ := PG.nrm_admissible F.S.adm₁ (hS.κsmooth 0) (hκ₀ 0)
  have hA₂ := PG.nrm_admissible (PU.Lt_admissible F.S.C.Ω.isOpen F.S.adm₂) (hS.κsmooth 1) (hκ₀ 1)
  have hInv (j : Fin 2) : SmoothElliptic F.S.C.Ω (fun x => (F.S.C.gm j x)⁻¹) :=
    ⟨Global.GP.contDiffOn_inv_entry ⟨F.S.C.gm_smooth j, F.S.C.gm_posDef j⟩,
      fun x hx => (F.S.C.gm_posDef j x hx).inv⟩
  exact ⟨_, _, _, DH, D2H, hN₁, hN₂, hRest,
    F.weak_jets_of_trace_rest hext (hS.κsmooth 1) (hκ₀ 1) hN₁ hN₂ hA₁ hA₂ hInv hRest⟩


set_option maxHeartbeats 850000 in
/-- The same constants apply to every fixed-`m` tail. Only the common
transition mass on that tail remains as a hypothesis. -/
theorem caseI_outputs_of_uniform_mass (hn : 3 ≤ n) (K : ℕ → ℝ) (hK : 0 < K 0)
    {Kc CG DG : ℝ} (hKc : 0 ≤ Kc) (hDG : 0 ≤ DG) :
    ∃ Kc' CF CJ Cf C₀, ∀ m (Fs : ℕ → CaseI n), CaseI.Conv Fs →
      (∀ j, (Fs j).S.Std K Kc ∧ (Fs j).S.CoeffBound2 Kc ∧ (Fs j).S.C.GreenBd CG (Fs j).S.G ∧
        CaseIScaledBounds (Fs j) DG ∧ Convex ℝ ((Fs j).S.C.Ω : Set (E n)) ∧
        (∀ x ∈ (Fs j).S.C.Ω, ∀ a, ∃ w : ℂ, ‖w‖ = 1 ∧
          (Fs j).D a x = Dbal (fun _ => w) ((Fs j).S.C.gm a) x) ∧
        ∃ A : ℝ, 2 * (Fs j).S.C.Cdepth / ((Fs j).S.C.c₀ * (Fs j).S.C.dstar m) < A ∧
          (Fs j).S.ExtendsTo ((Fs j).S.cone A)) →
      ∀ᶠ j in atTop, ∀ Cprep, CaseITransitionMass (Fs j) m Cprep →
        CaseIOut (Fs j) m K Kc' CG CF CJ Cf C₀ Cprep ∧ CaseIJetPayload (Fs j) m Kc' CF Cprep := by
  let : NeZero n := ⟨by omega⟩
  have hn₂ : 2 ≤ n := by omega
  let Kn := (Real.sqrt ((K 0)⁻¹ ^ n))⁻¹ * ((2 : ℝ) * n + 1) * Kc
  let Kc' := max Kc Kn
  obtain ⟨δ, hδ, C₀, -, hmetric⟩ := caseI_metric_gate hn K hK.le hKc
  obtain ⟨Cf, hframe⟩ := caseI_conv_frame_bounds (n := n) K hK
  obtain ⟨M, hM, hdrift⟩ := caseI_conv_drift_size (n := n) K hK.le hKc
  obtain ⟨CF, -, hsource⟩ := CaseIScaledBounds.source_bound (n := n) K hK hDG hM
  refine ⟨Kc', CF, 1 + M, Cf, C₀, fun m Fs hConv hFs => ?_⟩
  have hB (j) := (hFs j).1.bounded
  filter_upwards [caseI_conv_tensor_close Fs hConv hδ, hframe Fs hConv hB,
    hdrift Fs hConv (fun j => (hFs j).1), caseI_conv_Jone Fs hConv K hK hB m]
    with j hClose hFrame hDrift hJone Cprep hMass
  let F := Fs j
  obtain ⟨hStd, hCb₂, hGreen, hS, hconv, hPhase, hCone⟩ := hFs j
  have hStd' := Setting.std_mono_coeff hStd (show Kc ≤ Kc' from le_max_left _ _)
  have hCb₂' := Setting.coeffBound2_mono_coeff hCb₂ (show Kc ≤ Kc' from le_max_left _ _)
  obtain ⟨hN₁, hN₂⟩ := F.normOps hS hK hStd.bounded hKc hStd.coeff
  have hN₁' := F.S.C.normOp_mono_coeff hN₁ (show Kn ≤ Kc' from le_max_right _ _)
  have hN₂' := F.S.C.normOp_mono_coeff hN₂ (show Kn ≤ Kc' from le_max_right _ _)
  have hJets := F.jetPayload_of_mass hn₂ hK hStd' hS hN₁' hN₂' hMass
    (fun s hs => hsource F hStd.bounded hconv hS hDrift m s hs.1)
  refine ⟨⟨hStd', hCb₂', hGreen, hCone, hFrame.1, hFrame.2, F.bsize_of_drift hDrift,
    F.Jr_continuous, hJone, hmetric F hStd.bounded hStd.coeff hClose hPhase m, ?_⟩, hJets⟩
  intro s hs N H' hE
  obtain ⟨L₁,L₂,F₀,DH,D2H,hL₁,hL₂,hRest,-⟩ := hJets s hs N H' hE
  exact ⟨L₁,L₂,F₀,DH,D2H,hL₁,hL₂,hRest⟩

#print axioms caseI_outputs_of_uniform_mass



set_option maxHeartbeats 850000 in
/-- The only analytic assumption on the setup is the physical cone rate
for the genuine mixed kernel. -/
theorem setupI_weak_of_cone_rate (hRate : CaseIPhysicalConeRate n) : SetupIWeakStmt n := by
  intro hn I g hg om hω hom1 hom0 b hb hdivb hW Uf Vf hUs hVs hUeq hVeq hUW hVW hRe hU0 hV0
    G H hG hH hvan hbound
  obtain ⟨e, K, Kc, CG, DG, hK, hKc, hDG, hSeq⟩ := caseI_root_sequence (q := True) (fun _ => hRate)
    hn I hg hω hom1 hom0 hb hdivb hW hUs hVs hUW hVW hRe hU0 hV0 hvan (fun _ => hbound)
    hG hH hUeq hVeq
  obtain ⟨Kc', CF, CJ, Cf, C₀, hOutput⟩ := caseI_outputs_of_uniform_mass hn K hK (CG := CG) hKc hDG
  refine ⟨e, K, Kc', CG, CF, CJ, Cf, C₀, fun m hm => ?_⟩
  obtain ⟨Fs, hFs, hConv, hMass, hBack⟩ := hSeq m hm
  obtain ⟨Cprep, hCprep⟩ := hMass trivial
  have hOut := hOutput m Fs hConv (fun j => ⟨(hFs j).1, (hFs j).2.1, (hFs j).2.2.2⟩)
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 hOut
  let F (j : ℕ) := Fs (j + j₀)
  have h (j : ℕ) := hj₀ (j + j₀) (Nat.le_add_left _ _) Cprep (hCprep (j + j₀))
  refine ⟨F, Cprep, fun j => (h j).1, fun j => (hFs (j + j₀)).2.2.1, fun j => (h j).2, ?_, ?_⟩
  · intro k ε hε
    exact (tendsto_add_atTop_nat j₀).eventually (hConv k ε hε)
  · rintro ⟨j, hj⟩
    exact hBack ⟨j + j₀, hj⟩

#print axioms setupI_weak_of_cone_rate


/-- Transfer the numerical crossing bound to the already constructed
solution using the connected anchor joining the output ball to its input. -/
theorem caseI_cross_agree_on_output_ball (X : C8.CrossPlan n) {centre : P n} {v : E n} {η : ℝ}
    {Q : P n → ℝ} (W : C8.CrossAnchor X centre v η Q)
    {L₁ L₂ : Op n} {U : Opens (E n)} (h₁ : L₁.Admissible U) (h₂ : L₂.Admissible U)
    (hΩ : X.output ⊆ C8.Src.UU U) {src F G : P n → ℂ}
    (hF : C8.Src.WeakSrc L₁ L₂ src X.output F) (hG : C8.Src.WeakSrc L₁ L₂ src X.output G)
    (hag : F =ᵐ[volume.restrict (X.output ∩ X.input)] G) :
    F =ᵐ[volume.restrict (_root_.Metric.ball centre W.radius)] G := by
  let B := _root_.Metric.ball centre W.radius
  let V := B ∪ W.tube
  have hVOpen : IsOpen V := _root_.Metric.isOpen_ball.union W.tube_open
  have hR : 0 < W.radius := (_root_.Metric.mem_ball.mp W.anchor_close).trans_le' dist_nonneg
  have hConn : IsConnected V := (_root_.Metric.isConnected_ball hR).union
    ⟨_, W.anchor_close, W.anchor_mem⟩ W.tube_conn
  have hVO : V ⊆ X.output := union_subset W.radius_covers W.tube_output
  let Z := X.output ∩ X.input
  have hZ : IsOpen Z := (X.oOpen₁.prod X.oOpen₂).inter
    ((X.open₁.prod X.sOpen₂).union (X.sOpen₁.prod X.open₂))
  have hVZ : (V ∩ Z).Nonempty := by
    obtain ⟨p, hpT, hpI⟩ := W.tube_input
    exact ⟨p, Or.inr hpT, W.tube_output hpT, hpI⟩
  exact ae_restrict_of_ae_restrict_of_subset (show B ⊆ V from subset_union_left)
    (C8.Src.weakSrc_unique h₁ h₂ hVOpen hConn (hVO.trans hΩ)
      (C8.Src.weakSrc_mono hF hVO) (C8.Src.weakSrc_mono hG hVO)
      (hVOpen.inter hZ) hVZ inter_subset_left (ae_restrict_of_ae_restrict_of_subset inter_subset_right hag))


/-- The (L^2) norm on a product chart gains exactly (r^{-n})
under pullback by a scalar dilation of both endpoints. -/
theorem caseI_eLpNorm_pairAffine {Z : Type*} [NormedAddCommGroup Z] {a : E n} {r : ℝ} (hr : 0 < r)
    {D : Set (P n)} {f : P n → Z} (hf : MemLp f 2 (volume.restrict D)) :
    eLpNorm (f ∘ C8.pairAffine a r) 2 (volume.restrict (C8.pairAffine a r ⁻¹' D)) =
      ENNReal.ofReal ((r ^ n)⁻¹) * eLpNorm f 2 (volume.restrict D) := by
  let A := C8.pairAffine a r
  have hmap := C8.pairAffine_map_restrict a hr D
  have hfm : AEStronglyMeasurable f (Measure.map A (volume.restrict (A ⁻¹' D))) := by
    rw [hmap]
    exact hf.aestronglyMeasurable.smul_measure _
  rw [← eLpNorm_map_measure hfm (C8.pairAffine_measurableEmbedding a hr.ne').measurable.aemeasurable,
    hmap, eLpNorm_smul_measure_of_ne_top (by norm_num) _ _ hf.aestronglyMeasurable,
    smul_eq_mul]
  congr 1
  have he : (1 / (2 : ℝ≥0∞)).toReal = 1 / 2 := by norm_num
  rw [he, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
  congr 1
  have hrn : 0 < r ^ n := pow_pos hr _
  rw [two_mul, pow_add, ← pow_two, ← inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul (inv_pos.mpr hrn).le]
  norm_num


set_option maxHeartbeats 700000 in
/-- Control the already constructed kernel on the anchor ball by its mass
on the two input arms and that of the particular solution. -/
theorem caseI_cross_bound_on_existing (X : C8.CrossPlan n) {centre : P n} {v : E n} {η : ℝ}
    {Q : P n → ℝ} (W : C8.CrossAnchor X centre v η Q)
    {L₁ L₂ : Op n} {U : Opens (E n)} (h₁ : L₁.Admissible U) (h₂ : L₂.Admissible U)
    (hU₁ : X.Ω₁ ⊆ U) (hU₂ : X.Ω₂ ⊆ U) (hsep : X.Ω₁ ×ˢ X.Ω₂ ⊆ C8.Src.UU U)
    {σ₁ σ₂ : ℝ} (hσ₁ : σ₁ ∈ Ioo (0 : ℝ) 1) (hσ₂ : σ₂ ∈ Ioo (0 : ℝ) 1) (hσ : 1 < σ₁ + σ₂)
    {C₁ C₂ : ℝ}
    (hI₁ : ∀ w, L2Sol L₁.appT X.Ω₁ w →
      (eLpNorm w 2 (volume.restrict X.O₁)).toReal ≤
        C₁ * (eLpNorm w 2 (volume.restrict X.S₁)).toReal ^ σ₁ *
          (eLpNorm w 2 (volume.restrict X.Ω₁)).toReal ^ (1 - σ₁))
    (hI₂ : ∀ w, L2Sol L₂.app X.Ω₂ w →
      (eLpNorm w 2 (volume.restrict X.O₂)).toReal ≤
        C₂ * (eLpNorm w 2 (volume.restrict X.S₂)).toReal ^ σ₂ *
          (eLpNorm w 2 (volume.restrict X.Ω₂)).toReal ^ (1 - σ₂))
    {src P₀ F : P n → ℂ}
    (hP : C8.Src.WeakSrc L₁ L₂ src (X.Ω₁ ×ˢ X.Ω₂) P₀)
    (hPLp : MemLp P₀ 2 (volume.restrict (X.Ω₁ ×ˢ X.Ω₂)))
    {C : Set (P n)} (hC : IsCompact C) (hinput : X.input ⊆ C)
    {D : Set (P n)} (hCD : C ⊆ D) (hOD : X.output ⊆ D)
    (hF : C8.Src.WeakSrc L₁ L₂ src D F) :
    let Kc := ENNReal.ofReal C₁ ^ (2 : ℝ) * ENNReal.ofReal C₂ ^ (2 : ℝ)
    let K₀ := 1 + 3 * Real.sqrt Kc.toReal / (1 - (1 / 2 : ℝ) ^ (σ₁ + σ₂ - 1))
    let K := max K₀ 0 + 1
    eLpNorm F 2 (volume.restrict (_root_.Metric.ball centre W.radius)) ≤ ENNReal.ofReal
      (K * ((eLpNorm F 2 (volume.restrict X.input)).toReal +
        (eLpNorm P₀ 2 (volume.restrict (X.Ω₁ ×ˢ X.Ω₂))).toReal)) := by
  obtain ⟨F', hF', hBound, heq⟩ := caseI_cross_run_with_bounds X h₁ h₂ hU₁ hU₂ hsep hσ₁ hσ₂ hσ
    hI₁ hI₂ hP hPLp hC hinput hCD hF
  have hOut := (prod_mono X.oSub₁ X.oSub₂).trans hsep
  have hEq := caseI_cross_agree_on_output_ball X W h₁ h₂ hOut hF' (C8.Src.weakSrc_mono hF hOD) heq
  rw [← eLpNorm_congr_ae hEq]
  exact (eLpNorm_mono_measure _ (Measure.restrict_mono W.radius_covers le_rfl)).trans hBound

/-- On a common compact physical chart the actual source has a second-order
Green majorant, including its first-order drift contribution. -/
theorem caseI_source_physical_majorant {U : Opens (E n)}
    (D : Fin 2 → E n → Matrix (Fin n) (Fin n) ℂ) (b : Fin 2 → E n → Fin n → ℂ)
    (hD : ∀ j i k, ContDiffOn ℝ ∞ (fun x => D j x i k) U)
    (hs : ∀ j, ∀ x ∈ U, ∀ i k, D j x i k = D j x k i)
    (hb : ∀ j i, ContDiffOn ℝ ∞ (fun x => b j x i) U)
    (hdiv : ∀ j, ∀ x ∈ U, ∑ i, d1 (fun w => b j w i) i x = 0)
    {Q : Set (E n)} (hQ : IsCompact Q) (hQU : Q ⊆ U)
    {G : P n → ℂ} (hG : ContDiffOn ℝ ∞ G (C8.Src.UU U))
    {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (h₁ : ∀ p ∈ (Q ×ˢ Q) ∩ offDiag, ‖fderiv ℝ G p‖ ≤ M₁ * ‖p.1-p.2‖ ^ (1 - (n : ℝ)))
    (h₂ : ∀ p ∈ (Q ×ˢ Q) ∩ offDiag, ‖iteratedFDeriv ℝ 2 G p‖ ≤ M₂ * ‖p.1-p.2‖ ^ (-(n : ℝ))) :
    ∃ C ≥ (0 : ℝ), ∀ p : P n, p.1 ∈ Q → p.2 ∈ Q → p.1 ≠ p.2 →
      ‖caseI_src (balancedOp (D 0) (b 0)) (balancedOp (D 1) (b 1)) G p‖ ≤
        C * ‖p.1-p.2‖ ^ (-(n : ℝ)) := by
  have hcD (i k : Fin n) : ContinuousOn (fun x => caseITensor D x i k) U :=
    ((hD 1 i k).sub (hD 0 i k)).continuousOn
  have hBcoef (j : Fin 2) (i : Fin n) :
      ContinuousOn (fun x => (balancedOp (D j) (-b j)).b x i) U :=
    ((ContDiffOn.sum fun k _ => PU.contDiffOn_d1 U.isOpen (hD j k i) k).neg.add
      (hb j i).neg).continuousOn
  have hcB (i : Fin n) : ContinuousOn (fun x => caseIDrift D (fun j => -b j) x i) U :=
    (hBcoef 1 i).sub (hBcoef 0 i)
  obtain ⟨A, hA⟩ := Carleman.exists_upper_of_compact hQ
    ((continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun k _ => (hcD i k).norm).mono hQU)
  obtain ⟨B, hB⟩ := Carleman.exists_upper_of_compact hQ
    ((continuousOn_finsetSum _ fun i _ => (hcB i).norm).mono hQU)
  obtain ⟨R, hR⟩ := Carleman.exists_upper_of_compact hQ (continuous_norm.continuousOn (s := Q))
  let M := max (M₁ * (2 * max R 0)) M₂
  have hM : 0 ≤ M := hM₂.trans (le_max_right _ _)
  refine ⟨(max A 0 + max B 0) * M, by positivity, fun p hx hy hne => ?_⟩
  have hp : p ∈ C8.Src.UU U := ⟨⟨hQU hx, hQU hy⟩, hne⟩
  have hg := hG.contDiffAt ((C8.Src.UU_open U).mem_nhds hp)
  have hgS : ContDiffAt ℝ 2 (fun y => G (p.1,y)) p.2 :=
    (hg.of_le (by simp)).comp p.2 (contDiff_const.prodMk contDiff_id).contDiffAt
  have hPos : 0 < ‖p.1-p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hpow : 0 ≤ ‖p.1-p.2‖ ^ (-(n : ℝ)) := Real.rpow_nonneg hPos.le _
  have hsize : ‖p.1-p.2‖ ≤ 2 * max R 0 := by
    have hx' : ‖p.1‖ ≤ max R 0 := (le_abs_self ‖p.1‖).trans ((hR _ hx).trans (le_max_left _ _))
    have hy' : ‖p.2‖ ≤ max R 0 := (le_abs_self ‖p.2‖).trans ((hR _ hy).trans (le_max_left _ _))
    exact (norm_sub_le _ _).trans (by linarith)
  have hd₁ (i : Fin n) : ‖d1 (fun y => G (p.1,y)) i p.2‖ ≤ M * ‖p.1-p.2‖ ^ (-(n : ℝ)) := by
    have hEmb : HasFDerivAt (fun y : E n => (p.1,y))
        (ContinuousLinearMap.inr ℝ (E n) (E n)) p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
    have hh := (hg.differentiableAt (by simp)).hasFDerivAt.comp p.2 hEmb
    have haxis : ‖((0, axis i) : P n)‖ = 1 := by simp [Prod.norm_def, axis, PiLp.norm_single]
    change ‖fderiv ℝ (G ∘ fun y : E n => (p.1,y)) p.2 (axis i)‖ ≤ _
    rw [hh.fderiv]
    refine (show ‖fderiv ℝ G p (0,axis i)‖ ≤ ‖fderiv ℝ G p‖ from by
      simpa only [haxis, mul_one] using (fderiv ℝ G p).le_opNorm (0,axis i)).trans ((h₁ p ⟨⟨hx,hy⟩,hne⟩).trans ?_)
    have he : 1 - (n : ℝ) = 1 + -(n : ℝ) := sub_eq_add_neg _ _
    rw [he, Real.rpow_add hPos, Real.rpow_one, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hsize hM₁).trans (le_max_left _ _)) hpow
  have hd₂ (i k : Fin n) : ‖fderiv ℝ (fderiv ℝ (fun y => G (p.1,y))) p.2 (axis i) (axis k)‖ ≤
      M * ‖p.1-p.2‖ ^ (-(n : ℝ)) := by
    rw [← PU.d2_eq_fderiv hgS]
    exact (caseII_snd_hessian_le (C8.Src.UU_open U) hG hp i k).trans
      ((h₂ p ⟨⟨hx,hy⟩,hne⟩).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hpow))
  unfold caseI_src inY
  rw [caseI_balanced_appT_neg (hD 1) (hs 1) (hb 1) (hdiv 1) (hQU hy) hgS,
    caseI_balanced_appT_neg (hD 0) (hs 0) (hb 0) (hdiv 0) (hQU hy) hgS, mul_assoc]
  exact caseI_balanced_difference_norm_le D (fun j => -b j) (mul_nonneg hM hpow)
    ((le_abs_self _).trans ((hA _ hy).trans (le_max_left _ _)))
    ((le_abs_self _).trans ((hB _ hy).trans (le_max_left _ _))) hd₁ hd₂

#print axioms caseI_source_physical_majorant

/-- A crossing at a positive normalized height with a common bound and
a common lower bound on its chord lengths. -/
structure CaseIQuantitativeAnchor (L₁ L₂ : Op n) (centre : P n) (v : E n)
    (η K B : ℝ) (heightGap : P n → ℝ) where
  X : C8.CrossPlan n
  interpolation : CaseICrossEstimates X L₁ L₂
  interpolation_le : interpolation.const ≤ K
  anchor : C8.CrossAnchor X centre v η heightGap
  bounded : closure X.Ω₁ ×ˢ closure X.Ω₂ ⊆ _root_.Metric.closedBall centre B
  separated : ∀ p ∈ closure X.Ω₁ ×ˢ closure X.Ω₂, η ≤ ‖p.1-p.2‖
  C : Set (P n)
  compact : IsCompact C
  input : X.input ⊆ C
  support_sub : C ⊆ closure X.Ω₁ ×ˢ closure X.Ω₂
  gap : ∀ p ∈ C, η < heightGap p

set_option maxHeartbeats 2200000 in
open C8.MT in
/-- Uniform quantitative crossing for normalized positive levels in a
compact range. This uses compactness in the reference chord and height,
with the numerical budget as a filter tending to infinity. -/
theorem caseI_quantitative_anchor_uniform (swapPlan : Bool) (I : Interface n)
    {g : Fin 2 → MetricField n} {κ : Fin 2 → E n → ℂ} {b : Fin 2 → E n → Fin n → ℂ}
    (hg : ∀ j, SmoothElliptic I.U (g j)) (heq : g 0 0 = g 1 0)
    (hκ : ∀ j, ContDiffOn ℝ ∞ (κ j) I.U) (hκ0 : ∀ j, ∀ x ∈ I.U, κ j x ≠ 0)
    (hb : ∀ j i, ContDiffOn ℝ ∞ (fun x => b j x i) I.U)
    (hdiv : ∀ j, ∀ x ∈ I.U, ∑ i, d1 (fun z => b j z i) i x = 0)
    {δ A : ℝ} (hδ : 0 < δ) {v : E n} (hv : 0 < fderiv ℝ I.ρ 0 v) :
    let L := fun j => balancedOp (Dbal (κ j) (g j)) (b j)
    ∃ η > 0, ∃ K > 0, ∃ r₀ > 0, ∀ a : E n, ∀ r c : ℝ, ∀ om : E n,
      ‖a‖ < r₀ → 0 < r → r < r₀ → c ∈ Icc δ A → qd (g 0 0) (fun i => om i) = 1 →
      0 ≤ C8.heightAtScale I.ρ a r om →
      Nonempty (CaseIQuantitativeAnchor (C8.opAtScale (L 0) a r) (C8.opAtScale (L 1) a r)
        (if swapPlan then (0,om) else (om,0)) v η K 2
        (fun p => c * (C8.MT.nrm (g 0 0) (p.1-p.2) - 1) -
          C8.heightAtScale I.ρ a r (if swapPlan then p.1 else p.2))) := by
  dsimp only []
  let L := fun j => balancedOp (Dbal (κ j) (g j)) (b j)
  let T := Icc δ A ×ˢ {om : E n | qd (g 0 0) (fun i => om i) = 1}
  have hT : IsCompact T := isCompact_Icc.prod (C8.compact_unit_chords ((hg 0).2 0 I.zero_mem))
  let Local := (E n × ℝ) × ℝ
  let W := Local × ℝ
  let zero : W := (((0,0),0),0)
  let ok (k : W × (ℝ × E n)) : Prop :=
    let p := k.1.1.1
    let η := k.1.1.2
    let u := k.1.2
    let c := k.2.1
    let om := k.2.2
    0 < u → 0 < p.2 → 0 ≤ C8.heightAtScale I.ρ p.1 p.2 om →
    Nonempty (CaseIQuantitativeAnchor (C8.opAtScale (L 0) p.1 p.2) (C8.opAtScale (L 1) p.1 p.2)
      (if swapPlan then (0,om) else (om,0)) v η u⁻¹ 2
      (fun q => c * (C8.MT.nrm (g 0 0) (q.1-q.2) - 1) -
        C8.heightAtScale I.ρ p.1 p.2 (if swapPlan then q.1 else q.2)))
  have htube : ∀ᶠ w in 𝓝 zero, ∀ k ∈ T, ok (w,k) := by
    apply hT.eventually_forall_of_forall_eventually
    rintro ⟨c,om⟩ ⟨hc,hom⟩
    have hFlat : Tendsto (fun k : W × (ℝ × E n) => (k.1.1, k.2))
        (𝓝 (zero,(c,om))) (𝓝 ((((0 : E n), (0 : ℝ)), (0 : ℝ)),(c,om))) := by
      exact (continuous_fst.comp continuous_fst).continuousAt.prodMk continuous_snd.continuousAt
    have hScale : Tendsto (fun k : W × (ℝ × E n) => k.1.1.1)
        (𝓝 (zero,(c,om))) (𝓝 ((0 : E n), (0 : ℝ))) := by
      exact (continuous_fst.continuousAt.tendsto).comp ((continuous_fst.continuousAt.tendsto).comp hFlat)
    by_cases hord : 0 ≤ fderiv ℝ I.ρ 0 om
    · have hSelected : ∃ X : C8.CrossPlan n,
          Nonempty (C8.CrossCut X (fun _ => g 0 0) (fun _ => g 1 0)) ∧
          closure X.Ω₁ ×ˢ closure X.Ω₂ ⊆ offDiag ∧
          ∃ C : Set (P n), IsCompact C ∧ X.input ⊆ C ∧
            ∀ᶠ k : Local × (ℝ × E n) in 𝓝 (((0,0),0),(c,om)),
              Nonempty (C8.CrossAnchor X (if swapPlan then (0,k.2.2) else (k.2.2,0)) v k.1.2
                (fun q => k.2.1 * (C8.MT.nrm (g 0 0) (q.1-q.2) - 1) -
                  C8.heightAtScale I.ρ k.1.1.1 k.1.1.2 (if swapPlan then q.1 else q.2))) ∧
              closure X.Ω₁ ×ˢ closure X.Ω₂ ⊆
                _root_.Metric.closedBall (if swapPlan then (0,k.2.2) else (k.2.2,0)) 2 ∧
              ∀ q ∈ C, k.1.2 < k.2.1 * (C8.MT.nrm (g 0 0) (q.1-q.2) - 1) -
                C8.heightAtScale I.ρ k.1.1.1 k.1.1.2 (if swapPlan then q.1 else q.2) := by
        cases swapPlan
        · obtain ⟨X, ⟨cut⟩, hSep, C, hCc, hInput, _, hGeom⟩ :=
            C8.normalized_cross_anchor_retained_nhds I (hg 0) (hg 1) heq (hδ.trans_le hc.1) hom hord hv
          have cut' : C8.CrossCut X (fun _ => g 0 0) (fun _ => g 1 0) :=
            cut.changeMetrics cut.cut₁.hstrict (by simpa only [← heq] using cut.cut₂.hstrict)
          refine ⟨X,⟨cut'⟩,hSep,C,hCc,hInput,hGeom.mono ?_⟩
          exact fun _ ⟨_,hA,hB,_,hG⟩ => ⟨hA,hB,hG⟩
        · obtain ⟨X, ⟨cut⟩, hSep, C, hCc, hInput, _, hGeom⟩ :=
            C8.normalized_cross_anchor_retained_nhds I (hg 1) (hg 0) heq.symm (hδ.trans_le hc.1)
              (by rw [← heq]; exact hom) hord hv
          have cut' : C8.CrossCut X.swap (fun _ => g 0 0) (fun _ => g 1 0) :=
            cut.swap.changeMetrics (by simpa only [heq] using cut.swap.cut₁.hstrict) cut.swap.cut₂.hstrict
          have hSep' : closure X.swap.Ω₁ ×ˢ closure X.swap.Ω₂ ⊆ offDiag := by
            intro q hq
            exact (C8.swap_offDiag q).mp (hSep (a := q.swap) ⟨hq.2,hq.1⟩)
          refine ⟨X.swap,⟨cut'⟩,hSep',Prod.swap '' C,hCc.image continuous_swap,
            fun p hp => ⟨p.swap, hInput (X.swap_input.mp hp), Prod.swap_swap p⟩, ?_⟩
          filter_upwards [hGeom] with k ⟨_,⟨hA⟩,hB,_,hG⟩
          refine ⟨⟨?_⟩,?_,?_⟩
          · have hQ : ((fun q : P n => k.2.1 * (C8.MT.nrm (g 1 0) (q.1-q.2) - 1) -
                C8.heightAtScale I.ρ k.1.1.1 k.1.1.2 q.2) ∘ Prod.swap) = fun q =>
                k.2.1 * (C8.MT.nrm (g 0 0) (q.1-q.2) - 1) -
                  C8.heightAtScale I.ρ k.1.1.1 k.1.1.2 q.1 := by
              funext q
              change k.2.1 * (C8.MT.nrm (g 1 0) (q.swap.1-q.swap.2)-1) -
                C8.heightAtScale I.ρ k.1.1.1 k.1.1.2 q.1 = _
              rw [C8.swap_diff, C8.nrm_neg, ← heq]
            exact hQ ▸ hA.swap
          · intro q hq
            have h := hB (a := q.swap) ⟨hq.2,hq.1⟩
            apply _root_.Metric.mem_closedBall.mpr
            change dist q (0,k.2.2) ≤ 2
            rw [← C8.swap_dist q (0,k.2.2)]
            exact _root_.Metric.mem_closedBall.mp h
          · rintro _ ⟨q,hq,rfl⟩
            change k.1.2 < k.2.1 * (C8.MT.nrm (g 0 0) (q.swap.1-q.swap.2)-1) -
              C8.heightAtScale I.ρ k.1.1.1 k.1.1.2 q.2
            rw [C8.swap_diff, C8.nrm_neg, heq]
            exact hG q hq
      obtain ⟨X,⟨cut⟩,hsep,C,hCc,hInput,hGeom⟩ := hSelected
      obtain ⟨M, hM, hI⟩ := caseI_cross_interp_atScale hg I.zero_mem hκ hκ0 hb hdiv cut
      let A₀ := closure X.Ω₁ ×ˢ closure X.Ω₂
      have hA₀ : IsCompact A₀ := X.bd₁.isCompact_closure.prod X.bd₂.isCompact_closure
      have hAn : A₀.Nonempty := X.conn₁.nonempty.closure.prod X.conn₂.nonempty.closure
      have hCont : Continuous (fun p : P n => ‖p.1-p.2‖) :=
        (continuous_fst.sub continuous_snd).norm
      obtain ⟨p₀, hp₀, hmin⟩ := hA₀.exists_isMinOn hAn hCont.continuousOn
      have hpos : 0 < ‖p₀.1-p₀.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hsep hp₀))
      have hη : ∀ᶠ k : W × (ℝ × E n) in 𝓝 (zero,(c,om)), k.1.1.2 ≤ ‖p₀.1-p₀.2‖ :=
        ((continuous_snd.continuousAt.tendsto).comp
          ((continuous_fst.continuousAt.tendsto).comp hFlat)).eventually (ge_mem_nhds hpos)
      have hBudget : ∀ᶠ k : W × (ℝ × E n) in 𝓝 (zero,(c,om)), k.1.2 < M⁻¹ :=
        (continuous_snd.comp continuous_fst).continuousAt.eventually
          (gt_mem_nhds (inv_pos.mpr hM))
      filter_upwards [hFlat.eventually hGeom, hScale.eventually hI, hη, hBudget]
        with k hgk hik hηk hMk hu hr _
      have hMK : M ≤ k.1.2⁻¹ := by
        exact (le_inv_comm₀ hM hu).mpr hMk.le
      obtain ⟨⟨anchor⟩, hBounded, hgap⟩ := hgk
      obtain ⟨G, hG⟩ := hik hr
      have hiClosure : X.input ⊆ A₀ :=
        union_subset (prod_mono subset_closure (X.sSub₂.trans subset_closure))
          (prod_mono (X.sSub₁.trans subset_closure) subset_closure)
      exact ⟨⟨X, G, hG.trans hMK, anchor, hBounded, fun p hp => hηk.trans (hmin hp),
        C ∩ A₀, hCc.inter_right (hA₀.isClosed), fun p hp => ⟨hInput hp, hiClosure hp⟩,
        inter_subset_right, fun p hp => hgap p hp.1⟩⟩
    · have hH := C8.heightAtScale_continuous_zero I.smooth 0 om
      have hTo : Tendsto (fun k : W × (ℝ × E n) => (k.1.1.1,k.2.2))
          (𝓝 (zero,(c,om))) (𝓝 (((0 : E n), (0 : ℝ)),om)) := by
        rw [nhds_prod_eq (x := ((0 : E n), (0 : ℝ))) (y := om)]
        exact hScale.prodMk ((continuous_snd.comp continuous_snd).continuousAt.tendsto)
      have hh : C8.heightAtScale I.ρ 0 0 om < 0 := by
        simpa [C8.heightAtScale] using lt_of_not_ge hord
      exact (hTo.eventually (hH.eventually_lt continuousAt_const hh)).mono
        (fun _ h _ _ hn => False.elim ((not_lt_of_ge hn) h))
  obtain ⟨s, hs, hsball⟩ := _root_.Metric.mem_nhds_iff.mp htube
  refine ⟨s / 2, half_pos hs, (s / 2)⁻¹, inv_pos.mpr (half_pos hs), s, hs,
    fun a r c om ha hr hrs hc hom hord => ?_⟩
  have hsmall : (((a,r),s/2),s/2) ∈ _root_.Metric.ball zero s := by
    simp only [zero, _root_.Metric.mem_ball, Prod.dist_eq, dist_zero_right, max_lt_iff, Real.norm_eq_abs,
      abs_of_nonneg hr.le, abs_of_nonneg (half_pos hs).le]
    exact ⟨⟨⟨ha, hrs⟩, half_lt_self hs⟩, half_lt_self hs⟩
  exact hsball hsmall (c,om) ⟨hc,hom⟩ (half_pos hs) hr hord

#print axioms caseI_quantitative_anchor_uniform

/-- An interpolation estimate with the constant available to the caller. -/
def CaseIInterpBound (T : (E n → ℂ) → E n → ℂ) (Ω S O : Set (E n)) (σ C : ℝ) : Prop :=
  ∀ w, L2Sol T Ω w → (eLpNorm w 2 (volume.restrict O)).toReal ≤
    C * (eLpNorm w 2 (volume.restrict S)).toReal ^ σ *
      (eLpNorm w 2 (volume.restrict Ω)).toReal ^ (1 - σ)

/-- One interpolation constant for every operator in a parameter neighborhood. -/
def CaseIUniformInterp {α : Type*} (l : Filter α) (T : α → (E n → ℂ) → E n → ℂ)
    (Ω S O : Set (E n)) (σ : ℝ) : Prop :=
  ∃ C ≥ (0 : ℝ), ∀ᶠ p in l, CaseIInterpBound (T p) Ω S O σ C

private theorem caseI_interp_output_mono {T : (E n → ℂ) → E n → ℂ} {Ω S A B : Set (E n)} {σ C : ℝ}
    (hAB : A ⊆ B) (hB : B ⊆ Ω) (hC : CaseIInterpBound T Ω S B σ C) : CaseIInterpBound T Ω S A σ C :=
  fun w hw => (PG.toReal_eLpNorm_mono hAB
      (hw.1.mono_measure (Measure.restrict_mono hB le_rfl))).trans (hC w hw)

private theorem caseI_interp_identity (T : (E n → ℂ) → E n → ℂ) (Ω S : Set (E n)) :
    CaseIInterpBound T Ω S S 1 1 := fun w _ => by simp

private theorem caseI_interp_lower_exponent {T : (E n → ℂ) → E n → ℂ} {Ω S O : Set (E n)} {τ σ C : ℝ}
    (hS : S ⊆ Ω) (hτ : 0 ≤ τ) (hτσ : τ ≤ σ) (hσ : σ ≤ 1)
    (hC : CaseIInterpBound T Ω S O σ C) : CaseIInterpBound T Ω S O τ (max C 0) := by
  intro w hw
  let a := (eLpNorm w 2 (volume.restrict S)).toReal
  let b := (eLpNorm w 2 (volume.restrict Ω)).toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hab : a ≤ b := PG.toReal_eLpNorm_mono hS hw.1
  have hb : 0 ≤ b := ha.trans hab
  have he : a ^ σ * b ^ (1 - σ) ≤ a ^ τ * b ^ (1 - τ) := calc
    _ = a ^ τ * a ^ (σ - τ) * b ^ (1 - σ) := by
      rw [← Real.rpow_add_of_nonneg ha hτ (sub_nonneg.mpr hτσ)]
      ring_nf
    _ ≤ a ^ τ * b ^ (σ - τ) * b ^ (1 - σ) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha hab (sub_nonneg.mpr hτσ)) (Real.rpow_nonneg ha _))
        (Real.rpow_nonneg hb _)
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_add_of_nonneg hb (sub_nonneg.mpr hτσ) (sub_nonneg.mpr hσ)]
      ring_nf
  change (eLpNorm w 2 (volume.restrict O)).toReal ≤ max C 0 * a ^ τ * b ^ (1 - τ)
  calc
    _ ≤ C * a ^ σ * b ^ (1 - σ) := hC w hw
    _ ≤ max C 0 * a ^ σ * b ^ (1 - σ) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ha _)) (Real.rpow_nonneg hb _)
    _ ≤ _ := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left he (le_max_right _ _)

private theorem caseI_interp_output_union {T : (E n → ℂ) → E n → ℂ} {Ω S A B : Set (E n)} {σ Ca Cb : ℝ}
    (hA : A ⊆ Ω) (hB : B ⊆ Ω) (hAm : MeasurableSet A) (hBm : MeasurableSet B)
    (hCa : CaseIInterpBound T Ω S A σ Ca) (hCb : CaseIInterpBound T Ω S B σ Cb) :
    CaseIInterpBound T Ω S (A ∪ B) σ (Ca + Cb) := by
  intro w hw
  let ν := volume.restrict Ω
  have hrest (C : Set (E n)) (hC : C ⊆ Ω) : ν.restrict C = volume.restrict C := by
    exact Measure.restrict_restrict_of_subset hC
  have hI : (A ∪ B).indicator w = A.indicator w + (B \ A).indicator w := by
    ext x
    by_cases hxa : x ∈ A <;> by_cases hxb : x ∈ B <;> simp [hxa,hxb]
  have hBA : B \ A ⊆ B := sdiff_subset
  have h := eLpNorm_add_le (μ := ν) (p := 2) (f := A.indicator w) (g := (B \ A).indicator w)
    (by norm_num)
  rw [← hI, eLpNorm_indicator_eq_eLpNorm_restrict (hAm.union hBm).nullMeasurableSet,
    eLpNorm_indicator_eq_eLpNorm_restrict hAm.nullMeasurableSet,
    eLpNorm_indicator_eq_eLpNorm_restrict (hBm.diff hAm).nullMeasurableSet,
    hrest _ (union_subset hA hB), hrest _ hA, hrest _ (hBA.trans hB)] at h
  have hwA := hw.1.mono_measure (Measure.restrict_mono hA le_rfl)
  have hwB := hw.1.mono_measure (Measure.restrict_mono hB le_rfl)
  have hwBA := hwB.mono_measure (Measure.restrict_mono hBA le_rfl)
  have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hwA.eLpNorm_ne_top, hwBA.eLpNorm_ne_top⟩) h
  rw [ENNReal.toReal_add hwA.eLpNorm_ne_top hwBA.eLpNorm_ne_top] at h'
  have h'' := (PG.toReal_eLpNorm_mono hBA hwB)
  calc
    _ ≤ (eLpNorm w 2 (volume.restrict A)).toReal + (eLpNorm w 2 (volume.restrict B)).toReal :=
      h'.trans (add_le_add_right h'' _)
    _ ≤ _ := by rw [add_mul, add_mul]; exact add_le_add (hCa w hw) (hCb w hw)


private theorem caseI_interp_compose_domains {T : (E n → ℂ) → E n → ℂ} {Ω B S I O : Set (E n)}
    (hB : B ⊆ Ω) (hlocal : ∀ φ, ContDiff ℝ ∞ φ → ∀ x ∉ tsupport φ, T φ x = 0)
    {σ τ C D : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hC : CaseIInterpBound T Ω S I σ C) (hD : CaseIInterpBound T B I O τ D) :
    CaseIInterpBound T Ω S O (σ * τ) (max D 0 * max C 0 ^ τ) := by
  let C' := max C 0
  let D' := max D 0
  have hC' : 0 ≤ C' := le_max_right .. 
  have hD' : 0 ≤ D' := le_max_right ..
  intro w hw
  let s := (eLpNorm w 2 (volume.restrict S)).toReal
  let b := (eLpNorm w 2 (volume.restrict Ω)).toReal
  let b' := (eLpNorm w 2 (volume.restrict B)).toReal
  let i := (eLpNorm w 2 (volume.restrict I)).toReal
  let o := (eLpNorm w 2 (volume.restrict O)).toReal
  have hs : 0 ≤ s := ENNReal.toReal_nonneg
  have hbb : b' ≤ b := PG.toReal_eLpNorm_mono hB hw.1
  have hb' : 0 ≤ b' := ENNReal.toReal_nonneg
  have hb := hb'.trans hbb
  have hi : 0 ≤ i := ENNReal.toReal_nonneg
  have hσe : 0 ≤ 1 - σ := sub_nonneg.mpr hσ.2
  have hτe : 0 ≤ 1 - τ := sub_nonneg.mpr hτ.2
  have hci : i ≤ C' * s ^ σ * b ^ (1 - σ) :=
    (hC w hw).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg hs _)) (Real.rpow_nonneg hb _))
  have hdo : o ≤ D' * i ^ τ * b' ^ (1 - τ) :=
    (hD w (C8.l2sol_restrict hB hw hlocal)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg hi _)) (Real.rpow_nonneg hb' _))
  change o ≤ D' * C' ^ τ * s ^ (σ * τ) * b ^ (1 - σ * τ)
  calc
    o ≤ D' * i ^ τ * b' ^ (1 - τ) := hdo
    _ ≤ D' * (C' * s ^ σ * b ^ (1 - σ)) ^ τ * b ^ (1 - τ) := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hi hci hτ.1) hD')
        (Real.rpow_le_rpow hb' hbb hτe) (Real.rpow_nonneg hb' _)
        (mul_nonneg hD' (Real.rpow_nonneg (by positivity) _))
    _ = _ := by
      rw [Real.mul_rpow (mul_nonneg hC' (Real.rpow_nonneg hs _)) (Real.rpow_nonneg hb _),
        Real.mul_rpow hC' (Real.rpow_nonneg hs _), ← Real.rpow_mul hs, ← Real.rpow_mul hb]
      rw [show 1 - σ * τ = (1 - σ) * τ + (1 - τ) by ring,
        Real.rpow_add_of_nonneg hb (mul_nonneg hσe hτ.1) hτe]
      ring


/-- Enlargement of the ambient solution domain leaves a local
interpolation estimate valid with the same exponent. -/
private theorem caseI_interp_domain_mono {T : (E n → ℂ) → E n → ℂ} {Ω B S O : Set (E n)}
    (hB : B ⊆ Ω) (hlocal : ∀ φ, ContDiff ℝ ∞ φ → ∀ x ∉ tsupport φ, T φ x = 0)
    {σ C : ℝ} (hσ : σ ≤ 1) (hC : CaseIInterpBound T B S O σ C) :
    CaseIInterpBound T Ω S O σ (max C 0) := by
  intro w hw
  have hb := PG.toReal_eLpNorm_mono hB hw.1
  have hσe := sub_nonneg.mpr hσ
  have ha : 0 ≤ (eLpNorm w 2 (volume.restrict S)).toReal ^ σ :=
    Real.rpow_nonneg ENNReal.toReal_nonneg _
  exact (hC w (C8.l2sol_restrict hB hw hlocal)).trans (mul_le_mul
    (mul_le_mul_of_nonneg_right (le_max_left ..) ha)
    (Real.rpow_le_rpow ENNReal.toReal_nonneg hb hσe)
    (Real.rpow_nonneg ENNReal.toReal_nonneg _) (mul_nonneg (le_max_right ..) ha))

/-- Propagate local interpolation across a connected domain. Fix the exponent, observation domains, and bound before the parameter varies. -/
private theorem caseI_interp_compact_chain {α : Type*} {l : Filter α}
    (T : α → (E n → ℂ) → E n → ℂ) {Ω S K : Set (E n)}
    (hΩ : IsConnected Ω) (hS : IsOpen S) (hSne : S.Nonempty) (hSΩ : S ⊆ Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hlocal : ∀ k φ, ContDiff ℝ ∞ φ → ∀ x ∉ tsupport φ, T k φ x = 0)
    (hstep : ∀ x ∈ Ω, ∃ R > 0, ∀ y ∈ _root_.Metric.ball x R, ∀ N ∈ 𝓝 y,
      ∃ J ⊆ N, ∃ O : Set (E n), IsOpen O ∧ x ∈ O ∧ O ⊆ Ω ∧
        ∃ τ ∈ Ioc (0 : ℝ) 1, CaseIUniformInterp l T Ω J O τ) :
    ∃ σ ∈ Ioc (0 : ℝ) 1, CaseIUniformInterp l T Ω S K σ := by
  let V := {x | ∃ W : Set (E n), IsOpen W ∧ x ∈ W ∧ W ⊆ Ω ∧
    ∃ σ ∈ Ioc (0 : ℝ) 1, CaseIUniformInterp l T Ω S W σ}
  have hVo : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨W,hWo,hxW,hWΩ,σ,hσ,hinterp⟩
    exact Filter.mem_of_superset (hWo.mem_nhds hxW) fun y hy => ⟨W,hWo,hy,hWΩ,σ,hσ,hinterp⟩
  have hSV : S ⊆ V :=
    fun x hx => ⟨S,hS,hx,hSΩ,1,⟨zero_lt_one,le_rfl⟩, 1, zero_le_one,
      Filter.Eventually.of_forall fun k => caseI_interp_identity (T k) Ω S⟩
  have hVcl : closure V ∩ Ω ⊆ V := by
    rintro x ⟨hxc,hxΩ⟩
    obtain ⟨R,hR,hs⟩ := hstep x hxΩ
    obtain ⟨y,hy,hyV⟩ := mem_closure_iff_nhds.mp hxc _ (_root_.Metric.ball_mem_nhds x hR)
    obtain ⟨W,hWo,hyW,hWΩ,σ,hσ,hinterp⟩ := hyV
    obtain ⟨J,hJW,O,hOo,hxO,hOΩ,τ,hτ,hj⟩ := hs y hy W (hWo.mem_nhds hyW)
    refine ⟨O,hOo,hxO,hOΩ,σ * τ,⟨mul_pos hσ.1 hτ.1, (mul_le_mul hσ.2 hτ.2 hτ.1.le zero_le_one).trans_eq (one_mul 1)⟩,?_⟩
    obtain ⟨C, hC, hCI⟩ := hinterp
    obtain ⟨D, hD, hDJ⟩ := hj
    refine ⟨max D 0 * max C 0 ^ τ, by positivity, ?_⟩
    filter_upwards [hCI,hDJ] with k hk hkj
    exact caseI_interp_compose_domains subset_rfl (hlocal k) ⟨hσ.1.le,hσ.2⟩ ⟨hτ.1.le,hτ.2⟩
      (caseI_interp_output_mono hJW hWΩ hk) hkj
  have hΩV : Ω ⊆ V :=
    hΩ.isPreconnected.subset_of_closure_inter_subset hVo
      (hSne.mono (subset_inter hSΩ hSV)) hVcl
  choose W hWo hWx hWΩ σ hσ hI using fun x : K => hΩV (hKΩ x.2)
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover W hWo fun x hx => mem_iUnion.2 ⟨⟨x,hx⟩,hWx _⟩
  classical
  have hfin (t : Finset K) :
      ∃ τ ∈ Ioc (0 : ℝ) 1, CaseIUniformInterp l T Ω S (⋃ i ∈ t, W i) τ := by
    induction t using Finset.induction_on with
    | empty =>
      exact ⟨1,⟨zero_lt_one,le_rfl⟩,0, le_rfl,Filter.Eventually.of_forall fun k w hw => by simp⟩
    | insert i t hi ih =>
      obtain ⟨τ,hτ,hinterp⟩ := ih
      refine ⟨min (σ i) τ, ⟨lt_min (hσ i).1 hτ.1, (min_le_right ..).trans hτ.2⟩, ?_⟩
      obtain ⟨C,hC,hCI⟩ := hI i
      obtain ⟨D,hD,hDT⟩ := hinterp
      refine ⟨max C 0 + max D 0, by positivity, ?_⟩
      rw [Finset.set_biUnion_insert]
      filter_upwards [hCI,hDT] with k hk hkt
      have hz : 0 ≤ min (σ i) τ := le_min (hσ i).1.le hτ.1.le
      exact caseI_interp_output_union (hWΩ i) (iUnion₂_subset fun j _ => hWΩ j)
        (hWo i).measurableSet (isOpen_biUnion fun j _ => hWo j).measurableSet
        (caseI_interp_lower_exponent hSΩ hz (min_le_left ..) (hσ i).2 hk)
        (caseI_interp_lower_exponent hSΩ hz (min_le_right ..) hτ.2 hkt)
  obtain ⟨τ,hτ,hinterp⟩ := hfin t
  obtain ⟨C,hC,hCI⟩ := hinterp
  exact ⟨τ,hτ,C,hC,hCI.mono (fun _ => caseI_interp_output_mono ht (iUnion₂_subset fun j _ => hWΩ j))⟩

open C8 C8.MT _root_.Metric in
/-- Ball-to-ball interpolation on a connected ambient domain yields interpolation
from any nonempty open observation region to any compact subset. -/
private theorem caseI_interp_from_radial_balls {α : Type*} {l : Filter α}
    (T : α → (E n → ℂ) → E n → ℂ) {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    {Ω S K : Set (E n)} (hΩo : IsOpen Ω) (hΩ : IsConnected Ω)
    (hS : IsOpen S) (hSne : S.Nonempty) (hSΩ : S ⊆ Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hlocal : ∀ k φ, ContDiff ℝ ∞ φ → ∀ x ∉ tsupport φ, T k φ x = 0)
    (hball : ∀ (y : E n) (a b c : ℝ), 0 < a → a < b → b < c →
      radialBall G y (c ^ 2) ⊆ Ω →
      ∃ σ ∈ Ioc (0 : ℝ) 1, CaseIUniformInterp l T (radialBall G y (c ^ 2)) (radialBall G y (a ^ 2)) (radialBall G y (b ^ 2)) σ) :
    ∃ σ ∈ Ioc (0 : ℝ) 1, CaseIUniformInterp l T Ω S K σ := by
  obtain ⟨k,hk,M,hM,hbounds⟩ := nrm_bounds hG
  refine caseI_interp_compact_chain T hΩ hS hSne hSΩ hK hKΩ hlocal ?_
  intro x hx
  obtain ⟨R₀,hR₀,hRsub⟩ := Metric.isOpen_iff.mp hΩo x hx
  let c := R₀ / (4 * k)
  let b := c / 2
  let R := min (R₀ / 4) (b / (4 * M))
  have hc : 0 < c := by dsimp [c]; positivity
  have hb : 0 < b := half_pos hc
  have hR : 0 < R := lt_min (by positivity) (by positivity)
  refine ⟨R,hR,fun y hy N hN => ?_⟩
  obtain ⟨r,hr,hrN⟩ := Metric.mem_nhds_iff.mp hN
  let a := min (b / 2) (r / (2 * k))
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have hab : a < b := (min_le_left ..).trans_lt (half_lt_self hb)
  have hbc : b < c := half_lt_self hc
  have hIn : radialBall G y (a ^ 2) ⊆ N := by
    rw [radialBall_eq_nrm hG y ha]
    intro z hz
    apply hrN
    rw [mem_ball, dist_eq_norm]
    have hz' := (hbounds (z-y)).1.trans_lt (mul_lt_mul_of_pos_left hz hk)
    have ha' := mul_le_mul_of_nonneg_left (min_le_right (b/2) (r/(2*k))) hk.le
    have he : k * (r/(2*k)) = r/2 := by field_simp
    rw [he] at ha'
    exact hz'.trans (ha'.trans_lt (half_lt_self hr))
  have hOut : ball x R ⊆ radialBall G y (b ^ 2) := by
    rw [radialBall_eq_nrm hG y hb]
    intro z hz
    have hdist : dist z y < 2 * R := by
      have hzy := dist_triangle z x y
      rw [dist_comm x y] at hzy
      rw [mem_ball] at hy hz
      linarith only [hzy,hy,hz]
    change nrm G (z-y) < b
    rw [dist_eq_norm] at hdist
    have hR' := mul_le_mul_of_nonneg_left (min_le_right (R₀/4) (b/(4*M)))
      (show 0 ≤ M * 2 by positivity)
    have he : M * 2 * (b / (4*M)) = b/2 := by field_simp; ring
    rw [he] at hR'
    exact ((hbounds (z-y)).2.trans_lt (mul_lt_mul_of_pos_left hdist hM)).trans
      (by linarith only [hR', hb])
  have hBig : radialBall G y (c ^ 2) ⊆ Ω := by
    rw [radialBall_eq_nrm hG y hc]
    intro z hz
    apply hRsub
    rw [mem_ball]
    have hn := (hbounds (z-y)).1.trans_lt (mul_lt_mul_of_pos_left hz hk)
    rw [← dist_eq_norm] at hn
    have he : k*c = R₀/4 := by dsimp [c]; field_simp
    change dist z y < k * c at hn
    rw [he] at hn
    have hd := dist_triangle z y x
    have hy' := (mem_ball.mp hy).trans_le (min_le_left ..)
    linarith only [hd,hn,hy',hR₀]
  obtain ⟨σ,hσ,hI⟩ := hball y a b c ha hab hbc hBig
  have hOsub := (radialBall_mono G y
    (pow_le_pow_left₀ hb.le hbc.le 2)).trans hBig
  refine ⟨_,hIn,ball x R,isOpen_ball,mem_ball_self hR,hOut.trans hOsub,σ,hσ,?_⟩
  obtain ⟨C,hC,hCI⟩ := hI
  refine ⟨max C 0, by positivity, ?_⟩
  filter_upwards [hCI] with p hp
  exact caseI_interp_output_mono hOut hOsub (caseI_interp_domain_mono hBig (hlocal p) hσ.2 hp)

open C8 C8.MT in
/-- Retain the numerical constant in one fixed radial cutoff about a
normalized center. -/
private theorem caseI_scaled_radial_interp {U : Opens (E n)}
    {g : MetricField n} (hg : SmoothElliptic U g) (h0 : (0 : E n) ∈ U)
    {κ : E n → ℂ} (hκ : ContDiffOn ℝ ∞ κ U) (hκ0 : ∀ x ∈ U, κ x ≠ 0)
    {v : E n → Fin n → ℂ} (hv : ∀ i, ContDiffOn ℝ ∞ (fun x => v x i) U)
    (hdiv : ∀ x ∈ U, ∑ i, d1 (fun z => v z i) i x = 0) (transposeTest : Bool)
    (a : E n) {a₀ a₁ a₂ b c₁ c₂ c : ℝ}
    (h0a : 0 < a₀) (h01 : a₀ < a₁) (h12 : a₁ < a₂) (h2b : a₂ < b)
    (hb1 : b < c₁) (h12c : c₁ < c₂) (h2c : c₂ < c) :
    let L := balancedOp (Dbal κ g) v
    CaseIUniformInterp (smallScale n) (fun p => if transposeTest then (opAtScale L p.1 p.2).appT
      else (opAtScale L p.1 p.2).app) (radialBall (g 0) a c) (radialBall (g 0) a a₂)
      (radialBall (g 0) a b) ((b⁻¹ - c₁⁻¹) / (a₀⁻¹ - c₁⁻¹)) := by
  let G := g 0
  have hG := hg.2 0 h0
  let V : Opens (E n) := ⟨radialBall G a c, radialBall_isOpen _ _ _⟩
  have hc : 0 < c := h0a.trans (h01.trans (h12.trans (h2b.trans (hb1.trans (h12c.trans h2c)))))
  let C := {x : E n | radiusSq G (x-a) ∈ Icc 0 c}
  have hC : IsCompact C := radiusSq_band_compact hG a hc.le
  have hV : IsCompact (closure (V : Set (E n))) :=
    hC.of_isClosed_subset isClosed_closure (closure_minimal
      (fun x hx => ⟨qd_nonneg_of_posDef hG _, hx.le⟩) hC.isClosed)
  obtain ⟨ψ, χ, K, Sc, W⟩ := radial_cut_data hG a h0a h01 h12 h2b hb1 h12c h2c
  obtain ⟨B, hB, hI⟩ := caseI_balanced_interp_atScale (Ω := V)
    hg h0 hκ hκ0 hv hdiv transposeTest hV W
  let O := {x | radiusSq G (x - a) ∈ Ioo a₁ b}
  let S := radialBall G a a₂
  have hsO : S ∪ O = radialBall G a b := by
    ext x
    change radiusSq G (x-a) < a₂ ∨ (a₁ < radiusSq G (x-a) ∧ radiusSq G (x-a) < b) ↔
      radiusSq G (x-a) < b
    constructor
    · exact fun h => h.elim (fun hx => hx.trans h2b) And.right
    · intro hx
      by_cases hr : radiusSq G (x-a) < a₂
      · exact Or.inl hr
      · exact Or.inr ⟨h12.trans_le (le_of_not_gt hr), hx⟩
  have hσ := caseI_cut_exponent W.h1 W.h2
  refine ⟨max 1 0 + B, by positivity, ?_⟩
  rw [← hsO]
  have hI' := (show smallScale n ≤ 𝓝 ((0 : E n), (0 : ℝ)) from nhdsWithin_le_nhds) hI
  filter_upwards [hI', (self_mem_nhdsWithin : {p : E n × ℝ | 0 < p.2} ∈ smallScale n)] with p hp hr
  exact caseI_interp_output_union W.hSΩ W.hOΩ W.hS.measurableSet W.hO.measurableSet
    (caseI_interp_lower_exponent W.hSΩ hσ.1.le hσ.2.le le_rfl (caseI_interp_identity _ _ _)) (hp hr)

open C8 C8.MT in
private theorem caseI_scaled_radial_ball_interp {U : Opens (E n)}
    {g : MetricField n} (hg : SmoothElliptic U g) (h0 : (0 : E n) ∈ U)
    {κ : E n → ℂ} (hκ : ContDiffOn ℝ ∞ κ U) (hκ0 : ∀ x ∈ U, κ x ≠ 0)
    {v : E n → Fin n → ℂ} (hv : ∀ i, ContDiffOn ℝ ∞ (fun x => v x i) U)
    (hdiv : ∀ x ∈ U, ∑ i, d1 (fun z => v z i) i x = 0) (transposeTest : Bool)
    (y : E n) {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    let L := balancedOp (Dbal κ g) v
    ∃ σ ∈ Ioc (0 : ℝ) 1,
      CaseIUniformInterp (smallScale n) (fun p => if transposeTest then (opAtScale L p.1 p.2).appT
        else (opAtScale L p.1 p.2).app) (radialBall (g 0) y (c ^ 2)) (radialBall (g 0) y (a ^ 2))
        (radialBall (g 0) y (b ^ 2)) σ := by
  let a₀ := (a/2)^2
  let a₁ := (3*a/4)^2
  let c₁ := ((b+c)/2)^2
  let c₂ := ((b+3*c)/4)^2
  have hb := ha.trans hab
  have h0a : 0 < a₀ := by dsimp [a₀]; positivity
  have h01 : a₀ < a₁ := pow_lt_pow_left₀ (by linarith) (by linarith : 0 ≤ a/2) two_ne_zero
  have h12 : a₁ < a^2 := pow_lt_pow_left₀ (by linarith) (by linarith : 0 ≤ 3*a/4) two_ne_zero
  have h2b : a^2 < b^2 := pow_lt_pow_left₀ hab ha.le two_ne_zero
  have hb1 : b^2 < c₁ := pow_lt_pow_left₀ (by linarith) hb.le two_ne_zero
  have h12c : c₁ < c₂ := pow_lt_pow_left₀ (by linarith) (by linarith : 0 ≤ (b+c)/2) two_ne_zero
  have h2c : c₂ < c^2 := pow_lt_pow_left₀ (by linarith) (by linarith : 0 ≤ (b+3*c)/4) two_ne_zero
  have hc₁ : 0 < c₁ := (sq_pos_of_pos hb).trans hb1
  have hci : c₁⁻¹ < (b^2)⁻¹ := (inv_lt_inv₀ hc₁ (sq_pos_of_pos hb)).2 hb1
  have hbi : (b^2)⁻¹ < a₀⁻¹ := (inv_lt_inv₀ (sq_pos_of_pos hb) h0a).2 ((h01.trans h12).trans h2b)
  have hσ := caseI_cut_exponent hci hbi
  exact ⟨_, ⟨hσ.1,hσ.2.le⟩, caseI_scaled_radial_interp hg h0 hκ hκ0 hv hdiv transposeTest
    y h0a h01 h12 h2b hb1 h12c h2c⟩

open C8 in
/-- The zero-level cross has two constants fixed before taking the small
normalization scale, including the annular observation chain. -/
theorem caseI_quantitative_start (transposeFirst : Bool) (hn : 2 ≤ n) (I : Interface n)
    {g : Fin 2 → MetricField n} {κ : Fin 2 → E n → ℂ} {v : Fin 2 → E n → Fin n → ℂ}
    (hg : ∀ j, SmoothElliptic I.U (g j)) (heq : g 0 0 = g 1 0)
    (hκ : ∀ j, ContDiffOn ℝ ∞ (κ j) I.U) (hκ0 : ∀ j, ∀ x ∈ I.U, κ j x ≠ 0)
    (hv : ∀ j i, ContDiffOn ℝ ∞ (fun x => v j x i) I.U)
    (hdiv : ∀ j, ∀ x ∈ I.U, ∑ i, d1 (fun z => v j z i) i x = 0) :
    let L := fun j => balancedOp (Dbal (κ j) (g j)) (v j)
    ∃ W : StartPlan (g 0 0) (fderiv ℝ I.ρ 0), ∃ σ₁ σ₂ : ℝ,
      σ₁ ∈ Ioo (0 : ℝ) 1 ∧ σ₂ ∈ Ioo (0 : ℝ) 1 ∧ 1 < σ₁ + σ₂ ∧
        CaseIUniformInterp (smallScale n) (fun p => if transposeFirst then (opAtScale (L 0) p.1 p.2).appT
          else (opAtScale (L 0) p.1 p.2).app) W.X.Ω₁ W.X.S₁ W.X.O₁ σ₁ ∧
        CaseIUniformInterp (smallScale n) (fun p => if !transposeFirst then (opAtScale (L 1) p.1 p.2).appT
          else (opAtScale (L 1) p.1 p.2).app) W.X.Ω₂ W.X.S₂ W.X.O₂ σ₂ := by
  let L := fun j => balancedOp (Dbal (κ j) (g j)) (v j)
  let T₁ := fun p : E n × ℝ => if transposeFirst then (opAtScale (L 0) p.1 p.2).appT
    else (opAtScale (L 0) p.1 p.2).app
  let T₂ := fun p : E n × ℝ => if !transposeFirst then (opAtScale (L 1) p.1 p.2).appT
    else (opAtScale (L 1) p.1 p.2).app
  have hlocal : ∀ p φ, ContDiff ℝ ∞ φ → ∀ x ∉ tsupport φ, T₁ p φ x = 0 := by
    intro p φ hφ x hx
    cases transposeFirst
    · exact Cross.app_local _ (Cross.ev_zero_of_notMem hx)
    · exact Cross.appT_local _ (Cross.ev_zero_of_notMem hx)
  refine startPlan_exists_with_roles_of_interp hn I ((hg 0).2 0 I.zero_mem)
    (CaseIUniformInterp (smallScale n) T₁) (CaseIUniformInterp (smallScale n) T₂)
    (fun hΩo hΩ hSo hSne hSΩ hK hKΩ =>
      caseI_interp_from_radial_balls T₁ ((hg 0).2 0 I.zero_mem) hΩo hΩ hSo hSne hSΩ hK hKΩ hlocal
        (fun y a b c ha hab hbc _ => caseI_scaled_radial_ball_interp (hg 0) I.zero_mem
          (hκ 0) (hκ0 0) (hv 0) (hdiv 0) transposeFirst y ha hab hbc)) ?_ ?_
  · intro Ω S O K τ σ hOK hKΩ hSΩ hτ hτσ hσ hI
    obtain ⟨C, hC, hCI⟩ := hI
    exact ⟨max C 0, by positivity, hCI.mono fun _ h =>
      caseI_interp_output_mono hOK hKΩ (caseI_interp_lower_exponent hSΩ hτ hτσ hσ h)⟩
  · intro a a₀ a₁ a₂ b c₁ c₂ c h0a h01 h12 h2b hb1 h12c h2c
    simpa only [T₂, L, heq] using
      caseI_scaled_radial_interp (hg 1) I.zero_mem (hκ 1) (hκ0 1) (hv 1) (hdiv 1)
        (!transposeFirst) a h0a h01 h12 h2b hb1 h12c h2c

#print axioms caseI_quantitative_start

/-- The numerical crossing estimate is unchanged by pulling back both
physical factors through the same dilation. -/
theorem caseI_cross_scaled_bound (X : C8.CrossPlan n) {centre : P n} {v : E n} {η : ℝ}
    {heightGap : P n → ℝ} (W : C8.CrossAnchor X centre v η heightGap) (_hη : 0 < η)
    {L₁ L₂ : Op n} {U : Opens (E n)} (h₁ : L₁.Admissible U) (h₂ : L₂.Admissible U)
    (a : E n) {r : ℝ} (hr : 0 < r)
    (hΩ : C8.pairAffine a r '' (X.Ω₁ ×ˢ X.Ω₂) ⊆ C8.Src.UU U)
    (hΩ₁ : GB.affine a r '' X.Ω₁ ⊆ U) (hΩ₂ : GB.affine a r '' X.Ω₂ ⊆ U)
    (G : CaseICrossEstimates X (C8.opAtScale L₁ a r) (C8.opAtScale L₂ a r))
    {src P₀ F : P n → ℂ}
    (hP : C8.Src.WeakSrc L₁ L₂ src (C8.pairAffine a r '' (X.Ω₁ ×ˢ X.Ω₂)) P₀)
    (hPLp : MemLp P₀ 2 (volume.restrict (C8.pairAffine a r '' (X.Ω₁ ×ˢ X.Ω₂))))
    {C : Set (P n)} (hC : IsCompact C) (hinput : X.input ⊆ C)
    {D : Set (P n)} (hDo : IsOpen D) (hDU : D ⊆ C8.Src.UU U)
    (hCD : C8.pairAffine a r '' C ⊆ D) (hOD : C8.pairAffine a r '' X.output ⊆ D)
    (hF : C8.Src.WeakSrc L₁ L₂ src D F) :
    let A := C8.pairAffine a r
    (eLpNorm F 2 (volume.restrict (_root_.Metric.ball (A centre) (r * η)))).toReal ≤
      G.const * ((eLpNorm F 2 (volume.restrict (A '' X.input))).toReal +
        (eLpNorm P₀ 2 (volume.restrict (A '' (X.Ω₁ ×ˢ X.Ω₂)))).toReal) := by
  let A := C8.pairAffine a r
  have hACont : Continuous A :=
    ((GB.affine_contDiff a r).continuous.comp continuous_fst).prodMk
      ((GB.affine_contDiff a r).continuous.comp continuous_snd)
  let U' : Opens (E n) := ⟨GB.affine a r ⁻¹' U, U.isOpen.preimage (GB.affine_contDiff a r).continuous⟩
  have h₁' : (C8.opAtScale L₁ a r).Admissible U' := C8.admissible_opAtScale h₁ a hr
  have h₂' : (C8.opAtScale L₂ a r).Admissible U' := C8.admissible_opAtScale h₂ a hr
  have hsep : X.Ω₁ ×ˢ X.Ω₂ ⊆ C8.Src.UU U' := by
    rw [← C8.pairAffine_preimage_UU a hr.ne']
    exact image_subset_iff.mp hΩ
  have hpre (S : Set (P n)) : A ⁻¹' (A '' S) = S := preimage_image_eq _ (C8.pairAffine_injective a hr.ne')
  let src' : P n → ℂ := fun p => (r : ℂ) ^ 2 * src (A p)
  have hP' : WeakSrc (C8.opAtScale L₁ a r) (C8.opAtScale L₂ a r) src' (X.Ω₁ ×ˢ X.Ω₂) (P₀ ∘ A) := by
    have h := C8.weakSrc_scale h₁ (hΩ.trans (UU_sub U))
      (C8.pairAffine_image_open a hr.ne' _ (X.open₁.prod X.open₂)) hP a hr
    rwa [hpre] at h
  have hpLp : MemLp (P₀ ∘ A) 2 (volume.restrict (X.Ω₁ ×ˢ X.Ω₂)) := by
    have h := C8.pairAffine_memLp (a := a) hr hPLp
    rwa [hpre] at h
  have hF' := C8.weakSrc_scale h₁ (hDU.trans (UU_sub U)) hDo hF a hr
  have hLe := caseI_cross_bound_on_existing X W h₁' h₂' (image_subset_iff.mp hΩ₁)
    (image_subset_iff.mp hΩ₂) hsep G.σ₁_mem G.σ₂_mem G.σ_sum G.estimate₁ G.estimate₂
    hP' hpLp hC hinput (image_subset_iff.mp hCD) (image_subset_iff.mp hOD) hF'
  change eLpNorm (F ∘ A) 2 (volume.restrict (_root_.Metric.ball centre W.radius)) ≤
    ENNReal.ofReal (G.const * ((eLpNorm (F ∘ A) 2 (volume.restrict X.input)).toReal +
      (eLpNorm (P₀ ∘ A) 2 (volume.restrict (X.Ω₁ ×ˢ X.Ω₂))).toReal)) at hLe
  let B := _root_.Metric.ball centre η
  have hBsub : closure B ⊆ X.output :=
    (_root_.Metric.closure_ball_subset_closedBall).trans
      ((_root_.Metric.closedBall_subset_ball W.radius_gt).trans W.radius_covers)
  have hLpB : MemLp F 2 (volume.restrict (A '' B)) := by
    apply (hF.1 (A '' closure B) ((image_mono hBsub).trans hOD)
      ((isCompact_closedBall centre η).of_isClosed_subset isClosed_closure
        _root_.Metric.closure_ball_subset_closedBall |>.image
          hACont)).mono_measure
    exact Measure.restrict_mono (image_mono subset_closure) le_rfl
  have hLpI : MemLp F 2 (volume.restrict (A '' X.input)) :=
    (hF.1 _ hCD (hC.image hACont)).mono_measure
      (Measure.restrict_mono (image_mono hinput) le_rfl)
  have hN {f : P n → ℂ} {S : Set (P n)} (hf : MemLp f 2 (volume.restrict (A '' S))) :
      (eLpNorm (f ∘ A) 2 (volume.restrict S)).toReal =
        (r ^ n)⁻¹ * (eLpNorm f 2 (volume.restrict (A '' S))).toReal := by
    have he := caseI_eLpNorm_pairAffine (a := a) hr hf
    rw [hpre] at he
    rw [he, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have hL := (eLpNorm_mono_measure (F ∘ A)
    (Measure.restrict_mono (_root_.Metric.ball_subset_ball W.radius_gt.le) le_rfl)).trans hLe
  have ht : (eLpNorm (F ∘ A) 2 (volume.restrict B)).toReal ≤
      G.const * ((eLpNorm (F ∘ A) 2 (volume.restrict X.input)).toReal +
        (eLpNorm (P₀ ∘ A) 2 (volume.restrict (X.Ω₁ ×ˢ X.Ω₂))).toReal) := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hL
    rwa [ENNReal.toReal_ofReal (by unfold CaseICrossEstimates.const; positivity)] at hh
  rw [hN hLpB, hN hLpI, hN hPLp, ← mul_add, mul_left_comm G.const] at ht
  have ht' := (mul_le_mul_iff_of_pos_left (inv_pos.mpr (pow_pos hr n))).mp ht
  rw [C8.pairAffine_ball_image a hr centre η] at ht'
  exact ht'

#print axioms caseI_cross_scaled_bound

/-- A compact set has a fixed finite number of radius-`δ` balls sufficient
to bound the integral on any subset whose local ball masses are bounded. -/
theorem caseI_lintegral_of_local_ball_bounds {Q : Set (P n)} (hQ : IsCompact Q)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ {E : Set (P n)}, E ⊆ Q → ∀ (f : P n → ℝ≥0∞) (M : ℝ≥0∞),
      (∀ p ∈ E, (∫⁻ x in _root_.Metric.ball p δ, f x) ≤ M) →
      (∫⁻ x in E, f x) ≤ (N : ℝ≥0∞) * M := by
  classical
  let W (q : Q) := _root_.Metric.ball (q : P n) (δ/2)
  obtain ⟨t, ht⟩ := hQ.elim_finite_subcover W (fun _ => _root_.Metric.isOpen_ball) fun x hx =>
    mem_iUnion.mpr ⟨⟨x,hx⟩,_root_.Metric.mem_ball_self (half_pos hδ)⟩
  refine ⟨t.card, fun {E} hEQ f M hM => ?_⟩
  have hSub : E ⊆ ⋃ q ∈ t, E ∩ W q := by
    intro p hp
    obtain ⟨q,hq⟩ := mem_iUnion.mp (ht (hEQ hp))
    obtain ⟨hq',hqp⟩ := mem_iUnion.mp hq
    exact mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨hq',hp,hqp⟩⟩
  have hOne (q : Q) : (∫⁻ x in E ∩ W q, f x) ≤ M := by
    rcases (E ∩ W q).eq_empty_or_nonempty with he | ⟨p,hp,hpq⟩
    · simp [he]
    · apply le_trans (lintegral_mono_set ?_) (hM p hp)
      rintro x ⟨hx,hxq⟩
      exact _root_.Metric.mem_ball.mpr ((dist_triangle_right x p q).trans_lt
        (by linarith [_root_.Metric.mem_ball.mp hxq, _root_.Metric.mem_ball.mp hpq]))
  have hFin (u : Finset Q) : (∫⁻ x in ⋃ q ∈ u, E ∩ W q, f x) ≤ (u.card : ℝ≥0∞) * M := by
    induction u using Finset.induction_on with
    | empty => simp
    | insert q u hqu ih =>
      rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem hqu, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
      exact (lintegral_union_le f _ _).trans (add_le_add (hOne q) ih)
  exact (lintegral_mono_set hSub).trans (hFin t)

#print axioms caseI_lintegral_of_local_ball_bounds

/-- A physical power bound gives an L² bound on a separated normalized probe. -/
theorem caseI_power_mass_atScale {Q : Set (P n)} (hQ : IsCompact Q)
    {d : ℝ} (hd : 0 < d) {M e : ℝ} (hM : 0 ≤ M) (he : e ≤ 0) :
    ∃ C ≥ (0 : ℝ), ∀ {a : E n} {r : ℝ}, 0 < r → ∀ {S : Set (P n)}, MeasurableSet S →
      S ⊆ Q → (∀ p ∈ S, d ≤ ‖p.1-p.2‖) → ∀ {src : P n → ℂ},
      MemLp src 2 (volume.restrict (C8.pairAffine a r '' S)) →
      (∀ᵐ p ∂volume.restrict (C8.pairAffine a r '' S), ‖src p‖ ≤ M * ‖p.1-p.2‖ ^ e) →
      (eLpNorm src 2 (volume.restrict (C8.pairAffine a r '' S))).toReal ≤ C * r ^ (n + e) := by
  let dM := M * d ^ e
  have hdM : 0 ≤ dM := mul_nonneg hM (Real.rpow_nonneg hd.le _)
  let V := (volume Q) ^ ((2 : ℝ)⁻¹)
  have hV : V ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hQ.measure_lt_top.ne
  refine ⟨V.toReal * dM, by positivity, fun {a r} hr {S} hS hSQ hSep {src} hs hsPt => ?_⟩
  let A := C8.pairAffine a r
  have hpre : A ⁻¹' (A '' S) = S := preimage_image_eq _ (C8.pairAffine_injective a hr.ne')
  have hs' : MemLp (src ∘ A) 2 (volume.restrict S) := by
    have hh := C8.pairAffine_memLp (a := a) hr hs
    rwa [hpre] at hh
  have hNorm := caseI_eLpNorm_pairAffine (a := a) hr hs
  rw [hpre] at hNorm
  have hPt := (C8.pairAffine_ae_iff (a := a) hr).mpr hsPt
  rw [hpre] at hPt
  have hnPt : ∀ᵐ p ∂volume.restrict S, ‖(src ∘ A) p‖ ≤ r ^ e * dM := by
    filter_upwards [ae_restrict_mem hS, hPt] with p hp h
    have hdist : ‖(A p).1-(A p).2‖ = r * ‖p.1-p.2‖ := by
      rw [C8.pairAffine_diff, norm_smul, Real.norm_of_nonneg hr.le]
    rw [hdist, Real.mul_rpow hr.le (norm_nonneg _)] at h
    change ‖src (A p)‖ ≤ _
    refine h.trans ?_
    rw [mul_left_comm]
    dsimp only [dM]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hd (hSep p hp) he) hM) (by positivity)
  have hLn := eLpNorm_le_of_ae_bound (p := 2) hs'.aestronglyMeasurable hnPt
  rw [Measure.restrict_apply_univ] at hLn
  have hLn' : eLpNorm (src ∘ A) 2 (volume.restrict S) ≤ V * ENNReal.ofReal (r ^ e * dM) := by
    apply hLn.trans
    have h2 : (2 : ℝ≥0∞).toReal⁻¹ = (2 : ℝ)⁻¹ := by norm_num
    rw [h2]
    exact mul_le_mul' (ENNReal.rpow_le_rpow (measure_mono hSQ) (by positivity)) le_rfl
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top hV ENNReal.ofReal_ne_top) hLn'
  rw [hNorm, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at ht
  apply (mul_le_mul_iff_of_pos_left (inv_pos.mpr (pow_pos hr n))).mp
  convert ht using 1
  rw [Real.rpow_add hr, Real.rpow_natCast]
  field_simp [hr.ne']

/-- On normalized separated probes in a fixed compact set, the physical
source has bounded L² mass. The source power exactly cancels the volume gain. -/
theorem caseI_source_mass_atScale {Q : Set (P n)} (hQ : IsCompact Q)
    {d : ℝ} (hd : 0 < d) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C ≥ (0 : ℝ), ∀ {a : E n} {r : ℝ}, 0 < r → ∀ {S : Set (P n)}, MeasurableSet S →
      S ⊆ Q → (∀ p ∈ S, d ≤ ‖p.1-p.2‖) → ∀ {src : P n → ℂ},
      MemLp src 2 (volume.restrict (C8.pairAffine a r '' S)) →
      (∀ p ∈ C8.pairAffine a r '' S, ‖src p‖ ≤ M * ‖p.1-p.2‖ ^ (-(n : ℝ))) →
      (eLpNorm src 2 (volume.restrict (C8.pairAffine a r '' S))).toReal ≤ C := by
  obtain ⟨C, hC, hMass⟩ := caseI_power_mass_atScale hQ hd hM (neg_nonpos.mpr (Nat.cast_nonneg n))
  refine ⟨C, hC, fun {a r} hr {S} hS hSQ hSep {src} hs hsPt => ?_⟩
  have h := hMass hr hS hSQ hSep hs ((ae_restrict_mem
    ((C8.pairAffine_measurableEmbedding a hr.ne').measurableSet_image.mpr hS)).mono hsPt)
  simpa using h

#print axioms caseI_source_mass_atScale

/-- Close the numerical crossing estimate with a physical particular
solution. Its source bound is uniform in the scale of the probe. -/
theorem caseI_cross_scaled_bound_with_particular (i₀ : Fin n)
    {L₁ L₂ : Op n} {U : Opens (E n)} (h₁ : L₁.Admissible U) (h₂ : L₂.Admissible U)
    {Q : Set (E n)} (hQ : IsCompact Q) (hQU : Q ⊆ U)
    {src : P n → ℂ} (hs : L2LocOn (C8.Src.UU U) src)
    (hsA : ∀ φ, TestOn (C8.Src.UU U) φ → ∫ p, src p * inX L₁.appT φ p = 0)
    {M : ℝ} (hM : 0 ≤ M)
    (hsPt : ∀ p : P n, p.1 ∈ Q → p.2 ∈ Q → p.1 ≠ p.2 → ‖src p‖ ≤ M * ‖p.1-p.2‖ ^ (-(n : ℝ)))
    {T : Set (P n)} (hT : IsCompact T) {d B : ℝ} (hd : 0 < d) (hB : 0 < B) :
    ∃ C ≥ (0 : ℝ), ∃ r₀ > 0, ∀ (X : C8.CrossPlan n) {centre : P n} {v : E n}
      {η : ℝ} {heightGap : P n → ℝ}, 0 < η → C8.CrossAnchor X centre v η heightGap →
      ∀ (a : E n), a ∈ Q → ∀ r ∈ Ioo 0 r₀,
      GB.affine a r '' closure X.Ω₁ ⊆ Q → GB.affine a r '' closure X.Ω₂ ⊆ Q →
      X.Ω₂ ⊆ _root_.Metric.ball 0 B → closure X.Ω₁ ×ˢ closure X.Ω₂ ⊆ T →
      (∀ p ∈ closure X.Ω₁ ×ˢ closure X.Ω₂, d ≤ ‖p.1-p.2‖) →
      ∀ G : CaseICrossEstimates X (C8.opAtScale L₁ a r) (C8.opAtScale L₂ a r),
      ∀ {C₀ : Set (P n)}, IsCompact C₀ → X.input ⊆ C₀ →
      ∀ {D : Set (P n)}, IsOpen D → D ⊆ C8.Src.UU U → C8.pairAffine a r '' C₀ ⊆ D →
      C8.pairAffine a r '' X.output ⊆ D →
      ∀ {F : P n → ℂ}, C8.Src.WeakSrc L₁ L₂ src D F →
      (eLpNorm F 2 (volume.restrict (_root_.Metric.ball (C8.pairAffine a r centre) (r * η)))).toReal ≤
        G.const * ((eLpNorm F 2 (volume.restrict (C8.pairAffine a r '' X.input))).toReal + C * r ^ 2) := by
  obtain ⟨P, hP, ρ, hρ, hPart⟩ := caseI_particular_subball_bound i₀ h₁ h₂ hQ hQU hs hsA
  obtain ⟨M₀, hM₀, hSrc⟩ := caseI_source_mass_atScale hT hd hM
  refine ⟨P * B ^ 2 * M₀, by positivity, ρ / B, div_pos hρ hB, ?_⟩
  intro X centre v η heightGap hη W a ha r hr hQ₁ hQ₂ hBB hClosure hSep G C₀ hC₀ hInput D hDo hDU hCD hOD F hF
  let A₁ := GB.affine a r '' X.Ω₁
  let A₂ := GB.affine a r '' X.Ω₂
  have hA₁o : IsOpen A₁ := ((Homeomorph.smul (isUnit_iff_ne_zero.mpr hr.1.ne').unit).trans
    (Homeomorph.addRight a)).isOpenMap _ X.open₁
  have hA₂o : IsOpen A₂ := ((Homeomorph.smul (isUnit_iff_ne_zero.mpr hr.1.ne').unit).trans
    (Homeomorph.addRight a)).isOpenMap _ X.open₂
  have hA₁Q : closure A₁ ⊆ Q := by simpa only [A₁, C8.affine_homeomorph_image_closure a hr.1.ne'] using hQ₁
  have hA₂Q : closure A₂ ⊆ Q := by simpa only [A₂, C8.affine_homeomorph_image_closure a hr.1.ne'] using hQ₂
  have hASep : closure A₁ ×ˢ closure A₂ ⊆ C8.Src.UU U := by
    have he : closure A₁ ×ˢ closure A₂ = C8.pairAffine a r '' (closure X.Ω₁ ×ˢ closure X.Ω₂) := by
      rw [C8.pairAffine_image_prod]
      simp only [A₁, A₂, C8.affine_homeomorph_image_closure a hr.1.ne']
    rw [he]
    rintro _ ⟨q,hq,rfl⟩
    have hne : q.1 ≠ q.2 := by
      intro h
      simpa [h] using hd.trans_le (hSep q hq)
    exact ⟨⟨hQU (hQ₁ (mem_image_of_mem _ hq.1)), hQU (hQ₂ (mem_image_of_mem _ hq.2))⟩,
      (GB.affine_measurableEmbedding a hr.1.ne').injective.ne hne⟩
  have hRadius : r * B ∈ Ioo 0 ρ := ⟨mul_pos hr.1 hB, (lt_div_iff₀ hB).mp hr.2⟩
  have hAB : A₂ ⊆ _root_.Metric.ball a (r * B) := by
    rintro _ ⟨x,hx,rfl⟩
    have hxB := mem_ball_zero_iff.mp (hBB hx)
    rw [_root_.Metric.mem_ball, dist_eq_norm, GB.affine, add_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg hr.1.le]
    exact mul_lt_mul_of_pos_left hxB hr.1
  obtain ⟨P₀,hLp,hPn,hWeak⟩ := hPart a ha (r * B) hRadius A₁ A₂ hA₁o hA₂o hA₁Q hAB hASep
  have hRect : C8.pairAffine a r '' (X.Ω₁ ×ˢ X.Ω₂) = A₁ ×ˢ A₂ := C8.pairAffine_image_prod a r _ _
  have hLpS : MemLp src 2 (volume.restrict (A₁ ×ˢ A₂)) := by
    apply (hs (closure A₁ ×ˢ closure A₂) hASep
      ((hQ.of_isClosed_subset isClosed_closure hA₁Q).prod
        (hQ.of_isClosed_subset isClosed_closure hA₂Q))).mono_measure
    exact Measure.restrict_mono (Set.prod_mono subset_closure subset_closure) le_rfl
  have hSrcM : (eLpNorm src 2 (volume.restrict (A₁ ×ˢ A₂))).toReal ≤ M₀ := by
    rw [← hRect]
    exact hSrc hr.1 (X.open₁.prod X.open₂).measurableSet
      ((Set.prod_mono subset_closure subset_closure).trans hClosure)
      (fun p hp => hSep p ⟨subset_closure hp.1, subset_closure hp.2⟩)
      (hRect ▸ hLpS) (fun p hp => by
        rw [hRect] at hp
        have hh := hASep (show p ∈ closure A₁ ×ˢ closure A₂ from ⟨subset_closure hp.1, subset_closure hp.2⟩)
        exact hsPt p (hA₁Q (subset_closure hp.1)) (hA₂Q (subset_closure hp.2)) hh.2)
  have hPN : (eLpNorm P₀ 2 (volume.restrict (A₁ ×ˢ A₂))).toReal ≤ P * B ^ 2 * M₀ * r ^ 2 := by
    refine hPn.trans ((mul_le_mul_of_nonneg_left hSrcM (by positivity)).trans_eq ?_)
    ring
  have hN := caseI_cross_scaled_bound X W hη h₁ h₂ a hr.1
    (by rw [hRect]; exact (Set.prod_mono subset_closure subset_closure).trans hASep)
    ((subset_closure.trans hA₁Q).trans hQU) ((subset_closure.trans hA₂Q).trans hQU) G
    (hRect ▸ hWeak) (hRect ▸ hLp) hC₀ hInput hDo hDU hCD hOD hF
  refine hN.trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by unfold CaseICrossEstimates.const; positivity))
  rwa [hRect]

#print axioms caseI_cross_scaled_bound_with_particular

/-- Cover a normalized probe by a fixed finite number of coordinate balls.
The centers of the larger balls lie in the probe itself. -/
theorem caseI_probe_mass_of_local_mass {Q : Set (P n)} (hQ : IsCompact Q)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C ≥ (0 : ℝ), ∀ {a : E n} {r : ℝ}, 0 < r → ∀ {S : Set (P n)}, S ⊆ Q →
      ∀ {F : P n → ℂ}, MemLp F 2 (volume.restrict (C8.pairAffine a r '' S)) →
      ∀ {B : ℝ}, 0 ≤ B →
      (∀ p ∈ S, let Bp := _root_.Metric.ball (C8.pairAffine a r p) (r * δ)
        MemLp F 2 (volume.restrict Bp) ∧
          (eLpNorm F 2 (volume.restrict Bp)).toReal ≤ B) →
      (eLpNorm F 2 (volume.restrict (C8.pairAffine a r '' S))).toReal ≤ C * B := by
  obtain ⟨N, hN⟩ := caseI_lintegral_of_local_ball_bounds hQ hδ
  refine ⟨Real.sqrt (N : ℝ), Real.sqrt_nonneg _, fun {a r} hr {S} hSQ {F} hF {B} hB hLocal => ?_⟩
  let A := C8.pairAffine a r
  have hpre (T : Set (P n)) : A ⁻¹' (A '' T) = T :=
    preimage_image_eq _ (C8.pairAffine_injective a hr.ne')
  let Sqrt := Real.sqrt (N : ℝ)
  let scale := (r^n)⁻¹
  have hScale : 0 < scale := inv_pos.mpr (pow_pos hr _)
  have hNrm (T : Set (P n)) (hf : MemLp F 2 (volume.restrict (A '' T))) :
      MemLp (F ∘ A) 2 (volume.restrict T) ∧
      (eLpNorm (F ∘ A) 2 (volume.restrict T)).toReal =
        scale * (eLpNorm F 2 (volume.restrict (A '' T))).toReal := by
    have hLp := C8.pairAffine_memLp (a := a) hr hf
    have hNorm := caseI_eLpNorm_pairAffine (a := a) hr hf
    rw [hpre] at hLp hNorm
    exact ⟨hLp, by rw [hNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hScale.le]⟩
  have hGet (T : Set (P n)) (hf : MemLp (F ∘ A) 2 (volume.restrict T)) :
      (eLpNorm (F ∘ A) 2 (volume.restrict T)) ^ (2 : ℕ) =
        ∫⁻ x in T, ‖F (A x)‖ₑ ^ (2 : ℕ) := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num) hf.aestronglyMeasurable
    rw [show ((2 : NNReal) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast] at h
    simpa only [ENNReal.rpow_natCast, ENNReal.coe_ofNat, Function.comp_apply] using h
  have hBound (p : P n) (hp : p ∈ S) :
      (∫⁻ x in _root_.Metric.ball p δ, ‖F (A x)‖ₑ ^ (2 : ℕ)) ≤ ENNReal.ofReal (scale * B) ^ (2 : ℕ) := by
    have hImg : A '' _root_.Metric.ball p δ = _root_.Metric.ball (A p) (r * δ) :=
      C8.pairAffine_ball_image a hr p δ
    have h : MemLp F 2 (volume.restrict (A '' _root_.Metric.ball p δ)) ∧
        (eLpNorm F 2 (volume.restrict (A '' _root_.Metric.ball p δ))).toReal ≤ B := by
      rw [hImg]
      exact hLocal p hp
    obtain ⟨hLp, hNorm⟩ := hNrm _ h.1
    rw [← hGet _ hLp]
    apply pow_le_pow_left
    exact (ENNReal.le_ofReal_iff_toReal_le hLp.eLpNorm_ne_top (mul_nonneg hScale.le hB)).mpr
      (hNorm.trans_le (mul_le_mul_of_nonneg_left h.2 hScale.le))
  obtain ⟨hL, hScaleNorm⟩ := hNrm S hF
  have hMass := hN hSQ (fun x => ‖F (A x)‖ₑ ^ (2 : ℕ)) (ENNReal.ofReal (scale * B) ^ (2 : ℕ)) hBound
  rw [← hGet _ hL] at hMass
  have ht := ENNReal.toReal_mono (by finiteness) hMass
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (mul_nonneg hScale.le hB), hScaleNorm] at ht
  have hsq : (scale * (eLpNorm F 2 (volume.restrict (A '' S))).toReal) ^ 2 ≤ (scale * (Sqrt * B)) ^ 2 := by
    refine ht.trans_eq ?_
    simp only [mul_pow, show Sqrt ^ 2 = (N : ℝ) from Real.sq_sqrt (Nat.cast_nonneg N)]
    ring
  apply (mul_le_mul_iff_of_pos_left hScale).mp
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

#print axioms caseI_probe_mass_of_local_mass

open C8 in
/-- Select one ordinary C8 extension on a layer large enough to contain
all probes used in a subsequent quantitative argument. -/
theorem caseI_root_layer_extension (hn : 2 ≤ n) (I : Interface n)
    {L₁ L₂ : Op n} (h₁ : L₁.Admissible I.U) (h₂ : L₂.Admissible I.U)
    {g₁ g₂ : MetricField n} (hg₁ : SmoothElliptic I.U g₁) (hg₂ : SmoothElliptic I.U g₂)
    (heq : g₁ 0 = g₂ 0) {κ₁ κ₂ : E n → ℂ}
    (hpr₁ : ∀ x ∈ I.U, L₁.a x = κ₁ x • cplx (g₁ x)⁻¹)
    (hpr₂ : ∀ x ∈ I.U, L₂.a x = κ₂ x • cplx (g₂ x)⁻¹)
    {H src : P n → ℂ} (hs : L2LocOn (UU I.U) src)
    (hsA : ∀ φ, TestOn (UU I.U) φ → ∫ p, src p * inX L₁.appT φ p = 0)
    (hH : WeakSrc L₁ L₂ src I.X H)
    {C r₀ : ℝ} (hC : 0 < C) (hr₀ : 0 < r₀) (hU : _root_.Metric.ball (0 : E n) r₀ ⊆ I.U) :
    ∃ r ∈ Ioc (0 : ℝ) r₀, ∃ F : P n → ℂ,
      WeakSrc L₁ L₂ src (I.X ∪ layer I (g₁ 0) r C) F ∧
      F =ᵐ[volume.restrict I.X] H := by
  obtain ⟨δ,hδ,η,hη,hstart,hstep⟩ :=
    layerContinuation hn I L₁ L₂ h₁ h₂ g₁ g₂ hg₁ hg₂ heq κ₁ κ₂ hpr₁ hpr₂ H src hs hsA hH C r₀ hC hr₀ hU
  let claim := fun c : ℝ => ∃ r ∈ Ioc (0 : ℝ) r₀, ∃ F : P n → ℂ,
    WeakSrc L₁ L₂ src (I.X ∪ layer I (g₁ 0) r c) F ∧ F =ᵐ[volume.restrict I.X] H
  have hmono {u v : ℝ} (huv : u ≤ v) (hv : claim v) : claim u := by
    obtain ⟨r,hr,F,hF,hFH⟩ := hv
    refine ⟨r,hr,F,weakSrc_mono hF (union_subset_union subset_rfl ?_),hFH⟩
    rintro p ⟨hp,hpc⟩
    exact ⟨hp, hpc.trans_le (mul_le_mul_of_nonneg_right huv (Real.sqrt_nonneg _))⟩
  have hclaims (k : ℕ) : claim (min C (δ + k * η)) := by
    induction k with
    | zero => simpa using hmono (min_le_right C δ) hstart
    | succ k ih =>
      by_cases hcap : C ≤ δ + k*η
      · have hcap' : C ≤ δ + (k+1 : ℕ) * η := by push_cast; linarith
        rw [min_eq_left hcap] at ih
        rwa [min_eq_left hcap']
      · have hLt : δ + k*η < C := lt_of_not_ge hcap
        rw [min_eq_right hLt.le] at ih
        obtain ⟨r,hr,F,hF,hFH⟩ := ih
        have hδc : δ ≤ δ + k * η := le_add_of_nonneg_right (by positivity)
        obtain ⟨s,hs,F',hF',hF'F⟩ := hstep _ ⟨hδc,hLt.le⟩ r hr F hF
        have hec : δ + (k+1 : ℕ) * η = δ + k * η + η := by push_cast; ring
        rw [hec]
        exact hmono (min_le_right ..) ⟨s,⟨hs.1,hs.2.trans hr.2⟩,F',hF',hF'F.trans hFH⟩
  obtain ⟨k,hk⟩ := exists_nat_gt ((C-δ)/η)
  have hk' : C ≤ δ + k*η := by
    have := (div_lt_iff₀ hη).mp hk
    linarith
  simpa only [min_eq_left hk'] using hclaims k

#print axioms caseI_root_layer_extension

/-- The compact starting observation has one exterior margin under every
sufficiently small affine perturbation. -/
theorem caseI_start_exterior_margin (I : Interface n) {G : Matrix (Fin n) (Fin n) ℝ}
    (W : C8.StartPlan G (fderiv ℝ I.ρ 0)) :
    ∃ ε > (0 : ℝ), ∀ᶠ p : E n × ℝ in 𝓝 (0,0), ∀ q ∈ W.support,
      ε < -min (C8.heightAtScale I.ρ p.1 p.2 q.1) (C8.heightAtScale I.ρ p.1 p.2 q.2) := by
  rcases W.support.eq_empty_or_nonempty with hE | hNe
  · exact ⟨1, zero_lt_one, Eventually.of_forall (by simp [hE])⟩
  let β := fderiv ℝ I.ρ 0
  have hβ : Continuous (fun q : P n => -min (β q.1) (β q.2)) :=
    ((β.continuous.comp continuous_fst).min (β.continuous.comp continuous_snd)).neg
  obtain ⟨w, hw, hmin⟩ := W.support_compact.exists_isMinOn hNe hβ.continuousOn
  let ε := (-min (β w.1) (β w.2)) / 2
  have hε : 0 < ε := half_pos (neg_pos.mpr (W.exterior w hw))
  refine ⟨ε, hε, W.support_compact.eventually_forall_of_forall_eventually ?_⟩
  intro q hq
  have hmap₁ : Continuous (fun p : (E n × ℝ) × P n => (p.1,p.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hmap₂ : Continuous (fun p : (E n × ℝ) × P n => (p.1,p.2.2)) :=
    continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have h₁ := (C8.heightAtScale_continuous_zero I.smooth 0 q.1).comp
    (x := ((0,0),q)) hmap₁.continuousAt
  have h₂ := (C8.heightAtScale_continuous_zero I.smooth 0 q.2).comp
    (x := ((0,0),q)) hmap₂.continuousAt
  have h := (h₁.min h₂).neg
  have hh : ε < -min (β q.1) (β q.2) :=
    (half_lt_self (neg_pos.mpr (W.exterior w hw))).trans_le (hmin hq)
  exact continuousAt_const.eventually_lt h (by simpa only [C8.heightAtScale, ite_true] using hh)

#print axioms caseI_start_exterior_margin

set_option maxHeartbeats 1600000 in
/-- A normalized probe at positive separation maps into a larger physical
height layer once its center is sufficiently close to the origin. -/
theorem caseI_physical_probe_geometry (I : Interface n) {G : Matrix (Fin n) (Fin n) ℝ}
    {R B d k L C A : ℝ} (hB : 0 < B) (hd : 0 < d)
    (hk : 0 < k) (hL : 0 ≤ L) (hC : 0 < C)
    (hNorm : ∀ v : E n, ‖v‖ ≤ k * C8.MT.nrm G v)
    (hρ : ∀ x ∈ _root_.Metric.ball (0 : E n) R, ∀ y ∈ _root_.Metric.ball (0 : E n) R,
      |I.ρ x - I.ρ y| ≤ L * ‖x-y‖)
    (hLarge : A + L * B < C * (d / k))
    {a : E n} {r : ℝ} (hr : 0 < r) {p₀ : P n} :
    let F := C8.pairAffine a r
    let p := F p₀
    ‖p‖ + r * B < R → min (I.ρ p.1) (I.ρ p.2) ≤ A * r →
    ∀ q ∈ _root_.Metric.closedBall p₀ B, d ≤ ‖q.1-q.2‖ →
      F q ∈ C8.layer I G R C := by
  dsimp only []
  let F := C8.pairAffine a r
  let p := F p₀
  intro hpR hpρ q hq hdq
  have hD : dist (F q) p ≤ r * B := by
    rw [show p = F p₀ from rfl, C8.pairAffine_dist a hr]
    exact mul_le_mul_of_nonneg_left (_root_.Metric.mem_closedBall.mp hq) hr.le
  have hpNorm : ‖p‖ < R := hpR.trans_le' (le_add_of_nonneg_right (by positivity))
  have hqNorm : ‖F q‖ < R := by
    have hh := norm_sub_le (F q - p) (-p)
    rw [show F q - p - -p = F q by abel, norm_neg, ← dist_eq_norm] at hh
    exact (hh.trans (add_le_add_left hD _)).trans_lt (by simpa [add_comm] using hpR)
  have h₁ : (F q).1 ∈ _root_.Metric.ball (0 : E n) R :=
    mem_ball_zero_iff.mpr ((norm_fst_le _).trans_lt hqNorm)
  have h₂ : (F q).2 ∈ _root_.Metric.ball (0 : E n) R :=
    mem_ball_zero_iff.mpr ((norm_snd_le _).trans_lt hqNorm)
  have hp₁ : p.1 ∈ _root_.Metric.ball (0 : E n) R :=
    mem_ball_zero_iff.mpr ((norm_fst_le _).trans_lt hpNorm)
  have hp₂ : p.2 ∈ _root_.Metric.ball (0 : E n) R :=
    mem_ball_zero_iff.mpr ((norm_snd_le _).trans_lt hpNorm)
  have hD₁ : ‖(F q).1-p.1‖ ≤ r * B := by
    exact (norm_fst_le (F q - p)).trans (by simpa only [dist_eq_norm] using hD)
  have hD₂ : ‖(F q).2-p.2‖ ≤ r * B := by
    exact (norm_snd_le (F q - p)).trans (by simpa only [dist_eq_norm] using hD)
  have hmin : min (I.ρ (F q).1) (I.ρ (F q).2) ≤ (A + L * B) * r := by
    rcases le_total (I.ρ p.1) (I.ρ p.2) with h | h
    · rw [min_eq_left h] at hpρ
      have hh := (le_abs_self _).trans ((hρ _ h₁ _ hp₁).trans (mul_le_mul_of_nonneg_left hD₁ hL))
      exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right h] at hpρ
      have hh := (le_abs_self _).trans ((hρ _ h₂ _ hp₂).trans (mul_le_mul_of_nonneg_left hD₂ hL))
      exact (min_le_right _ _).trans (by linarith)
  have hLower : d / k ≤ C8.MT.nrm G (q.1-q.2) :=
    (div_le_iff₀ hk).mpr (by simpa only [mul_comm] using hdq.trans (hNorm _))
  have hPhysicalLower : r * (d / k) ≤ C8.MT.nrm G ((F q).1-(F q).2) := by
    rw [C8.pairAffine_diff, C8.nrm_smul, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left hLower hr.le
  have hne : (F q).1 ≠ (F q).2 := by
    intro h
    have hh : 0 < r * (d/k) := by positivity
    have hz : C8.MT.nrm G (0 : E n) = 0 := by simp [C8.MT.nrm, C8.MT.qd, C8.MT.bf]
    exact (lt_irrefl (0 : ℝ)) (by simpa only [h, sub_self, hz] using hh.trans_le hPhysicalLower)
  refine ⟨⟨⟨h₁,h₂⟩,hne⟩, ?_⟩
  exact hmin.trans_lt ((mul_lt_mul_of_pos_right hLarge hr).trans_le
    ((le_of_eq (show C * (d/k) * r = C * (r * (d/k)) by ring)).trans
      (mul_le_mul_of_nonneg_left hPhysicalLower hC.le)))

/-- The positive crossing margin lowers normalized height by a fixed
amount when the probe chords have a common upper bound. -/
theorem caseI_positive_height_drop (I : Interface n) {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) {a : E n} {r c η B : ℝ} (hr : 0 < r) (hη : 0 < η) (hB : 0 < B)
    (ha : I.ρ a = c*r) {q : P n} (hne : q.1 ≠ q.2) (hBound : C8.MT.nrm G (q.1-q.2) ≤ B)
    (swapPlan : Bool)
    (hGap : η < c * (C8.MT.nrm G (q.1-q.2) - 1) -
      C8.heightAtScale I.ρ a r (if swapPlan then q.1 else q.2)) :
    C8.normalizedHeight I G (C8.pairAffine a r q) < c - η/B := by
  let F := C8.pairAffine a r
  let d := C8.MT.nrm G (q.1-q.2)
  have hd : 0 < d := C8.nrm_pos hG (sub_ne_zero.mpr hne)
  have hdiv : η / B * d ≤ η :=
    (mul_le_mul_of_nonneg_left hBound (by positivity)).trans_eq (div_mul_cancel₀ _ hB.ne')
  have hρ :
      I.ρ (GB.affine a r (if swapPlan then q.1 else q.2)) < (c - η / B) * (r * d) := by
    have h : C8.heightAtScale I.ρ a r (if swapPlan then q.1 else q.2) < c * (d - 1) - η := by
      change η < c * (d - 1) - _ at hGap
      linarith only [hGap]
    rw [C8.heightAtScale, ite_eq_right hr.ne', div_lt_iff₀ hr] at h
    have hle := mul_le_mul_of_nonneg_right hdiv hr.le
    nlinarith only [h, hle, ha]
  unfold C8.normalizedHeight
  rw [C8.pairAffine_diff, C8.nrm_smul, abs_of_pos hr, div_lt_iff₀ (mul_pos hr hd)]
  have hmin : min (I.ρ (F q).1) (I.ρ (F q).2) ≤ I.ρ (GB.affine a r (if swapPlan then q.1 else q.2)) := by
    cases swapPlan
    · exact min_le_right _ _
    · exact min_le_left _ _
  exact hmin.trans_lt hρ

#print axioms caseI_physical_probe_geometry
#print axioms caseI_positive_height_drop

open C8 C8.MT in
/-- Transfer the numerical estimates of a zero-level plan into a
uniformly separated and anchored family of start probes. -/
theorem caseI_quantitative_start_probe_of_plan (I : Interface n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) (W : StartPlan M (fderiv ℝ I.ρ 0))
    (swapPlan : Bool) {v : E n} (hv : 0 < fderiv ℝ I.ρ 0 v)
    {L₁ L₂ : Op n} {K : ℝ} (_hK : 0 < K)
    (hI : ∀ᶠ p : E n × ℝ in smallScale n,
      ∃ G : CaseICrossEstimates (if swapPlan then W.X.swap else W.X)
        (opAtScale L₁ p.1 p.2) (opAtScale L₂ p.1 p.2), G.const ≤ K) :
    ∃ η > 0, ∃ B > 0, ∃ r₀ > 0, ∀ a : E n, ∀ r : ℝ, ∀ om : E n, ‖a‖ < r₀ →
      0 < r → r < r₀ → nrm M om = 1 →
      Nonempty (CaseIQuantitativeAnchor (opAtScale L₁ a r) (opAtScale L₂ a r)
        (if swapPlan then (0,om) else (om,0)) v η K B
        (fun q => -min (heightAtScale I.ρ a r q.1) (heightAtScale I.ρ a r q.2))) := by
  obtain ⟨ε,hε,hExt⟩ := caseI_start_exterior_margin I W
  obtain ⟨η₀,hη₀,r₁,hr₁,hAnchor⟩ := W.anchor_uniform I hM hv
  let X := if swapPlan then W.X.swap else W.X
  let R := closure W.X.Ω₁ ×ˢ closure W.X.Ω₂
  have hR : IsCompact R := W.X.bd₁.isCompact_closure.prod W.X.bd₂.isCompact_closure
  have hRne : R.Nonempty := W.X.conn₁.nonempty.closure.prod W.X.conn₂.nonempty.closure
  have hCont : Continuous (fun p : P n => ‖p.1-p.2‖) := (continuous_fst.sub continuous_snd).norm
  obtain ⟨p₀, hp₀, hmin⟩ := hR.exists_isMinOn hRne hCont.continuousOn
  have hSep : 0 < ‖p₀.1-p₀.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (W.separated hp₀))
  let η := min ε (min η₀ ‖p₀.1-p₀.2‖)
  have hη : 0 < η := lt_min hε (lt_min hη₀ hSep)
  have hη₁ : η ≤ η₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hη₂ : η ≤ ‖p₀.1-p₀.2‖ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨R₀, hR₀⟩ := Carleman.exists_upper_of_compact hR continuous_norm.continuousOn
  obtain ⟨k,hk,_,_,hNorm⟩ := nrm_bounds hM
  let B := max R₀ 0 + k + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hBall (om : E n) (hom : nrm M om = 1) : R ⊆ _root_.Metric.closedBall (om,0) B := by
    intro q hq
    have hq₀ : ‖q‖ ≤ max R₀ 0 := (le_abs_self _).trans ((hR₀ q hq).trans (le_max_left _ _))
    have hOm : ‖((om,0) : P n)‖ ≤ k := by
      have h := (hNorm om).1
      rw [hom, mul_one] at h
      simpa [Prod.norm_def, max_eq_left (norm_nonneg om)] using h
    rw [_root_.Metric.mem_closedBall, dist_eq_norm]
    exact (norm_sub_le _ _).trans ((add_le_add hq₀ hOm).trans (le_add_of_nonneg_right zero_le_one))
  have hc (X : CrossPlan n) : X.input ⊆ closure X.Ω₁ ×ˢ closure X.Ω₂ :=
    union_subset (prod_mono subset_closure (X.sSub₂.trans subset_closure))
      (prod_mono (X.sSub₁.trans subset_closure) subset_closure)
  have hI' : ∀ᶠ p : E n × ℝ in 𝓝 (0,0), 0 < p.2 →
      ∃ G : CaseICrossEstimates X (opAtScale L₁ p.1 p.2) (opAtScale L₂ p.1 p.2), G.const ≤ K := by
    exact eventually_nhdsWithin_iff.mp hI
  obtain ⟨r₂,hr₂,hr₂b⟩ := _root_.Metric.mem_nhds_iff.mp (hExt.and hI')
  refine ⟨η,hη,B,hB,min r₁ r₂,lt_min hr₁ hr₂,fun a r om ha hr hrr hom => ?_⟩
  have hsmall : (a,r) ∈ _root_.Metric.ball ((0 : E n),(0 : ℝ)) r₂ := by
    simp only [_root_.Metric.mem_ball, Prod.dist_eq, dist_zero_right, Real.norm_eq_abs, max_lt_iff,
      abs_of_pos hr]
    exact ⟨ha.trans_le (min_le_right _ _), hrr.trans_le (min_le_right _ _)⟩
  obtain ⟨J,hJ⟩ := (hr₂b hsmall).2 hr
  obtain ⟨anchor⟩ := hAnchor a r om (ha.trans_le (min_le_left _ _))
    (by simpa only [abs_of_pos hr] using hrr.trans_le (min_le_left _ _)) hom
  let gap (q : P n) := -min (heightAtScale I.ρ a r q.1) (heightAtScale I.ρ a r q.2)
  let anchor' : CrossAnchor W.X (om,0) v η gap :=
    { anchor with radius_gt := hη₁.trans_lt anchor.radius_gt
                  tube_margin := fun q hq => hη₁.trans_lt (anchor.tube_margin q hq) }
  let C := W.support ∩ R
  have hC : IsCompact C := W.support_compact.inter_right hR.isClosed
  have hi : W.X.input ⊆ C := fun p hp => ⟨W.input_subset hp,hc W.X hp⟩
  have hG (q : P n) (hq : q ∈ C) : η < gap q :=
    (min_le_left _ _).trans_lt ((hr₂b hsmall).1 q hq.1)
  cases swapPlan
  · exact ⟨⟨W.X,J,hJ,anchor',hBall om hom,fun q hq => hη₂.trans (hmin hq),
      C,hC,hi,inter_subset_right,hG⟩⟩
  · have hQ : gap ∘ Prod.swap = gap := by
      funext q
      simp [gap,min_comm]
    have hA : CrossAnchor W.X.swap (0,om) v η gap := by
      change CrossAnchor W.X.swap ((om,0) : P n).swap v η gap
      rw [← hQ]
      exact anchor'.swap
    refine ⟨⟨W.X.swap,J,hJ,hA,?_,?_,Prod.swap '' C,hC.image continuous_swap,
      ?_,?_,?_⟩⟩
    · intro p hp
      have h := hBall om hom (a := p.swap) ⟨hp.2,hp.1⟩
      apply _root_.Metric.mem_closedBall.mpr
      change dist p (0,om) ≤ B
      rw [← swap_dist p (0,om)]
      exact _root_.Metric.mem_closedBall.mp h
    · intro p hp
      have hh := hη₂.trans (hmin (show p.swap ∈ R from ⟨hp.2,hp.1⟩))
      simpa only [swap_diff,norm_neg] using hh
    · intro p hp
      exact ⟨p.swap,hi (W.X.swap_input.mp hp),Prod.swap_swap p⟩
    · rintro _ ⟨q,hq,rfl⟩
      exact ⟨hq.2.2,hq.2.1⟩
    · rintro _ ⟨q,hq,rfl⟩
      have h := congrFun hQ q
      change gap q.swap = gap q at h
      change η < gap q.swap
      rw [h]
      exact hG q hq

#print axioms caseI_quantitative_start_probe_of_plan

open C8 C8.MT in
/-- Both coordinate orderings of the quantitative starting probe. -/
theorem caseI_quantitative_start_probe (swapPlan : Bool) (hn : 2 ≤ n) (I : Interface n)
    {g : Fin 2 → MetricField n} {κ : Fin 2 → E n → ℂ} {b : Fin 2 → E n → Fin n → ℂ}
    (hg : ∀ j, SmoothElliptic I.U (g j)) (heq : g 0 0 = g 1 0)
    (hκ : ∀ j, ContDiffOn ℝ ∞ (κ j) I.U) (hκ0 : ∀ j, ∀ x ∈ I.U, κ j x ≠ 0)
    (hb : ∀ j i, ContDiffOn ℝ ∞ (fun x => b j x i) I.U)
    (hdiv : ∀ j, ∀ x ∈ I.U, ∑ i, d1 (fun z => b j z i) i x = 0)
    {v : E n} (hv : 0 < fderiv ℝ I.ρ 0 v) :
    let L := fun j => balancedOp (Dbal (κ j) (g j)) (b j)
    ∃ η > 0, ∃ K > 0, ∃ B > 0, ∃ r₀ > 0, ∀ a : E n, ∀ r : ℝ, ∀ om : E n, ‖a‖ < r₀ →
      0 < r → r < r₀ → nrm (g 0 0) om = 1 →
      Nonempty (CaseIQuantitativeAnchor (opAtScale (L 0) a r) (opAtScale (L 1) a r)
        (if swapPlan then (0,om) else (om,0)) v η K B
        (fun q => -min (heightAtScale I.ρ a r q.1) (heightAtScale I.ρ a r q.2))) := by
  let L := fun j => balancedOp (Dbal (κ j) (g j)) (b j)
  cases swapPlan
  · obtain ⟨W,σ₁,σ₂,hσ₁,hσ₂,hσ,⟨C₁,_,hI₁⟩,⟨C₂,_,hI₂⟩⟩ :=
      caseI_quantitative_start true hn I hg heq hκ hκ0 hb hdiv
    let Kc := ENNReal.ofReal C₁ ^ (2 : ℝ) * ENNReal.ofReal C₂ ^ (2 : ℝ)
    let K := max (1 + 3 * Real.sqrt Kc.toReal / (1-(1/2 : ℝ)^(σ₁+σ₂-1))) 0 + 1
    have hK : 0 < K := by dsimp [K]; positivity
    obtain ⟨η,hη,B,hB,r₀,hr₀,hP⟩ := caseI_quantitative_start_probe_of_plan I ((hg 0).2 0 I.zero_mem)
      W false hv (L₁ := L 0) (L₂ := L 1) hK (by
        filter_upwards [hI₁,hI₂] with p h₁ h₂
        exact ⟨⟨σ₁,σ₂,C₁,C₂,hσ₁,hσ₂,hσ,h₁,h₂⟩,le_rfl⟩)
    exact ⟨η,hη,K,hK,B,hB,r₀,hr₀,hP⟩
  · let e : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
    have e0 : e 0 = 1 := Equiv.swap_apply_left _ _
    have e1 : e 1 = 0 := Equiv.swap_apply_right _ _
    obtain ⟨W,σ₁,σ₂,hσ₁,hσ₂,hσ,⟨C₁,_,hI₁⟩,⟨C₂,_,hI₂⟩⟩ :=
      caseI_quantitative_start false hn I (g := g ∘ e) (κ := κ ∘ e) (v := b ∘ e)
        (fun j => hg (e j)) (by simpa only [Function.comp_apply,e0,e1] using heq.symm)
        (fun j => hκ (e j)) (fun j => hκ0 (e j)) (fun j => hb (e j)) (fun j => hdiv (e j))
    let Kc := ENNReal.ofReal C₂ ^ (2 : ℝ) * ENNReal.ofReal C₁ ^ (2 : ℝ)
    let K := max (1 + 3 * Real.sqrt Kc.toReal / (1-(1/2 : ℝ)^(σ₂+σ₁-1))) 0 + 1
    have hK : 0 < K := by dsimp [K]; positivity
    obtain ⟨η,hη,B,hB,r₀,hr₀,hP⟩ := caseI_quantitative_start_probe_of_plan I
      (show ((g ∘ e) 0 0).PosDef by simpa only [Function.comp_apply,e0] using (hg 1).2 0 I.zero_mem)
      W true hv (L₁ := L 0) (L₂ := L 1) hK (by
        filter_upwards [hI₁,hI₂] with p h₁ h₂
        refine ⟨⟨σ₂,σ₁,C₂,C₁,hσ₂,hσ₁,by simpa only [add_comm] using hσ,?_,?_⟩,le_rfl⟩
        · simpa [CaseIInterpBound, L, CrossPlan.swap, e1, Function.comp_apply] using h₂
        · simpa [CaseIInterpBound, L, CrossPlan.swap, e0, Function.comp_apply] using h₁)
    exact ⟨η,hη,K,hK,B,hB,r₀,hr₀, by simpa only [Function.comp_apply,e0,← heq] using hP⟩

#print axioms caseI_quantitative_start_probe

private theorem caseI_toReal_eLpNorm_mono {X Z : Type*} [MeasureSpace X]
    [NormedAddCommGroup Z] {f : X → Z} {A B : Set X} (h : A ⊆ B)
    (hf : MemLp f 2 (volume.restrict B)) :
    (eLpNorm f 2 (volume.restrict A)).toReal ≤ (eLpNorm f 2 (volume.restrict B)).toReal :=
  ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure _ (Measure.restrict_mono h le_rfl))

private theorem caseI_eLpNorm_union_le {A B : Set (P n)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {f : P n → ℂ} (hf : MemLp f 2 (volume.restrict (A ∪ B))) :
    (eLpNorm f 2 (volume.restrict (A ∪ B))).toReal ≤ (eLpNorm f 2 (volume.restrict A)).toReal +
      (eLpNorm f 2 (volume.restrict B)).toReal := by
  let μ := (volume : Measure (P n)).restrict (A ∪ B)
  have hI : (A ∪ B).indicator f = A.indicator f + (B \ A).indicator f := by
    ext x
    by_cases hxa : x ∈ A <;> by_cases hxb : x ∈ B <;> simp [hxa,hxb]
  have h := eLpNorm_add_le (μ := μ) (p := 2) (f := A.indicator f) (g := (B \ A).indicator f)
    (by norm_num)
  rw [← hI, eLpNorm_indicator_eq_eLpNorm_restrict (hA.union hB).nullMeasurableSet,
    eLpNorm_indicator_eq_eLpNorm_restrict hA.nullMeasurableSet,
    eLpNorm_indicator_eq_eLpNorm_restrict (hB.diff hA).nullMeasurableSet,
    Measure.restrict_restrict_of_subset subset_rfl,
    Measure.restrict_restrict_of_subset subset_union_left,
    Measure.restrict_restrict_of_subset (sdiff_subset.trans subset_union_right)] at h
  have hFA := hf.mono_measure (Measure.restrict_mono subset_union_left le_rfl)
  have hFB := hf.mono_measure (Measure.restrict_mono subset_union_right le_rfl)
  have hFC : MemLp f 2 (volume.restrict (B \ A)) :=
    hFB.mono_measure (Measure.restrict_mono sdiff_subset le_rfl)
  have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hFA.eLpNorm_ne_top,hFC.eLpNorm_ne_top⟩) h
  rw [ENNReal.toReal_add hFA.eLpNorm_ne_top hFC.eLpNorm_ne_top] at ht
  have hmono : (eLpNorm f 2 (volume.restrict (B \ A))).toReal ≤
      (eLpNorm f 2 (volume.restrict B)).toReal :=
    caseI_toReal_eLpNorm_mono sdiff_subset hFB
  exact ht.trans (add_le_add le_rfl hmono)

/-- Combine known cross data with the local mass estimate below the current
height. Every observation set uses the same fixed compact probe region. -/
theorem caseI_input_mass (hn : 2 ≤ n) {Q : Set (P n)} (hQ : IsCompact Q)
    {d δ M : ℝ} (hd : 0 < d) (hδ : 0 < δ) (hM : 0 ≤ M)
    {E₀ : Set (P n)} (hE : MeasurableSet E₀) {F : P n → ℂ}
    (hF : ∀ᵐ p ∂volume.restrict E₀, ‖F p‖ ≤ M * ‖p.1-p.2‖ ^ ((2 : ℝ)-n)) :
    ∃ C₀ ≥ (0 : ℝ), ∃ C₁ ≥ (0 : ℝ), ∀ {a : E n} {r : ℝ}, 0 < r →
      ∀ {S : Set (P n)}, MeasurableSet S → S ⊆ Q → (∀ p ∈ S, d ≤ ‖p.1-p.2‖) →
      MemLp F 2 (volume.restrict (C8.pairAffine a r '' S)) →
      ∀ {B : ℝ}, 0 ≤ B →
      (∀ p ∈ S, C8.pairAffine a r p ∉ E₀ →
        let Bp := _root_.Metric.ball (C8.pairAffine a r p) (r * δ)
        MemLp F 2 (volume.restrict Bp) ∧ (eLpNorm F 2 (volume.restrict Bp)).toReal ≤ B * r^2) →
      (eLpNorm F 2 (volume.restrict (C8.pairAffine a r '' S))).toReal ≤ (C₀ + C₁ * B) * r^2 := by
  have he : (2 : ℝ)-n ≤ 0 := sub_nonpos.mpr (by exact_mod_cast hn)
  obtain ⟨C₀,hC₀,hP⟩ := caseI_power_mass_atScale hQ hd hM he
  obtain ⟨C₁,hC₁,hB⟩ := caseI_probe_mass_of_local_mass hQ hδ
  refine ⟨C₀,hC₀,C₁,hC₁,fun {a r} hr {S} hS hSQ hSep hLp {B} hB₀ hLocal => ?_⟩
  let A := C8.pairAffine a r
  let S₀ := S ∩ A ⁻¹' E₀
  let S₁ := S \ A ⁻¹' E₀
  have hAE : MeasurableSet (A ⁻¹' E₀) :=
    (C8.pairAffine_measurableEmbedding a hr.ne').measurable hE
  have hS₀ : MeasurableSet S₀ := hS.inter hAE
  have hS₁ : MeasurableSet S₁ := hS.diff hAE
  have hUnion : S = S₀ ∪ S₁ := by ext p; simp [S₀,S₁]
  have hA₀E : A '' S₀ ⊆ E₀ := by rintro _ ⟨p,hp,rfl⟩; exact hp.2
  have hLp₀ := hLp.mono_measure (Measure.restrict_mono (image_mono (show S₀ ⊆ S from inter_subset_left)) le_rfl)
  have hLp₁ := hLp.mono_measure (Measure.restrict_mono (image_mono (show S₁ ⊆ S from sdiff_subset)) le_rfl)
  have hMass₀ := hP (a := a) hr hS₀ (inter_subset_left.trans hSQ)
    (fun p hp => hSep p hp.1) hLp₀ (ae_restrict_of_ae_restrict_of_subset hA₀E hF)
  rw [show (n : ℝ) + (2 - n) = 2 by ring, Real.rpow_two] at hMass₀
  have hMass₁ := hB (a := a) hr (sdiff_subset.trans hSQ) hLp₁ (show 0 ≤ B * r^2 by positivity)
    (fun p hp => hLocal p hp.1 hp.2)
  have hu : A '' S = A '' S₀ ∪ A '' S₁ := by rw [← image_union, ← hUnion]
  have hMeas (T : Set (P n)) : MeasurableSet (A '' T) ↔ MeasurableSet T :=
    (C8.pairAffine_measurableEmbedding a hr.ne').measurableSet_image
  rw [hu] at hLp ⊢
  exact ((caseI_eLpNorm_union_le ((hMeas S₀).mpr hS₀) ((hMeas S₁).mpr hS₁) hLp).trans
    (add_le_add hMass₀ hMass₁)).trans_eq (by ring)

#print axioms caseI_input_mass

open C8 in
/-- Enlarging numerical and spatial bounds, and shrinking the margin,
preserves a quantitative probe. -/
def CaseIQuantitativeAnchor.relax {L₁ L₂ : Op n} {p : P n} {v : E n}
    {η η' K K' B B' : ℝ} {gap : P n → ℝ}
    (W : CaseIQuantitativeAnchor L₁ L₂ p v η K B gap)
    (hη : η' ≤ η) (hK : K ≤ K') (hB : B ≤ B') :
    CaseIQuantitativeAnchor L₁ L₂ p v η' K' B' gap where
  X := W.X
  interpolation := W.interpolation
  interpolation_le := W.interpolation_le.trans hK
  anchor := { W.anchor with radius_gt := hη.trans_lt W.anchor.radius_gt
                            tube_margin := fun q hq => hη.trans_lt (W.anchor.tube_margin q hq) }
  bounded := W.bounded.trans (_root_.Metric.closedBall_subset_closedBall hB)
  separated := fun q hq => hη.trans (W.separated q hq)
  C := W.C
  compact := W.compact
  input := W.input
  support_sub := W.support_sub
  gap := fun q hq => hη.trans_lt (W.gap q hq)

open C8 C8.MT in
/-- Put the zero-level and positive-level probes on the same radius, mass
budget and separation threshold, in both coordinate orderings. -/
theorem caseI_quantitative_probes (hn : 2 ≤ n) (I : Interface n)
    {g : Fin 2 → MetricField n} {κ : Fin 2 → E n → ℂ} {b : Fin 2 → E n → Fin n → ℂ}
    (hg : ∀ j, SmoothElliptic I.U (g j)) (heq : g 0 0 = g 1 0)
    (hκ : ∀ j, ContDiffOn ℝ ∞ (κ j) I.U) (hκ0 : ∀ j, ∀ x ∈ I.U, κ j x ≠ 0)
    (hb : ∀ j i, ContDiffOn ℝ ∞ (fun x => b j x i) I.U)
    (hdiv : ∀ j, ∀ x ∈ I.U, ∑ i, d1 (fun z => b j z i) i x = 0)
    {v : E n} (hv : 0 < fderiv ℝ I.ρ 0 v) (H : ℝ) :
    let L := fun j => balancedOp (Dbal (κ j) (g j)) (b j)
    ∃ δ > 0, ∃ η > 0, η ≤ δ ∧ ∃ K > 0, ∃ B > 0, ∃ r₀ > 0,
      ∀ (a : E n) (r : ℝ) (om : E n), ‖a‖ < r₀ → 0 < r → r < r₀ → nrm (g 0 0) om = 1 →
      ∀ (swapPlan : Bool) (c : ℝ), 0 ≤ heightAtScale I.ρ a r om →
      c ≤ H →
      Nonempty (CaseIQuantitativeAnchor (opAtScale (L 0) a r) (opAtScale (L 1) a r)
        (if swapPlan then (0,om) else (om,0)) v η K B
        (if c ≤ δ then
          fun q => -δ - min (heightAtScale I.ρ a r q.1) (heightAtScale I.ρ a r q.2)
        else fun q => c * (nrm (g 0 0) (q.1-q.2) - 1) -
          heightAtScale I.ρ a r (if swapPlan then q.1 else q.2))) := by
  obtain ⟨η₁,hη₁,K₁,hK₁,B₁,hB₁,r₁,hr₁,hS₁⟩ :=
    caseI_quantitative_start_probe false hn I hg heq hκ hκ0 hb hdiv hv
  obtain ⟨η₂,hη₂,K₂,hK₂,B₂,hB₂,r₂,hr₂,hS₂⟩ :=
    caseI_quantitative_start_probe true hn I hg heq hκ hκ0 hb hdiv hv
  let δ := min η₁ η₂ / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨η₃,hη₃,K₃,hK₃,r₃,hr₃,hP₁⟩ :=
    caseI_quantitative_anchor_uniform false I hg heq hκ hκ0 hb hdiv (A := H) hδ hv
  obtain ⟨η₄,hη₄,K₄,hK₄,r₄,hr₄,hP₂⟩ :=
    caseI_quantitative_anchor_uniform true I hg heq hκ hκ0 hb hdiv (A := H) hδ hv
  let η := min δ (min η₃ η₄)
  let K := max (max K₁ K₂) (max K₃ K₄)
  let B := max (max B₁ B₂) 2
  let r₀ := min (min r₁ r₂) (min r₃ r₄)
  have hη : 0 < η := lt_min hδ (lt_min hη₃ hη₄)
  have hr₀ : 0 < r₀ := lt_min (lt_min hr₁ hr₂) (lt_min hr₃ hr₄)
  have hη₃' : η ≤ η₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hη₄' : η ≤ η₄ := (min_le_right _ _).trans (min_le_right _ _)
  have hmid₁ : 4 * δ ≤ η₁ := by dsimp [δ]; linarith [min_le_left η₁ η₂]
  have hmid₂ : 4 * δ ≤ η₂ := by dsimp [δ]; linarith [min_le_right η₁ η₂]
  have heta (j : ℝ) (hj : 4 * δ ≤ j) : η + 2 * δ ≤ j := by
    have := min_le_left δ (min η₃ η₄)
    linarith
  have hB : 0 < B := (show (0 : ℝ) < 2 by norm_num).trans_le (le_max_right _ _)
  have hK : 0 < K := hK₁.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨δ,hδ,η,hη,min_le_left _ _,K,hK,B,hB,r₀,hr₀,fun a r om ha hr hrr hom s c hOrd hc => ?_⟩
  have hu : qd (g 0 0) (fun i => om i) = 1 := by
    have h := nrm_sq ((hg 0).2 0 I.zero_mem) om
    simpa [hom, radiusSq] using h.symm
  by_cases hstart : c ≤ δ
  · rw [ite_eq_left hstart]
    let liftGap (q : P n) := -min (heightAtScale I.ρ a r q.1) (heightAtScale I.ρ a r q.2)
    have lift (center : P n) {η' K' B' : ℝ}
        (W : CaseIQuantitativeAnchor (opAtScale (balancedOp (Dbal (κ 0) (g 0)) (b 0)) a r)
          (opAtScale (balancedOp (Dbal (κ 1) (g 1)) (b 1)) a r) center v η' K' B' liftGap)
        (hη' : η + 2 * δ ≤ η') (hK' : K' ≤ K) (hB' : B' ≤ B) :
        CaseIQuantitativeAnchor (opAtScale (balancedOp (Dbal (κ 0) (g 0)) (b 0)) a r)
          (opAtScale (balancedOp (Dbal (κ 1) (g 1)) (b 1)) a r) center v η K B
          (fun q => -δ - min (heightAtScale I.ρ a r q.1) (heightAtScale I.ρ a r q.2)) := by
      have hηle : η ≤ η' := hη'.trans' (le_add_of_nonneg_right (by positivity))
      let newGap (q : P n) := -δ - min (heightAtScale I.ρ a r q.1) (heightAtScale I.ρ a r q.2)
      have hGap (q : P n) (hq : η' < liftGap q) : η < newGap q := by
        dsimp only [liftGap,newGap] at hq ⊢
        linarith only [hq,hη',hδ]
      let anchor : CrossAnchor W.X center v η newGap :=
        { W.anchor with radius_gt := hηle.trans_lt W.anchor.radius_gt
                        tube_margin := fun q hq => hGap q (W.anchor.tube_margin q hq) }
      exact ⟨W.X,W.interpolation,W.interpolation_le.trans hK',anchor,
        W.bounded.trans (_root_.Metric.closedBall_subset_closedBall hB'),
        fun q hq => hηle.trans (W.separated q hq),W.C,W.compact,W.input,W.support_sub,
        fun q hq => hGap q (W.gap q hq)⟩
    cases s
    · obtain ⟨W⟩ := hS₁ a r om (ha.trans_le ((min_le_left _ _).trans (min_le_left _ _))) hr
        (hrr.trans_le ((min_le_left _ _).trans (min_le_left _ _))) hom
      exact ⟨lift _ W (heta _ hmid₁) ((le_max_left _ _).trans (le_max_left _ _))
        ((le_max_left _ _).trans (le_max_left _ _))⟩
    · obtain ⟨W⟩ := hS₂ a r om (ha.trans_le ((min_le_left _ _).trans (min_le_right _ _))) hr
        (hrr.trans_le ((min_le_left _ _).trans (min_le_right _ _))) hom
      exact ⟨lift _ W (heta _ hmid₂) ((le_max_right _ _).trans (le_max_left _ _))
        ((le_max_right _ _).trans (le_max_left _ _))⟩
  · rw [ite_eq_right hstart]
    have hc' : c ∈ Icc δ H := ⟨(lt_of_not_ge hstart).le,hc⟩
    cases s
    · obtain ⟨W⟩ := hP₁ a r c om (ha.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hr
        (hrr.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hc' hu hOrd
      exact ⟨W.relax hη₃' ((le_max_left _ _).trans (le_max_right _ _)) (le_max_right _ _)⟩
    · obtain ⟨W⟩ := hP₂ a r c om (ha.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hr
        (hrr.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hc' hu hOrd
      exact ⟨W.relax hη₄' ((le_max_right _ _).trans (le_max_right _ _)) (le_max_right _ _)⟩

#print axioms caseI_quantitative_probes

open C8 C8.MT in
/-- Normalize a physical pair about the endpoint of smaller height.
The normalized chord has unit length in the frozen metric. -/
theorem caseI_normalized_pair_shape (I : Interface n) {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) {p : P n} (hp : p ∈ offDiag) :
    let r := nrm G (p.1-p.2)
    let c := normalizedHeight I G p
    ∃ s : Bool, ∃ a om : E n, 0 < r ∧ ‖a‖ ≤ ‖p‖ ∧ nrm G om = 1 ∧
      I.ρ a = c * r ∧ 0 ≤ heightAtScale I.ρ a r om ∧
      pairAffine a r (if s then (0,om) else (om,0)) = p := by
  let r := nrm G (p.1-p.2)
  let c := normalizedHeight I G p
  have hr : 0 < r := nrm_pos hG (sub_ne_zero.mpr hp)
  have hcalc : r⁻¹ * r = 1 := inv_mul_cancel₀ hr.ne'
  have hn₁ : nrm G (r⁻¹ • (p.1-p.2)) = 1 := by
    rw [nrm_smul, abs_of_pos (inv_pos.mpr hr)]
    exact hcalc
  have hn₂ : nrm G (r⁻¹ • (p.2-p.1)) = 1 := by
    rw [show p.2-p.1 = -(p.1-p.2) by abel, smul_neg, nrm_neg]
    exact hn₁
  rcases le_total (I.ρ p.2) (I.ρ p.1) with h | h
  · refine ⟨false,p.2,r⁻¹ • (p.1-p.2),hr,norm_snd_le p,hn₁,?_,?_,?_⟩
    · unfold normalizedHeight
      rw [min_eq_right h, div_mul_cancel₀ _ hr.ne']
    · rw [heightAtScale, ite_eq_right hr.ne', GB.affine, smul_smul, mul_inv_cancel₀ hr.ne',
        one_smul, sub_add_cancel]
      exact div_nonneg (sub_nonneg.mpr h) hr.le
    · apply Prod.ext
      · change r • (r⁻¹ • (p.1-p.2)) + p.2 = p.1
        rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, sub_add_cancel]
      · change r • (0 : E n) + p.2 = p.2
        simp
  · refine ⟨true,p.1,r⁻¹ • (p.2-p.1),hr,norm_fst_le p,hn₂,?_,?_,?_⟩
    · unfold normalizedHeight
      rw [min_eq_left h, div_mul_cancel₀ _ hr.ne']
    · rw [heightAtScale, ite_eq_right hr.ne', GB.affine, smul_smul, mul_inv_cancel₀ hr.ne',
        one_smul, sub_add_cancel]
      exact div_nonneg (sub_nonneg.mpr h) hr.le
    · apply Prod.ext
      · change r • (0 : E n) + p.1 = p.1
        simp
      · change r • (r⁻¹ • (p.2-p.1)) + p.1 = p.2
        rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, sub_add_cancel]

open C8 in
/-- Local physical value mass below a given height. A bound is
chosen before choosing the point and its chord length. -/
def CaseILayerValueMass (I : Interface n) (G : Matrix (Fin n) (Fin n) ℝ)
    (D : Set (P n)) (F : P n → ℂ) (c η R M : ℝ) : Prop :=
  ∀ p ∈ offDiag, ‖p‖ < R → normalizedHeight I G p ≤ c →
    let r := C8.MT.nrm G (p.1-p.2)
    let q := _root_.Metric.ball p (η * r)
    closure q ⊆ D ∧ MemLp F 2 (volume.restrict q) ∧
      (eLpNorm F 2 (volume.restrict q)).toReal ≤ M * r ^ 2

#print axioms caseI_normalized_pair_shape

open C8 C8.MT in
set_option maxHeartbeats 3000000 in
/-- Uniform physical L² mass on balls of fixed relative radius, up to any
finite height. A single qualitative extension on a larger layer is used
at every crossing. -/
theorem caseI_uniform_layer_value (hn : 2 ≤ n) (I : Interface n)
    {g : Fin 2 → MetricField n} {κ : Fin 2 → E n → ℂ} {b : Fin 2 → E n → Fin n → ℂ}
    (hg : ∀ j, SmoothElliptic I.U (g j)) (heq : g 0 0 = g 1 0)
    (hκ : ∀ j, ContDiffOn ℝ ∞ (κ j) I.U) (hκ0 : ∀ j, ∀ x ∈ I.U, κ j x ≠ 0)
    (hb : ∀ j i, ContDiffOn ℝ ∞ (fun x => b j x i) I.U)
    (hdiv : ∀ j, ∀ x ∈ I.U, ∑ i, d1 (fun z => b j z i) i x = 0)
    {H src : P n → ℂ} {Q : Set (E n)} (hQ : IsCompact Q) (hQU : Q ⊆ I.U)
    {R₀ B₀ Bsrc A : ℝ} (hR₀ : 0 < R₀) (hB₀ : 0 ≤ B₀) (hBsrc : 0 ≤ Bsrc) (hA : 0 < A)
    (hBall : _root_.Metric.ball (0 : E n) R₀ ⊆ Q)
    (hH₀ : ∀ᵐ p ∂volume.restrict (I.X ∩ Q ×ˢ Q), ‖H p‖ ≤ B₀ * ‖p.1-p.2‖ ^ ((2 : ℝ)-n))
    (hs : L2LocOn (UU I.U) src)
    (hsrc : ∀ p : P n, p.1 ∈ Q → p.2 ∈ Q → p.1 ≠ p.2 → ‖src p‖ ≤ Bsrc * ‖p.1-p.2‖ ^ (-(n : ℝ))) :
    let L := fun j => balancedOp (Dbal (κ j) (g j)) (b j)
    (∀ φ, TestOn (UU I.U) φ → ∫ p, src p * inX (L 0).appT φ p = 0) →
    WeakSrc (L 0) (L 1) src I.X H →
    ∃ C > A, ∃ R ∈ Ioc (0 : ℝ) R₀, ∃ F : P n → ℂ,
      WeakSrc (L 0) (L 1) src (I.X ∪ layer I (g 0 0) R C) F ∧
      F =ᵐ[volume.restrict I.X] H ∧ ∃ η > 0, ∃ B ≥ (0 : ℝ), ∃ s ∈ Ioc (0 : ℝ) R,
        CaseILayerValueMass I (g 0 0) (I.X ∪ layer I (g 0 0) R C) F A η s B := by
  dsimp only []
  intro hsrcX hHW
  let G := g 0 0
  let L := fun j => balancedOp (Dbal (κ j) (g j)) (b j)
  have hG : G.PosDef := (hg 0).2 0 I.zero_mem
  have hL (j : Fin 2) : (L j).Admissible I.U := caseI_balanced_admissible (hg j) (hκ j) (hκ0 j) (hb j)
  let μ (j : Fin 2) (x : E n) : ℂ := κ j x * (Jg (g j) x : ℂ)
  have hpr (j : Fin 2) (x : E n) (_ : x ∈ I.U) : (L j).a x = μ j x • cplx (g j x)⁻¹ := by
    ext i k
    simp [L, balancedOp, Dbal, Dg, μ, cplx, Matrix.smul_apply, mul_assoc]
  obtain ⟨v, _, hv, _⟩ := normal_dual_direction hG I.regular
  obtain ⟨δ,hδ,η,hη,_,K,hK,B,hB,r₀,hr₀,hProbe⟩ :=
    caseI_quantitative_probes hn I hg heq hκ hκ0 hb hdiv hv A
  obtain ⟨k,hk,m,hm,hNorm⟩ := nrm_bounds hG
  obtain ⟨L₀,hL₀⟩ := Carleman.exists_upper_of_compact hQ
    (I.smooth.continuous_fderiv (by simp)).norm.continuousOn
  let Lip := max L₀ 0
  have hLip : 0 ≤ Lip := le_max_right _ _
  have hρ (x : E n) (hx : x ∈ _root_.Metric.ball (0 : E n) R₀)
      (y : E n) (hy : y ∈ _root_.Metric.ball (0 : E n) R₀) :
      |I.ρ x - I.ρ y| ≤ Lip * ‖x-y‖ := by
    have hh := (convex_ball (0 : E n) R₀).norm_image_sub_le_of_norm_fderiv_le (C := Lip)
      (fun z _ => I.smooth.differentiable (by simp) z)
      (fun z hz => (le_abs_self _).trans ((hL₀ z (hBall hz)).trans (le_max_left _ _))) hy hx
    simpa only [Real.norm_eq_abs] using hh
  let C := (A + Lip * B) * (k / η) + A + 1
  have hCA : A < C := by dsimp [C]; nlinarith [mul_nonneg (add_nonneg hA.le (mul_nonneg hLip hB.le)) (div_nonneg hk.le hη.le)]
  have hCL : A + Lip * B < C * (η/k) := by
    have hc : (k/η) * (η/k) = 1 := by field_simp
    calc
      _ < A + Lip * B + (A+1) * (η/k) := lt_add_of_pos_right _ (by positivity)
      _ = C * (η/k) := by
        unfold C
        calc
          _ = (A + Lip * B) * ((k/η)*(η/k)) + (A+1)*(η/k) := by rw [hc, mul_one]
          _ = _ := by ring
  obtain ⟨R,hR,F,hF,hFH⟩ := caseI_root_layer_extension hn I (hL 0) (hL 1) (hg 0) (hg 1) heq
    (hpr 0) (hpr 1) hs hsrcX hHW (hA.trans hCA) hR₀ (hBall.trans hQU)
  let D := I.X ∪ layer I G R C
  have hDo : IsOpen D := (interface_cross_open I).union (layer_open I G R C)
  have hRQU : _root_.Metric.ball (0 : E n) R ⊆ Q := (_root_.Metric.ball_subset_ball hR.2).trans hBall
  have hDU : D ⊆ UU I.U := union_subset (cross_sub_UU I) (layer_sub_UU I G (hRQU.trans hQU))
  let E₀ := I.X ∩ _root_.Metric.ball (0 : E n) R ×ˢ _root_.Metric.ball (0 : E n) R
  have hE : MeasurableSet E₀ := (interface_cross_open I).measurableSet.inter
    (_root_.Metric.isOpen_ball.prod _root_.Metric.isOpen_ball).measurableSet
  have hFE : ∀ᵐ p ∂volume.restrict E₀, ‖F p‖ ≤ B₀ * ‖p.1-p.2‖ ^ ((2 : ℝ)-n) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (inter_subset_left : E₀ ⊆ I.X) hFH,
      ae_restrict_of_ae_restrict_of_subset (inter_subset_inter_right _ (Set.prod_mono hRQU hRQU)) hH₀]
      with p he hh
    rwa [he]
  let T := _root_.Metric.closedBall (0 : P n) (k+B)
  have hT : IsCompact T := isCompact_closedBall _ _
  let Θ := 1 + 2 * m * B
  have hΘ : 0 < Θ := by dsimp [Θ]; positivity
  let τ := η * (η / k)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  let Pmax := 2 * m * (k+B)
  have hPmax : 0 < Pmax := by dsimp [Pmax]; positivity
  let Δ := η/Pmax
  have hΔ : 0 < Δ := div_pos hη hPmax
  obtain ⟨Bpart,hBpart,rPart,hrPart,hPart⟩ := caseI_cross_scaled_bound_with_particular
    (⟨0, by omega⟩ : Fin n) (hL 0) (hL 1) hQ hQU hs hsrcX hBsrc hsrc hT hη (by positivity : 0 < k+B+1)
  obtain ⟨Bcross,hBcross,Bobs,hBobs,hObs⟩ := caseI_input_mass hn hT hη hτ hB₀ hE hFE
  have hIter (t u : ℝ) (ht : t ≤ A) (htu : t ≤ u + Δ) (Rprev : ℝ) (hRprev : 0 < Rprev)
      (Bprev : ℝ) (hBprev : 0 ≤ Bprev) (hBefore : δ < t → CaseILayerValueMass I G D F u η Rprev Bprev) :
      ∃ s ∈ Ioc (0 : ℝ) R, CaseILayerValueMass I G D F t η s
        (K * (Bcross + Bobs * (Bprev * Pmax^2) + Bpart)) := by
    let s := min R (min (min r₀ rPart / (2*m+1)) (min R Rprev / Θ))
    have hs0 : 0 < s := lt_min hR.1
      (lt_min (div_pos (lt_min hr₀ hrPart) (by positivity)) (div_pos (lt_min hR.1 hRprev) hΘ))
    refine ⟨s,⟨hs0,min_le_left _ _⟩,fun p hp hps hpt => ?_⟩
    let r := nrm G (p.1-p.2)
    let c := normalizedHeight I G p
    obtain ⟨flip,a,om,hr,ha,hom,haρ,hOrd,hPair⟩ := caseI_normalized_pair_shape I hG hp
    let center : P n := if flip then (0,om) else (om,0)
    let P := pairAffine a r
    have hP : P center = p := hPair
    have hpNorm : ‖p.1-p.2‖ ≤ 2*‖p‖ :=
      (norm_sub_le p.1 p.2).trans (by linarith [norm_fst_le p,norm_snd_le p])
    have hrp : r ≤ 2*m*‖p‖ :=
      ((hNorm (p.1-p.2)).2.trans (mul_le_mul_of_nonneg_left hpNorm hm.le)).trans_eq (by ring)
    have hscale : (2*m+1) * ‖p‖ < min r₀ rPart := by
      have hh := hps.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      exact (lt_div_iff₀ (show 0 < 2*m+1 by positivity)).mp hh |>.trans_eq' (mul_comm _ _)
    have hra : ‖a‖ < r₀ := ha.trans_lt ((le_mul_of_one_le_left (norm_nonneg _) (by linarith)).trans_lt
      (hscale.trans_le (min_le_left _ _)))
    have hrr : r < min r₀ rPart := hrp.trans_lt ((mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans_lt hscale)
    have hθ : Θ * ‖p‖ < min R Rprev := by
      have hh := hps.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      exact (lt_div_iff₀ hΘ).mp hh |>.trans_eq' (mul_comm _ _)
    have hpNear : ‖p‖ + r * B < min R Rprev := by
      refine lt_of_le_of_lt ?_ hθ
      dsimp [Θ]
      nlinarith only [mul_le_mul_of_nonneg_right hrp hB.le]
    obtain ⟨W⟩ := hProbe a r om hra hr (hrr.trans_le (min_le_left _ _)) hom flip c hOrd
      (hpt.trans ht)
    have hcenter : ‖center‖ ≤ k := by
      have hh := (hNorm om).1
      rw [hom,mul_one] at hh
      cases flip <;> simpa [center, Prod.norm_def, max_comm, max_eq_left (norm_nonneg om)] using hh
    have hXT : closure W.X.Ω₁ ×ˢ closure W.X.Ω₂ ⊆ T := by
      intro q hq
      have hdq := _root_.Metric.mem_closedBall.mp (W.bounded hq)
      rw [dist_eq_norm] at hdq
      have hf := norm_sub_le (q-center) (-center)
      rw [show q-center-(-center) = q by abel, norm_neg] at hf
      rw [_root_.Metric.mem_closedBall,dist_zero_right]
      exact (hf.trans (add_le_add hdq hcenter)).trans_eq (add_comm _ _)
    have hLayer (q) (hq : q ∈ closure W.X.Ω₁ ×ˢ closure W.X.Ω₂) : P q ∈ layer I G R C := by
      have hgeom := caseI_physical_probe_geometry I (G := G) hB hη hk hLip (hA.trans hCA)
        (fun z => (hNorm z).1)
        (fun x hx y hy => hρ x ((_root_.Metric.ball_subset_ball hR.2) hx) y ((_root_.Metric.ball_subset_ball hR.2) hy))
        hCL (a := a) hr (p₀ := center)
      change ‖P center‖ + r * B < R → min (I.ρ (P center).1) (I.ρ (P center).2) ≤ A*r →
        ∀ z ∈ _root_.Metric.closedBall center B, η ≤ ‖z.1-z.2‖ → P z ∈ layer I G R C at hgeom
      rw [hP] at hgeom
      exact hgeom (hpNear.trans_le (min_le_left _ _))
        (by have h := (div_le_iff₀ hr).mp (show c ≤ A from hpt.trans ht); exact h)
        q (W.bounded hq) (W.separated q hq)
    have hQ₁ : GB.affine a r '' closure W.X.Ω₁ ⊆ Q := by
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨y,hy⟩ := W.X.conn₂.nonempty
      exact hRQU (hLayer (x,y) ⟨hx,subset_closure hy⟩).1.1.1
    have hQ₂ : GB.affine a r '' closure W.X.Ω₂ ⊆ Q := by
      rintro _ ⟨y,hy,rfl⟩
      obtain ⟨x,hx⟩ := W.X.conn₁.nonempty
      exact hRQU (hLayer (x,y) ⟨subset_closure hx,hy⟩).1.1.2
    have hQ₂b : W.X.Ω₂ ⊆ _root_.Metric.ball 0 (k+B+1) := by
      intro y hy
      obtain ⟨x,hx⟩ := W.X.conn₁.nonempty
      have htq := _root_.Metric.mem_closedBall.mp (hXT (a := ((x,y) : Thm21.P n)) ⟨subset_closure hx,subset_closure hy⟩)
      exact mem_ball_zero_iff.mpr ((norm_snd_le ((x,y) : Thm21.P n)).trans_lt
        ((by simpa only [dist_zero_right] using htq : ‖((x,y) : Thm21.P n)‖ ≤ k+B).trans_lt (lt_add_one _)))
    have hCD : P '' W.C ⊆ D := by rintro _ ⟨q,hq,rfl⟩; exact Or.inr (hLayer q (W.support_sub hq))
    have hOut : P '' W.X.output ⊆ D := by
      rintro _ ⟨q,hq,rfl⟩
      exact Or.inr (hLayer q ⟨subset_closure (W.X.oSub₁ hq.1),subset_closure (W.X.oSub₂ hq.2)⟩)
    have hInputLp : MemLp F 2 (volume.restrict (P '' W.X.input)) :=
      (hF.1 _ hCD (W.compact.image (pairAffine_smooth a r).continuous)).mono_measure
        (Measure.restrict_mono (image_mono W.input) le_rfl)
    have hObsBound := hObs (a := a) hr ((W.X.open₁.prod W.X.sOpen₂).union
        (W.X.sOpen₁.prod W.X.open₂)).measurableSet
      (W.input.trans (W.support_sub.trans hXT)) (fun q hq => W.separated q (W.support_sub (W.input hq)))
      hInputLp (B := Bprev * Pmax^2) (by positivity)
    have hObs' : (eLpNorm F 2 (volume.restrict (P '' W.X.input))).toReal ≤
        (Bcross+Bobs*(Bprev*Pmax^2))*r^2 := by
      apply hObsBound
      intro q hq hnot
      have hqC := W.input hq
      have hqR := W.support_sub hqC
      have hqL := hLayer q hqR
      have hqU : P q ∈ UU I.U := layer_sub_UU I G (hRQU.trans hQU) hqL
      have hqX : P q ∉ I.X := fun hh => hnot ⟨hh,hqL.1.1⟩
      have hqS := W.separated q hqR
      have hqne : q.1 ≠ q.2 := by
        intro he
        simpa [he] using hη.trans_le hqS
      have hqT := _root_.Metric.mem_closedBall.mp (hXT hqR)
      have hqN : ‖q‖ ≤ k+B := by simpa only [dist_zero_right] using hqT
      have hqNorm : ‖q.1-q.2‖ ≤ 2*(k+B) :=
        (norm_sub_le q.1 q.2).trans (by linarith [norm_fst_le q,norm_snd_le q])
      have hqP : nrm G (q.1-q.2) ≤ Pmax :=
        ((hNorm (q.1-q.2)).2.trans (mul_le_mul_of_nonneg_left hqNorm hm.le)).trans_eq (by dsimp [Pmax]; ring)
      have hcδ : δ < c := by
        by_contra! hneg
        have hh := W.gap q hqC
        rw [ite_eq_left hneg] at hh
        have hh' : min (heightAtScale I.ρ a r q.1) (heightAtScale I.ρ a r q.2) < -δ := by
          linarith only [hh,hη]
        obtain h₁ | h₂ := min_lt_iff.mp hh'
        · rw [heightAtScale, ite_eq_right hr.ne', div_lt_iff₀ hr,haρ] at h₁
          have hρ₁ : I.ρ (P q).1 < 0 := by
            change I.ρ (GB.affine a r q.1) < 0
            nlinarith only [h₁,mul_le_mul_of_nonneg_right hneg hr.le]
          exact hqX ⟨Or.inl ⟨⟨hqU.1.1,hρ₁⟩,hqU.1.2⟩,hqU.2⟩
        · rw [heightAtScale, ite_eq_right hr.ne', div_lt_iff₀ hr,haρ] at h₂
          have hρ₂ : I.ρ (P q).2 < 0 := by
            change I.ρ (GB.affine a r q.2) < 0
            nlinarith only [h₂,mul_le_mul_of_nonneg_right hneg hr.le]
          exact hqX ⟨Or.inr ⟨hqU.1.1,⟨hqU.1.2,hρ₂⟩⟩,hqU.2⟩
      have hh := W.gap q hqC
      rw [ite_eq_right (not_le.mpr hcδ)] at hh
      have hdrop := caseI_positive_height_drop I hG hr hη hPmax haρ hqne hqP flip hh
      have hPrevHeight : normalizedHeight I G (P q) ≤ u :=
        hdrop.le.trans (by dsimp [Δ] at htu; linarith [hpt])
      have hPrevNear : ‖P q‖ < Rprev := by
        have hdq := _root_.Metric.mem_closedBall.mp (W.bounded hqR)
        have heq := C8.pairAffine_dist a hr q center
        change dist (P q) (P center) = r * dist q center at heq
        rw [hP] at heq
        have hd := heq.trans_le (mul_le_mul_of_nonneg_left hdq hr.le)
        have ht := norm_sub_le (P q - p) (-p)
        rw [show P q-p-(-p) = P q by abel,norm_neg,← dist_eq_norm] at ht
        exact (ht.trans (add_le_add_left hd _)).trans_lt ((by simpa [add_comm] using hpNear :
          r * B + ‖p‖ < min R Rprev).trans_le (min_le_right _ _))
      obtain ⟨_,hLp,hMass⟩ := hBefore (hcδ.trans_le hpt) (P q) hqU.2 hPrevNear hPrevHeight
      have hphys : nrm G ((P q).1-(P q).2) = r * nrm G (q.1-q.2) := by
        rw [pairAffine_diff,nrm_smul, abs_of_pos hr]
      have hrel : r * τ ≤ η * nrm G ((P q).1-(P q).2) := by
        have hkq : η / k ≤ nrm G (q.1-q.2) :=
          (div_le_iff₀ hk).mpr (by simpa only [mul_comm] using hqS.trans (hNorm _).1)
        rw [hphys]
        dsimp [τ]
        nlinarith only [mul_le_mul_of_nonneg_left hkq (show 0 ≤ r * η by positivity)]
      have hm' : nrm G ((P q).1-(P q).2) ≤ r * Pmax := by
        rw [hphys]
        exact mul_le_mul_of_nonneg_left hqP hr.le
      have hn' : 0 ≤ nrm G ((P q).1-(P q).2) := Real.sqrt_nonneg _
      have hsmall : _root_.Metric.ball (P q) (r*τ) ⊆
          _root_.Metric.ball (P q) (η*nrm G ((P q).1-(P q).2)) := _root_.Metric.ball_subset_ball hrel
      refine ⟨hLp.mono_measure (Measure.restrict_mono hsmall le_rfl), ?_⟩
      change (eLpNorm F 2 (volume.restrict (_root_.Metric.ball (P q) (r*τ)))).toReal ≤
        (Bprev * Pmax^2) * r^2
      have hPow : Bprev * nrm G ((P q).1-(P q).2)^2 ≤ Bprev * (r * Pmax)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn' hm' 2) hBprev
      calc
        _ ≤ (eLpNorm F 2 (volume.restrict (_root_.Metric.ball (P q) (η * nrm G ((P q).1-(P q).2))))).toReal :=
          caseI_toReal_eLpNorm_mono hsmall hLp
        _ ≤ Bprev * nrm G ((P q).1-(P q).2)^2 := hMass
        _ ≤ Bprev * (r * Pmax)^2 := hPow
        _ = _ := by ring
    have haR : a ∈ _root_.Metric.ball (0 : E n) R :=
      mem_ball_zero_iff.mpr ((ha.trans (le_add_of_nonneg_right (show 0 ≤ r*B from by positivity))).trans_lt
        (hpNear.trans_le (min_le_left _ _)))
    have hBound := hPart W.X hη W.anchor a (hRQU haR) r
      ⟨hr,hrr.trans_le (min_le_right _ _)⟩ hQ₁ hQ₂ hQ₂b hXT W.separated W.interpolation
      W.compact W.input hDo hDU hCD hOut hF
    change (eLpNorm F 2 (volume.restrict (_root_.Metric.ball (P center) (r*η)))).toReal ≤
      W.interpolation.const * ((eLpNorm F 2 (volume.restrict (P '' W.X.input))).toReal + Bpart*r^2) at hBound
    rw [hP] at hBound
    have hBsub : closure (_root_.Metric.ball center η) ⊆ W.X.output :=
      _root_.Metric.closure_ball_subset_closedBall.trans
        ((_root_.Metric.closedBall_subset_ball W.anchor.radius_gt).trans W.anchor.radius_covers)
    have hComp : IsCompact (P '' closure (_root_.Metric.ball center η)) :=
      ((isCompact_closedBall center η).of_isClosed_subset isClosed_closure
        _root_.Metric.closure_ball_subset_closedBall).image (pairAffine_smooth a r).continuous
    have hmassLp : MemLp F 2 (volume.restrict (_root_.Metric.ball p (η*r))) := by
      rw [mul_comm η, ← hP, ← pairAffine_ball_image a hr]
      exact (hF.1 _ ((image_mono hBsub).trans hOut) hComp).mono_measure
        (Measure.restrict_mono (image_mono subset_closure) le_rfl)
    have hClosure : closure (_root_.Metric.ball p (η*r)) ⊆ D := by
      let e : Thm21.P n ≃ₜ Thm21.P n :=
        (Homeomorph.smul (isUnit_iff_ne_zero.mpr hr.ne').unit).trans (Homeomorph.addRight (a,a))
      have hImg : e '' _root_.Metric.ball center η = _root_.Metric.ball p (η*r) := by
        change P '' _root_.Metric.ball center η = _
        rw [pairAffine_ball_image a hr]
        change _root_.Metric.ball (P center) (r*η) = _
        rw [hP, mul_comm]
      rw [← hImg, ← e.image_closure]
      exact (image_mono hBsub).trans hOut
    refine ⟨hClosure,hmassLp, ?_⟩
    rw [mul_comm η]
    calc
      _ ≤ W.interpolation.const * ((eLpNorm F 2 (volume.restrict (P '' W.X.input))).toReal +
          Bpart * r^2) := hBound
      _ ≤ K * ((Bcross + Bobs*(Bprev*Pmax^2))*r^2 + Bpart*r^2) :=
        mul_le_mul W.interpolation_le (add_le_add hObs' le_rfl)
          (add_nonneg ENNReal.toReal_nonneg (mul_nonneg hBpart (sq_nonneg r))) hK.le
      _ = _ := by
        change _ = K * (Bcross + Bobs*(Bprev*Pmax^2) + Bpart) * r^2
        ring
  let mass (j : ℕ) := min A (δ + j * Δ)
  have hclaim (j : ℕ) : ∃ B ≥ (0 : ℝ), ∃ s ∈ Ioc (0 : ℝ) R, CaseILayerValueMass I G D F (mass j) η s B := by
    induction j with
    | zero =>
      obtain ⟨s,hs,hB⟩ := hIter (mass 0) (mass 0) (min_le_left _ _)
        (le_add_of_nonneg_right hΔ.le) R hR.1 0 le_rfl
        (fun hh => False.elim (not_lt_of_ge (by simpa [mass] using min_le_right A δ) hh))
      exact ⟨_, by positivity, s, hs, hB⟩
    | succ j ih =>
      obtain ⟨B,hB,s,hs,hprev⟩ := ih
      have hStep : mass (j+1) ≤ mass j + Δ := by
        dsimp [mass]
        rw [show δ + ((j+1 : ℕ) : ℝ)*Δ = δ + j*Δ + Δ by push_cast; ring]
        by_cases hcap : A ≤ δ + j*Δ
        · rw [min_eq_left hcap]
          exact (min_le_left _ _).trans (le_add_of_nonneg_right hΔ.le)
        · rw [min_eq_right (le_of_not_ge hcap)]
          exact min_le_right _ _
      obtain ⟨s',hs',hnew⟩ := hIter (mass (j+1)) (mass j) (min_le_left _ _)
        hStep s hs.1 B hB (fun _ => hprev)
      exact ⟨_, by positivity, s', hs', hnew⟩
  obtain ⟨j,hj⟩ := exists_nat_gt ((A-δ)/Δ)
  have hj' : mass j = A := by
    have h := (div_lt_iff₀ hΔ).mp hj
    exact min_eq_left (by linarith)
  obtain ⟨Bv,hBv,s,hs,hvMass⟩ := hclaim j
  exact ⟨C,hCA,R,hR,F,hF,hFH,η,hη,Bv,hBv,s,hs,hj' ▸ hvMass⟩

#print axioms caseI_uniform_layer_value

private theorem caseI_eLpNorm_measurePreserving {X Y F : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup F]
    {μ : Measure X} {ν : Measure Y} {e : X → Y} (h : MeasurePreserving e μ ν)
    {f : Y → F} (hf : AEStronglyMeasurable f ν) :
    eLpNorm (f ∘ e) 2 μ = eLpNorm f 2 ν := by
  have hh : AEStronglyMeasurable f (Measure.map e μ) := by rw [h.map_eq]; exact hf
  rw [← eLpNorm_map_measure hh h.measurable.aemeasurable, h.map_eq]

open LocalCalderon.Thm21.ENodeE1Reg in
set_option maxHeartbeats 2000000 in
/-- Local gradient mass for a fixed product operator, written back in the
original product coordinates. -/
theorem caseI_product_gradient_window
    {S : Op (n+n)} {U : Opens (E (n+n))} (hS : S.Admissible U)
    {g : MetricField (n+n)} (hg : SmoothElliptic U g) (h0 : (0 : E (n+n)) ∈ U)
    (ha : ∀ x ∈ U, S.a x = cplx (g x)⁻¹) (hc : ∀ x ∈ U, S.c x = 0)
    {D : Set (P n)} (hDo : IsOpen D) (hDU : (pe n).symm ⁻¹' D ⊆ U)
    {F f : P n → ℂ} (hf : L2LocOn D f)
    (hW : VeryWeakSol S ((pe n).symm ⁻¹' D) (F ∘ (pe n).symm) (f ∘ (pe n).symm)) :
    ∃ DF : P n → P n →L[ℝ] ℂ,
      TauCeti.HasWeakFDerivOn volume (⟨D,hDo⟩ : Opens (P n)) F DF ∧
      ∃ σ > 0, ∃ C ≥ (0 : ℝ), ∃ R > 0, ∀ p : P n, ‖p‖ < R → ∀ ρ ∈ Ioo 0 R,
        closure (_root_.Metric.ball p ρ) ⊆ D →
        MemLp DF 2 (volume.restrict (_root_.Metric.ball p (σ*ρ))) ∧
        ρ * (eLpNorm DF 2 (volume.restrict (_root_.Metric.ball p (σ*ρ)))).toReal ≤
          C * ((eLpNorm F 2 (volume.restrict (_root_.Metric.ball p ρ))).toReal +
            ρ ^ 2 * (eLpNorm f 2 (volume.restrict (_root_.Metric.ball p ρ))).toReal) := by
  let D' : Opens (E (n+n)) := ⟨(pe n).symm ⁻¹' D,hDo.preimage (pe n).symm.continuous⟩
  have hS' : S.Admissible D' := Inhom.admissible_subset hS hDU
  obtain ⟨Du,D2u,hH2,_⟩ := interiorH2 (n+n) S D' hS' _ _ (ENodeE1Product.transport_l2 hf) hW
  let DF (p : P n) := precP n (Du (pe n p))
  have hDcomp : (F ∘ (pe n).symm) ∘ pe n = F := by funext p; simp
  have hDmap : MapsTo (pe n) D D' := fun x hx => by simpa [D'] using hx
  have hDF := TauCeti.HasWeakFDerivOn.comp_continuousLinearEquiv (μ := (volume : Measure (P n)))
    (U := ⟨D,hDo⟩) hH2.1.2.2 (pe n) pe_measurePreserving hDmap
  rw [hDcomp] at hDF
  obtain ⟨C,hC,R,hR,hGrad⟩ := caseI_gradient_physical hS hg h0 ha hc
  let A := max ‖(pe n : P n →L[ℝ] E (n+n))‖ 1
  let B := max ‖((pe n).symm : E (n+n) →L[ℝ] P n)‖ 1
  have hA1 : 1 ≤ A := le_max_right _ _
  have hB1 : 1 ≤ B := le_max_right _ _
  have hA : 0 < A := zero_lt_one.trans_le hA1
  have hB : 0 < B := zero_lt_one.trans_le hB1
  let σ := (4 * A * B)⁻¹
  have hσ : 0 < σ := by dsimp [σ]; positivity
  let R' := min R (R/A)
  have hR' : 0 < R' := lt_min hR (div_pos hR hA)
  refine ⟨DF,hDF,σ,hσ,A*(2*B)*C,by positivity,R',hR', ?_⟩
  intro p hp ρ hρ hBall
  let p' := pe n p
  let ρ' := ρ / (2*B)
  let W : Opens (E (n+n)) := ⟨_root_.Metric.ball p' ρ',_root_.Metric.isOpen_ball⟩
  let K := _root_.Metric.closedBall p' (ρ'/2)
  let K₀ := _root_.Metric.ball p ρ
  let K₁ := _root_.Metric.ball p (σ*ρ)
  have hp' : ‖p'‖ < R := ((pe n : P n →L[ℝ] E (n+n)).le_opNorm p).trans_lt
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans_lt
      (by have h := (lt_div_iff₀ hA).mp (hp.trans_le (min_le_right _ _)); simpa only [mul_comm] using h))
  have hρ'₀ : 0 < ρ' := div_pos hρ.1 (by positivity)
  have hρ'ρ : ρ' ≤ ρ := div_le_self hρ.1.le (by linarith)
  have hρ' : ρ' ∈ Ioo 0 R := ⟨hρ'₀,hρ'ρ.trans_lt (hρ.2.trans_le (min_le_left _ _))⟩
  have hW' : (pe n).symm '' closure (W : Set (E (n+n))) ⊆ K₀ := by
    rintro _ ⟨z,hz,rfl⟩
    have hz' := _root_.Metric.mem_closedBall.mp (_root_.Metric.closure_ball_subset_closedBall hz)
    have h := ((pe n).symm : E (n+n) →L[ℝ] P n).le_opNorm (z-p')
    have hEq : (pe n).symm z - p = (pe n).symm (z-p') := by simp [p']
    rw [_root_.Metric.mem_ball,dist_eq_norm,hEq]
    have he : B * ρ' = ρ/2 := by dsimp [ρ']; field_simp
    refine h.trans_lt ?_
    rw [dist_eq_norm] at hz'
    exact ((mul_le_mul (le_max_left _ _) hz' (norm_nonneg _) hB.le).trans_eq he).trans_lt (half_lt_self hρ.1)
  have hKW : K ⊆ W := _root_.Metric.closedBall_subset_ball (half_lt_self hρ'₀)
  have hWsub : closure (W : Set (E (n+n))) ⊆ D' := fun x hx =>
    hBall (subset_closure (hW' (mem_image_of_mem _ hx)))
  have hWD : W ≤ D' := subset_closure.trans hWsub
  have hWU : (W : Set (E (n+n))) ⊆ U := hWD.trans hDU
  have hCrossW : H2Loc W (F ∘ (pe n).symm) Du D2u :=
    ⟨⟨fun Z hZ => hH2.1.1 Z (hZ.trans hWD), fun Z hZ => hH2.1.2.1 Z (hZ.trans hWD), hH2.1.2.2.mono hWD⟩,
      fun Z hZ => hH2.2.1 Z (hZ.trans hWD), hH2.2.2.mono hWD⟩
  have hWweak : VeryWeakSol S W (F ∘ (pe n).symm) (f ∘ (pe n).symm) :=
    ⟨fun Z hZ => hW.1 Z (hZ.trans hWD), fun φ hφ hφc hφs => hW.2 φ hφ hφc (hφs.trans hWD)⟩
  have hWc : IsCompact (closure (W : Set (E (n+n)))) :=
    (isCompact_closedBall p' ρ').of_isClosed_subset isClosed_closure _root_.Metric.closure_ball_subset_closedBall
  have hWmem₁ := (hH2.1.1 _ hWsub hWc).mono_measure
    (Measure.restrict_mono (show (W : Set (E (n+n))) ⊆ closure (W : Set (E (n+n))) from subset_closure) le_rfl)
  have hWmem₂ := ((ENodeE1Product.transport_l2 hf) _ hWsub hWc).mono_measure
    (Measure.restrict_mono (show (W : Set (E (n+n))) ⊆ closure (W : Set (E (n+n))) from subset_closure) le_rfl)
  have hGrad' := hGrad p' hp' ρ' hρ' (F ∘ (pe n).symm) (f ∘ (pe n).symm) Du D2u hWU hWweak hCrossW hWmem₁ hWmem₂
  have hK₁ : pe n '' K₁ ⊆ K := by
    rintro _ ⟨q,hq,rfl⟩
    have hq' := _root_.Metric.mem_ball.mp hq
    have hpq : dist (pe n q) p' ≤ A * dist q p := by
      rw [dist_eq_norm,dist_eq_norm,show pe n q - p' = pe n (q-p) by simp [p']]
      exact ((pe n : P n →L[ℝ] E (n+n)).le_opNorm (q-p)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    have he : A * (σ*ρ) = ρ'/2 := by dsimp [σ,ρ']; field_simp <;> ring
    exact _root_.Metric.mem_closedBall.mpr
      ((hpq.trans_lt (mul_lt_mul_of_pos_left hq' hA)).le.trans_eq he)
  have hKmem : MemLp Du 2 (volume.restrict K) :=
    hH2.1.2.1 _ (hKW.trans hWD) (isCompact_closedBall _ _)
  have hPe (T : Set (P n)) :
      MeasurePreserving (pe n) (volume.restrict T) (volume.restrict (pe n '' T)) := by
    have h := (pe_measurePreserving (n := n)).restrict_preimage_emb
      (pe n).toHomeomorph.measurableEmbedding (pe n '' T)
    rwa [(pe n).injective.preimage_image] at h
  have hQe (T : Set (E (n+n))) :
      MeasurePreserving (pe n).symm (volume.restrict T) (volume.restrict ((pe n).symm '' T)) := by
    have h := (pe_symm_measurePreserving (n := n)).restrict_preimage_emb
      (pe n).symm.toHomeomorph.measurableEmbedding ((pe n).symm '' T)
    rwa [(pe n).symm.injective.preimage_image] at h
  have hMemP := ((hKmem.mono_measure (Measure.restrict_mono hK₁ le_rfl)).comp_measurePreserving (hPe K₁))
  have hDFmem : MemLp DF 2 (volume.restrict K₁) := memLp_clm (precP n) hMemP
  have hDFnorm : (eLpNorm DF 2 (volume.restrict K₁)).toReal ≤
      A * (eLpNorm Du 2 (volume.restrict K)).toReal := by
    have hPt : ∀ᵐ q ∂volume.restrict K₁, ‖DF q‖ ≤ A * ‖Du (pe n q)‖ :=
      Eventually.of_forall fun q => by
        change ‖(Du (pe n q)).comp (pe n : P n →L[ℝ] E (n+n))‖ ≤ _
        exact ((Du (pe n q)).opNorm_comp_le _).trans (by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hDFmem.aestronglyMeasurable hPt 2
    have hMemImg := hKmem.mono_measure (Measure.restrict_mono hK₁ le_rfl)
    have hm := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMemP.eLpNorm_ne_top) h
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA.le,
      caseI_eLpNorm_measurePreserving (hPe K₁) hMemImg.aestronglyMeasurable] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left (caseI_toReal_eLpNorm_mono hK₁ hKmem) hA.le)
  have hFLoc : L2LocOn D F := by
    intro T hTD hT
    have hImg : pe n '' T ⊆ D' := image_subset_iff.mpr (fun x hx => hDmap (hTD hx))
    have h := (hW.1 _ hImg (hT.image (pe n).continuous)).comp_measurePreserving (hPe T)
    exact h.ae_eq (Eventually.of_forall fun q => by simp)
  have hFin₁ := (hFLoc _ hBall ((isCompact_closedBall p ρ).of_isClosed_subset isClosed_closure
    _root_.Metric.closure_ball_subset_closedBall)).mono_measure
    (Measure.restrict_mono (show K₀ ⊆ closure K₀ from subset_closure) le_rfl)
  have hBounds (u : P n → ℂ) (hU : MemLp u 2 (volume.restrict K₀)) :
      (eLpNorm (u ∘ (pe n).symm) 2 (volume.restrict W)).toReal ≤
        (eLpNorm u 2 (volume.restrict K₀)).toReal := by
    have hSub : (pe n).symm '' (W : Set (E (n+n))) ⊆ K₀ :=
      (image_mono subset_closure).trans hW'
    rw [caseI_eLpNorm_measurePreserving (hQe W) (hU.mono_measure (Measure.restrict_mono hSub le_rfl)).aestronglyMeasurable]
    exact caseI_toReal_eLpNorm_mono hSub hU
  have hFin₂ := (hf _ hBall ((isCompact_closedBall p ρ).of_isClosed_subset isClosed_closure
    _root_.Metric.closure_ball_subset_closedBall)).mono_measure
    (Measure.restrict_mono (show K₀ ⊆ closure K₀ from subset_closure) le_rfl)
  have hFinal := hGrad'.trans (mul_le_mul_of_nonneg_left
    (add_le_add (hBounds F hFin₁) (mul_le_mul (pow_le_pow_left₀ hρ'₀.le hρ'ρ 2) (hBounds f hFin₂)
      ENNReal.toReal_nonneg (by positivity))) hC)
  refine ⟨hDFmem,?_⟩
  calc
    _ ≤ ρ * (A * (eLpNorm Du 2 (volume.restrict K)).toReal) :=
      mul_le_mul_of_nonneg_left hDFnorm hρ.1.le
    _ = A*(2*B) * (ρ' * (eLpNorm Du 2 (volume.restrict K)).toReal) := by
      dsimp [ρ']; field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left hFinal (by positivity)).trans_eq (by ring)

#print axioms caseI_product_gradient_window

open C8 C8.MT LocalCalderon.Thm21.ENodeE1Reg in
set_option maxHeartbeats 2500000 in
/-- Upgrade the physical value masses to value and first-jet masses on
smaller balls of fixed relative radius. -/
theorem caseI_uniform_layer_jet (I : Interface n)
    {g : Fin 2 → MetricField n} {κ : Fin 2 → E n → ℂ} {b : Fin 2 → E n → Fin n → ℂ}
    (hg : ∀ j, SmoothElliptic I.U (g j))
    (hκ : ∀ j, ContDiffOn ℝ ∞ (κ j) I.U) (hκ0 : ∀ j, ∀ x ∈ I.U, κ j x ≠ 0)
    (hb : ∀ j i, ContDiffOn ℝ ∞ (fun x => b j x i) I.U)
    (hdiv : ∀ j, ∀ x ∈ I.U, ∑ i, d1 (fun z => b j z i) i x = 0)
    {D : Set (P n)} (hDo : IsOpen D) (hDU : D ⊆ UU I.U)
    {Q : Set (E n)} (hQ : IsCompact Q) (hQU : Q ⊆ I.U)
    {R₀ Msrc : ℝ} (hR₀ : 0 < R₀) (hBall : _root_.Metric.ball (0 : E n) R₀ ⊆ Q)
    (hMsrc : 0 ≤ Msrc) {src F : P n → ℂ} (hs : L2LocOn (UU I.U) src)
    (hsrc : ∀ p : P n, p.1 ∈ Q → p.2 ∈ Q → p.1 ≠ p.2 →
      ‖src p‖ ≤ Msrc * ‖p.1-p.2‖ ^ (-(n : ℝ)))
    {A η R M : ℝ} (hη : 0 < η) (hR : 0 < R) (hM : 0 ≤ M)
    (hValue : CaseILayerValueMass I (g 0 0) D F A η R M) :
    let L := fun j => balancedOp (Dbal (κ j) (g j)) (b j)
    WeakSrc (L 0) (L 1) src D F →
      ∃ DF : P n → P n →L[ℝ] ℂ, TauCeti.HasWeakFDerivOn volume (⟨D,hDo⟩ : Opens (P n)) F DF ∧
      ∃ τ > 0, ∃ B ≥ (0 : ℝ), ∃ s > 0,
      ∀ p ∈ offDiag, ‖p‖ < s → normalizedHeight I (g 0 0) p ≤ A →
        let d := nrm (g 0 0) (p.1-p.2)
        let U := _root_.Metric.ball p (τ*d)
        MemLp F 2 (volume.restrict U) ∧ MemLp DF 2 (volume.restrict U) ∧
        (eLpNorm F 2 (volume.restrict U)).toReal ≤ B*d^2 ∧
        (eLpNorm DF 2 (volume.restrict U)).toReal ≤ B*d := by
  dsimp only []
  intro hF
  let L := fun j => balancedOp (Dbal (κ j) (g j)) (b j)
  let μ (j : Fin 2) (x : E n) : ℂ := κ j x * (Jg (g j) x : ℂ)
  have hL (j : Fin 2) : (L j).Admissible I.U := caseI_balanced_admissible (hg j) (hκ j) (hκ0 j) (hb j)
  have hμ (j : Fin 2) : ContDiffOn ℝ ∞ (μ j) I.U :=
    (hκ j).mul (Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_Jg (hg j)))
  have hμ0 (j : Fin 2) (x : E n) (hx : x ∈ I.U) : μ j x ≠ 0 :=
    mul_ne_zero (hκ0 j x hx)
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ((hg j).2 x hx).det_pos).ne')
  have hpr (j : Fin 2) (x : E n) (_ : x ∈ I.U) : (L j).a x = μ j x • cplx (g j x)⁻¹ := by
    ext i k
    simp [L, balancedOp, Dbal, Dg, μ, cplx, Matrix.smul_apply, mul_assoc]
  let m (j : Fin 2) := fun x => (g j x)⁻¹
  have hm (j : Fin 2) : SmoothElliptic I.U (m j) :=
    ⟨fun i k => Global.GP.contDiffOn_inv_entry (hg j) i k, fun x hx => ((hg j).2 x hx).inv⟩
  let N₁ := Nrm (μ 0) (L 0)
  let N₂ := Nrm (μ 1) (Lt (L 1))
  have hN₁ (x) (hx : x ∈ I.U) : N₁.a x = cplx (m 0 x) := PG.nrm_a (hpr 0) (hμ0 0) x hx
  have hN₂ (x) (hx : x ∈ I.U) : N₂.a x = cplx (m 1 x) :=
    PG.nrm_a (L := Lt (L 1)) (hpr 1) (hμ0 1) x hx
  have hAdm₁ : N₁.Admissible I.U := PG.nrm_admissible (hL 0) (hμ 0) (hμ0 0)
  have hAdm₂ : N₂.Admissible I.U := PG.nrm_admissible (Lt_admissible I.U.isOpen (hL 1)) (hμ 1) (hμ0 1)
  let S := SumOp N₁ N₂
  let U : Opens (E (n+n)) := ⟨(pe n).symm ⁻¹' ((I.U : Set (E n)) ×ˢ I.U),
    (I.U.isOpen.prod I.U.isOpen).preimage (pe n).symm.continuous⟩
  have hU₁ : ∀ w ∈ U, proj1 w ∈ I.U := fun w hw => hw.1
  have hU₂ : ∀ w ∈ U, proj2 w ∈ I.U := fun w hw => hw.2
  obtain ⟨mS,hmS,hSa⟩ := SumOp_elliptic N₁ N₂ (m 0) (m 1) hU₁ hU₂ (hm 0) (hm 1) hN₁ hN₂
  obtain ⟨hAs,hBs,hCs⟩ := SumOp_smooth N₁ N₂ hU₁ hU₂ hAdm₁.1 hAdm₁.2.1 hAdm₁.2.2.1
    hAdm₂.1 hAdm₂.2.1 hAdm₂.2.2.1
  have hS : S.Admissible U :=
    ⟨hAs,hBs,hCs,fun _ => 1,mS,contDiffOn_const,fun _ _ => one_ne_zero,hmS,
      fun w hw => by rw [one_smul]; exact hSa w hw⟩
  let gS : MetricField (n+n) := fun w => (mS w)⁻¹
  have hgS : SmoothElliptic U gS :=
    ⟨fun i k => Global.GP.contDiffOn_inv_entry hmS i k, fun w hw => (hmS.2 w hw).inv⟩
  have hSa' (w) (hw : w ∈ U) : S.a w = cplx (gS w)⁻¹ := by
    change S.a w = cplx ((mS w)⁻¹)⁻¹
    rw [Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hmS.2 w hw).det_pos.ne')]
    exact hSa w hw
  have hSc (w) (hw : w ∈ U) : S.c w = 0 := by
    have hLt : (Lt (L 1)).c (proj2 w) = 0 :=
      (caseI_balanced_transpose_coeff (caseI_tensor_smooth (hg 1) (hκ 1))
        (fun _ hx => caseI_tensor_symm (hg 1) (κ 1) hx) (hb 1) (hdiv 1) (hU₂ w hw)).2
    change (μ 0 (proj1 w))⁻¹ * 0 + (μ 1 (proj2 w))⁻¹ * (Lt (L 1)).c (proj2 w) = 0
    simp [hLt]
  have hD' : (pe n).symm ⁻¹' D ⊆ U := fun _ hw => (hDU hw).1
  have hDU' : D ⊆ (I.U : Set (E n)) ×ˢ I.U := fun _ hw => (hDU hw).1
  have hu0 : (0 : E (n+n)) ∈ U := by
    change (pe n).symm 0 ∈ (I.U : Set (E n)) ×ˢ I.U
    simp [I.zero_mem]
  let f : P n → ℂ := fun p => src p * (μ 1 p.2)⁻¹
  have hfD : L2LocOn D f := by
    intro T hTD hT
    have hsrcT := hs T (hTD.trans hDU) hT
    have hcont : ContinuousOn (fun p : P n => (μ 1 p.2)⁻¹) T :=
      ((hμ 1).inv (hμ0 1)).continuousOn.comp continuous_snd.continuousOn
        (fun p hp => (hDU' (hTD hp)).2)
    obtain ⟨B,hB⟩ := hT.exists_bound_of_continuousOn hcont
    apply MemLp.of_le_mul (c := max B 0) hsrcT
      (hsrcT.aestronglyMeasurable.mul (hcont.aestronglyMeasurable hT.isClosed.measurableSet))
    filter_upwards [ae_restrict_mem hT.isClosed.measurableSet] with p hp
    change ‖src p * (μ 1 p.2)⁻¹‖ ≤ _
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hB p hp).trans (le_max_left _ _)) (norm_nonneg _)
  obtain ⟨_,_,hEq⟩ := sum_veryWeak_with_coefficients (hL 0) (hL 1) (hμ 0) (hμ0 0) (hμ 1) (hμ0 1)
    (hm 0) (hm 1) hN₁ hN₂ hDo hDU' hF.1 (fun T hT hTc => hs T (hT.trans hDU) hTc) hF.2
  have hEq' : VeryWeakSol S ((pe n).symm ⁻¹' D) (F ∘ (pe n).symm) (f ∘ (pe n).symm) := hEq
  obtain ⟨DF,hDF,σ,hσ,C,hC,Rgrad,hRgrad,hGrad⟩ :=
    caseI_product_gradient_window hS hgS hu0 hSa' hSc hDo hD' hfD hEq'
  have hG := (hg 0).2 0 I.zero_mem
  obtain ⟨k,hk,m₀,hm₀,hNorm⟩ := nrm_bounds hG
  obtain ⟨Kμ,hKμ⟩ := hQ.exists_bound_of_continuousOn (((hμ 1).inv (hμ0 1)).continuousOn.mono hQU)
  let β := min η (min (1/(4*m₀)) 1)
  have hβ : 0 < β := lt_min hη (lt_min (by positivity) one_pos)
  have hβη : β ≤ η := min_le_left _ _
  have hβ₁ : β ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  let T := _root_.Metric.closedBall (0 : P n) (k+1)
  let ε := 1/(2*m₀)
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨Csrc,hCsrc,hSrc⟩ := caseI_source_mass_atScale (isCompact_closedBall (0 : P n) (k+1)) hε hMsrc
  let B := max M (C*(M+β^2*(max Kμ 0*Csrc))/β)
  have hB : 0 ≤ B := hM.trans (le_max_left _ _)
  let τ := min β (σ*β)
  have hτ : 0 < τ := lt_min hβ (mul_pos hσ hβ)
  let s := min R (min (Rgrad/(2*m₀+1)) (R₀/(2*m₀+1)))
  have hs₀ : 0 < s := lt_min hR (lt_min (by positivity) (by positivity))
  refine ⟨DF,hDF,τ,hτ,B,hB,s,hs₀,fun p hp hpSmall hpA => ?_⟩
  let d := nrm (g 0 0) (p.1-p.2)
  have hd : 0 < d := nrm_pos hG (sub_ne_zero.mpr hp)
  have hpdist : ‖p.1-p.2‖ ≤ 2*‖p‖ :=
    (norm_sub_le p.1 p.2).trans (by linarith [norm_fst_le p,norm_snd_le p])
  have hd₁ : d ≤ 2*m₀*‖p‖ :=
    ((hNorm (p.1-p.2)).2.trans (mul_le_mul_of_nonneg_left hpdist hm₀.le)).trans_eq (by ring)
  let U := _root_.Metric.ball p (β*d)
  have hsR : ‖p‖ + β*d < R₀ := by
    have hh : (2*m₀+1)*‖p‖ < R₀ := by
      have h := (lt_div_iff₀ (show 0 < 2*m₀+1 by positivity)).mp
        (hpSmall.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      simpa only [mul_comm] using h
    nlinarith only [hh, (mul_le_of_le_one_left hd.le hβ₁).trans hd₁]
  have hUQ (q) (hq : q ∈ closure U) : q.1 ∈ Q ∧ q.2 ∈ Q := by
    have hq' := _root_.Metric.mem_closedBall.mp (_root_.Metric.closure_ball_subset_closedBall hq)
    have hn : ‖q‖ < R₀ := by
      have h := norm_sub_le (q-p) (-p)
      rw [show q-p-(-p) = q by abel,norm_neg,← dist_eq_norm] at h
      exact (h.trans (add_le_add_left hq' _)).trans_lt (by simpa [add_comm] using hsR)
    exact ⟨hBall (mem_ball_zero_iff.mpr ((norm_fst_le _).trans_lt hn)),
      hBall (mem_ball_zero_iff.mpr ((norm_snd_le _).trans_lt hn))⟩
  obtain ⟨hDwide,hFwide,hFmass⟩ := hValue p hp (hpSmall.trans_le (min_le_left _ _)) hpA
  have hUwide : U ⊆ _root_.Metric.ball p (η*d) :=
    _root_.Metric.ball_subset_ball (mul_le_mul_of_nonneg_right hβη hd.le)
  have hUD := (closure_mono hUwide).trans hDwide
  have hUc : IsCompact (closure U) := (isCompact_closedBall p (β*d)).of_isClosed_subset
    isClosed_closure _root_.Metric.closure_ball_subset_closedBall
  have hUsrc := (hs _ (hUD.trans hDU) hUc).mono_measure (Measure.restrict_mono subset_closure le_rfl)
  have hUf := (hfD _ hUD hUc).mono_measure (Measure.restrict_mono subset_closure le_rfl)
  have hfBound : (eLpNorm f 2 (volume.restrict U)).toReal ≤
      max Kμ 0 * (eLpNorm src 2 (volume.restrict U)).toReal := by
    have hPt : ∀ᵐ q ∂volume.restrict U, ‖f q‖ ≤ max Kμ 0 * ‖src q‖ := by
      filter_upwards [ae_restrict_mem (_root_.Metric.isOpen_ball.measurableSet : MeasurableSet U)] with q hq
      change ‖src q * (μ 1 q.2)⁻¹‖ ≤ _
      rw [norm_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right ((hKμ _ (hUQ q (subset_closure hq)).2).trans (le_max_left _ _)) (norm_nonneg _)
    have hh := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hUf.aestronglyMeasurable hPt 2
    have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hUsrc.eLpNorm_ne_top) hh
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_max_right _ _)] at ht
  obtain ⟨flip,a,om,_,_,hom,_,_,hpNorm⟩ := caseI_normalized_pair_shape I hG hp
  let z : P n := if flip then (0,om) else (om,0)
  let Ξ := _root_.Metric.ball z β
  have hzB : ‖z‖ ≤ k := by
    have h := (hNorm om).1
    rw [hom,mul_one] at h
    cases flip <;> simpa [z, Prod.norm_def, max_comm, max_eq_left (norm_nonneg om)] using h
  have hΞ : Ξ ⊆ T := by
    intro q hq
    change q ∈ _root_.Metric.closedBall 0 (k+1)
    rw [_root_.Metric.mem_closedBall,dist_zero_right]
    have h := norm_sub_le (q-z) (-z)
    rw [show q-z-(-z) = q by abel, norm_neg, ← dist_eq_norm] at h
    have hq' := _root_.Metric.mem_ball.mp hq
    linarith only [h,hq',hzB,hβ₁]
  have hSep (q : P n) (hq : q ∈ Ξ) : ε ≤ ‖q.1-q.2‖ := by
    have hz : nrm (g 0 0) (z.1-z.2) = 1 := by
      cases flip <;> simp [z,nrm_neg,hom]
    have hzNorm : (m₀)⁻¹ ≤ ‖z.1-z.2‖ := by
      have hh := (hNorm (z.1-z.2)).2
      rw [hz] at hh
      exact (inv_le_iff_one_le_mul₀ hm₀).mpr (by simpa only [mul_comm] using hh)
    have hq' := _root_.Metric.mem_ball.mp hq
    rw [dist_eq_norm] at hq'
    have h₁ := (norm_fst_le (q-z)).trans_lt hq'
    have h₂ := (norm_snd_le (q-z)).trans_lt hq'
    have h := norm_sub_le (z.1-q.1) (z.2-q.2)
    have he : z.1-z.2 = (z.1-q.1)-(z.2-q.2) + (q.1-q.2) := by abel
    have htotal := (norm_add_le ((z.1-q.1)-(z.2-q.2)) (q.1-q.2)).trans (add_le_add_left h _)
    rw [← he,norm_sub_rev z.1 q.1,norm_sub_rev z.2 q.2] at htotal
    have hβ' : 2*β ≤ ε := by
      have h := (min_le_right η _).trans (min_le_left (1/(4*m₀)) 1)
      dsimp [ε]
      have hh : 2 * (1/(4*m₀)) = 1/(2*m₀) := by field_simp <;> ring
      exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq hh
    have hε' : (m₀)⁻¹ = 2*ε := by dsimp [ε]; field_simp
    change ‖q.1-z.1‖ < β at h₁
    change ‖q.2-z.2‖ < β at h₂
    linarith only [h₁,h₂,htotal,hβ',hzNorm,hε']
  have hIm : pairAffine a d '' Ξ = U := by
    rw [show Ξ = _root_.Metric.ball z β from rfl,pairAffine_ball_image a hd,show pairAffine a d z = p from hpNorm,mul_comm]
  have hSrcM : (eLpNorm src 2 (volume.restrict U)).toReal ≤ Csrc := by
    rw [← hIm]
    apply hSrc (a := a) hd (_root_.Metric.isOpen_ball.measurableSet : MeasurableSet Ξ) hΞ hSep
      (by rwa [hIm])
    intro q hq
    rw [hIm] at hq
    exact hsrc q (hUQ q (subset_closure hq)).1 (hUQ q (subset_closure hq)).2
      (hDU (hUD (subset_closure hq))).2
  have hGradSmall : ‖p‖ < Rgrad := by
    have hh := (lt_div_iff₀ (show 0 < 2*m₀+1 by positivity)).mp
      (hpSmall.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    nlinarith [norm_nonneg p]
  have hβd : β*d ∈ Ioo 0 Rgrad := by
    refine ⟨mul_pos hβ hd,?_⟩
    have hh := (lt_div_iff₀ (show 0 < 2*m₀+1 by positivity)).mp
      (hpSmall.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    nlinarith only [hh,(mul_le_of_le_one_left hd.le hβ₁).trans hd₁,norm_nonneg p]
  obtain ⟨hLD,hND⟩ := hGrad p hGradSmall (β*d) hβd hUD
  have hFinal : β*d * (eLpNorm DF 2 (volume.restrict (_root_.Metric.ball p (σ*(β*d))))).toReal ≤
      C * ((M + β^2*(max Kμ 0*Csrc))*d^2) := by
    have hval : (eLpNorm F 2 (volume.restrict U)).toReal ≤ M*d^2 :=
      (caseI_toReal_eLpNorm_mono hUwide hFwide).trans hFmass
    have hsource : (eLpNorm f 2 (volume.restrict U)).toReal ≤ max Kμ 0*Csrc :=
      hfBound.trans (mul_le_mul_of_nonneg_left hSrcM (le_max_right _ _))
    calc
      _ ≤ C * ((eLpNorm F 2 (volume.restrict U)).toReal +
        (β*d)^2 * (eLpNorm f 2 (volume.restrict U)).toReal) := hND
      _ ≤ C * (M*d^2 + (β*d)^2 * (max Kμ 0*Csrc)) :=
        mul_le_mul_of_nonneg_left (add_le_add hval (mul_le_mul_of_nonneg_left hsource (sq_nonneg _))) hC
      _ = _ := by ring
  have hSmallU : _root_.Metric.ball p (τ*d) ⊆ _root_.Metric.ball p (σ*(β*d)) := by
    apply _root_.Metric.ball_subset_ball
    exact (mul_le_mul_of_nonneg_right (min_le_right β (σ*β)) hd.le).trans_eq (mul_assoc _ _ _)
  have hSmallV : _root_.Metric.ball p (τ*d) ⊆ _root_.Metric.ball p (η*d) :=
    (_root_.Metric.ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_left β (σ*β)) hd.le)).trans hUwide
  refine ⟨hFwide.mono_measure (Measure.restrict_mono hSmallV le_rfl),
    hLD.mono_measure (Measure.restrict_mono hSmallU le_rfl),
    (caseI_toReal_eLpNorm_mono hSmallV hFwide).trans
      (hFmass.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg d))), ?_⟩
  refine (caseI_toReal_eLpNorm_mono hSmallU hLD).trans ?_
  apply (mul_le_mul_iff_of_pos_left (mul_pos hβ hd)).mp
  refine hFinal.trans ?_
  have hmul : β * (C*(M+β^2*(max Kμ 0*Csrc))/β) = C*(M+β^2*(max Kμ 0*Csrc)) := by field_simp
  rw [show β*d*(B*d) = β*B*d^2 by ring, ← mul_assoc C, ← hmul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hβ.le) (sq_nonneg d)

#print axioms caseI_uniform_layer_jet

open C8 C8.MT in
set_option maxHeartbeats 1600000 in
/-- Local masses of orders two and one imply precisely the uniform
normalized shell mass of a single common physical extension. -/
theorem caseI_shell_mass_of_ball_mass {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    {Q : Set (P n)} {F : P n → ℂ} {DF : P n → P n →L[ℝ] ℂ}
    {τ B : ℝ} (hτ : 0 < τ) (hB : 0 ≤ B)
    (hF : ∀ p ∈ Q, p ∈ offDiag →
      let d := nrm G (p.1-p.2)
      let U := _root_.Metric.ball p (τ*d)
      MemLp F 2 (volume.restrict U) ∧ MemLp DF 2 (volume.restrict U) ∧
      (eLpNorm F 2 (volume.restrict U)).toReal ≤ B*d^2 ∧
      (eLpNorm DF 2 (volume.restrict U)).toReal ≤ B*d) :
    CaseIUniformRootMass Q F DF := by
  intro R hR δ hδ
  obtain ⟨k,hk,m,hm,hNorm⟩ := nrm_bounds hG
  let τ' := τ * (δ/k)
  have hτ' : 0 < τ' := mul_pos hτ (div_pos hδ hk)
  let Pmax := 2*m*R
  have hPmax : 0 < Pmax := by dsimp [Pmax]; positivity
  let C₀ := B * Pmax^2
  let C₁ := B * Pmax
  have hC₀ : 0 ≤ C₀ := by positivity
  have hC₁ : 0 ≤ C₁ := by positivity
  obtain ⟨N,hPack⟩ := caseI_lintegral_of_local_ball_bounds (isCompact_closedBall (0 : P n) R) hτ'
  refine ⟨N*(C₀^2+C₁^2),by positivity,fun r hr => ?_⟩
  let A := pairAffine (0 : E n) r
  let c : ℂ := ((r^n * (r^2)⁻¹ : ℝ) : ℂ)
  let J := (r^n)⁻¹
  let S := (_root_.Metric.closedBall (0 : P n) R ∩ {p | δ ≤ ‖p.1-p.2‖}) ∩ A ⁻¹' Q
  let f₀ : P n → ℂ := c • (F ∘ A)
  let f₁ : P n → P n →L[ℝ] ℂ := c • (r • (DF ∘ A))
  have hJ : 0 < J := inv_pos.mpr (pow_pos hr _)
  have hNc : ‖c‖ = r^n * (r^2)⁻¹ := by dsimp [c]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hE₀ : ‖c‖ * J * r^2 = 1 := by rw [hNc]; dsimp [J]; field_simp [hr.ne']
  have hE₁ : ‖c‖ * r * J * r = 1 := by
    convert hE₀ using 1 <;> ring
  have hf₁ (x : P n) : f₁ x = c • (r • DF (A x)) := rfl
  have hget {Z : Type} [NormedAddCommGroup Z] {z : P n → Z} {T : Set (P n)}
      (hZ : MemLp z 2 (volume.restrict T)) :
      (eLpNorm z 2 (volume.restrict T)) ^ (2 : ℕ) = ∫⁻ x in T, ‖z x‖ₑ ^ (2 : ℕ) := by
    have eh := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num) hZ.aestronglyMeasurable
    rw [show ((2 : NNReal) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast] at eh
    simpa only [ENNReal.rpow_natCast, ENNReal.coe_ofNat] using eh
  have hpull {Z : Type} [NormedAddCommGroup Z] {z : P n → Z} {T : Set (P n)}
      (hZ : MemLp z 2 (volume.restrict (A '' T))) :
      MemLp (z ∘ A) 2 (volume.restrict T) ∧
        eLpNorm (z ∘ A) 2 (volume.restrict T) = ENNReal.ofReal J * eLpNorm z 2 (volume.restrict (A '' T)) := by
    have hp : A ⁻¹' (A '' T) = T := preimage_image_eq _ (pairAffine_injective 0 hr.ne')
    have h₁ := pairAffine_memLp (a := (0 : E n)) hr hZ
    have h₂ := caseI_eLpNorm_pairAffine (a := (0 : E n)) hr hZ
    rw [hp] at h₁ h₂
    exact ⟨h₁,h₂⟩
  have hLocal (p : P n) (hp : p ∈ S) :
      (∫⁻ x in _root_.Metric.ball p τ', ‖f₀ x‖ₑ ^ 2 + ‖f₁ x‖ₑ ^ 2) ≤
        ENNReal.ofReal C₀ ^ (2 : ℕ) + ENNReal.ofReal C₁ ^ (2 : ℕ) := by
    let d := nrm G ((A p).1-(A p).2)
    have hnorm : d = r * nrm G (p.1-p.2) := by
      dsimp [d]
      rw [pairAffine_diff,nrm_smul,abs_of_pos hr]
    have hd₀ : r * (δ/k) ≤ d := by
      rw [hnorm]
      apply mul_le_mul_of_nonneg_left _ hr.le
      exact (div_le_iff₀ hk).mpr (by simpa only [mul_comm] using hp.1.2.trans (hNorm _).1)
    have hd₁ : d ≤ r * Pmax := by
      have hpR : ‖p‖ ≤ R := by simpa only [_root_.Metric.mem_closedBall,dist_zero_right] using hp.1.1
      have hpN : ‖p.1-p.2‖ ≤ 2*R :=
        (norm_sub_le p.1 p.2).trans (by linarith [norm_fst_le p,norm_snd_le p])
      rw [hnorm]
      exact mul_le_mul_of_nonneg_left ((hNorm _).2.trans
        ((mul_le_mul_of_nonneg_left hpN hm.le).trans_eq (by dsimp [Pmax]; ring))) hr.le
    have hd : 0 < d := (mul_pos hr (div_pos hδ hk)).trans_le hd₀
    have hpD : A p ∈ offDiag := by
      intro he
      have hz : nrm G (0 : E n) = 0 := by simp [nrm,qd,bf]
      change 0 < nrm G ((A p).1-(A p).2) at hd
      rw [he,sub_self,hz] at hd
      exact (lt_irrefl _) hd
    obtain ⟨hF₀,hF₁,hN₀,hN₁⟩ := hF (A p) hp.2 hpD
    let W := _root_.Metric.ball p τ'
    have hAW : A '' W ⊆ _root_.Metric.ball (A p) (τ*d) := by
      rw [show A '' W = _root_.Metric.ball (A p) (r*τ') from pairAffine_ball_image 0 hr p τ']
      apply _root_.Metric.ball_subset_ball
      exact (show r*τ' = τ*(r*(δ/k)) by dsimp [τ']; ring).trans_le
        (mul_le_mul_of_nonneg_left hd₀ hτ.le)
    obtain ⟨hLp₀,hPull₀⟩ := hpull (z := F) (T := W) (hF₀.mono_measure (Measure.restrict_mono hAW le_rfl))
    obtain ⟨hLp₁,hPull₁⟩ := hpull (z := DF) (T := W) (hF₁.mono_measure (Measure.restrict_mono hAW le_rfl))
    have hLf₀ : MemLp f₀ 2 (volume.restrict W) := hLp₀.const_smul c
    have hLf₁ : MemLp f₁ 2 (volume.restrict W) := (hLp₁.const_smul r).const_smul c
    have hq₀ : (eLpNorm F 2 (volume.restrict (A '' W))).toReal ≤ (B * Pmax^2) * r^2 :=
      ((caseI_toReal_eLpNorm_mono hAW hF₀).trans hN₀).trans
        ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hd₁ 2) hB).trans_eq (by ring))
    have hq₁ : (eLpNorm DF 2 (volume.restrict (A '' W))).toReal ≤ (B * Pmax) * r :=
      ((caseI_toReal_eLpNorm_mono hAW hF₁).trans hN₁).trans
        ((mul_le_mul_of_nonneg_left hd₁ hB).trans_eq (by ring))
    have hEst₀ : (eLpNorm f₀ 2 (volume.restrict W)).toReal ≤ C₀ := by
      rw [show f₀ = c • (F ∘ A) from rfl,eLpNorm_const_smul,hPull₀,ENNReal.toReal_mul,
        ENNReal.toReal_mul,toReal_eNorm,ENNReal.toReal_ofReal hJ.le]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq₀ hJ.le) (norm_nonneg _)).trans_eq ?_
      rw [show ‖c‖ * (J * (B*Pmax^2*r^2)) = (‖c‖*J*r^2)*C₀ by dsimp [C₀]; ring,hE₀,one_mul]
    have hEst₁ : (eLpNorm f₁ 2 (volume.restrict W)).toReal ≤ C₁ := by
      have hBound : ∀ᵐ x ∂volume.restrict W, ‖f₁ x‖ ≤ (‖c‖*r) * ‖(DF ∘ A) x‖ :=
        Eventually.of_forall fun x => by
          rw [hf₁]
          calc
            _ ≤ ‖c‖ * ‖r • DF (A x)‖ := norm_smul_le _ _
            _ = _ := by rw [norm_smul, Real.norm_of_nonneg hr.le, mul_assoc]; rfl
      have hLp := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hLf₁.aestronglyMeasurable hBound 2
      have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hLp₁.eLpNorm_ne_top) hLp
      rw [hPull₁, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hJ.le,
        ENNReal.toReal_ofReal (mul_nonneg (norm_nonneg _) hr.le)] at ht
      refine ht.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq₁ hJ.le)
        (mul_nonneg (norm_nonneg _) hr.le)).trans_eq ?_)
      rw [show ‖c‖*r * (J * (B*Pmax*r)) = (‖c‖*r*J*r)*C₁ by dsimp [C₁]; ring,hE₁,one_mul]
    have hE₀' := (ENNReal.le_ofReal_iff_toReal_le hLf₀.eLpNorm_ne_top hC₀).mpr hEst₀
    have hE₁' := (ENNReal.le_ofReal_iff_toReal_le hLf₁.eLpNorm_ne_top hC₁).mpr hEst₁
    have hm₀ : AEMeasurable (fun x => ‖f₀ x‖ₑ ^ 2) (volume.restrict W) :=
      hLf₀.aestronglyMeasurable.eNorm.pow_const _
    rw [lintegral_add_left' hm₀, ← hget hLf₀, ← hget hLf₁]
    exact add_le_add (pow_le_pow_left hE₀' _) (pow_le_pow_left hE₁' _)
  change (∫⁻ p in S, ‖f₀ p‖ₑ ^ 2 + ‖c • (r • DF (A p))‖ₑ ^ 2) ≤ _
  simp_rw [← hf₁]
  have hh := hPack (E := S) (fun p hp => hp.1.1) (fun p => ‖f₀ p‖ₑ ^ 2 + ‖f₁ p‖ₑ ^ 2)
    (ENNReal.ofReal C₀ ^ (2 : ℕ) + ENNReal.ofReal C₁ ^ (2 : ℕ)) hLocal
  exact hh.trans_eq (by rw [ENNReal.ofReal_mul (Nat.cast_nonneg N),ENNReal.ofReal_natCast,
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ENNReal.ofReal_pow hC₀, ENNReal.ofReal_pow hC₁])

#print axioms caseI_shell_mass_of_ball_mass

open C8 C8.MT in
set_option maxHeartbeats 1800000 in
/-- The physical C8 extension has uniform normalized transition mass
through every bounded separated shell. -/
theorem caseI_physical_cone_rate : CaseIPhysicalConeRate n := by
  intro hn I g hg hg0 om hω hω₁ hω₀ b hb hdiv hab G H hvan hbound rootL rootB hG hGsm hGb hH A hA
  let L := fun j => balancedOp (Dbal (om j) (g j)) (b j)
  let src := caseI_src (L 0) (L 1) G
  let B := fun φ => (L 1).app φ - (L 0).app φ
  have hGpos := (hg 0).2 0 I.zero_mem
  have heq : g 0 0 = g 1 0 := (hg0 0).trans (hg0 1).symm
  have hωne (j : Fin 2) (x : E n) (hx : x ∈ I.U) : om j x ≠ 0 := by
    intro hz
    simpa [hz] using hω₁ j x hx
  have hL (j : Fin 2) : (L j).Admissible I.U :=
    caseI_balanced_admissible (hg j) (hω j) (hωne j) (hb j)
  have hc (j : Fin 2) : ContDiffOn ℝ ∞ (L j).c I.U := contDiffOn_const
  have hcT (j : Fin 2) : ContDiffOn ℝ ∞ (PU.Lt (L j)).c I.U :=
    caseI_balanced_cT_smooth (caseI_tensor_smooth (hg j) (hω j))
      (fun _ hx => caseI_tensor_symm (hg j) (om j) hx) (hb j) (hdiv j)
  have hsrc : L2LocOn (UU I.U) src :=
    caseI_source_l2 (hL 0) (hcT 0).continuousOn (hL 1) (hcT 1).continuousOn hGsm
  have hSrcPair : ∀ φ, TestOn (UU I.U) φ →
      (∫ p, G p * inY B φ p) = ∫ p, src p * φ p :=
    fun φ hφ => caseI_source_pairing (hL 0) (hc 0).continuousOn (hcT 0).continuousOn
      (hL 1) (hc 1).continuousOn (hcT 1).continuousOn hGsm hφ
  have hsrcX : ∀ φ, TestOn (UU I.U) φ → ∫ p, src p * inX (L 0).appT φ p = 0 :=
    caseI_source_weak_x (hL 0) (hc 0) (hcT 0) (hL 1) (hc 1) (hcT 1).continuousOn
      hGsm (green_joint (hL 0) hG)
  have hWeakH : WeakSrc (L 0) (L 1) src I.X H :=
    (weakMixed_iff_src hSrcPair (cross_sub_UU I)).mp hH
  obtain ⟨rCone,hrCone,ConeHeight,hConeHeight,hConeU,hCone⟩ :=
    cone_sub_layer I (hg 0) (zero_le_one.trans hA.le)
  obtain ⟨B₀,V,hV,hHpt⟩ := hbound
  obtain ⟨R₁,hR₁,hR₁V⟩ := _root_.Metric.mem_nhds_iff.mp hV
  let R₀ := min rCone (R₁/2)
  have hR₀ : 0 < R₀ := lt_min hrCone (half_pos hR₁)
  let Q := _root_.Metric.closedBall (0 : E n) (R₀/2)
  have hQ : IsCompact Q := isCompact_closedBall _ _
  have hQR : Q ⊆ _root_.Metric.ball (0 : E n) R₀ := _root_.Metric.closedBall_subset_ball (half_lt_self hR₀)
  have hQV : Q ⊆ V := hQR.trans ((_root_.Metric.ball_subset_ball (min_le_right _ _)).trans
    ((_root_.Metric.ball_subset_ball (half_le_self hR₁.le)).trans hR₁V))
  have hQU : Q ⊆ I.U := hQR.trans ((_root_.Metric.ball_subset_ball (min_le_left _ _)).trans hConeU)
  have hQH : ∀ᵐ p ∂volume.restrict (I.X ∩ Q ×ˢ Q),
      ‖H p‖ ≤ max B₀ 0 * ‖p.1-p.2‖ ^ ((2 : ℝ)-n) := by
    apply (ae_restrict_of_ae_restrict_of_subset (inter_subset_inter_right _ (Set.prod_mono hQV hQV)) hHpt).mono
    intro p hp
    exact hp.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _))
  obtain ⟨M₁,hM₁⟩ := hGb Q hQU hQ 1
  obtain ⟨M₂,hM₂⟩ := hGb Q hQU hQ 2
  have hG₁ : ∀ p ∈ ((Q : Set (E n)) ×ˢ Q) ∩ offDiag,
      ‖fderiv ℝ G p‖ ≤ max M₁ 0 * ‖p.1-p.2‖ ^ (1-(n : ℝ)) := by
    intro p hp
    have h := hM₁ p.1 hp.1.1 p.2 hp.1.2 hp.2
    rw [norm_iteratedFDeriv_one, show (2 : ℝ)-n-(1 : ℕ) = 1-n by push_cast; ring] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hG₂ : ∀ p ∈ ((Q : Set (E n)) ×ˢ Q) ∩ offDiag,
      ‖iteratedFDeriv ℝ 2 G p‖ ≤ max M₂ 0 * ‖p.1-p.2‖ ^ (-(n : ℝ)) := by
    intro p hp
    have h := hM₂ p.1 hp.1.1 p.2 hp.1.2 hp.2
    rw [show (2 : ℝ)-n-(2 : ℕ) = -(n : ℝ) by push_cast; ring] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  obtain ⟨Msrc,hMsrc,hSrcMajor⟩ := caseI_source_physical_majorant
    (fun j => Dbal (om j) (g j)) b (fun j => caseI_tensor_smooth (hg j) (hω j))
    (fun j _ hx => caseI_tensor_symm (hg j) (om j) hx) hb hdiv hQ hQU hGsm
    (le_max_right M₁ 0) (le_max_right M₂ 0)
    (fun p hp => hG₁ p hp) (fun p hp => hG₂ p hp)
  obtain ⟨C,hC,R,hR,F,hF,hFH,η,hη,M,hM,s,hs,hMass⟩ :=
    caseI_uniform_layer_value (by omega : 2 ≤ n) I hg heq hω hωne hb hdiv hQ hQU
      (half_pos hR₀) (le_max_right B₀ 0) hMsrc hConeHeight _root_.Metric.ball_subset_closedBall
      hQH hsrc hSrcMajor hsrcX hWeakH
  let D := I.X ∪ layer I (g 0 0) R C
  have hD : IsOpen D := (interface_cross_open I).union (layer_open _ _ _ _)
  have hRQ : _root_.Metric.ball (0 : E n) R ⊆ Q :=
    (_root_.Metric.ball_subset_ball hR.2).trans _root_.Metric.ball_subset_closedBall
  have hDU : D ⊆ UU I.U := union_subset (cross_sub_UU I) (layer_sub_UU I (g 0 0) (hRQ.trans hQU))
  obtain ⟨DF,hDF,β,hβ,M',hM',s',hs',hJet⟩ :=
    caseI_uniform_layer_jet I hg hω hωne hb hdiv hD hDU hQ hQU (half_pos hR₀)
      _root_.Metric.ball_subset_closedBall hMsrc hsrc hSrcMajor hη hs.1 hM hMass hF
  let t := min s' R
  have ht : 0 < t := lt_min hs' hR.1
  let UA := _root_.Metric.ball (0 : E n) t
  let O : Opens (P n) := ⟨layer I (g 0 0) t ConeHeight, layer_open _ _ _ _⟩
  have hUA : UA ⊆ I.U := ((_root_.Metric.ball_subset_ball (min_le_right _ _)).trans hRQ).trans hQU
  have hOD : (O : Set (P n)) ⊆ layer I (g 0 0) R C := by
    rintro p ⟨⟨hp,hne⟩,hh⟩
    refine ⟨⟨(Set.prod_mono (_root_.Metric.ball_subset_ball (min_le_right _ _))
      (_root_.Metric.ball_subset_ball (min_le_right _ _))) hp,hne⟩,
      hh.trans_le (mul_le_mul_of_nonneg_right hC.le (Real.sqrt_nonneg _))⟩
  have hNX : I.X ∪ (O : Set (P n)) ⊆ D := union_subset_union subset_rfl hOD
  have hConeO : coneSet I.U I.W (g 0) UA A ⊆ O := hCone t
    ((min_le_right _ _).trans (hR.2.trans ((half_le_self hR₀.le).trans (min_le_left _ _))))
  refine ⟨UA,_root_.Metric.ball_mem_nhds _ ht,hUA,O,hConeO, hOD.trans ?_,F,DF,
    (weakMixed_iff_src hSrcPair (hNX.trans hDU)).mpr (weakSrc_mono hF hNX),hFH,
    hDF.mono hNX, ?_⟩
  · exact (layer_sub_UU I (g 0 0) (hRQ.trans hQU)).trans inter_subset_right
  · apply caseI_shell_mass_of_ball_mass hGpos hβ hM'
    intro p hp hpOff
    have hpSmall : ‖p‖ < s' := by
      rw [Prod.norm_def,max_lt_iff]
      exact ⟨(mem_ball_zero_iff.mp hp.2.1).trans_le (min_le_left _ _),
        (mem_ball_zero_iff.mp hp.2.2).trans_le (min_le_left _ _)⟩
    have hpHeight : normalizedHeight I (g 0 0) p ≤ ConeHeight := by
      rcases hp.1 with hpX | hpO
      · exact ((normalizedHeight_neg_iff I hGpos (cross_sub_UU I hpX)).mpr hpX).le.trans hConeHeight.le
      · exact ((layer_iff_height I hGpos hpOff).mp hpO).2.le
    exact hJet p hpOff hpSmall hpHeight

/-- Concrete Case I setup with the uniform cone mass derived from the
root Green bound, the observed kernel, and the quantitative continuation. -/
theorem setupI_weak : SetupIWeakStmt n :=
  setupI_weak_of_cone_rate caseI_physical_cone_rate

#print axioms caseI_physical_cone_rate
#print axioms setupI_weak

#print axioms caseI_cross_bound_on_existing

#print axioms caseI_green_atScale
#print axioms caseI_particular_subball_bound
#print axioms caseI_subball_right_inverse_bound
#print axioms caseI_transition_mass_of_root_majorant
#print axioms Setting.caseI_traceRest_of_cone_mass
#print axioms caseI_cross_run_bound
#print axioms caseI_root_sequence
#print axioms caseI_normalized_sequence
#print axioms caseI_data_atScale
#print axioms caseI_setting_cone_model_atScale
#print axioms caseI_setting_of_dilation
#print axioms caseI_cone_preparation
#print axioms caseI_source_weak_x
#print axioms CaseI.weak_jets_of_trace_rest
#print axioms caseI_source_pairing
#print axioms caseI_source_l2
#print axioms caseI_source_pairing_one

end LocalCalderon.Thm21.Geom
