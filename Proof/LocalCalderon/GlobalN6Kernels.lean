module

public import Proof.LocalCalderon.GlobalN6Normalize
public import Proof.LocalCalderon.GlobalDefs
import Proof.LocalCalderon.PropGermH2
import Proof.LocalCalderon.ProductUCPTranspose
import Proof.LocalCalderon.GlobalG11K0Patch
import Proof.LocalCalderon.GlobalG11Adm
import Proof.LocalCalderon.GlobalN4Response
import Proof.LocalCalderon.GlobalG11Readout
import Proof.LocalCalderon.ENodeC6Glue
import Proof.LocalCalderon.GlobalPatchBasic
import Proof.LocalCalderon.GlobalN6ContactGeometry
import Proof.LocalCalderon.GlobalPatchG5Patch
import Proof.LocalCalderon.GlobalN4Density
import Proof.LocalCalderon.GlobalG11Transpose
import Proof.LocalCalderon.GlobalPatchReg
import Mathlib

public section
noncomputable section

namespace LocalCalderon.Global

open Set Filter MeasureTheory TopologicalSpace _root_.LocalCalderon.Thm21
open scoped ContDiff Topology

variable {n : ℕ}

private theorem n6_l2Loc_clm {U : Set (E n)} {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) {u : E n → F} (hu : L2Loc U u) : L2Loc U (fun x => L (u x)) :=
  fun K hKU hK => (hu K hKU hK).of_le_mul
    (L.continuous.comp_aestronglyMeasurable (hu K hKU hK).aestronglyMeasurable)
    (.of_forall fun x => L.le_opNorm (u x))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxRecDepth 2000 in
/-- Complex smooth multiplication of an H² jet, obtained from the real
Leibniz rule and constant complex multiplication. -/
theorem n6_h2Loc_mul {U : Opens (E n)} {u k : E n → ℂ} {Du : E n → E n →L[ℝ] ℂ}
    {D2u : E n → E n →L[ℝ] E n →L[ℝ] ℂ}
    (hu : H2Loc U u Du D2u) (hk : ContDiff ℝ ∞ k) :
    ∃ D D2, H2Loc U (fun x => k x * u x) D D2 ∧
      (∀ x v, D x v = k x * Du x v + fderiv ℝ k x v * u x) ∧
      ∀ x v w, D2 x v w = k x * D2u x v w + fderiv ℝ k x v * Du x w +
        fderiv ℝ k x w * Du x v + fderiv ℝ (fderiv ℝ k) x v w * u x := by
  let _ : NormedAddCommGroup (E n →L[ℝ] ℂ) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (E n →L[ℝ] ℂ) := ContinuousLinearMap.toNormedSpace
  let _ : NormedAddCommGroup (E n →L[ℝ] E n →L[ℝ] ℂ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (E n →L[ℝ] E n →L[ℝ] ℂ) := ContinuousLinearMap.toNormedSpace
  let r := fun x => (k x).re
  let s := fun x => (k x).im
  let J : ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℂ Complex.I
  let Jd := ContinuousLinearMap.compL ℝ (E n) ℂ ℂ J
  let Jdd := ContinuousLinearMap.compL ℝ (E n) (E n →L[ℝ] ℂ) (E n →L[ℝ] ℂ) Jd
  have hr : ContDiff ℝ ∞ r := Complex.reCLM.contDiff.comp hk
  have hs : ContDiff ℝ ∞ s := Complex.imCLM.contDiff.comp hk
  obtain ⟨⟨hr₀, hr₁, hrw⟩, hr₂, hrww⟩ := PG.h2loc_smul hu hr
  obtain ⟨⟨hs₀, hs₁, hsw⟩, hs₂, hsww⟩ := PG.h2loc_smul hu hs
  let D := fun x => PG.cD r u Du x + Jd (PG.cD s u Du x)
  let D2 := fun x => PG.cD2 r u Du D2u x + Jdd (PG.cD2 s u Du D2u x)
  have e (x : E n) : k x = (r x : ℂ) + Complex.I * s x := by
    simpa only [mul_comm Complex.I] using (Complex.re_add_im (k x)).symm
  have e₀ : (fun x => k x * u x) = (fun x => r x • u x) + fun x => J (s x • u x) := by
    funext x
    rw [e]
    change ((r x : ℂ) + Complex.I * s x) * u x = r x • u x + Complex.I * (s x • u x)
    simp only [Complex.real_smul]
    ring
  refine ⟨D, D2, ?_, ?_, ?_⟩
  · rw [e₀]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro K hK hKc
      exact (hr₀ K hK hKc).add (n6_l2Loc_clm J hs₀ K hK hKc)
    · intro K hK hKc
      change MemLp (PG.cD r u Du + fun x => Jd (PG.cD s u Du x)) 2 (volume.restrict K)
      exact (hr₁ K hK hKc).add (n6_l2Loc_clm (U := (U : Set (E n))) Jd (u := PG.cD s u Du) hs₁ K hK hKc)
    · exact hrw.add (hsw.clm_comp J)
    · intro K hK hKc
      change MemLp (PG.cD2 r u Du D2u + fun x => Jdd (PG.cD2 s u Du D2u x)) 2 (volume.restrict K)
      have h1 : MemLp (PG.cD2 r u Du D2u) 2 (volume.restrict K) := hr₂ K hK hKc
      have h2 : MemLp (fun x => Jdd (PG.cD2 s u Du D2u x)) 2 (volume.restrict K) := by
        have hb := hs₂ K hK hKc
        obtain ⟨C, _, hC⟩ := Jdd.bound
        exact hb.of_le_mul (Jdd.continuous.comp_aestronglyMeasurable hb.aestronglyMeasurable)
          (.of_forall fun x => hC (PG.cD2 s u Du D2u x))
      exact h1.add h2
    · exact hrww.add (hsww.clm_comp Jd)
  · intro x v
    have h₁ (f : ℂ →L[ℝ] ℝ) : fderiv ℝ (f ∘ k) x = f.comp (fderiv ℝ k x) :=
      (f.hasFDerivAt.comp x (hk.differentiable (by simp) x).hasFDerivAt).fderiv
    change PG.cD r u Du x v + J (PG.cD s u Du x v) = _
    rw [PG.cD_apply, PG.cD_apply, e]
    change _ + Complex.I * _ = _
    rw [show fderiv ℝ r x = Complex.reCLM.comp (fderiv ℝ k x) from h₁ Complex.reCLM,
      show fderiv ℝ s x = Complex.imCLM.comp (fderiv ℝ k x) from h₁ Complex.imCLM]
    simp only [Complex.real_smul, ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply]
    conv_rhs => rw [← Complex.re_add_im (fderiv ℝ k x v)]
    ring
  · intro x v w
    have h₁ (f : ℂ →L[ℝ] ℝ) (y : E n) :
        fderiv ℝ (f ∘ k) y = f.comp (fderiv ℝ k y) :=
      (f.hasFDerivAt.comp y (hk.differentiable (by simp) y).hasFDerivAt).fderiv
    have h₂ (f : ℂ →L[ℝ] ℝ) :
        fderiv ℝ (fderiv ℝ (f ∘ k)) x =
          (ContinuousLinearMap.compL ℝ (E n) ℂ ℝ f).comp (fderiv ℝ (fderiv ℝ k) x) := by
      rw [funext (h₁ f)]
      exact ((ContinuousLinearMap.compL ℝ (E n) ℂ ℝ f).hasFDerivAt.comp x
        (((hk.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt)).fderiv
    change PG.cD2 r u Du D2u x v w + J (PG.cD2 s u Du D2u x v w) = _
    rw [PG.cD2_apply hr, PG.cD2_apply hs, e]
    change _ + Complex.I * _ = _
    rw [show fderiv ℝ r x = Complex.reCLM.comp (fderiv ℝ k x) from h₁ Complex.reCLM x,
      show fderiv ℝ s x = Complex.imCLM.comp (fderiv ℝ k x) from h₁ Complex.imCLM x,
      show fderiv ℝ (fderiv ℝ r) x = _ from h₂ Complex.reCLM,
      show fderiv ℝ (fderiv ℝ s) x = _ from h₂ Complex.imCLM]
    simp only [Complex.real_smul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
      Complex.reCLM_apply, Complex.imCLM_apply]
    conv_rhs => rw [← Complex.re_add_im (fderiv ℝ k x v), ← Complex.re_add_im (fderiv ℝ k x w),
      ← Complex.re_add_im (fderiv ℝ (fderiv ℝ k) x v w)]
    ring


/-- Divide the Green kernel by the forward reference in its first slot and
the transpose reference in its second slot. -/
@[expose] def n6ReferenceKernel (G : P n → ℂ) (k l : E n → ℂ) (p : P n) : ℂ :=
  (k p.1)⁻¹ * (G p * (l p.2)⁻¹)

theorem n6_reference_kernelOp (U : Set (E n)) (G : P n → ℂ) (k l f : E n → ℂ) (x : E n) :
    kernelOp U (n6ReferenceKernel G k l) f x =
      (k x)⁻¹ * kernelOp U G (fun y => (l y)⁻¹ * f y) x := by
  unfold kernelOp n6ReferenceKernel
  rw [← integral_const_mul]
  congr 1
  funext y
  ring

private theorem n6_ref_mul_bdd {K : Set (E n)} (hK : IsCompact K) {l : E n → ℂ}
    (hl : Continuous l) (hl₀ : ∀ y ∈ K, l y ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ‖(l y)⁻¹‖ ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hl.continuousOn.inv₀ hl₀)
  exact ⟨max C 0, le_max_right _ _, fun y hy => (hC y hy).trans (le_max_left _ _)⟩

private theorem n6_ref_mul_input {l : E n → ℂ} (hl : Continuous l)
    {K : Set (E n)} {f : E n → ℂ} (hf : MemLp f 2 volume)
    (hs : ∀ y ∉ K, f y = 0) {C : ℝ} (hb : ∀ y ∈ K, ‖(l y)⁻¹‖ ≤ C) :
    MemLp (fun y => (l y)⁻¹ * f y) 2 volume ∧
      eLpNorm (fun y => (l y)⁻¹ * f y) 2 volume ≤ ENNReal.ofReal C * eLpNorm f 2 volume := by
  have hm := hl.measurable.inv.aestronglyMeasurable.mul hf.aestronglyMeasurable
  have hd : ∀ᵐ y ∂volume, ‖(l y)⁻¹ * f y‖ ≤ C * ‖f y‖ := by
    refine .of_forall fun y => ?_
    by_cases hy : y ∈ K
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hb y hy) (norm_nonneg _)
    · simp [hs y hy]
  exact ⟨hf.of_le_mul hm hd, eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm hd _⟩

/-- The Schur-type local operator bound survives division by the references. -/
theorem n6_reference_kernel_bounded {U : Opens (E n)} {L : Op n} {G : P n → ℂ}
    (hG : GreenKernel L U G) {k l : E n → ℂ} (hk : Continuous k) (hl : Continuous l)
    (hk₀ : ∀ x ∈ U, k x ≠ 0) (hl₀ : ∀ x ∈ U, l x ≠ 0)
    (K : Set (E n)) (hKU : K ⊆ U) (hKC : IsCompact K) :
    ∃ C : ℝ, ∀ f : E n → ℂ, MemLp f 2 volume → (∀ y, y ∉ K → f y = 0) →
      (∀ᵐ x ∂(volume.restrict K), Integrable
        (fun y => n6ReferenceKernel G k l (x, y) * f y) (volume.restrict U)) ∧
      eLpNorm (kernelOp U (n6ReferenceKernel G k l) f) 2 (volume.restrict K) ≤
        ENNReal.ofReal C * eLpNorm f 2 volume := by
  obtain ⟨A, hA₀, hA⟩ := n6_ref_mul_bdd hKC hk (fun x hx => hk₀ x (hKU hx))
  obtain ⟨B, hB₀, hB⟩ := n6_ref_mul_bdd hKC hl (fun y hy => hl₀ y (hKU hy))
  obtain ⟨C, hC⟩ := hG.bounded K hKU hKC
  refine ⟨A * (max 0 C * B), fun f hf hs => ?_⟩
  let F := fun y => (l y)⁻¹ * f y
  obtain ⟨hF, hbF⟩ := n6_ref_mul_input hl hf hs hB
  obtain ⟨hi, ho⟩ := hC F hF (fun y hy => by simp [F, hs y hy])
  refine ⟨?_, ?_⟩
  · filter_upwards [hi] with x hx
    exact (hx.const_mul (k x)⁻¹).congr (.of_forall fun y => by
      unfold n6ReferenceKernel F
      ring)
  · have hbO : eLpNorm (kernelOp U G F) 2 (volume.restrict K) < ⊤ :=
      ho.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF.eLpNorm_lt_top)
    have hmO : AEStronglyMeasurable (kernelOp U G F) (volume.restrict K) := by
      by_contra h
      rw [eLpNorm_of_not_aestronglyMeasurable h] at hbO
      exact (lt_irrefl ⊤) hbO
    have he := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (hk.measurable.inv.aestronglyMeasurable.mul hmO)
      (c := A) (p := 2) (g := kernelOp U G F) (by
        filter_upwards [ae_restrict_mem hKC.isClosed.measurableSet] with x hx
        change ‖(k x)⁻¹ * kernelOp U G F x‖ ≤ _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hA x hx) (norm_nonneg _))
    rw [show kernelOp U (n6ReferenceKernel G k l) f = k⁻¹ * kernelOp U G F from
      funext (n6_reference_kernelOp U G k l f)]
    rw [ENNReal.ofReal_mul hA₀, mul_assoc, ENNReal.ofReal_mul (le_max_left _ _), mul_assoc]
    refine he.trans (mul_le_mul' le_rfl (ho.trans ?_))
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) hbF


/-- The right inverse of the divided kernel is the operator with the two
reference multipliers. -/
theorem n6_reference_kernel_right_inv [NeZero n] {U : Opens (E n)}
    {L : Op n} {G : P n → ℂ} (hL : L.Admissible U) (hc : ContDiffOn ℝ ∞ L.c U)
    (hG : GreenKernel L U G) {k l : E n → ℂ} (hk : ContDiff ℝ ∞ k) (hl : ContDiff ℝ ∞ l)
    (hk₀ : ∀ x ∈ U, k x ≠ 0) (hl₀ : ∀ x ∈ U, l x ≠ 0)
    {f : E n → ℂ} (hf : MemLp f 2 volume) (hfc : HasCompactSupport f) (hfU : tsupport f ⊆ U)
    {φ : E n → ℂ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    (∫ x, kernelOp U (n6ReferenceKernel G k l) f x * (n6ReferenceOp L k l).appT φ x) =
      ∫ x, f x * φ x := by
  let K := tsupport f
  let F := fun x => (l x)⁻¹ * f x
  let ψ := fun x => l x * φ x
  obtain ⟨B, -, hB⟩ := n6_ref_mul_bdd hfc hl.continuous (fun x hx => hl₀ x (hfU hx))
  have hF : MemLp F 2 volume :=
    (n6_ref_mul_input hl.continuous hf (fun _ hx => image_eq_zero_of_notMem_tsupport hx) hB).1
  have hFc : HasCompactSupport F := hfc.mul_left
  have hFU : tsupport F ⊆ U := tsupport_mul_subset_right.trans hfU
  have hψ : ContDiff ℝ ∞ ψ := hl.mul hφ
  have hψc : HasCompactSupport ψ := hφc.mul_left
  have hψU : tsupport ψ ⊆ U := tsupport_mul_subset_right.trans hφU
  calc
    _ = ∫ x, kernelOp U G F x * L.appT ψ x := by
      apply integral_congr_ae
      exact .of_forall fun x => by
        change kernelOp U (n6ReferenceKernel G k l) f x * (n6ReferenceOp L k l).appT φ x =
          kernelOp U G F x * L.appT ψ x
        by_cases hx : x ∈ U
        · rw [n6_reference_kernelOp,
            n6_reference_appT hL hc hk hl.contDiffOn hk₀ hl₀ hφ.contDiffOn x hx]
          change (k x)⁻¹ * kernelOp U G F x * (k x * L.appT ψ x) = _
          have hx₀ := hk₀ x hx
          field_simp
        · rw [(PU.app_appT_zero _ (fun h => hx (hφU h))).2,
            (PU.app_appT_zero _ (fun h => hx (hψU h))).2, mul_zero, mul_zero]
    _ = ∫ x, F x * ψ x := hG.right_inv F hF hFc hFU ψ hψ hψc hψU
    _ = _ := by
      apply integral_congr_ae
      exact .of_forall fun x => by
        change ((l x)⁻¹ * f x) * (l x * φ x) = f x * φ x
        by_cases hx : x ∈ U
        · have hx₀ := hl₀ x hx
          field_simp
        · simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hfU h))]

private theorem n6_reference_localL2 {U V : Opens (E n)} {X : Set (P n)}
    (hX : X ⊆ (U : Set (E n)) ×ˢ (V : Set (E n)))
    {G : P n → ℂ} (hF : L2LocOn X G) {k l : E n → ℂ} (hk : Continuous k) (hl : Continuous l)
    (hk₀ : ∀ x ∈ U, k x ≠ 0) (hl₀ : ∀ x ∈ V, l x ≠ 0) :
    L2LocOn X (n6ReferenceKernel G k l) := by
  intro K hK hKc
  have hK₁ : Prod.fst '' K ⊆ U := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hX (hK hp)).1
  have hK₂ : Prod.snd '' K ⊆ V := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hX (hK hp)).2
  obtain ⟨A, hA₀, hA⟩ :=
    n6_ref_mul_bdd (hKc.image continuous_fst) hk (fun x hx => hk₀ x (hK₁ hx))
  obtain ⟨B, hB₀, hB⟩ :=
    n6_ref_mul_bdd (hKc.image continuous_snd) hl (fun x hx => hl₀ x (hK₂ hx))
  have hg := hF K hK hKc
  have hkM : AEStronglyMeasurable (fun p : P n => (k p.1)⁻¹) (volume.restrict K) :=
    (hk.measurable.comp measurable_fst).inv.aestronglyMeasurable
  have hlM : AEStronglyMeasurable (fun p : P n => (l p.2)⁻¹) (volume.restrict K) :=
    (hl.measurable.comp measurable_snd).inv.aestronglyMeasurable
  refine hg.of_le_mul (c := A * B) (hkM.mul (hg.aestronglyMeasurable.mul hlM)) ?_
  filter_upwards [ae_restrict_mem hKc.isClosed.measurableSet] with p hp
  rw [n6ReferenceKernel, norm_mul, norm_mul, mul_comm ‖G p‖, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (hA p.1 (mem_image_of_mem _ hp)) (hB p.2 (mem_image_of_mem _ hp))
      (norm_nonneg _) hA₀) (norm_nonneg _)

theorem n6_reference_kernel_offDiag {U : Opens (E n)} {L : Op n} {G : P n → ℂ}
    (hG : GreenKernel L U G) {k l : E n → ℂ} (hk : Continuous k) (hl : Continuous l)
    (hk₀ : ∀ x ∈ U, k x ≠ 0) (hl₀ : ∀ x ∈ U, l x ≠ 0) :
    L2LocOn (((U : Set (E n)) ×ˢ (U : Set (E n))) ∩ LocalCalderon.Thm21.offDiag)
      (n6ReferenceKernel G k l) := by
  exact n6_reference_localL2 inter_subset_left hG.offDiag_l2 hk hl hk₀ hl₀

private theorem n6_reference_jet (L : Op n) {k l u : E n → ℂ}
    {Du D : E n → E n →L[ℝ] ℂ} {D2u D2 : E n → E n →L[ℝ] E n →L[ℝ] ℂ}
    {x : E n} (hk : ContDiffAt ℝ 2 k x)
    (hD : ∀ v, D x v = k x * Du x v + fderiv ℝ k x v * u x)
    (hD2 : ∀ v w, D2 x v w = k x * D2u x v w + fderiv ℝ k x v * Du x w +
      fderiv ℝ k x w * Du x v + fderiv ℝ (fderiv ℝ k) x v w * u x) :
    (n6ReferenceOp L k l).jet u Du D2u x = l x * L.jet (fun y => k y * u y) D D2 x := by
  have hdk (i : Fin n) : fderiv ℝ k x (axis i) = d1 k i x := rfl
  have hd₂ (i j : Fin n) : fderiv ℝ (fderiv ℝ k) x (axis i) (axis j) = d2 k i j x :=
    (PU.d2_eq_fderiv hk i j).symm
  simp only [Op.jet, n6ReferenceOp, PU.Op.app_eq_d _ hk, Matrix.smul_apply, smul_eq_mul,
    hD, hD2, hdk, hd₂,
    Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    mul_add, add_mul, sub_mul, mul_sub, neg_mul, mul_neg]
  rw [Finset.sum_comm (f := fun i j => l x * (L.a x j i * d1 k j x) * Du x (axis i))]
  simp only [mul_assoc, mul_left_comm (k x)]
  ring_nf
  have e (f g : Fin n → Fin n → ℂ) (h : ∀ i j, f i j = g i j) :
      (∑ i, ∑ j, f i j) = ∑ i, ∑ j, g i j :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h i j
  rw [e (fun i j => l x * L.a x i j * k x * D2u x (axis i) (axis j))
    (fun i j => l x * k x * L.a x i j * D2u x (axis i) (axis j)) (fun _ _ => by ring),
    e (fun i j => l x * L.a x i j * d2 k i j x * u x)
    (fun i j => l x * u x * L.a x i j * d2 k i j x) (fun _ _ => by ring)]
  ring

/-- Both inverse properties of the Green kernel are preserved by reference
normalization, including the left inverse on weak Sobolev jets. -/
theorem n6_reference_isGreenKernel [NeZero n] {U : Opens (E n)}
    {L : Op n} {G : P n → ℂ} (hL : L.Admissible U) (hc : ContDiffOn ℝ ∞ L.c U)
    (hG : GreenKernel L U G) {k l : E n → ℂ} (hk : ContDiff ℝ ∞ k) (hl : ContDiff ℝ ∞ l)
    (hk₀ : ∀ x ∈ U, k x ≠ 0) (hl₀ : ∀ x ∈ U, l x ≠ 0) :
    GreenKernel (n6ReferenceOp L k l) U (n6ReferenceKernel G k l) := by
  refine ⟨n6_reference_kernel_bounded hG hk.continuous hl.continuous hk₀ hl₀,
    fun f hf hfc hfU φ hφ hφc hφU =>
      n6_reference_kernel_right_inv hL hc hG hk hl hk₀ hl₀ hf hfc hfU hφ hφc hφU,
    ?_, n6_reference_kernel_offDiag hG hk.continuous hl.continuous hk₀ hl₀⟩
  intro u Du D2u hu huc huU
  obtain ⟨D, D2, hH2, hD, hD2⟩ := n6_h2Loc_mul hu hk
  let w := fun y => k y * u y
  have hwc : HasCompactSupport w := huc.mul_left
  have hwU : tsupport w ⊆ U := tsupport_mul_subset_right.trans huU
  have hleft := hG.left_inv w D D2 hH2 hwc hwU
  filter_upwards [hleft, ae_restrict_mem U.isOpen.measurableSet] with x hw hx
  rw [n6_reference_kernelOp]
  have he : ∀ y ∈ (U : Set (E n)), (l y)⁻¹ * (n6ReferenceOp L k l).jet u Du D2u y =
      L.jet w D D2 y := by
    intro y hy
    rw [n6_reference_jet L (hk.contDiffAt.of_le (by simp)) (hD y) (hD2 y),
      ← mul_assoc, inv_mul_cancel₀ (hl₀ y hy), one_mul]
  have hInt : kernelOp U G (fun y => (l y)⁻¹ * (n6ReferenceOp L k l).jet u Du D2u y) x =
      kernelOp U G (L.jet w D D2) x := by
    unfold kernelOp
    exact setIntegral_congr_fun U.isOpen.measurableSet (fun y hy => congrArg (G (x, y) * ·) (he y hy))
  rw [hInt, hw]
  change (k x)⁻¹ * (k x * u x) = u x
  rw [← mul_assoc, inv_mul_cancel₀ (hk₀ x hx), one_mul]


section Rectangles

open Thm21.Cross
open scoped Manifold

variable [NeZero n] {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M]

/-- Away from the pole the global representation gives the homogeneous equation
on an arbitrary product of separated coordinate patches. -/
theorem n6_green_rect_x {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} {q : M → ℂ} (hA : SmoothForm A) (hq : MemLp q ⊤ μ)
    {G : M × M → ℂ}
    (hGt : ∀ F : M → ℂ, MemLp F 2 μ → ∀ u Du, WeakDirichlet g μ (-A) q u Du F →
      u =ᵐ[μ] fun y => ∫ x, G (x, y) * F x ∂μ)
    (c d : CoordPatch n M) {V W : Set (E n)} (hW : IsOpen W)
    (hVc : IsCompact (closure V)) (hWc : IsCompact (closure W))
    (hVU : closure V ⊆ (c.U : Set (E n))) (hWU : closure W ⊆ (d.U : Set (E n)))
    (hsep : Disjoint (c.φ '' closure V) (d.φ '' closure W))
    (hG : MemLp G 2 ((μ.restrict (c.φ '' closure V)).prod (μ.restrict (d.φ '' closure W))))
    {φ : P n → ℂ} (hφ : TestOn (V ×ˢ W) φ) :
    ∫ p, G (c.φ p.1, d.φ p.2) * inX (patchOp c g A q).appT φ p = 0 := by
  have : IsFiniteMeasure μ := hμ.isFiniteMeasure
  let T := (patchOp c g A q).appT
  let H : P n → ℂ := fun p => G (c.φ p.1, d.φ p.2)
  let X := c.φ '' closure V
  let Y := d.φ '' closure W
  have hXc : IsCompact X := hVc.image_of_continuousOn (c.smooth.continuousOn.mono hVU)
  have hYc : IsCompact Y := hWc.image_of_continuousOn (d.smooth.continuousOn.mono hWU)
  have hrect := G11.memLp_read_rect hμ c d hVc hWc hVU hWU hG
  have hL : MemLp H 2 (volume.restrict (V ×ˢ W)) := by
    rw [volume_restrict_rect]
    exact hrect.mono_measure (Measure.prod_mono (Measure.restrict_mono subset_closure le_rfl)
      (Measure.restrict_mono subset_closure le_rfl))
  have hAdm := G11.patchOp_admissible hμ c hA hq
  have hT := GK.goodOp_mono (goodOp_appT hAdm c.U.isOpen) (subset_closure.trans hVU)
  have hTX := GK.goodX_mono (goodX_appT hAdm c.U.isOpen) (subset_closure.trans hVU)
  have hVf : volume V ≠ ⊤ := ne_top_of_le_ne_top hVc.measure_lt_top.ne (measure_mono subset_closure)
  have hWf : volume W ≠ ⊤ := ne_top_of_le_ne_top hWc.measure_lt_top.ne (measure_mono subset_closure)
  rw [integral_inX_eq hTX (prod_mono le_rfl (subset_univ _)) hφ]
  apply prod_of_fibre_x hTX hVf hWf hL _ hφ
  apply ae_fibre_x hT hW hVf hWf hL
  intro ψ χ hψ hχ
  have hψU : TestFn c.U ψ := ⟨hψ.1, hψ.2.1, hψ.2.2.trans (subset_closure.trans hVU)⟩
  have hχU : tsupport χ ⊆ (d.U : Set (E n)) := hχ.2.2.trans (subset_closure.trans hWU)
  let a := T ψ
  let b := χ
  have ha0 : ∀ x ∉ V, a x = 0 := fun x hx => hT.zero ψ hψ x (fun ht => hx (hψ.2.2 ht))
  have hb0 : ∀ y ∉ W, b y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport (fun ht => hy (hχ.2.2 ht))
  obtain ⟨ha, ha', Du, hu⟩ := G11.patch_smooth_test_lift hμ hA hq c hψU
  have hb := GK.memLp_two_cont hχ.1 hχ.2.1
  have hb' := G11.Fsrc_memLp hμ d hb hχ.2.1 hχU
  let α := G11.Fsrc g c a
  let ζ := G11.Fsrc g d b
  have hα : ∀ x ∉ X, α x = 0 :=
    G11.Fsrc_zero_off_image c (fun x hx => ha0 x (fun ht => hx (subset_closure ht)))
  have hζ : ∀ y ∉ Y, ζ y = 0 :=
    G11.Fsrc_zero_off_image d (fun y hy => hb0 y (fun ht => hy (subset_closure ht)))
  have hzero : ∀ y ∈ Y, G11.patchExt c ψ y = 0 := by
    intro y hy
    have hnX : y ∉ X := fun hx => Set.disjoint_left.mp hsep hx hy
    by_cases hyU : y ∈ c.φ '' (c.U : Set (E n))
    · obtain ⟨x, hx, rfl⟩ := hyU
      rw [G11.patchExt_apply c ψ hx]
      exact image_eq_zero_of_notMem_tsupport (fun ht => hnX
        (mem_image_of_mem _ (subset_closure (hψ.2.2 ht))))
    · simp [G11.patchExt, indicator_of_notMem hyU]
  have hI : Integrable (fun p => G p * (α p.1 * ζ p.2)) ((μ.restrict X).prod (μ.restrict Y)) :=
    hG.integrable_mul (G11.memLp_tensor_two (ha'.restrict X) (hb'.restrict Y))
  have hInt : (∫ p, G p * (α p.1 * ζ p.2) ∂(μ.prod μ)) = 0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := X ×ˢ Y)]
    · rw [← Measure.prod_restrict, integral_prod_symm _ hI]
      apply integral_eq_zero_of_ae
      have heq := ae_restrict_of_ae (s := Y) (hGt α ha' _ _ hu)
      filter_upwards [heq, ae_restrict_mem hYc.isClosed.measurableSet] with y hy hyY
      change (∫ x in X, G (x, y) * (α x * ζ y) ∂μ) = 0
      have ee : (fun x => G (x, y) * (α x * ζ y)) =
          (fun x => G (x, y) * α x * ζ y) := by funext x; ring
      rw [ee, integral_mul_const, setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => by rw [hα x hx, mul_zero]), ← hy, hzero y hyY, zero_mul]
    · intro p hp
      by_cases hx : p.1 ∈ X
      · simp [hζ p.2 (fun hy => hp ⟨hx, hy⟩)]
      · simp [hα p.1 hx]
  have hfull := (G11.integral_tensor_Fsrc hμ c d hVc hWc hVU hWU
    (fun x hx => ha0 x (fun ht => hx (subset_closure ht)))
    (fun y hy => hb0 y (fun ht => hy (subset_closure ht))) ha hb hG).symm.trans hInt
  calc
    _ = ∫ p in V ×ˢ W, H p * (a p.1 * b p.2) := by simp only [H, T, a, b, mul_comm (χ _)]
    _ = ∫ p, H p * (a p.1 * b p.2) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro p hp
      by_cases hx : p.1 ∈ V
      · simp [hb0 p.2 (fun hy => hp ⟨hx, hy⟩)]
      · simp [ha0 p.1 hx]
    _ = 0 := hfull



/-- Both equations for the actual global Green kernel hold on separated chart
rectangles, without requiring one coordinate patch for both points. -/
theorem n6_green_rect_joint {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} {q : M → ℂ} (hA : SmoothForm A) (hq : MemLp q ⊤ μ)
    {G : M × M → ℂ} (hG : IsGreen g μ A q G)
    (c d : CoordPatch n M) {V W : Set (E n)} (hV : IsOpen V) (hW : IsOpen W)
    (hVc : IsCompact (closure V)) (hWc : IsCompact (closure W))
    (hVU : closure V ⊆ (c.U : Set (E n))) (hWU : closure W ⊆ (d.U : Set (E n)))
    (hsep : Disjoint (c.φ '' closure V) (d.φ '' closure W)) :
    WeakJoint (patchOp c g A q).appT (patchOp d g A q).app (V ×ˢ W)
      (fun p => G (c.φ p.1, d.φ p.2)) := by
  have : IsFiniteMeasure μ := hμ.isFiniteMeasure
  have hXc := hVc.image_of_continuousOn (c.smooth.continuousOn.mono hVU)
  have hYc := hWc.image_of_continuousOn (d.smooth.continuousOn.mono hWU)
  have hmem := hG.separated _ _ hXc hYc hsep
  have hM : MemLp (fun p => G (c.φ p.1, d.φ p.2)) 2 (volume.restrict (V ×ˢ W)) := by
    rw [volume_restrict_rect]
    exact (G11.memLp_read_rect hμ c d hVc hWc hVU hWU hmem).mono_measure
      (Measure.prod_mono (Measure.restrict_mono subset_closure le_rfl)
        (Measure.restrict_mono subset_closure le_rfl))
  refine ⟨fun K hK _ => hM.mono_measure (Measure.restrict_mono hK le_rfl), fun φ hφ => ⟨?_, ?_⟩⟩
  · exact n6_green_rect_x hμ hA hq hG.transpose c d hW hVc hWc hVU hWU hsep hmem hφ
  · let ψ := φ ∘ Prod.swap
    have hψ : TestOn (W ×ˢ V) ψ := by
      refine ⟨hφ.1.comp (contDiff_snd.prodMk contDiff_fst), hφ.2.1.comp_homeomorph (Homeomorph.prodComm _ _), ?_⟩
      intro p hp
      have h := hφ.2.2 (tsupport_comp_subset_preimage φ continuous_swap hp)
      exact ⟨h.2, h.1⟩
    have hneg : SmoothForm (-A) := fun x i => (hA x i).neg
    have hGt : ∀ F : M → ℂ, MemLp F 2 μ → ∀ u Du, WeakDirichlet g μ (-(-A)) q u Du F →
        u =ᵐ[μ] fun y => ∫ x, G (y, x) * F x ∂μ := by
      intro F hF u Du hu
      exact hG.forward F hF u Du (by simpa using hu)
    have hswap : MemLp (fun p : M × M => G (p.2, p.1)) 2
        ((μ.restrict (d.φ '' closure W)).prod (μ.restrict (c.φ '' closure V))) :=
      hmem.comp_measurePreserving Measure.measurePreserving_swap
    have hX := n6_green_rect_x hμ hneg hq hGt d c hV hWc hVc hWU hVU hsep.symm hswap hψ
    have hs (p : P n) :
        inX (patchOp d g (-A) q).appT ψ p = inY (patchOp d g A q).app φ p.swap := by
      apply n4_patch_appT_neg_eq_app hA d
      · exact hφ.1.comp (contDiff_const.prodMk contDiff_id)
      · intro y hy
        exact hWU (subset_closure (hφ.2.2 (tsupport_slice_snd_subset p.2 hy)).2)
    calc
      _ = ∫ p : P n, G (c.φ p.swap.1, d.φ p.swap.2) *
          inY (patchOp d g A q).app φ p.swap := by
        simp only [Measure.volume_eq_prod]
        exact (integral_prod_swap _).symm
      _ = 0 := by simpa only [Prod.fst_swap, Prod.snd_swap, hs] using hX

private theorem n6_ae_map_iff_on {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {f : X → Y} (hf : AEMeasurable f μ)
    {s : Set X} (hs : MeasurableSet s) (hm : ∀ᵐ x ∂μ, x ∈ s)
    (hemb : MeasurableEmbedding (fun x : s => f x)) {Q : Y → Prop} :
    (∀ᵐ y ∂μ.map f, Q y) ↔ ∀ᵐ x ∂μ, Q (f x) := by
  let ν := Measure.comap (Subtype.val : s → X) μ
  have hval : MeasurableEmbedding (Subtype.val : s → X) := MeasurableEmbedding.subtypeVal hs
  have hmap : ν.map Subtype.val = μ := by
    rw [hval.map_comap, Subtype.range_coe, Measure.restrict_eq_self_of_ae_mem hm]
  have he' : f =ᵐ[ν.map Subtype.val] hf.mk f := by
    rw [hmap]
    exact hf.ae_eq_mk
  have he : f ∘ (Subtype.val : s → X) =ᵐ[ν] hf.mk f ∘ Subtype.val :=
    (Measure.tendsto_ae_map hval.measurable.aemeasurable) he' 
  have hcomp : μ.map f = ν.map (fun x : s => f x) := by
    calc
      _ = μ.map (hf.mk f) := Measure.map_congr hf.ae_eq_mk
      _ = (ν.map Subtype.val).map (hf.mk f) := congrArg (Measure.map (hf.mk f)) hmap.symm
      _ = ν.map (hf.mk f ∘ Subtype.val) := Measure.map_map hf.measurable_mk hval.measurable
      _ = _ := Measure.map_congr he.symm
  rw [hcomp, hemb.ae_map_iff]
  have hp : (∀ᵐ x ∂μ.restrict s, Q (f x)) ↔ ∀ᵐ x : s ∂ν, Q (f x) := ae_restrict_iff_subtype hs
  rw [Measure.restrict_eq_self_of_ae_mem hm] at hp
  exact hp.symm

/-- Product null sets can be read and pushed forward by a pair of charts. -/
theorem n6_rect_ae_iff {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    (c d : CoordPatch n M) {K T : Set (E n)} (hK : IsCompact K) (hT : IsCompact T)
    (hKU : K ⊆ (c.U : Set (E n))) (hTU : T ⊆ (d.U : Set (E n)))
    {Q : M × M → Prop} :
    (∀ᵐ p ∂((μ.restrict (c.φ '' K)).prod (μ.restrict (d.φ '' T))), Q p) ↔
      ∀ᵐ p ∂((volume.restrict K).prod (volume.restrict T)), Q (c.φ p.1, d.φ p.2) := by
  let ρ := (GP.patchMeasure g c).restrict K
  let σ := (GP.patchMeasure g d).restrict T
  have hr : ρ.map c.φ = μ.restrict (c.φ '' K) := G11.patchMeasure_restrict_map hμ c hK hKU
  have hs : σ.map d.φ = μ.restrict (d.φ '' T) := G11.patchMeasure_restrict_map hμ d hT hTU
  have hφr : AEMeasurable c.φ ρ := (GP.aemeasurable_phi g c).mono_measure Measure.restrict_le_self
  have hφs : AEMeasurable d.φ σ := (GP.aemeasurable_phi g d).mono_measure Measure.restrict_le_self
  letI : IsFiniteMeasure μ := hμ.isFiniteMeasure
  letI : IsFiniteMeasure σ := ⟨by
    have hh : σ.map d.φ univ < ⊤ := by rw [hs]; exact measure_lt_top _ _
    rwa [Measure.map_apply_of_aemeasurable hφs MeasurableSet.univ, preimage_univ] at hh⟩
  rw [← hr, ← hs, Measure.map_prod_map_of_aemeasurable ρ σ hφr hφs]
  have hprod : AEMeasurable (Prod.map c.φ d.φ) (ρ.prod σ) := by fun_prop
  let V := (c.U : Set (E n)) ×ˢ (d.U : Set (E n))
  have hV : MeasurableSet V := (c.U.isOpen.prod d.U.isOpen).measurableSet
  have hρV : ∀ᵐ x ∂ρ, x ∈ (c.U : Set (E n)) :=
    (ae_restrict_mem hK.measurableSet : ∀ᵐ x ∂(GP.patchMeasure g c).restrict K, x ∈ K).mono hKU
  have hσV : ∀ᵐ x ∂σ, x ∈ (d.U : Set (E n)) :=
    (ae_restrict_mem hT.measurableSet : ∀ᵐ x ∂(GP.patchMeasure g d).restrict T, x ∈ T).mono hTU
  have haeV : ∀ᵐ p ∂(ρ.prod σ), p ∈ V := by
    apply (Measure.ae_prod_iff_ae_ae hV).mpr
    filter_upwards [hρV] with x hx
    filter_upwards [hσV] with y hy
    exact ⟨hx, hy⟩
  have hEmb : MeasurableEmbedding (fun p : V => Prod.map c.φ d.φ p) :=
    ((GP.measurableEmbedding c).prodMap (GP.measurableEmbedding d)).comp
      (MeasurableEquiv.Set.prod (c.U : Set (E n)) (d.U : Set (E n))).measurableEmbedding
  rw [n6_ae_map_iff_on hprod hV haeV hEmb]
  obtain ⟨a, _, ha⟩ := G11.restrict_le_smul_patchMeasure g c hK hKU
  obtain ⟨b, _, hb⟩ := G11.restrict_le_smul_patchMeasure g d hT hTU
  have hle := Measure.prod_mono ha hb
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul] at hle
  have hρ : ρ ≪ volume.restrict K := by
    change ((GP.patchMeasure g c).restrict K) ≪ _
    rw [GP.patchMeasure, restrict_withDensity hK.measurableSet,
      Measure.restrict_restrict hK.measurableSet, inter_eq_left.2 hKU]
    exact withDensity_absolutelyContinuous _ _
  have hσ : σ ≪ volume.restrict T := by
    change ((GP.patchMeasure g d).restrict T) ≪ _
    rw [GP.patchMeasure, restrict_withDensity hT.measurableSet,
      Measure.restrict_restrict hT.measurableSet, inter_eq_left.2 hTU]
    exact withDensity_absolutelyContinuous _ _
  exact ⟨fun h => h.filter_mono ((ae_mono hle).trans (Measure.ae_smul_measure_le _)),
    fun h => h.filter_mono (hρ.prod hσ).ae_le⟩

theorem n6_coordImage_open (c : CoordPatch n M) {V : Set (E n)} (hV : IsOpen V)
    (hVU : V ⊆ c.U) : IsOpen (c.φ '' V) := by
  have he : c.φ '' V = c.φ '' (c.U : Set (E n)) ∩ c.ψ ⁻¹' V := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hVU hy, rfl⟩, by rwa [mem_preimage, c.left_inv y (hVU hy)]⟩
    · rintro ⟨⟨y, hy, rfl⟩, hyr⟩
      exact ⟨y, by simpa only [mem_preimage, c.left_inv y hy] using hyr, rfl⟩
  rw [he]
  exact c.inv_smooth.continuousOn.isOpen_inter_preimage c.isOpen_image hV

private theorem n6_chart_map_restrict_open {g : Metric n M} {μ : Measure M}
    (hμ : MetricVolume g μ) (c : CoordPatch n M) {V : Set (E n)} (hV : IsOpen V)
    (hVU : V ⊆ c.U) :
    ((GP.patchMeasure g c).restrict V).map c.φ = μ.restrict (c.φ '' V) := by
  have hm := (n6_coordImage_open c hV hVU).measurableSet
  have he : (GP.patchMeasure g c).restrict (c.φ ⁻¹' (c.φ '' V)) =
      (GP.patchMeasure g c).restrict V := by
    apply Measure.restrict_congr_set
    have hu : ∀ᵐ y ∂(GP.patchMeasure g c), y ∈ (c.U : Set (E n)) :=
      (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem c.U.isOpen.measurableSet)
    filter_upwards [hu] with y hy
    constructor
    · rintro ⟨z, hz, he⟩
      have eq : y = z := by rw [← c.left_inv y hy, ← c.left_inv z (hVU hz), he]
      simpa [eq] using hz
    · intro hyV
      exact mem_image_of_mem _ hyV
  rw [← he, ← Measure.restrict_map_of_aemeasurable (GP.aemeasurable_phi g c) hm,
    ← GP.restrict_eq_map hμ c, Measure.restrict_restrict hm,
    inter_eq_left.2 (image_mono hVU)]

/-- A pair of chart changes preserves null sets on arbitrary open subdomains. -/
theorem n6_rect_ae_iff_open_domain {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    (c d : CoordPatch n M) {V W : Set (E n)} (hV : IsOpen V) (hW : IsOpen W)
    (hVU : V ⊆ (c.U : Set (E n))) (hWU : W ⊆ (d.U : Set (E n)))
    {Q : M × M → Prop} :
    (∀ᵐ p ∂((μ.prod μ).restrict ((c.φ '' V) ×ˢ (d.φ '' W))), Q p) ↔
      ∀ᵐ p ∂(volume.restrict (V ×ˢ W)), Q (c.φ p.1, d.φ p.2) := by
  have : IsFiniteMeasure μ := hμ.isFiniteMeasure
  rw [← Measure.prod_restrict, volume_restrict_rect]
  let ρ := (GP.patchMeasure g c).restrict V
  let σ := (GP.patchMeasure g d).restrict W
  have hr : ρ.map c.φ = μ.restrict (c.φ '' V) := n6_chart_map_restrict_open hμ c hV hVU
  have hs : σ.map d.φ = μ.restrict (d.φ '' W) := n6_chart_map_restrict_open hμ d hW hWU
  have hφr : AEMeasurable c.φ ρ := (GP.aemeasurable_phi g c).mono_measure Measure.restrict_le_self
  have hφs : AEMeasurable d.φ σ := (GP.aemeasurable_phi g d).mono_measure Measure.restrict_le_self
  letI : IsFiniteMeasure σ := ⟨by
    have hh : σ.map d.φ univ < ⊤ := by rw [hs]; exact measure_lt_top _ _
    rwa [Measure.map_apply_of_aemeasurable hφs MeasurableSet.univ, preimage_univ] at hh⟩
  rw [← hr, ← hs, Measure.map_prod_map_of_aemeasurable ρ σ hφr hφs]
  have hprod : AEMeasurable (Prod.map c.φ d.φ) (ρ.prod σ) := by fun_prop
  let U := (c.U : Set (E n)) ×ˢ (d.U : Set (E n))
  have hU : MeasurableSet U := (c.U.isOpen.prod d.U.isOpen).measurableSet
  have hρV : ∀ᵐ x ∂ρ, x ∈ (c.U : Set (E n)) :=
    (ae_restrict_mem hV.measurableSet : ∀ᵐ x ∂ρ, x ∈ V).mono hVU
  have hσV : ∀ᵐ x ∂σ, x ∈ (d.U : Set (E n)) :=
    (ae_restrict_mem hW.measurableSet : ∀ᵐ x ∂σ, x ∈ W).mono hWU
  have haeU : ∀ᵐ p ∂(ρ.prod σ), p ∈ U := by
    apply (Measure.ae_prod_iff_ae_ae hU).mpr
    filter_upwards [hρV] with x hx
    filter_upwards [hσV] with y hy
    exact ⟨hx, hy⟩
  have hEmb : MeasurableEmbedding (fun p : U => Prod.map c.φ d.φ p) :=
    ((GP.measurableEmbedding c).prodMap (GP.measurableEmbedding d)).comp
      (MeasurableEquiv.Set.prod (c.U : Set (E n)) (d.U : Set (E n))).measurableEmbedding
  rw [n6_ae_map_iff_on hprod hU haeU hEmb]
  have hρ : ρ ≪ volume.restrict V := by
    change ((GP.patchMeasure g c).restrict V) ≪ _
    rw [GP.patchMeasure, restrict_withDensity hV.measurableSet,
      Measure.restrict_restrict hV.measurableSet, inter_eq_left.2 hVU]
    exact withDensity_absolutelyContinuous _ _
  have hσ : σ ≪ volume.restrict W := by
    change ((GP.patchMeasure g d).restrict W) ≪ _
    rw [GP.patchMeasure, restrict_withDensity hW.measurableSet,
      Measure.restrict_restrict hW.measurableSet, inter_eq_left.2 hWU]
    exact withDensity_absolutelyContinuous _ _
  have hr' := (GP.patchMeasure_ac_restrict g c).restrict V
  have hs' := (GP.patchMeasure_ac_restrict g d).restrict W
  rw [Measure.restrict_restrict hV.measurableSet, inter_eq_left.mpr hVU] at hr'
  rw [Measure.restrict_restrict hW.measurableSet, inter_eq_left.mpr hWU] at hs'
  exact ⟨fun h => h.filter_mono (hr'.prod hs').ae_le, fun h => h.filter_mono (hρ.prod hσ).ae_le⟩

theorem n6_rect_ae_iff_open {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    (c d : CoordPatch n M) {V W : Set (E n)} (hV : IsOpen V) (hW : IsOpen W)
    (_hVc : IsCompact (closure V)) (_hWc : IsCompact (closure W))
    (hVU : closure V ⊆ (c.U : Set (E n))) (hWU : closure W ⊆ (d.U : Set (E n)))
    {Q : M × M → Prop} :
    (∀ᵐ p ∂((μ.prod μ).restrict ((c.φ '' V) ×ˢ (d.φ '' W))), Q p) ↔
      ∀ᵐ p ∂(volume.restrict (V ×ˢ W)), Q (c.φ p.1, d.φ p.2) :=
    n6_rect_ae_iff_open_domain hμ c d hV hW (subset_closure.trans hVU) (subset_closure.trans hWU)

/-- Product unique continuation in manifold chart rectangles. -/
theorem n6_product_ucp {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {Ω O : Set (M × M)} (hΩ : IsConnected Ω)
    {F : M × M → ℂ} (hO : IsOpen O) (hOne : O.Nonempty) (hOΩ : O ⊆ Ω)
    (hF : F =ᵐ[(μ.prod μ).restrict O] 0)
    (hrect : ∀ p ∈ Ω, ∃ (c d : CoordPatch n M) (V W : Set (E n)) (L₁ L₂ : Op n),
      IsOpen V ∧ IsOpen W ∧ IsConnected V ∧ IsConnected W ∧
      IsCompact (closure V) ∧ IsCompact (closure W) ∧
      closure V ⊆ c.U ∧ closure W ⊆ d.U ∧
      p ∈ (c.φ '' V) ×ˢ (d.φ '' W) ∧ (c.φ '' V) ×ˢ (d.φ '' W) ⊆ Ω ∧
      L₁.Admissible c.U ∧ L₂.Admissible d.U ∧
      WeakJoint L₁.appT L₂.app (V ×ˢ W) (fun z => F (c.φ z.1, d.φ z.2))) :
    F =ᵐ[(μ.prod μ).restrict Ω] 0 := by
  letI : SecondCountableTopology (EuclideanHalfSpace n) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin n) // 0 ≤ x 0})
  letI : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace n) M
  let Z := {p : M × M | ∃ V, IsOpen V ∧ p ∈ V ∧ F =ᵐ[(μ.prod μ).restrict V] 0}
  have hZ : IsOpen Z := isOpen_iff_forall_mem_open.mpr fun _ ⟨V, hV, hpV, hfV⟩ =>
    ⟨V, fun y hy => ⟨V, hV, hy, hfV⟩, hV, hpV⟩
  have hOZ : O ⊆ Z := fun _ hx => ⟨O, hO, hx, hF⟩
  have hΩZ : Ω ⊆ Z := by
    apply hΩ.isPreconnected.subset_of_closure_inter_subset hZ
      (hOne.mono (subset_inter hOΩ hOZ))
    rintro p ⟨hpcl, hpΩ⟩
    obtain ⟨c, d, V, W, L₁, L₂, hV, hW, hVc, hWc, hVK, hWK, hVU, hWU,
      hp, _, hL₁, hL₂, hJ⟩ := hrect p hpΩ
    let Y := (c.φ '' V) ×ˢ (d.φ '' W)
    have hY : IsOpen Y := (n6_coordImage_open c hV (subset_closure.trans hVU)).prod
      (n6_coordImage_open d hW (subset_closure.trans hWU))
    obtain ⟨w, hwY, hwZ⟩ := mem_closure_iff.mp hpcl Y hY hp
    obtain ⟨A, hA, hwA, hFA⟩ := hwZ
    let T : Set (E n × E n) := (V ×ˢ W) ∩ (Prod.map c.φ d.φ) ⁻¹' A
    have m₁ : MapsTo (Prod.fst : P n → E n) (V ×ˢ W) (c.U : Set (E n)) :=
      fun _ hx => hVU (subset_closure hx.1)
    have m₂ : MapsTo (Prod.snd : P n → E n) (V ×ˢ W) (d.U : Set (E n)) :=
      fun _ hx => hWU (subset_closure hx.2)
    have hMap : ContinuousOn (Prod.map c.φ d.φ) (V ×ˢ W) :=
      (c.smooth.continuousOn.comp continuous_fst.continuousOn m₁).prodMk
        (d.smooth.continuousOn.comp continuous_snd.continuousOn m₂)
    have hT : IsOpen T := hMap.isOpen_inter_preimage (hV.prod hW) hA
    have hTne : T.Nonempty := by
      obtain ⟨⟨x, hx, he₁⟩, ⟨y, hy, he₂⟩⟩ := hwY
      exact ⟨(x, y), ⟨hx, hy⟩, show (c.φ x, d.φ y) ∈ A by rwa [he₁, he₂]⟩
    have hFA' : ∀ᵐ x ∂((μ.prod μ).restrict Y), x ∈ A → F x = 0 := by
      have h := (ae_restrict_iff' (μ := μ.prod μ) hA.measurableSet).mp hFA
      exact ae_restrict_of_ae h
    have hTV := (n6_rect_ae_iff_open hμ c d hV hW hVK hWK hVU hWU).mp hFA'
    have hT0 : (fun z => F (c.φ z.1, d.φ z.2)) =ᵐ[volume.restrict T] 0 := by
      filter_upwards [ae_mono (Measure.restrict_mono (s := T) inter_subset_left le_rfl) hTV,
        ae_restrict_mem hT.measurableSet] with z hz zT
      exact hz zT.2
    have h0 := productUCP hL₁ hL₂ (hV.prod hW) (hVc.prod hWc)
      (prod_mono (subset_closure.trans hVU) (subset_closure.trans hWU)) hJ hT hTne inter_subset_left hT0
    exact ⟨Y, hY, hp, (n6_rect_ae_iff_open hμ c d hV hW hVK hWK hVU hWU).mpr h0⟩
  choose V hVo hVp hVzero using fun p : Ω => hΩZ p.2
  have hcover : Ω ⊆ ⋃ p : Ω, V p := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hVp ⟨x, hx⟩⟩
  obtain ⟨t, ht, htc⟩ := (IsLindelof.of_coe (s := Ω)).elim_countable_subcover V hVo hcover
  have hAE : F =ᵐ[(μ.prod μ).restrict (⋃ p ∈ t, V p)] 0 :=
    (ae_restrict_biUnion_iff V ht (fun x => F x = 0)).mpr (fun p _ => hVzero p)
  exact ae_restrict_of_ae_restrict_of_subset htc hAE

end Rectangles


private theorem n6_joint_cancel_left {k x y z : ℂ} (hk : k ≠ 0) :
    (k⁻¹ * (x * y)) * (k * z) = x * (y * z) := by field_simp

private theorem n6_joint_cancel_right {l x y z : ℂ} (hl : l ≠ 0) :
    (x * (y * l⁻¹)) * (l * z) = y * (x * z) := by field_simp

set_option maxHeartbeats 1500000 in
/-- Reference normalization is also valid when the two Green variables are
read in different charts. -/
theorem n6_reference_weakJoint [NeZero n] {U V : Opens (E n)} {X : Set (P n)}
    (hX : X ⊆ (U : Set (E n)) ×ˢ (V : Set (E n)))
    {L₁ L₂ : Op n} (hL₁ : L₁.Admissible U)
    (hc₁ : ContDiffOn ℝ ∞ L₁.c U)
    {G : P n → ℂ} (hG : WeakJoint L₁.appT L₂.app X G)
    {k₁ l₁ k₂ l₂ : E n → ℂ}
    (hk₁ : ContDiff ℝ ∞ k₁) (hl₁ : ContDiff ℝ ∞ l₁)
    (hk₂ : ContDiff ℝ ∞ k₂) (hl₂ : ContDiff ℝ ∞ l₂)
    (hk₁₀ : ∀ x ∈ U, k₁ x ≠ 0) (hl₁₀ : ∀ x ∈ U, l₁ x ≠ 0)
    (hl₂₀ : ∀ x ∈ V, l₂ x ≠ 0) :
    WeakJoint (n6ReferenceOp L₁ k₁ l₁).appT (n6ReferenceOp L₂ k₂ l₂).app X
      (n6ReferenceKernel G k₁ l₂) := by
  refine ⟨n6_reference_localL2 hX hG.1 hk₁.continuous hl₂.continuous hk₁₀ hl₂₀,
    fun φ hφ => ?_⟩
  let ψ₁ (p : P n) := (l₂ p.2)⁻¹ * (l₁ p.1 * φ p)
  let ψ₂ (p : P n) := (k₁ p.1)⁻¹ * (k₂ p.2 * φ p)
  have hψ₁ : TestOn X ψ₁ := by
    have hOpen : IsOpen ((Prod.snd : P n → E n) ⁻¹' (V : Set (E n))) := V.isOpen.preimage continuous_snd
    have hs : tsupport (fun p : P n => l₁ p.1 * φ p) ⊆ Prod.snd ⁻¹' V :=
      tsupport_mul_subset_right.trans (hφ.2.2.trans (fun _ hp => (hX hp).2))
    exact ⟨PU.contDiff_inv_mul hOpen (hl₂.comp contDiff_snd).contDiffOn
        (fun p hp => hl₂₀ p.2 hp) ((hl₁.comp contDiff_fst).mul hφ.1) hs,
      hφ.2.1.mul_left.mul_left, tsupport_mul_subset_right.trans
        (tsupport_mul_subset_right.trans hφ.2.2)⟩
  have hψ₂ : TestOn X ψ₂ := by
    have hOpen : IsOpen ((Prod.fst : P n → E n) ⁻¹' (U : Set (E n))) := U.isOpen.preimage continuous_fst
    have hs : tsupport (fun p : P n => k₂ p.2 * φ p) ⊆ Prod.fst ⁻¹' U :=
      tsupport_mul_subset_right.trans (hφ.2.2.trans (fun _ hp => (hX hp).1))
    exact ⟨PU.contDiff_inv_mul hOpen (hk₁.comp contDiff_fst).contDiffOn
        (fun p hp => hk₁₀ p.1 hp) ((hk₂.comp contDiff_snd).mul hφ.1) hs,
      hφ.2.1.mul_left.mul_left, tsupport_mul_subset_right.trans
        (tsupport_mul_subset_right.trans hφ.2.2)⟩
  constructor
  · rw [← (hG.2 ψ₁ hψ₁).1]
    apply integral_congr_ae
    exact .of_forall fun p => by
      change n6ReferenceKernel G k₁ l₂ p * inX (n6ReferenceOp L₁ k₁ l₁).appT φ p =
        G p * inX L₁.appT ψ₁ p
      by_cases hp : p ∈ tsupport φ
      · have hpU := (hX (hφ.2.2 hp)).1
        have hφs : ContDiff ℝ ∞ (fun x => φ (x, p.2)) :=
          hφ.1.comp (contDiff_id.prodMk contDiff_const)
        simp only [inX]
        rw [n6_reference_appT hL₁ hc₁ hk₁ hl₁.contDiffOn hk₁₀ hl₁₀ hφs.contDiffOn p.1 hpU]
        have he : L₁.appT (fun x => ψ₁ (x, p.2)) p.1 =
            (l₂ p.2)⁻¹ * L₁.appT (fun x => l₁ x * φ (x, p.2)) p.1 :=
          Cross.appT_cmul L₁ (l₂ p.2)⁻¹ (fun x => l₁ x * φ (x, p.2)) p.1
        rw [he]
        unfold n6ReferenceKernel
        exact n6_joint_cancel_left (hk₁₀ p.1 hpU)
      · rw [show inX (n6ReferenceOp L₁ k₁ l₁).appT φ p = 0 from
          Cross.appT_local _ (Cross.ev_slice_x hp), show inX L₁.appT ψ₁ p = 0 from
          Cross.appT_local _ (Cross.ev_slice_x (fun h => hp
            (tsupport_mul_subset_right (tsupport_mul_subset_right h)))), mul_zero, mul_zero]
  · rw [← (hG.2 ψ₂ hψ₂).2]
    apply integral_congr_ae
    exact .of_forall fun p => by
      change n6ReferenceKernel G k₁ l₂ p * inY (n6ReferenceOp L₂ k₂ l₂).app φ p =
        G p * inY L₂.app ψ₂ p
      by_cases hp : p ∈ tsupport φ
      · have hpV := (hX (hφ.2.2 hp)).2
        have hφs : ContDiff ℝ ∞ (fun y => φ (p.1, y)) :=
          hφ.1.comp (contDiff_const.prodMk contDiff_id)
        simp only [inY]
        rw [n6_reference_app L₂ (hk₂.contDiffAt.of_le (by simp)) (hφs.contDiffAt.of_le (by simp))]
        have he : L₂.app (fun y => ψ₂ (p.1, y)) p.2 =
            (k₁ p.1)⁻¹ * L₂.app (fun y => k₂ y * φ (p.1, y)) p.2 :=
          Cross.app_cmul L₂ (k₁ p.1)⁻¹ (fun y => k₂ y * φ (p.1, y)) p.2
        rw [he]
        unfold n6ReferenceKernel
        exact n6_joint_cancel_right (hl₂₀ p.2 hpV)
      · rw [show inY (n6ReferenceOp L₂ k₂ l₂).app φ p = 0 from
          Cross.app_local _ (Cross.ev_slice_y hp), show inY L₂.app ψ₂ p = 0 from
          Cross.app_local _ (Cross.ev_slice_y (fun h => hp
            (tsupport_mul_subset_right (tsupport_mul_subset_right h)))), mul_zero, mul_zero]


theorem n6_weakJoint_congr_coeff {U V : Opens (E n)} {X : Set (P n)}
    (hX : X ⊆ (U : Set (E n)) ×ˢ (V : Set (E n)))
    {L₁ L₂ K₁ K₂ : Op n} {F : P n → ℂ}
    (h₁ : ∀ x ∈ U, L₁.a x = K₁.a x ∧ L₁.b x = K₁.b x ∧ L₁.c x = K₁.c x)
    (h₂ : ∀ x ∈ V, L₂.a x = K₂.a x ∧ L₂.b x = K₂.b x ∧ L₂.c x = K₂.c x)
    (hF : WeakJoint L₁.appT L₂.app X F) : WeakJoint K₁.appT K₂.app X F := by
  refine ⟨hF.1, fun φ hφ => ?_⟩
  have h₁e (p : P n) : inX K₁.appT φ p = inX L₁.appT φ p := by
    by_cases hp : p ∈ tsupport φ
    · have hx := (hX (hφ.2.2 hp)).1
      symm
      apply _root_.LocalCalderon.Global.Thm21.appT_congr_eventually
      · intro i j
        filter_upwards [U.isOpen.mem_nhds hx] with x hx
        rw [(h₁ x hx).1]
      · intro i
        filter_upwards [U.isOpen.mem_nhds hx] with x hx
        rw [(h₁ x hx).2.1]
      · exact (h₁ p.1 hx).2.2
    · rw [show inX K₁.appT φ p = 0 from Cross.appT_local _ (Cross.ev_slice_x hp),
        show inX L₁.appT φ p = 0 from Cross.appT_local _ (Cross.ev_slice_x hp)]
  have h₂e (p : P n) : inY K₂.app φ p = inY L₂.app φ p := by
    by_cases hp : p ∈ tsupport φ
    · obtain ⟨ha, hb, hc⟩ := h₂ p.2 (hX (hφ.2.2 hp)).2
      unfold inY Op.app Op.jet
      rw [ha, hb, hc]
    · rw [show inY K₂.app φ p = 0 from Cross.app_local _ (Cross.ev_slice_y hp),
        show inY L₂.app φ p = 0 from Cross.app_local _ (Cross.ev_slice_y hp)]
  simpa only [h₁e, h₂e] using hF.2 φ hφ

theorem n6_weakJoint_sub {U V : Opens (E n)} {X : Set (P n)}
    (hX : X ⊆ (U : Set (E n)) ×ˢ (V : Set (E n)))
    {L₁ L₂ : Op n} (h₁ : L₁.Admissible U) (h₂ : L₂.Admissible V)
    {F G : P n → ℂ} (hF : WeakJoint L₁.appT L₂.app X F) (hG : WeakJoint L₁.appT L₂.app X G) :
    WeakJoint L₁.appT L₂.app X (F - G) := by
  refine ⟨fun K hK hc => (hF.1 K hK hc).sub (hG.1 K hK hc), fun φ hφ => ?_⟩
  obtain ⟨hxm, hxb, hx0⟩ := Cross.goodX_appT h₁ U.isOpen φ hφ.1 hφ.2.1
    (hφ.2.2.trans (hX.trans (prod_mono Subset.rfl (subset_univ _))))
  obtain ⟨hym, hyb, hy0⟩ := Cross.goodY_app h₂ V.isOpen φ hφ.1 hφ.2.1
    (hφ.2.2.trans (hX.trans (prod_mono (subset_univ _) Subset.rfl)))
  constructor
  · simp only [Pi.sub_apply, sub_mul]
    rw [integral_sub
      (PG.integrable_mul_bdd hF.1 hφ.2.1 hφ.2.2 hxm hxb hx0)
      (PG.integrable_mul_bdd hG.1 hφ.2.1 hφ.2.2 hxm hxb hx0),
      (hF.2 φ hφ).1, (hG.2 φ hφ).1, sub_self]
  · simp only [Pi.sub_apply, sub_mul]
    rw [integral_sub
      (PG.integrable_mul_bdd hF.1 hφ.2.1 hφ.2.2 hym hyb hy0)
      (PG.integrable_mul_bdd hG.1 hφ.2.1 hφ.2.2 hym hyb hy0),
      (hF.2 φ hφ).2, (hG.2 φ hφ).2, sub_self]


private theorem n6_reference_one (L : Op n) : n6ReferenceOp L 1 1 = L := by
  cases L
  simp [n6ReferenceOp, d1, Op.app, Op.jet]

section MatchedKernels

open scoped Manifold

variable [NeZero n]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  {N : Type*} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanHalfSpace n) N] [IsManifold (𝓡∂ n) ∞ N]
  [MeasurableSpace N] [BorelSpace N]

local notation "J" => 𝓡∂ n

variable {g : Metric n M} {g' : Metric n N} {Γ : Set M} {Δ : Set N} {ι : M → N}
  {A : Form n M} {A' : Form n N} {q : M → ℂ} {q' : N → ℂ}
  {S : PreEnlarged n g g' Γ Δ ι A A' q q'}

private theorem n6_match_kernel_factors (C : N4Candidate S) (c : CoordPatch n M) (hc : c.φ '' c.U ⊆ C.W) :
    let c' := n4_imagePatch C c hc
    let P := patchOp c S.g₁ S.A₁ S.q₁
    let P' := patchOp c' S.g₂ S.A₂ S.q₂
    ∃ (k l : E n → ℂ) (r : ℝ), 0 < r ∧ ContDiff ℝ ∞ k ∧ ContDiff ℝ ∞ l ∧
      _root_.Metric.closedBall (0 : E n) r ⊆ c.U ∧
      ∀ z ∈ _root_.Metric.ball (0 : E n) r,
        k z = (C.a (c.φ z))⁻¹ ∧ l z = (C.b (c.φ z))⁻¹ ∧
          (n6ReferenceOp P' k l).a z = P.a z ∧
          (n6ReferenceOp P' k l).b z = P.b z ∧ (n6ReferenceOp P' k l).c z = P.c z := by
  dsimp only
  have hA : ContDiffOn ℝ ∞ (fun z => C.a (c.φ z)) c.U :=
    (C.matchOn.smooth.2.1.comp c.smooth (fun z hz => hc (mem_image_of_mem c.φ hz))).contDiffOn
  have hB : ContDiffOn ℝ ∞ (fun z => C.b (c.φ z)) c.U :=
    (C.matchOn.smooth.2.2.comp c.smooth (fun z hz => hc (mem_image_of_mem c.φ hz))).contDiffOn
  have hPos (z : E n) (hz : z ∈ c.U) := C.matchOn.pos _ (hc (mem_image_of_mem c.φ hz))
  obtain ⟨k, hk, hke⟩ := n4_exists_smooth_germ (hA.inv (fun z hz => (hPos z hz).1)) c.zero_mem
  obtain ⟨l, hl, hle⟩ := n4_exists_smooth_germ (hB.inv (fun z hz => (hPos z hz).2.1)) c.zero_mem
  have hU : ∀ᶠ z in 𝓝 (0 : E n), z ∈ c.U := c.U.isOpen.mem_nhds c.zero_mem
  let O := {z | z ∈ c.U ∧ k z = (C.a (c.φ z))⁻¹ ∧ l z = (C.b (c.φ z))⁻¹}
  have hO : O ∈ 𝓝 (0 : E n) := hU.and (hke.and hle)
  obtain ⟨r, hr, hball⟩ := _root_.Metric.mem_nhds_iff.mp hO
  have hclosed := (_root_.Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  refine ⟨k, l, r / 2, half_pos hr, hk, hl, fun z hz => (hclosed hz).1, ?_⟩
  intro z hz
  have hO' : _root_.Metric.ball (0 : E n) (r / 2) ⊆ O :=
    _root_.Metric.ball_subset_closedBall.trans hclosed
  obtain ⟨hzU, hka, hlb⟩ := hO' hz
  refine ⟨hka, hlb, ?_⟩
  let c' := n4_imagePatch C c hc
  have hfactor : (1 : E n → ℂ) =ᶠ[𝓝 z] fun y => C.a (c.φ y) * k y := by
    filter_upwards [_root_.Metric.isOpen_ball.mem_nhds hz] with y hy
    have h := hO' hy
    change 1 = _
    rw [h.2.1, mul_inv_cancel₀ (hPos y h.1).1]
  have hlfactor : (1 : E n → ℂ) z = C.b (c.φ z) * l z := by
    change 1 = _
    rw [hlb, mul_inv_cancel₀ (hPos z hzU).2.1]
  have he := n6_reference_agrees_of_gauge
    (g₁ := pullMetric S.g₁ c.φ) (g₂ := pullMetric S.g₂ c'.φ)
    (A₁ := pullForm S.A₁ c.φ) (A₂ := pullForm S.A₂ c'.φ)
    (q₁ := S.q₁ ∘ c.φ) (q₂ := S.q₂ ∘ c'.φ)
    contDiff_const hk (GP.pullMetric_posDef S.g₁ c hzU) (GP.pullMetric_posDef S.g₂ c' hzU)
    hfactor hlfactor
    (fun u hu => n4_density_for_local_functions C c hc hu.contDiffOn hzU)
  let R := n6ReferenceOp (patchOp c' S.g₂ S.A₂ S.q₂) k l
  let P := n6ReferenceOp (patchOp c S.g₁ S.A₁ S.q₁) 1 1
  change P.a z = R.a z ∧ P.b z = R.b z ∧ P.c z = R.c z at he
  have heP : P = patchOp c S.g₁ S.A₁ S.q₁ := n6_reference_one _
  rw [heP] at he
  exact ⟨he.1.symm, he.2.1.symm, he.2.2.symm⟩



set_option maxHeartbeats 2000000 in
/-- N5. The actual Green kernels agree under the density gauge throughout
the off-diagonal product of the matched domain. -/
theorem n6_match_green : match_greenStmt n M N := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ hn g g' Γ Δ ι A A' q q' S G₁ G₂ h₁ h₂ hcap W Φ a b hm
  letI : SecondCountableTopology (EuclideanHalfSpace n) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin n) // 0 ≤ x 0})
  letI : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace n) M
  let C : N4Candidate S := ⟨W, Φ, a, b, hm⟩
  let F (p : M × M) := G₁ p - a p.1 * b p.2 * G₂ (Φ p.1, Φ p.2)
  let Ω := (W ×ˢ W) \ diagonal M
  let O := (S.c₁.E ×ˢ S.c₁.E) \ diagonal M
  have h₂n : 2 ≤ n := by omega
  have : IsFiniteMeasure S.μ₁ := S.vol₁.isFiniteMeasure
  have : IsFiniteMeasure S.μ₂ := S.vol₂.isFiniteMeasure
  have hΩ : IsConnected Ω := n6_isConnected_offDiag_prod h₂n hm.isOpen hm.isConnected hm.sub
  have hO : IsOpen O := (S.c₁.isOpen_E.prod S.c₁.isOpen_E).sdiff isClosed_diagonal
  have hOne : O.Nonempty :=
    (n6_isConnected_offDiag_prod h₂n S.c₁.isOpen_E S.c₁.isConnected_E S.c₁.E_interior).nonempty
  have hOΩ : O ⊆ Ω := sdiff_subset_sdiff (prod_mono hm.cap_sub hm.cap_sub) Subset.rfl
  have hseed : F =ᵐ[(S.μ₁.prod S.μ₁).restrict O] 0 := by
    filter_upwards [ae_mono (Measure.restrict_mono (s := O) sdiff_subset le_rfl) hcap,
      ae_restrict_mem (S.c₁.isOpen_E.measurableSet.prod S.c₁.isOpen_E.measurableSet |>.diff
        (isClosed_diagonal.measurableSet : MeasurableSet (diagonal M)))] with p hp hO'
    obtain ⟨hx, ha, _⟩ := hm.on_cap p.1 hO'.1.1
    obtain ⟨hy, _, hb⟩ := hm.on_cap p.2 hO'.1.2
    change G₁ p - a p.1 * b p.2 * G₂ (Φ p.1, Φ p.2) = 0
    rw [hx, hy, ha, hb, one_mul, one_mul, hp, sub_self]
  have hq₁ : MemLp S.q₁ ⊤ S.μ₁ := S.smooth.2.2.1.continuous.memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hq₂ : MemLp S.q₂ ⊤ S.μ₂ := S.smooth.2.2.2.continuous.memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hF : F =ᵐ[(S.μ₁.prod S.μ₁).restrict Ω] 0 := by
    apply n6_product_ucp S.vol₁ hΩ hO hOne hOΩ hseed
    rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, hxy⟩
    obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hxy
    obtain ⟨c, hc₀, -, hcU⟩ := GP.exists_patch (hm.sub hx) (hm.isOpen.inter hU) ⟨hx, hxU⟩
    obtain ⟨d, hd₀, -, hdV⟩ := GP.exists_patch (hm.sub hy) (hm.isOpen.inter hV) ⟨hy, hyV⟩
    have hcW := hcU.trans inter_subset_left
    have hdW := hdV.trans inter_subset_left
    let c' := n4_imagePatch C c hcW
    let d' := n4_imagePatch C d hdW
    let P := patchOp c S.g₁ S.A₁ S.q₁
    let Q := patchOp d S.g₁ S.A₁ S.q₁
    let P' := patchOp c' S.g₂ S.A₂ S.q₂
    let Q' := patchOp d' S.g₂ S.A₂ S.q₂
    obtain ⟨kc, lc, r, hr, hkc, hlc, hrU, hcoefc⟩ := n6_match_kernel_factors C c hcW
    obtain ⟨kd, ld, s, hs, hkd, hld, hsV, hcoefd⟩ := n6_match_kernel_factors C d hdW
    let B := _root_.Metric.ball (0 : E n) r
    let D := _root_.Metric.ball (0 : E n) s
    have hB : IsOpen B := _root_.Metric.isOpen_ball
    have hD : IsOpen D := _root_.Metric.isOpen_ball
    have hB₀ : (0 : E n) ∈ B := _root_.Metric.mem_ball_self hr
    have hD₀ : (0 : E n) ∈ D := _root_.Metric.mem_ball_self hs
    have hBU : closure B ⊆ c.U := by rwa [closure_ball _ hr.ne']
    have hDV : closure D ⊆ d.U := by rwa [closure_ball _ hs.ne']
    have hBc : IsCompact (closure B) := by rw [closure_ball _ hr.ne']; exact isCompact_closedBall _ _
    have hDc : IsCompact (closure D) := by rw [closure_ball _ hs.ne']; exact isCompact_closedBall _ _
    have hsep : Disjoint (c.φ '' closure B) (d.φ '' closure D) :=
      hUV.mono ((image_mono hBU).trans (hcU.trans inter_subset_right))
        ((image_mono hDV).trans (hdV.trans inter_subset_right))
    have hsep' : Disjoint (c'.φ '' closure B) (d'.φ '' closure D) := by
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, h⟩
      have he : Φ (d.φ v) = Φ (c.φ u) := h
      have heq := hm.injOn (hdW (mem_image_of_mem d.φ (hDV hv)))
        (hcW (mem_image_of_mem c.φ (hBU hu))) he
      exact Set.disjoint_left.mp hsep (mem_image_of_mem c.φ hu) (heq ▸ mem_image_of_mem d.φ hv)
    have hP : P.Admissible c.U := G11.patchOp_admissible S.vol₁ c S.smooth.1 hq₁
    have hQ : Q.Admissible d.U := G11.patchOp_admissible S.vol₁ d S.smooth.1 hq₁
    have hP' : P'.Admissible c'.U := G11.patchOp_admissible S.vol₂ c' S.smooth.2.1 hq₂
    have hPc' : ContDiffOn ℝ ∞ P'.c c'.U := patchOp_contDiffOn_c c' S.g₂ S.smooth.2.1 S.smooth.2.2.2
    refine ⟨c, d, B, D, P, Q, hB, hD, _root_.Metric.isConnected_ball hr,
      _root_.Metric.isConnected_ball hs, hBc, hDc, hBU, hDV,
      ⟨⟨0, hB₀, hc₀⟩, ⟨0, hD₀, hd₀⟩⟩, ?_, hP, hQ, ?_⟩
    · rintro ⟨z₁, z₂⟩ ⟨⟨u, hu, he₁⟩, ⟨v, hv, he₂⟩⟩
      change c.φ u = z₁ at he₁
      change d.φ v = z₂ at he₂
      subst z₁
      subst z₂
      exact ⟨⟨hcW (mem_image_of_mem c.φ (hBU (subset_closure hu))),
        hdW (mem_image_of_mem d.φ (hDV (subset_closure hv)))⟩, fun hz =>
          Set.disjoint_left.mp hsep (mem_image_of_mem c.φ (subset_closure hu))
            (show c.φ u ∈ d.φ '' closure D by
              have he : c.φ u = d.φ v := hz
              rw [he]
              exact mem_image_of_mem d.φ (subset_closure hv))⟩
    · have hJ₁ := n6_green_rect_joint S.vol₁ S.smooth.1 hq₁ h₁ c d hB hD hBc hDc hBU hDV hsep
      have hJ₂ := n6_green_rect_joint S.vol₂ S.smooth.2.1 hq₂ h₂ c' d' hB hD hBc hDc hBU hDV hsep'
      let B' : Opens (E n) := ⟨B, hB⟩
      let D' : Opens (E n) := ⟨D, hD⟩
      have hbV : B' ≤ c'.U := subset_closure.trans hBU
      have hdD : D' ≤ d'.U := subset_closure.trans hDV
      have hkc₀ : ∀ z ∈ B', kc z ≠ 0 := fun z hz => by
        rw [(hcoefc z hz).1]
        exact inv_ne_zero (hm.pos _ (hcW (mem_image_of_mem c.φ (hbV hz)))).1
      have hlc₀ : ∀ z ∈ B', lc z ≠ 0 := fun z hz => by
        rw [(hcoefc z hz).2.1]
        exact inv_ne_zero (hm.pos _ (hcW (mem_image_of_mem c.φ (hbV hz)))).2.1
      have hld₀ : ∀ z ∈ D', ld z ≠ 0 := fun z hz => by
        rw [(hcoefd z hz).2.1]
        exact inv_ne_zero (hm.pos _ (hdW (mem_image_of_mem d.φ (hdD hz)))).2.1
      have hJ := n6_reference_weakJoint (X := B ×ˢ D) (U := B') (V := D') Subset.rfl
        (GK0.admissible_mono hP' hbV) (hPc'.mono hbV) hJ₂ hkc hlc hkd hld hkc₀ hlc₀ hld₀
      have hJ₂a := n6_weakJoint_congr_coeff (U := B') (V := D') Subset.rfl
        (fun z hz => (hcoefc z hz).2.2) (fun z hz => (hcoefd z hz).2.2) hJ
      apply Thm21.C6.wj_congr (n6_weakJoint_sub (prod_mono (subset_closure.trans hBU)
        (subset_closure.trans hDV)) hP hQ hJ₁ hJ₂a)
      filter_upwards [ae_restrict_mem (hB.prod hD).measurableSet] with z hz
      symm
      change G₁ (c.φ z.1, d.φ z.2) - a (c.φ z.1) * b (d.φ z.2) *
        G₂ (Φ (c.φ z.1), Φ (d.φ z.2)) =
        G₁ (c.φ z.1, d.φ z.2) -
          n6ReferenceKernel (fun z => G₂ (c'.φ z.1, d'.φ z.2)) kc ld z
      rw [n6ReferenceKernel, (hcoefc z.1 hz.1).1, (hcoefd z.2 hz.2).2.1, inv_inv, inv_inv]
      change _ = G₁ (c.φ z.1, d.φ z.2) -
        a (c.φ z.1) * (G₂ (Φ (c.φ z.1), Φ (d.φ z.2)) * b (d.φ z.2))
      ring
  have hOff : ∀ᵐ p ∂((S.μ₁.prod S.μ₁).restrict (W ×ˢ W)), p ∉ diagonal M :=
    ae_restrict_of_ae (G11.metricVolume_prod_offDiag S.vol₁)
  have hR : (S.μ₁.prod S.μ₁).restrict Ω = (S.μ₁.prod S.μ₁).restrict (W ×ˢ W) := by
    calc
      _ = ((S.μ₁.prod S.μ₁).restrict (W ×ˢ W)).restrict (diagonal M)ᶜ := by
        rw [Measure.restrict_restrict isClosed_diagonal.isOpen_compl.measurableSet]
        congr 1
        exact inter_comm (W ×ˢ W) (diagonal M)ᶜ
      _ = _ := Measure.restrict_eq_self_of_ae_mem hOff
  rw [hR] at hF
  filter_upwards [hF] with p hp
  exact sub_eq_zero.mp hp

end MatchedKernels

end LocalCalderon.Global
