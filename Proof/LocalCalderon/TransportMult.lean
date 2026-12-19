module

public import Proof.LocalCalderon.TransportGhost
public import Proof.LocalCalderon.TransportZT
public import Proof.LocalCalderon.TransportExt
public import Proof.LocalCalderon.WeakGreenHalf
public import Proof.LocalCalderon.WeakGreenLp
import Mathlib
import TauCeti.Analysis.Sobolev.Leibniz

/-! Multiplication of a zero-trace datum by a function smooth on the chart target. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon
open Set MeasureTheory Filter TopologicalSpace _root_.Metric
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} [NeZero n]

theorem fderivWithin_range_eq {T : Set (E n)} (hT : RelOpen T) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : E n → F) {y : E n} (hy : y ∈ T) :
    fderivWithin ℝ f (range (𝓡∂ n)) y = fderivWithin ℝ f T y := by
  obtain ⟨O, hO, rfl⟩ := hT
  rw [inter_comm O, fderivWithin_inter (hO.mem_nhds hy.1)]

theorem differentiableWithinAt_range {T : Set (E n)} (hT : RelOpen T) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E n → F} (hf : ContDiffOn ℝ ∞ f T) {y : E n}
    (hy : y ∈ T) : DifferentiableWithinAt ℝ f (range (𝓡∂ n)) y := by
  obtain ⟨O, hO, hTO⟩ := hT
  have h1 : DifferentiableWithinAt ℝ f T y := (hf.differentiableOn (by simp)) y hy
  refine h1.mono_of_mem_nhdsWithin ?_
  rw [hTO]
  exact inter_range_mem_nhdsWithin hO (by rw [hTO] at hy; exact hy.1)

theorem contDiffOn_range_of_support {T : Set (E n)} (hT : RelOpen T) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E n → F} {φ : E n → ℝ}
    (hg : ContDiffOn ℝ ∞ g T) (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ∩ range (𝓡∂ n) ⊆ T) :
    ContDiffOn ℝ ∞ (fun y => φ y • g y) (range (𝓡∂ n)) := by
  obtain ⟨O, hO, rfl⟩ := hT
  refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
  by_cases hxT : x ∈ O ∩ range (𝓡∂ n)
  · refine ⟨O, hO, hxT.1, ?_⟩
    rw [inter_comm]
    exact hφ.contDiffOn.smul hg
  · refine ⟨(tsupport φ)ᶜ, (isClosed_tsupport φ).isOpen_compl, fun h => hxT (hs ⟨h, hx⟩), ?_⟩
    have : EqOn (fun y => φ y • g y) (fun _ => (0 : F)) (range (𝓡∂ n) ∩ (tsupport φ)ᶜ) :=
      fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy.2]
    exact contDiffOn_const.congr this

/-- Seeley extension of a product `φ g` where `g` is smooth only on `T`. -/
theorem exists_test_mul {T : Set (E n)} (hT : RelOpen T) {g φ : E n → ℝ}
    (hg : ContDiffOn ℝ ∞ g T) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ∩ range (𝓡∂ n) ⊆ T) :
    ∃ Ψ : E n → ℝ, ContDiff ℝ ∞ Ψ ∧ HasCompactSupport Ψ ∧ tsupport Ψ ∩ range (𝓡∂ n) ⊆ T ∧
      EqOn Ψ (fun y => φ y * g y) (range (𝓡∂ n)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have hT' := hT
  obtain ⟨O, hO, rfl⟩ := hT
  have hF := contDiffOn_range_of_support hT' hg hφ hs
  have hF' : ContDiffOn ℝ ∞ (fun y => φ y * g y) (range (𝓡∂ (m + 1))) := by
    simpa [smul_eq_mul] using hF
  have hcF : HasCompactSupport (fun y => φ y * g y) := hc.mul_right
  have hsub : tsupport (fun y => φ y * g y) ⊆ (ghostOpen hO : Set (E (m + 1))) := by
    refine (tsupport_mul_subset_left).trans ?_
    exact (tsupport_subset_ghostOpen_iff hO).2 (by
      intro y hy; exact ⟨(hs hy).1, hy.2⟩)
  obtain ⟨Ψ, hΨ, hΨc, hΨs, hΨe⟩ := exists_test_of_contDiffOn (ghostOpen hO).isOpen hF' hcF hsub
  exact ⟨Ψ, hΨ, hΨc, (tsupport_subset_ghostOpen_iff hO).1 hΨs |>.trans (by
    intro y hy; exact ⟨hy.1, hy.2⟩), hΨe⟩

theorem fderiv_ext_eq {T : Set (E n)} (hT : RelOpen T) {g φ Ψ : E n → ℝ}
    (hg : ContDiffOn ℝ ∞ g T) (hφ : ContDiff ℝ ∞ φ) (hΨ : ContDiff ℝ ∞ Ψ)
    (he : EqOn Ψ (fun y => φ y * g y) (range (𝓡∂ n))) {y : E n} (hy : y ∈ T) (i : Fin n) :
    fderiv ℝ Ψ y (axis i) =
      g y * fderiv ℝ φ y (axis i) + fderivWithin ℝ g (range (𝓡∂ n)) y (axis i) * φ y := by
  have hyH : y ∈ range (𝓡∂ n) := hT.subset_range hy
  have hU : UniqueDiffWithinAt ℝ (range (𝓡∂ n)) y := (𝓡∂ n).uniqueDiffOn y hyH
  have h1 : fderiv ℝ Ψ y = fderivWithin ℝ Ψ (range (𝓡∂ n)) y :=
    ((hΨ.differentiable (by simp)) y).fderivWithin hU |>.symm
  have h2 : fderivWithin ℝ Ψ (range (𝓡∂ n)) y =
      fderivWithin ℝ (fun y => φ y * g y) (range (𝓡∂ n)) y :=
    fderivWithin_congr he (he hyH)
  have hgd := differentiableWithinAt_range hT hg hy
  have hφd : DifferentiableWithinAt ℝ φ (range (𝓡∂ n)) y :=
    ((hφ.differentiable (by simp)) y).differentiableWithinAt
  have hφe : fderivWithin ℝ φ (range (𝓡∂ n)) y = fderiv ℝ φ y :=
    ((hφ.differentiable (by simp)) y).fderivWithin hU
  have h3 : fderivWithin ℝ (fun y => φ y * g y) (range (𝓡∂ n)) y =
      φ y • fderivWithin ℝ g (range (𝓡∂ n)) y + g y • fderivWithin ℝ φ (range (𝓡∂ n)) y :=
    fderivWithin_mul hU hφd hgd
  rw [h1, h2, h3, hφe]
  simp
  ring

section ByPartsAlg

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem partialD_data {φ : E n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (i : Fin n) :
    Continuous (partialD i φ) ∧ HasCompactSupport (partialD i φ) ∧
      tsupport (partialD i φ) ⊆ tsupport φ :=
  ⟨(hφ.continuous_fderiv (by simp)).clm_apply continuous_const, hc.fderiv_apply ℝ (axis i),
    tsupport_fderiv_apply_subset ℝ (axis i)⟩

theorem byParts_add {T : Set (E n)} (hT : RelOpen T) {i : Fin n} {f1 f2 v1 v2 : E n → F}
    (hf1 : LocalL2 T f1) (hf2 : LocalL2 T f2) (hv1 : LocalL2 T v1) (hv2 : LocalL2 T v2)
    (h1 : ByParts T i f1 v1) (h2 : ByParts T i f2 v2) :
    ByParts T i (fun y => f1 y + f2 y) (fun y => v1 y + v2 y) := by
  intro φ hφ hc hs
  obtain ⟨hcont, hcc, hts⟩ := partialD_data hφ hc i
  have hs' : tsupport (partialD i φ) ∩ range (𝓡∂ n) ⊆ T := fun y hy => hs ⟨hts hy.1, hy.2⟩
  have i1 := integrableOn_smul_of_localL2 hT hcont hcc hs' hf1
  have i2 := integrableOn_smul_of_localL2 hT hcont hcc hs' hf2
  have j1 := integrableOn_smul_of_localL2 hT hφ.continuous hc hs hv1
  have j2 := integrableOn_smul_of_localL2 hT hφ.continuous hc hs hv2
  simp only [smul_add]
  rw [integral_add i1 i2, integral_add j1 j2, h1 φ hφ hc hs, h2 φ hφ hc hs]
  abel

theorem byParts_const_smul {T : Set (E n)} {i : Fin n} {f v : E n → ℂ} (c : ℂ)
    (h : ByParts T i f v) : ByParts T i (fun y => c • f y) (fun y => c • v y) := by
  intro φ hφ hc hs
  have e1 : ∀ y, partialD i φ y • (c • f y) = c • (partialD i φ y • f y) := fun y => smul_comm _ _ _
  have e2 : ∀ y, φ y • (c • v y) = c • (φ y • v y) := fun y => smul_comm _ _ _
  simp only [e1, e2, integral_smul, h φ hφ hc hs, smul_neg]

theorem contDiffOn_dpart_real {T : Set (E n)} (hT : RelOpen T) {a : E n → ℝ}
    (ha : ContDiffOn ℝ ∞ a T) (i : Fin n) :
    ContDiffOn ℝ ∞ (fun y => fderivWithin ℝ a (range (𝓡∂ n)) y (axis i)) T := by
  have h1 : ContDiffOn ℝ ∞ (fun y => fderivWithin ℝ a T y (axis i)) T :=
    (ha.fderivWithin hT.uniqueDiffOn (by simp)).clm_apply contDiffOn_const
  exact h1.congr fun y hy => by rw [fderivWithin_range_eq hT a hy]

theorem byParts_mul_real {T : Set (E n)} (hT : RelOpen T) {i : Fin n} {a : E n → ℝ}
    (ha : ContDiffOn ℝ ∞ a T) {w v : E n → F} (hw : LocalL2 T w) (hv : LocalL2 T v)
    (h : ByParts T i w v) :
    ByParts T i (fun y => a y • w y)
      (fun y => a y • v y + fderivWithin ℝ a (range (𝓡∂ n)) y (axis i) • w y) := by
  intro φ hφ hc hs
  obtain ⟨Ψ, hΨ, hΨc, hΨs, hΨe⟩ := exists_test_mul hT ha hφ hc hs
  obtain ⟨Ψ', hΨ', hΨ'c, hΨ's, hΨ'e⟩ := exists_test_mul hT (contDiffOn_dpart_real hT ha i) hφ hc hs
  obtain ⟨hcont, hcc, hts⟩ := partialD_data hΨ hΨc i
  have hs1 : tsupport (partialD i Ψ) ∩ range (𝓡∂ n) ⊆ T := fun y hy => hΨs ⟨hts hy.1, hy.2⟩
  have i1 := integrableOn_smul_of_localL2 hT hcont hcc hs1 hw
  have i2 := integrableOn_smul_of_localL2 hT hΨ'.continuous hΨ'c hΨ's hw
  have j1 := integrableOn_smul_of_localL2 hT hΨ.continuous hΨc hΨs hv
  have hmT := hT.measurableSet
  have hl : ∫ y in T, partialD i φ y • (a y • w y) =
      ∫ y in T, (partialD i Ψ y • w y - Ψ' y • w y) := by
    refine setIntegral_congr_fun hmT fun y hy => ?_
    have := fderiv_ext_eq hT ha hφ hΨ hΨe hy i
    have h2 := hΨ'e (hT.subset_range hy)
    simp only at h2
    show partialD i φ y • (a y • w y) = partialD i Ψ y • w y - Ψ' y • w y
    rw [← sub_smul, smul_smul]
    congr 1
    show fderiv ℝ φ y (axis i) * a y = fderiv ℝ Ψ y (axis i) - Ψ' y
    rw [this, h2]
    ring
  have hr : ∫ y in T, φ y • (a y • v y +
      fderivWithin ℝ a (range (𝓡∂ n)) y (axis i) • w y) =
      ∫ y in T, (Ψ y • v y + Ψ' y • w y) := by
    refine setIntegral_congr_fun hmT fun y hy => ?_
    have h1 := hΨe (hT.subset_range hy)
    have h2 := hΨ'e (hT.subset_range hy)
    simp only at h1 h2
    rw [smul_add, smul_smul, smul_smul, h1, h2]
  rw [hl, hr, integral_sub i1 i2, integral_add j1 i2, h Ψ hΨ hΨc hΨs]
  abel

end ByPartsAlg

section Complex

theorem contDiffOn_re {T : Set (E n)} {ρ : E n → ℂ} (hρ : ContDiffOn ℝ ∞ ρ T) :
    ContDiffOn ℝ ∞ (fun y => (ρ y).re) T := Complex.reCLM.contDiff.comp_contDiffOn hρ

theorem contDiffOn_im {T : Set (E n)} {ρ : E n → ℂ} (hρ : ContDiffOn ℝ ∞ ρ T) :
    ContDiffOn ℝ ∞ (fun y => (ρ y).im) T := Complex.imCLM.contDiff.comp_contDiffOn hρ

theorem dpart_re {T : Set (E n)} (hT : RelOpen T) {ρ : E n → ℂ} (hρ : ContDiffOn ℝ ∞ ρ T)
    {y : E n} (hy : y ∈ T) (i : Fin n) :
    fderivWithin ℝ (fun y => (ρ y).re) (range (𝓡∂ n)) y (axis i) = (dpart i ρ y).re := by
  have hU : UniqueDiffWithinAt ℝ (range (𝓡∂ n)) y := (𝓡∂ n).uniqueDiffOn y (hT.subset_range hy)
  have hd := (differentiableWithinAt_range hT hρ hy).hasFDerivWithinAt
  have := (Complex.reCLM.hasFDerivAt.comp_hasFDerivWithinAt y hd).fderivWithin hU
  have e : (fun y => (ρ y).re) = Complex.reCLM ∘ ρ := rfl
  rw [e, this]
  rfl

theorem dpart_im {T : Set (E n)} (hT : RelOpen T) {ρ : E n → ℂ} (hρ : ContDiffOn ℝ ∞ ρ T)
    {y : E n} (hy : y ∈ T) (i : Fin n) :
    fderivWithin ℝ (fun y => (ρ y).im) (range (𝓡∂ n)) y (axis i) = (dpart i ρ y).im := by
  have hU : UniqueDiffWithinAt ℝ (range (𝓡∂ n)) y := (𝓡∂ n).uniqueDiffOn y (hT.subset_range hy)
  have hd := (differentiableWithinAt_range hT hρ hy).hasFDerivWithinAt
  have := (Complex.imCLM.hasFDerivAt.comp_hasFDerivWithinAt y hd).fderivWithin hU
  have e : (fun y => (ρ y).im) = Complex.imCLM ∘ ρ := rfl
  rw [e, this]
  rfl

theorem contDiffOn_dpart {T : Set (E n)} (hT : RelOpen T) {ρ : E n → ℂ}
    (hρ : ContDiffOn ℝ ∞ ρ T) (i : Fin n) : ContDiffOn ℝ ∞ (dpart i ρ) T := by
  have h1 : ContDiffOn ℝ ∞ (fun y => fderivWithin ℝ ρ T y (axis i)) T :=
    (hρ.fderivWithin hT.uniqueDiffOn (by simp)).clm_apply contDiffOn_const
  exact h1.congr fun y hy => by
    unfold dpart; rw [fderivWithin_range_eq hT ρ hy]

theorem byParts_mul {T : Set (E n)} (hT : RelOpen T) {i : Fin n} {ρ : E n → ℂ}
    (hρ : ContDiffOn ℝ ∞ ρ T) {w v : E n → ℂ} (hw : LocalL2 T w) (hv : LocalL2 T v)
    (h : ByParts T i w v) :
    ByParts T i (fun y => ρ y * w y) (fun y => ρ y * v y + dpart i ρ y * w y) := by
  have ha := contDiffOn_re hρ
  have hb := contDiffOn_im hρ
  have hIw : LocalL2 T (fun y => Complex.I • w y) :=
    LocalL2.smul_continuousOn (c := fun _ => Complex.I) continuousOn_const hw
  have hIv : LocalL2 T (fun y => Complex.I • v y) :=
    LocalL2.smul_continuousOn (c := fun _ => Complex.I) continuousOn_const hv
  have hA := byParts_mul_real hT ha hw hv h
  have hB := byParts_mul_real hT hb hIw hIv (byParts_const_smul Complex.I h)
  have hca := (contDiffOn_dpart_real hT ha i).continuousOn
  have hcb := (contDiffOn_dpart_real hT hb i).continuousOn
  have hLA : LocalL2 T (fun y => (ρ y).re • w y) :=
    LocalL2.smul_continuousOn ha.continuousOn hw
  have hLB : LocalL2 T (fun y => (ρ y).im • (Complex.I • w y)) :=
    LocalL2.smul_continuousOn hb.continuousOn hIw
  have hLA' : LocalL2 T (fun y => (ρ y).re • v y +
      fderivWithin ℝ (fun y => (ρ y).re) (range (𝓡∂ n)) y (axis i) • w y) :=
    (LocalL2.smul_continuousOn ha.continuousOn hv).add (LocalL2.smul_continuousOn hca hw)
  have hLB' : LocalL2 T (fun y => (ρ y).im • (Complex.I • v y) +
      fderivWithin ℝ (fun y => (ρ y).im) (range (𝓡∂ n)) y (axis i) • (Complex.I • w y)) :=
    (LocalL2.smul_continuousOn hb.continuousOn hIv).add (LocalL2.smul_continuousOn hcb hIw)
  have hS := byParts_add hT hLA hLB hLA' hLB' hA hB
  refine byParts_congr hT (fun y _ => ?_) (fun y hy => ?_) hS
  · simp only [Complex.real_smul, smul_eq_mul]
    apply Complex.ext <;> simp <;> ring
  · rw [dpart_re hT hρ hy, dpart_im hT hρ hy]
    simp only [Complex.real_smul, smul_eq_mul]
    apply Complex.ext <;> simp <;> ring

theorem dpart_eq_fderiv_interior {T : Set (E n)} (hT : RelOpen T) (j : Fin n) (a : E n → ℂ)
    {x : E n} (hx : x ∈ interior T) : dpart j a x = fderiv ℝ a x (axis j) := by
  unfold dpart
  rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hx)
    hT.subset_range)]

theorem weakPartial_mul {T : Set (E n)} (hT : RelOpen T) {j : Fin n} {a : E n → ℂ}
    (ha : ContDiffOn ℝ ∞ a T) {f g : E n → ℂ} (hf : LocalL2 T f) (h : WeakPartial T j f g) :
    WeakPartial T j (fun y => a y * f y) (fun y => a y * g y + dpart j a y * f y) := by
  refine ⟨?_, ?_⟩
  · exact (LocalL2.smul_continuousOn (c := a) ha.continuousOn h.1).add
      (LocalL2.smul_continuousOn (c := dpart j a) (contDiffOn_dpart hT ha j).continuousOn hf)
  · have haI : ContDiffOn ℝ ∞ a (interior T) := ha.mono interior_subset
    have hΦ : ContDiffOn ℝ ∞ (fun x => ContinuousLinearMap.mul ℝ ℂ (a x)) (interior T) :=
      (ContinuousLinearMap.mul ℝ ℂ).contDiff.comp_contDiffOn haI
    have hc := h.2.contDiffOn_clm_apply_of_ne_zero hΦ (by simp)
    refine hc.congr_ae_deriv ?_
    refine (ae_restrict_iff' isOpen_interior.measurableSet).mpr (Eventually.of_forall fun x hx => ?_)
    have hxT : T ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hx
    have hda : DifferentiableAt ℝ a x := (ha.contDiffAt hxT).differentiableAt (by simp)
    have hfd : fderiv ℝ (fun x => ContinuousLinearMap.mul ℝ ℂ (a x)) x =
        (ContinuousLinearMap.mul ℝ ℂ).comp (fderiv ℝ a x) :=
      ((ContinuousLinearMap.mul ℝ ℂ).hasFDerivAt.comp x hda.hasFDerivAt).fderiv
    beta_reduce
    rw [hfd, dpart_eq_fderiv_interior hT j a hx]
    simp

theorem zt_mul {T : Set (E n)} (hT : RelOpen T) {ρ : E n → ℂ} (hρ : ContDiffOn ℝ ∞ ρ T)
    {w : E n → ℂ} {v : Fin n → E n → ℂ} (h : ZT T w v) :
    ZT T (fun y => ρ y * w y) (fun i y => ρ y * v i y + dpart i ρ y * w y) := by
  refine ⟨LocalL2.smul_continuousOn (c := ρ) hρ.continuousOn h.localL2, fun i => ⟨?_, ?_⟩, ?_⟩
  · exact (LocalL2.smul_continuousOn (c := ρ) hρ.continuousOn (h.localL2_deriv i)).add
      (LocalL2.smul_continuousOn (c := dpart i ρ) (contDiffOn_dpart hT hρ i).continuousOn
        h.localL2)
  · exact byParts_mul hT hρ h.localL2 (h.localL2_deriv i) (h.byParts i)
  · intro i j
    obtain ⟨z, hz⟩ := h.2.2 i j
    have h1 := weakPartial_mul hT hρ (h.localL2_deriv i) hz
    have h2 := weakPartial_mul hT (contDiffOn_dpart hT hρ i) h.localL2 (h.weakPartial hT j)
    exact ⟨_, weakPartial_add h1 h2⟩

end Complex

end LocalCalderon
