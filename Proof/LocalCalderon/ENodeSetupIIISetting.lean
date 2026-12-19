module

public import Proof.LocalCalderon.ENodeSetupIIICoeff
public import Proof.LocalCalderon.ENodeSetupIIIGreen
public import Proof.LocalCalderon.ENodeSetupIIIGreenScale
public import Proof.LocalCalderon.ENodeSetupIIISource
public import Proof.LocalCalderon.GlobalPatchG5Adm
public import Proof.LocalCalderon.GreenJoint
import Mathlib

@[expose] public section
noncomputable section

namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory TopologicalSpace Filter
open scoped ContDiff ENNReal
open C8

variable {n : ℕ}

theorem cross_atScale (I : Interface n) (C : Collar n) {r : ℝ} (hr : 0 < r)
    (hmap : ∀ x ∈ C.Ω, r • x ∈ I.U)
    (hW : C.W = {x | x ∈ C.Ω ∧ r • x ∈ I.W}) :
    cross (C.Ω : Set (E n)) C.W ⊆ pairAffine 0 r ⁻¹' I.X := by
  intro p hp
  have pr (x : E n) (hx : x ∈ C.W) : r • x ∈ I.W := (show x ∈ {x | x ∈ C.Ω ∧ r • x ∈ I.W} from hW ▸ hx).2
  have hp' : p.1 ≠ p.2 := hp.2
  have hsep : (pairAffine 0 r p).1 ≠ (pairAffine 0 r p).2 :=
    (GB.affine_measurableEmbedding (0 : E n) hr.ne').injective.ne hp'
  refine ⟨?_, hsep⟩
  rcases hp.1 with h | h
  · exact Or.inl ⟨by simpa [pairAffine, GB.affine] using pr _ h.1,
      by simpa [pairAffine, GB.affine] using hmap _ h.2⟩
  · exact Or.inr ⟨by simpa [pairAffine, GB.affine] using hmap _ h.1,
      by simpa [pairAffine, GB.affine] using pr _ h.2⟩

theorem weakMixed_mono_atScale {L₁ L₂ : Op n} {B : (E n → ℂ) → E n → ℂ}
    {D E : Set (P n)} {G H : P n → ℂ}
    (h : WeakMixed L₁ L₂ B E G H) (hD : D ⊆ E) : WeakMixed L₁ L₂ B D G H :=
  ⟨fun Q hQ hQc => h.1 Q (hQ.trans hD) hQc,
    fun φ hφ => h.2 φ ⟨hφ.1, hφ.2.1, hφ.2.2.trans hD⟩⟩

/-- Build the case (iii) setting from a dilated collar and a continuous representative
of the root Green kernel. The setting retains the actual source and scaled coefficients. -/
def caseIII_setting_of_dilation (I : Interface n) (C : Collar n) {r : ℝ} (hr : 0 < r)
    {g : MetricField n} (hg : SmoothElliptic I.U g)
    {A : Fin 2 → E n → Fin n → ℂ}
    (hA : ∀ j i, ContDiffOn ℝ ∞ (fun x => A j x i) I.U)
    {q : Fin 2 → E n → ℂ} (hq : ∀ j, LInfLoc (I.U : Set (E n)) (q j))
    {f : E n → ℂ} (hf : L2Loc (I.U : Set (E n)) f)
    {G H : P n → ℂ} (hG : GreenKernel (magOp g (A 0) (q 0)) I.U G)
    (hGc : ContDiffOn ℝ 1 G (Src.UU I.U))
    (hH : WeakMixed (magOp g (A 0) (q 0)) (magOp g (A 1) (q 1))
      (fun φ y => (Jg g y : ℂ) * f y * φ y) I.X G H)
    (hmap : ∀ x ∈ C.Ω, r • x ∈ I.U)
    (hgm : ∀ j x, x ∈ C.Ω → C.gm j x = g (r • x))
    (hW : C.W = {x | x ∈ C.Ω ∧ r • x ∈ I.W}) : Setting n := by
  let L := fun j => magOp g (A j) (q j)
  let gd := metricAtScale g (0,r)
  let Ad := fun j x i => (r : ℂ) * A j (GB.affine 0 r x) i
  let qd := fun j x => (r : ℂ)^2 * q j (GB.affine 0 r x)
  let fd := fun x => (r : ℂ)^2 * f (GB.affine 0 r x)
  let M := fun j => magOp gd (Ad j) (qd j)
  let B := fun (φ : E n → ℂ) y => (Jg gd y : ℂ) * fd y * φ y
  let c : ℂ := ((r ^ n * (r ^ 2)⁻¹ : ℝ) : ℂ)
  let Gd := fun p => c * G (pairAffine 0 r p)
  let Hd := fun p => c * H (pairAffine 0 r p)
  let fJ := fun x => (Jg gd x : ℂ) * fd x
  let src := fun p : P n => Gd p * fJ p.2
  have hm : (C.Ω : Set (E n)) ⊆ GB.affine 0 r ⁻¹' I.U := fun x hx => by
    have h := hmap x hx
    simpa [GB.affine] using h
  have hgd : SmoothElliptic C.Ω gd := by
    have h := smoothElliptic_metricAtScale hg 0 r
    exact ⟨fun i k => (h.1 i k).mono hm, fun x hx => h.2 x (hm hx)⟩
  have hAd (j : Fin 2) (i : Fin n) : ContDiffOn ℝ ∞ (fun x => Ad j x i) C.Ω :=
    contDiffOn_const.mul ((hA j i).comp (GB.affine_contDiff 0 r).contDiffOn hm)
  have hqd (j : Fin 2) : LInfLoc (C.Ω : Set (E n)) (qd j) :=
    fun Q hQ hQc => local_memLp_atScale (hq j) 0 hr ((r : ℂ)^2) Q (hQ.trans hm) hQc
  have hfd : L2Loc (C.Ω : Set (E n)) fd :=
    fun Q hQ hQc => local_memLp_atScale hf 0 hr ((r : ℂ)^2) Q (hQ.trans hm) hQc
  have hM (j : Fin 2) : (M j).Admissible C.Ω :=
    Global.GP.magOp_admissible C.Ω.isOpen hgd (hAd j) (hqd j)
  have hL (j : Fin 2) : (L j).Admissible I.U :=
    Global.GP.magOp_admissible I.U.isOpen hg (hA j) (hq j)
  have hgM : GreenKernel (M 0) C.Ω Gd := by
    refine greenKernel_congr_coeff_on
      (greenKernel_restrict_open hm (greenKernel_atScale (hL 0) hG 0 hr)) ?_
    intro x hx
    obtain ⟨ha, hb, hc⟩ := magOp_atScale hg (hA 0) (q 0) 0 r (hm hx)
    exact ⟨ha.symm, hb.symm, hc.symm⟩
  have hGdc : ContDiffOn ℝ 1 Gd (Src.UU C.Ω) :=
    contDiffOn_const.mul (hGc.comp ((pairAffine_smooth 0 r).of_le (by simp)).contDiffOn
      (fun p hp => by change p ∈ pairAffine 0 r ⁻¹' Src.UU I.U; rw [pairAffine_preimage_UU 0 hr.ne' (U := I.U)]; exact ⟨⟨hm hp.1.1, hm hp.1.2⟩, hp.2⟩))
  have hfJ : L2Loc (C.Ω : Set (E n)) fJ := by
    intro Q hQ hQc
    have hc : ContinuousOn (fun x => (Jg gd x : ℂ)) Q :=
      Complex.continuous_ofReal.comp_continuousOn ((contDiffOn_Jg hgd).continuousOn.mono hQ)
    obtain ⟨D, hD⟩ := hQc.exists_bound_of_continuousOn hc
    have hfQ := hfd Q hQ hQc
    refine MemLp.of_le_mul (c := D) hfQ ((hc.aestronglyMeasurable hQc.measurableSet).mul hfQ.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hQc.measurableSet] with x hx
    exact (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_right (hD x hx) (norm_nonneg _))
  have hmix : WeakMixed (M 0) (M 1) B (cross (C.Ω : Set (E n)) C.W) Gd Hd := by
    have hIs : IsOpen I.X :=
      (((C8.W_isOpen I).prod I.U.isOpen).union (I.U.isOpen.prod (C8.W_isOpen I))).inter
        isClosed_diagonal.isOpen_compl
    have hIX : I.X ⊆ (I.U : Set (E n)) ×ˢ (I.U : Set (E n)) := by
      rintro _ ⟨h | h, _⟩
      · exact ⟨h.1.1, h.2⟩
      · exact ⟨h.1, h.2.1⟩
    exact weakMixed_mono_atScale (caseIII_mixed_atScale hg hA hq hIs hIX hH 0 hr c)
      (cross_atScale I C hr hmap hW)
  have hpr (j : Fin 2) (x : E n) (hx : x ∈ C.Ω) :
      (M j).a x = (Jg gd x : ℂ) • cplx (C.gm j x)⁻¹ := by
    have hgdx : C.gm j x = gd x := by simpa [gd, metricAtScale, GB.affine] using hgm j x hx
    rw [hgdx]
    ext i k
    simp [M, magOp, Dg, cplx, Matrix.smul_apply]
  exact {
    C := C
    L₁ := M 0
    L₂ := M 1
    κ := fun _ x => (Jg gd x : ℂ)
    B := B
    G := Gd
    H := Hd
    src := src
    adm₁ := hM 0
    adm₂ := hM 1
    pr₁ := hpr 0
    pr₂ := hpr 1
    green := hgM
    src_l2 := l2Loc_product_mul_snd (Src.UU_sub C.Ω) hGdc.continuousOn hfJ
    src_eq := fun φ _ => integral_congr_ae (Eventually.of_forall fun p => by
      simp only [B, src, fJ, inY, mul_assoc])
    src_joint := source_mul_snd_weakX (hM 0) hGdc.continuousOn (green_joint (hM 0) hgM) hfJ
    mixed := hmix }

/-- Transfer the cone continuation along the same dilation that defines the setting.
The geometric input is inclusion of the collar cone in the pullback of the root cone. -/
theorem caseIII_setting_extends {I : Interface n} {C : Collar n} {r : ℝ} (hr : 0 < r)
    {g : MetricField n} (hg : SmoothElliptic I.U g)
    {A : Fin 2 → E n → Fin n → ℂ}
    (hA : ∀ j i, ContDiffOn ℝ ∞ (fun x => A j x i) I.U)
    {q : Fin 2 → E n → ℂ} (hq : ∀ j, LInfLoc (I.U : Set (E n)) (q j))
    {f : E n → ℂ} (hf : L2Loc (I.U : Set (E n)) f)
    {G H : P n → ℂ} (hG : GreenKernel (magOp g (A 0) (q 0)) I.U G)
    (hGc : ContDiffOn ℝ 1 G (Src.UU I.U))
    (hH : WeakMixed (magOp g (A 0) (q 0)) (magOp g (A 1) (q 1))
      (fun φ y => (Jg g y : ℂ) * f y * φ y) I.X G H)
    (hmap : ∀ x ∈ C.Ω, r • x ∈ I.U)
    (hgm : ∀ j x, x ∈ C.Ω → C.gm j x = g (r • x))
    (hW : C.W = {x | x ∈ C.Ω ∧ r • x ∈ I.W})
    {O : Set (P n)} (hO : IsOpen O) (hOdiag : O ⊆ offDiag)
    {H' : P n → ℂ} (hH' : WeakMixed (magOp g (A 0) (q 0)) (magOp g (A 1) (q 1))
      (fun φ y => (Jg g y : ℂ) * f y * φ y) (I.X ∪ O) G H')
    (hagree : H' =ᵐ[volume.restrict I.X] H)
    {Z : Set (P n)} (hZ : Z ⊆ pairAffine 0 r ⁻¹' O ∩ ((C.Ω : Set (E n)) ×ˢ C.Ω)) :
    (caseIII_setting_of_dilation I C hr hg hA hq hf hG hGc hH hmap hgm hW).ExtendsTo Z := by
  let Pmap := pairAffine (0 : E n) r
  let N := Pmap ⁻¹' O ∩ ((C.Ω : Set (E n)) ×ˢ C.Ω)
  let D := (I.X ∪ O) ∩ ((I.U : Set (E n)) ×ˢ I.U)
  let c : ℂ := ((r ^ n * (r ^ 2)⁻¹ : ℝ) : ℂ)
  have hN : IsOpen N := (hO.preimage (pairAffine_smooth 0 r).continuous).inter
    (C.Ω.isOpen.prod C.Ω.isOpen)
  have hD : IsOpen D := ((((C8.W_isOpen I).prod I.U.isOpen).union
    (I.U.isOpen.prod (C8.W_isOpen I))).inter isClosed_diagonal.isOpen_compl).union hO |>.inter
    (I.U.isOpen.prod I.U.isOpen)
  have hPair : ∀ p ∈ ((C.Ω : Set (E n)) ×ˢ C.Ω), Pmap p ∈ ((I.U : Set (E n)) ×ˢ I.U) := by
    intro p hp
    exact ⟨by simpa [Pmap, pairAffine, GB.affine] using hmap p.1 hp.1,
      by simpa [Pmap, pairAffine, GB.affine] using hmap p.2 hp.2⟩
  have hCross := cross_atScale I C hr hmap hW
  have hPre : cross (C.Ω : Set (E n)) C.W ∪ N ⊆ Pmap ⁻¹' D := by
    rintro p (hp | hp)
    · have hpΩ : p ∈ ((C.Ω : Set (E n)) ×ˢ C.Ω) := by
        rcases hp.1 with h | h
        · exact ⟨C.W_sub h.1, h.2⟩
        · exact ⟨h.1, C.W_sub h.2⟩
      exact ⟨Or.inl (hCross hp), hPair p hpΩ⟩
    · exact ⟨Or.inr hp.1, hPair p hp.2⟩
  refine ⟨N, hN, hZ, ?_, inter_subset_right, fun p => c * H' (Pmap p), ?_, ?_⟩
  · intro p hp h
    exact hOdiag hp.1 (show (Pmap p).1 = (Pmap p).2 from congrArg (GB.affine 0 r) h)
  · exact weakMixed_mono_atScale
      (caseIII_mixed_atScale hg hA hq hD inter_subset_right
        (weakMixed_mono_atScale hH' inter_subset_left) 0 hr c) hPre
  · have h := (pairAffine_ae_iff (a := (0 : E n)) hr (D := I.X)).mpr hagree
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hCross h] with p hp
    exact congrArg (c * ·) hp

end LocalCalderon.Thm21.Geom
