module

public import Proof.LocalCalderon.ENodeDefs
public import Proof.LocalCalderon.Thm21LeavesMag
public import Proof.LocalCalderon.ENodeC8Src
public import Proof.LocalCalderon.ENodeC8Prep
import Proof.LocalCalderon.GlobalPatchG5Adm
import Proof.LocalCalderon.GreenBdBounds
import Proof.LocalCalderon.GlobalG11Readout
import Proof.LocalCalderon.GreenJoint
import Mathlib

@[expose] public section
noncomputable section

namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory TopologicalSpace
open scoped ContDiff Topology ENNReal
open _root_.LocalCalderon.Thm21.Cross C8.Src

variable {n : ℕ}

/-- A locally square-integrable multiplier in the second factor can be multiplied
by a continuous function on a separated product. -/
theorem l2Loc_product_mul_snd {U V : Set (E n)} {D : Set (P n)}
    (hD : D ⊆ U ×ˢ V) {g : P n → ℂ} (hg : ContinuousOn g D)
    {f : E n → ℂ} (hf : L2Loc V f) :
    L2LocOn D (fun p => g p * f p.2) := by
  intro Q hQD hQ
  let Q₁ := Prod.fst '' Q
  let Q₂ := Prod.snd '' Q
  have hQ₁ : IsCompact Q₁ := hQ.image continuous_fst
  have hQ₂ : IsCompact Q₂ := hQ.image continuous_snd
  have hQ₂V : Q₂ ⊆ V := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hD (hQD hp)).2
  have hrect : Q ⊆ Q₁ ×ˢ Q₂ := fun p hp => ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩
  let : IsFiniteMeasure (volume.restrict Q₁) := ⟨by simpa using hQ₁.measure_lt_top (μ := volume)⟩
  have hp := (hf Q₂ hQ₂V hQ₂).comp_snd (volume.restrict Q₁)
  have hp' : MemLp (fun p : P n => f p.2) 2 (volume.restrict Q) := by
    rw [← Cross.volume_restrict_rect] at hp
    exact hp.mono_measure (Measure.restrict_mono hrect le_rfl)
  have hgQ := hg.mono hQD
  obtain ⟨C, hC⟩ := hQ.exists_bound_of_continuousOn hgQ
  refine MemLp.of_le_mul (c := C) hp'
    ((hgQ.aestronglyMeasurable hQ.measurableSet).mul hp'.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hQ.measurableSet] with p hpQ
  exact (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_right (hC p hpQ) (norm_nonneg _))

set_option maxHeartbeats 500000 in
/-- A multiplier depending on the second variable preserves the first weak factor
equation. Square integrability is obtained using the continuous Green representative. -/
theorem source_mul_snd_weakX {U : Opens (E n)} {L : Op n} (hL : L.Admissible U)
    {G : P n → ℂ} (hG : ContinuousOn G (UU U))
    (hGweak : WeakJoint L.appT L.app (UU U) G)
    {f : E n → ℂ} (hf : L2Loc U f) :
    ∀ φ, TestOn (UU U) φ → ∫ p, (G p * f p.2) * inX L.appT φ p = 0 := by
  let F : P n → ℂ := fun p => G p * f p.2
  have hF : L2LocOn (UU U) F := l2Loc_product_mul_snd (UU_sub U) hG hf
  intro φ hφ
  refine GK.patch (fun φ => ∫ p, F p * inX L.appT φ p) ?_ ?_ hφ
  · intro ι s v hv
    have hv' : ∀ i ∈ s, TestOn ((U : Set (E n)) ×ˢ (U : Set (E n))) (v i) :=
      fun i hi => testOn_mono (hv i hi) (UU_sub U)
    simp only [GK.inX_finsum hL s hv', Finset.mul_sum]
    exact integral_finsetSum s fun i hi => int_X hL subset_rfl hF (hv i hi)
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
    have hAU : A ⊆ U := fun x hx => (hK (hAB (show (x,p.2) ∈ A ×ˢ B from ⟨hx,hBc⟩))).1.1
    have hG2 : MemLp G 2 (volume.restrict (A ×ˢ B)) :=
      (hGweak.1 _ hK (isCompact_closedBall _ _ |>.prod (isCompact_closedBall _ _))).mono_measure
        (Measure.restrict_mono hAB le_rfl)
    have hF2 : MemLp F 2 (volume.restrict (A ×ˢ B)) :=
      (hF _ hK (isCompact_closedBall _ _ |>.prod (isCompact_closedBall _ _))).mono_measure
        (Measure.restrict_mono hAB le_rfl)
    have hAf : volume A ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
    have hBf : volume B ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
    have g := GK.goodOp_mono (goodOp_appT hL U.isOpen) hAU
    have gx := GK.goodX_mono (goodX_appT hL U.isOpen) hAU
    have hfib := ae_fibre_x g Metric.isOpen_ball hAf hBf hG2 (fun ψ χ hψ hχ => by
      let T := fun p : P n => ψ p.1 * χ p.2
      have hT := testOn_tensor hψ hχ
      have hpt : ∀ z, inX L.appT T z = χ z.2 * L.appT ψ z.1 := by
        intro z
        change L.appT (fun x => ψ x * χ z.2) z.1 = _
        simp_rw [mul_comm (ψ _) (χ z.2)]
        exact g.cmul _ _ _
      have heq := (hGweak.2 T (testOn_mono hT (hAB.trans hK))).1
      rw [integral_inX_eq gx (X := A ×ˢ B) (prod_mono le_rfl (subset_univ _)) hT] at heq
      change (∫ p in A ×ˢ B, G p * inX L.appT T p) = 0 at heq
      simpa only [hpt] using heq)
    have hFfib : ∀ᵐ y ∂(volume.restrict B), L2Sol L.appT A (fun x => F (x,y)) := by
      filter_upwards [hfib] with y hy
      refine ⟨?_, fun ψ hψ hψc hψs => ?_⟩
      · simpa only [F, mul_comm] using hy.1.const_mul (f y)
      · simp only [F]
        have h := hy.2 ψ hψ hψc hψs
        calc
          ∫ x in A, G (x, y) * f y * L.appT ψ x =
              ∫ x in A, f y * (G (x, y) * L.appT ψ x) := by
                apply integral_congr_ae
                exact Filter.Eventually.of_forall fun _ => by ring
          _ = 0 := by rw [integral_const_mul, h, mul_zero]
    refine ⟨ε / 2, by linarith, hAB.trans hK, fun v hv => ?_⟩
    rw [integral_inX_eq gx (X := A ×ˢ B) (prod_mono le_rfl (subset_univ _)) hv]
    exact prod_of_fibre_x gx hAf hBf hF2 hFfib hv

/-- Apply C8 to the actual magnetic source and a continuous Green representative. -/
theorem caseIII_cone_preparation (hn : 2 ≤ n) (I : Interface n)
    {g : MetricField n} (hg : SmoothElliptic I.U g)
    {A : Fin 2 → E n → Fin n → ℂ}
    (hA : ∀ j i, ContDiffOn ℝ ∞ (fun x => A j x i) I.U)
    {q : Fin 2 → E n → ℂ} (hq : ∀ j, LInfLoc (I.U : Set (E n)) (q j))
    {f : E n → ℂ} (hf : L2Loc (I.U : Set (E n)) f)
    {G H : P n → ℂ} (hG : GreenKernel (magOp g (A 0) (q 0)) I.U G)
    (hH : WeakMixed (magOp g (A 0) (q 0)) (magOp g (A 1) (q 1))
      (fun φ y => (Jg g y : ℂ) * f y * φ y) I.X G H)
    (a : ℝ) (ha : 1 < a) :
    ∃ G' : P n → ℂ,
      G' =ᵐ[volume.restrict ((I.U : Set (E n)) ×ˢ (I.U : Set (E n)))] G ∧
      ContDiffOn ℝ 1 G' (UU I.U) ∧
      GreenKernel (magOp g (A 0) (q 0)) I.U G' ∧
      WeakMixed (magOp g (A 0) (q 0)) (magOp g (A 1) (q 1))
        (fun φ y => (Jg g y : ℂ) * f y * φ y) I.X G' H ∧
      (∀ Q ⊆ (I.U : Set (E n)), IsCompact Q → ∃ CG : ℝ,
        ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y →
          ‖G' (x,y)‖ + ‖x-y‖ * ‖fderiv ℝ G' (x,y)‖ ≤
            CG * ‖x-y‖ ^ (2 * alphaN n - n)) ∧
      ∃ UA ∈ 𝓝 (0 : E n), UA ⊆ I.U ∧ ∃ O : Set (P n), IsOpen O ∧
        coneSet I.U I.W g UA a ⊆ O ∧ O ⊆ offDiag ∧
        ∃ H' : P n → ℂ,
          WeakMixed (magOp g (A 0) (q 0)) (magOp g (A 1) (q 1))
            (fun φ y => (Jg g y : ℂ) * f y * φ y) (I.X ∪ O) G' H' ∧
          H' =ᵐ[volume.restrict I.X] H := by
  let B := fun (φ : E n → ℂ) y => (Jg g y : ℂ) * f y * φ y
  let L := fun j => magOp g (A j) (q j)
  have hL : ∀ j, (L j).Admissible I.U :=
    fun j => Global.GP.magOp_admissible I.U.isOpen hg (hA j) (hq j)
  obtain ⟨G', hGe, hGc, hGb⟩ := greenBounds hn (hL 0) hG
  let : NeZero n := ⟨by omega⟩
  have hG' : GreenKernel (L 0) I.U G' := Global.G11.greenKernel_congr_ae hG hGe.symm
  have hJ : ContinuousOn (fun x => (Jg g x : ℂ)) I.U :=
    Complex.continuous_ofReal.comp_continuousOn (contDiffOn_Jg hg).continuousOn
  let fJ := fun x => (Jg g x : ℂ) * f x
  have hfJ : L2Loc (I.U : Set (E n)) fJ := by
    intro Q hQU hQc
    let h := hJ.mono hQU
    obtain ⟨C, hC⟩ := hQc.exists_bound_of_continuousOn h
    have hfQ := hf Q hQU hQc
    refine MemLp.of_le_mul (c := C) hfQ
      ((h.aestronglyMeasurable hQc.measurableSet).mul hfQ.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hQc.measurableSet] with y hy
    exact (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_right (hC y hy) (norm_nonneg _))
  let src := fun p : P n => G' p * fJ p.2
  have hs : L2LocOn (UU I.U) src := l2Loc_product_mul_snd (UU_sub I.U) hGc.continuousOn hfJ
  have hsX := source_mul_snd_weakX (hL 0) hGc.continuousOn (green_joint (hL 0) hG') hfJ
  have hs_eq : ∀ φ, TestOn (UU I.U) φ → ∫ p, G' p * inY B φ p = ∫ p, src p * φ p := by
    intro φ _
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun p => by simp only [src, inY, B, fJ]; ring
  have hH' : WeakMixed (L 0) (L 1) B I.X G' H := by
    refine ⟨hH.1, fun φ hφ => ⟨(hH.2 φ hφ).1, (hH.2 φ hφ).2.trans ?_⟩⟩
    have hproj : tsupport φ ⊆ (I.U : Set (E n)) ×ˢ (I.U : Set (E n)) := by
      intro p hp
      rcases (hφ.2.2 hp).1 with h | h
      · exact ⟨h.1.1, h.2⟩
      · exact ⟨h.1, h.2.1⟩
    have he := (ae_restrict_iff' (isClosed_tsupport φ).measurableSet).mp
      (ae_restrict_of_ae_restrict_of_subset hproj hGe)
    apply integral_congr_ae
    filter_upwards [he] with p hp
    by_cases h : p ∈ tsupport φ
    · rw [hp h]
    · simp [inY, B, image_eq_zero_of_notMem_tsupport h]
  have hpr (j : Fin 2) (x : E n) :
      (L j).a x = (Jg g x : ℂ) • cplx (g x)⁻¹ := by
    ext i k
    simp [L, magOp, Dg, cplx, Matrix.smul_apply]
  refine ⟨G', hGe, hGc, hG', hH', hGb, ?_⟩
  exact C8.lem_preparation hn I (L 0) (L 1) (hL 0) (hL 1) g g hg hg rfl
    (fun x => (Jg g x : ℂ)) (fun x => (Jg g x : ℂ))
    (fun x _ => hpr 0 x) (fun x _ => hpr 1 x)
    B G' H src hG' hs hs_eq hsX hH' a ha

end LocalCalderon.Thm21.Geom
