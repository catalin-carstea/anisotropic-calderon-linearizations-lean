module

public import Proof.LocalCalderon.ENodeSetupIIIMagNormalized
public import Proof.LocalCalderon.CollarF2CaseIII
public import Proof.LocalCalderon.ENodeSetupIIISolutions
public import Proof.LocalCalderon.ENodeSetupIIIBasics
public import Proof.LocalCalderon.ENodeSetupIIIConeScale
public import Proof.LocalCalderon.CollarD1Std
public import Proof.LocalCalderon.ENodeSetupIIINearOne
import Proof.LocalCalderon.ENodeE6III
import Mathlib

@[expose] public section
noncomputable section

namespace LocalCalderon.Thm21.Geom
open Set _root_.Metric Filter MeasureTheory TopologicalSpace
open scoped ContDiff Topology ENNReal
open C8

variable {n : ℕ}

private theorem vBd_mono (C : Collar n) {v : E n → ℂ} {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hv : C.VBd a v) : C.VBd b v :=
  ⟨hv.1, fun y hy => ⟨(inv_anti₀ ha hab).trans (hv.2 y hy).1,
    (hv.2 y hy).2.1.trans hab, (hv.2 y hy).2.2.trans hab⟩⟩

private theorem coeffBound_mono (S : Setting n) {a b : ℝ} (hab : a ≤ b)
    (ha : S.CoeffBound a) : S.CoeffBound b := by
  intro x hx i k
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := ha x hx i k
  exact ⟨h₁.trans hab, h₂.trans hab, h₃.trans hab, h₄.trans hab, h₅.trans hab, h₆.trans hab⟩

private theorem coeffBound2_mono (S : Setting n) {a b : ℝ} (hab : a ≤ b)
    (ha : S.CoeffBound2 a) : S.CoeffBound2 b :=
  ⟨ha.1.mono fun _ h => ⟨h.1.trans hab, h.2.trans hab⟩,
    fun x hx i k => ⟨(ha.2 x hx i k).1.trans hab, (ha.2 x hx i k).2.trans hab⟩⟩

/-- The exact setup conclusion in normalized coordinates, once the two local
nonvanishing solutions have been selected. All coefficient and interpolation
bounds precede the collar power; the Green and source bounds follow it. -/
theorem setupIII_weak_of_normalized_solutions (hn : 2 ≤ n) (I : Interface n)
    (g : MetricField n) (hg : SmoothElliptic I.U g) (hg0 : g 0 = 1)
    (htan : ∃ a > (0 : ℝ), ∀ v : E n, fderiv ℝ I.ρ 0 v = a * v ⟨n - 1, by omega⟩)
    (A : Fin 2 → E n → Fin n → ℂ) (hA : ∀ j i, ContDiffOn ℝ ∞ (fun x => A j x i) I.U)
    (q : Fin 2 → E n → ℂ) (hq : ∀ j, LInfLoc (I.U : Set (E n)) (q j))
    (f : E n → ℂ) (hf : L2Loc (I.U : Set (E n)) f) (hfW : f =ᵐ[volume.restrict I.W] 0)
    (G H : P n → ℂ) (hG : GreenKernel (magOp g (A 0) (q 0)) I.U G)
    (hH : WeakMixed (magOp g (A 0) (q 0)) (magOp g (A 1) (q 1))
      (fun φ y => (Jg g y : ℂ) * f y * φ y) I.X G H)
    (hvan : I.Vanishes H)
    (Usol : Opens (E n)) (hsol₀ : (0 : E n) ∈ Usol) (hsolU : Usol ≤ I.U)
    (v u : E n → ℂ) (hv : ContDiffOn ℝ 1 v Usol) (hu : ContDiffOn ℝ 1 u Usol)
    (hv0 : ∀ x ∈ Usol, v x ≠ 0) (hu0 : ∀ x ∈ Usol, u x ≠ 0)
    (hsolv : ∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Usol →
      ∫ x, v x * (magOp g (A 0) (q 0)).app φ x = 0)
    (hsolu : ∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Usol →
      ∫ x, u x * (magOp g (A 1) (q 1)).appT φ x = 0) :
    ∃ (K : ℕ → ℝ) (Kc Cf CJ Cv : ℝ), 0 < Cv ∧ ∀ m : ℕ, ∃ (CG CF : ℝ) (S : Setting n)
      (gd : MetricField n) (A₀ A₁ : E n → Fin n → ℂ) (q₀ q₁ fd vd ud : E n → ℂ),
      CaseIIIOut S m K Kc CG CF Cf CJ Cv gd A₀ A₁ q₀ q₁ fd vd ud ∧
      CaseIIIJetPayload S m Kc CF fd ∧ S.DilOf I G H ∧
      ((∃ V ∈ 𝓝 (0 : E n), fd =ᵐ[volume.restrict V] 0) →
        ∃ V ∈ 𝓝 (0 : E n), f =ᵐ[volume.restrict V] 0) := by
  let L := fun j => magOp g (A j) (q j)
  have hL (j) : (L j).Admissible I.U :=
    Global.GP.magOp_admissible I.U.isOpen hg (hA j) (hq j)
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.mp Usol.isOpen 0 hsol₀
  let Q := closedBall (0 : E n) (ρ / 2)
  have hQ : IsCompact Q := isCompact_closedBall _ _
  have hQUsol : Q ⊆ Usol := (closedBall_subset_ball (half_lt_self hρ)).trans hρU
  have hQU : Q ⊆ I.U := hQUsol.trans hsolU
  obtain ⟨K₁, _, hCoeffs⟩ := Setting.coeffBounds_of_scale (hL 0) (hL 1) hQ hQU
  obtain ⟨K₂, hK₂, hNorms⟩ := mag_normalized_uniform_bounds hg hA hq hQ hQU
  let Kc := max K₁ K₂
  have hKc : 0 ≤ Kc := hK₂.trans (le_max_right _ _)
  obtain ⟨CJ, hCJ⟩ := hQ.exists_bound_of_continuousOn ((contDiffOn_Jg hg).continuousOn.mono hQU)
  obtain ⟨Cv₁, hCv₁, hVb₁⟩ := Collar.vBd_atScale_uniform hQ hQUsol hv (fun x hx => hv0 x (hQUsol hx))
  obtain ⟨Cv₂, hCv₂, hVb₂⟩ := Collar.vBd_atScale_uniform hQ hQUsol hu (fun x hx => hu0 x (hQUsol hx))
  let Cv := max Cv₁ Cv₂
  have hCv : 0 < Cv := zero_lt_one.trans_le (hCv₁.trans (le_max_left _ _))
  obtain ⟨ε, t₀, R₀, R, lam₀, K, hlam₀, hcollar⟩ := collar_exists_std hn I g g hg hg ⟨hg0,hg0⟩ htan
  have hK : 0 < K 0 := by
    obtain ⟨C, _, _, _, _, _, hC, _⟩ := hcollar (lam₀/2) ⟨half_pos hlam₀, half_lt_self hlam₀⟩
    exact D4Local.K0_pos C hC
  refine ⟨K, Kc, Cv, CJ, Cv, hCv, fun m => ?_⟩
  let d₀ := ((K 0)⁻¹ / 2) ^ m / 4
  let a₀ := 2 * K 0 / ((K 0)⁻¹ * d₀) + 1
  have hd₀ : 0 < d₀ := by dsimp [d₀]; positivity
  have ha₀ : 0 < a₀ := by dsimp [a₀]; positivity
  obtain ⟨ρ₁, hρ₁, a₁, ha₁, hConeScale⟩ := caseIII_cone_atScale_uniform I hg a₀ ha₀
  obtain ⟨G', hGe, hGc, hG', hH', hGb, UA, hUA, _, O, hO, hCO, hOdiag, H', hHCO, hHagree⟩ :=
    caseIII_cone_preparation hn I hg hA hq hf hG hH a₁ ha₁
  obtain ⟨e, he, hEUA⟩ := Metric.mem_nhds_iff.mp hUA
  let e₀ := min (ρ/2) (min (ρ₁/4) e)
  have he₀ : 0 < e₀ := lt_min (half_pos hρ) (lt_min (by positivity) he)
  let r := min (lam₀/2) (min 1 (e₀ / (K 0 + 1)))
  have hr : 0 < r := lt_min (half_pos hlam₀) (lt_min one_pos (by positivity))
  have hr1 : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hrlam : r < lam₀ := (min_le_left _ _).trans_lt (half_lt_self hlam₀)
  obtain ⟨C, _, _, _, _, _, hC, hMap, hW, hStd, hMarg, hConv⟩ := hcollar r ⟨hr, hrlam⟩
  have hsmall (x) (hx : x ∈ C.Ω) : r • x ∈ ball (0 : E n) e₀ := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
    have hxb := mem_ball_zero_iff.mp (hC.2.2.2.2.2.1 hx)
    have hrb : r * (K 0 + 1) ≤ e₀ :=
      (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
    nlinarith [mul_lt_mul_of_pos_left hxb hr]
  have hmap (x) (hx : x ∈ C.Ω) : r • x ∈ I.U := (hMap x hx).1
  have hgm (j) (x) (hx : x ∈ C.Ω) : C.gm j x = g (r • x) := by
    fin_cases j
    · exact (hMap x hx).2.1
    · exact (hMap x hx).2.2
  have hQmap (x) (hx : x ∈ C.Ω) : r • x ∈ Q :=
    ball_subset_closedBall (ball_subset_ball (min_le_left _ _) (hsmall x hx))
  have hQmap' : (C.Ω : Set (E n)) ⊆ GB.affine 0 r ⁻¹' Q := by
    intro x hx
    simpa [GB.affine] using hQmap x hx
  let S := caseIII_setting_of_dilation I C hr hg hA hq hf hG' hGc hH' hmap hgm hW
  let gd := metricAtScale g (0,r)
  let Ad := fun j x i => (r : ℂ) * A j (GB.affine 0 r x) i
  let qd := fun j x => (r : ℂ)^2 * q j (GB.affine 0 r x)
  let fd := fun x => (r : ℂ)^2 * f (GB.affine 0 r x)
  let vd := fun x => v (GB.affine 0 r x)
  let ud := fun x => u (GB.affine 0 r x)
  let c : ℂ := ((r^n * (r^2)⁻¹ : ℝ) : ℂ)
  have hD : S.DilOf I G H := by
    refine ⟨r, c, c, G', hr, hmap, hW, hGe, hGc, ?_, ?_⟩
    · intro p _
      change c * G' (pairAffine 0 r p) = _
      simp [pairAffine, GB.affine]
    · intro p
      change c * H (pairAffine 0 r p) = _
      simp [pairAffine, GB.affine]
  have hVan := van_of_dilation S I G H hD hvan
  have hQmapU : (C.Ω : Set (E n)) ⊆ GB.affine 0 r ⁻¹' I.U := hQmap'.trans (preimage_mono hQU)
  have hgd : SmoothElliptic C.Ω gd := by
    have h := smoothElliptic_metricAtScale hg 0 r
    exact ⟨fun i k => (h.1 i k).mono hQmapU, fun x hx => h.2 x (hQmapU hx)⟩
  have hgdC (j x) (hx : x ∈ C.Ω) : C.gm j x = gd x := by simpa [gd, metricAtScale, GB.affine] using hgm j x hx
  have hAd j i : ContDiffOn ℝ ∞ (fun x => Ad j x i) C.Ω :=
    contDiffOn_const.mul ((hA j i).comp (GB.affine_contDiff 0 r).contDiffOn hQmapU)
  have hqd j : LInfLoc (C.Ω : Set (E n)) (qd j) :=
    fun Q hQ hQc => local_memLp_atScale (hq j) 0 hr ((r : ℂ)^2) Q (hQ.trans hQmapU) hQc
  have hfd : L2Loc (C.Ω : Set (E n)) fd :=
    fun Q hQ hQc => local_memLp_atScale hf 0 hr ((r : ℂ)^2) Q (hQ.trans hQmapU) hQc
  have hfWd : fd =ᵐ[volume.restrict C.W] 0 := by
    have h := GB.affine_ae_pullback (x := (0 : E n)) hr hfW
    have hsub : C.W ⊆ GB.affine 0 r ⁻¹' I.W := by
      rw [hW]
      intro x hx
      simpa [GB.affine] using hx.2
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h] with x hx
    simp [fd, hx]
  have hCoeff := hCoeffs S 0 r hr hr1 hQmap' (fun x hx => magOp_atScale hg (hA 0) (q 0) 0 r (hQmapU hx))
    (fun x hx => magOp_atScale hg (hA 1) (q 1) 0 r (hQmapU hx))
  have hbsize : S.BSize CJ fd :=
    Setting.bSize_caseIII S hgd hfd hfWd (fun y hy => hCJ _ (hQmap' (C.Y_sub_Ω hy))) (fun _ _ => rfl)
  have hStdS : S.Std K Kc := by
    obtain ⟨c2,c1,c0,hBf,_⟩ := hbsize
    exact ⟨hC, coeffBound_mono S (le_max_left _ _) hCoeff.1, hVan, ⟨c2,c1,c0,hBf⟩, hStd, hMarg⟩
  have hDepth : 2 * C.Cdepth / (C.c₀ * C.dstar m) < a₀ := by
    have hdlo : d₀ ≤ C.dstar m := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right hC.2.2.2.2.2.2.2.2.2.2.2.1 (by norm_num)) _
    have hden : (K 0)⁻¹ * d₀ ≤ C.c₀ * C.dstar m :=
      mul_le_mul hC.2.2.2.2.2.2.2.2.1 hdlo hd₀.le C.c₀_pos.le
    have he : 2 * C.Cdepth / (C.c₀ * C.dstar m) ≤ 2 * K 0 / ((K 0)⁻¹ * d₀) := by
      calc
        _ ≤ 2 * K 0 / (C.c₀ * C.dstar m) :=
          div_le_div_of_nonneg_right (by linarith [hC.2.2.2.2.2.2.2.2.2.1])
            (le_trans (by positivity) hden)
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    exact he.trans_lt (lt_add_one _)
  have hCone : S.ExtendsTo (S.cone a₀) := by
    have hinc := hConeScale S hr (fun x hx =>
      ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) (hsmall x hx))
      (hgm 0) hW hConv UA (fun x hx =>
        hEUA (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) (hsmall x hx)))
    apply caseIII_setting_extends hr hg hA hq hf hG' hGc hH' hmap hgm hW hO hOdiag hHCO hHagree
    intro p hp
    refine ⟨?_, hp.1, hp.2.1⟩
    have h := hCO (hinc hp)
    simpa [pairAffine, GB.affine] using h
  obtain ⟨CG₀, hCG₀⟩ := hGb Q hQU hQ
  let CG := max 0 (‖c‖ * CG₀ * r ^ (2 * alphaN n - n))
  have hGreen₀ := C.greenBd_atScale hGc hCG₀ hQU 0 hr c hQmap'
  have hGreen : C.GreenBd CG S.G := by
    refine ⟨fun x hx y hy hxy => ⟨(hGreen₀.1 x hx y hy hxy).1, ?_⟩, hGreen₀.2⟩
    exact (hGreen₀.1 x hx y hy hxy).2.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _))
  have hsolg : SmoothElliptic Usol g :=
    ⟨fun i k => (hg.1 i k).mono hsolU, fun x hx => hg.2 x (hsolU hx)⟩
  obtain ⟨hUsol, hVsol⟩ := caseIII_solutions_atScale hr (hQmap'.trans (preimage_mono hQUsol))
    hsolg (fun j i => (hA j i).mono hsolU)
    (fun j Q hQ hQc => hq j Q (hQ.trans hsolU) hQc) hsolu hsolv
  have hvbd : C.VBd Cv vd := vBd_mono C (zero_lt_one.trans_le hCv₁) (le_max_left _ _) (hVb₁ C hr hr1 hQmap)
  have hubd : C.VBd Cv ud := vBd_mono C (zero_lt_one.trans_le hCv₂) (le_max_right _ _) (hVb₂ C hr hr1 hQmap)
  obtain ⟨hb, hc⟩ := hNorms 0 r hr hr1 C.Ω hQmap'
  obtain ⟨CF, L₁n, L₂n, hN₁, hN₂, _, _, hRest⟩ :=
    S.caseIII_traceRest_weak (f := fd) hn hStd.Yconn hDepth hCone hVan hGreen (le_max_left _ _) hKc hgd
      (fun _ => rfl) hgdC (fun x _ => by
        change (magOp gd (Ad 0) (qd 0)).a x = _
        ext i k
        simp [magOp, Dg, cplx, Matrix.smul_apply])
      (fun x _ => by
        change (magOp gd (Ad 1) (qd 1)).a x = _
        ext i k
        simp [magOp, Dg, cplx, Matrix.smul_apply])
      (fun x hx i => ⟨(hb x hx i).1.trans (le_max_right _ _), (hb x hx i).2.trans (le_max_right _ _)⟩)
      (hc.mono fun _ h => ⟨h.1.trans (le_max_right _ _), h.2.trans (le_max_right _ _)⟩)
  refine ⟨CG, CF, S, gd, Ad 0, Ad 1, qd 0, qd 1, fd, vd, ud, ?_, ?_, hD, ?_⟩
  · refine {
      std := hStdS
      cb2 := coeffBound2_mono S (le_max_left _ _) hCoeff.2
      green := hGreen
      geq := fun x hx => (hgdC 1 x hx).trans (hgdC 0 x hx).symm
      cone := ⟨a₀, hDepth, hCone⟩
      gdell := hgd
      A₀s := hAd 0
      A₁s := hAd 1
      q₀b := hqd 0
      q₁b := hqd 1
      L₁ := rfl
      L₂ := rfl
      bdef := fun _ _ => rfl
      fl2 := hfd
      fW := hfWd
      vbd := hvbd
      ubd := hubd
      solv := hVsol
      solu := hUsol
      jetv := C.jetFamily_zero_of_vBd hCv hvbd
      jetu := C.jetFamily_zero_of_vBd hCv hubd
      bsize := hbsize
      rest := fun N H' hU => ?_ }
    obtain ⟨DH,D2H,Cprep,ht⟩ := hRest N H' hU
    exact ⟨L₁n,L₂n,(fun p => S.G p * fd p.2),DH,D2H,Cprep,hN₁,hN₂,fun s hs => (ht s hs).1⟩
  · intro N H' hU
    obtain ⟨DH,D2H,Cprep,ht⟩ := hRest N H' hU
    exact ⟨L₁n,L₂n,(fun p => S.G p * fd p.2),DH,D2H,Cprep,hN₁,hN₂,ht⟩
  · intro h
    apply ae_zero_germ_of_dilation hr (c := (r : ℂ)^2) (by exact pow_ne_zero _ (by exact_mod_cast hr.ne'))
    simpa [fd, GB.affine] using h

/-- Complete case (iii) setup after the common linear chart normalization. -/
theorem setupIII_weak_normalized (hn : 2 ≤ n) (I : Interface n)
    (g : MetricField n) (hg : SmoothElliptic I.U g) (hg0 : g 0 = 1)
    (htan : ∃ a > (0 : ℝ), ∀ v : E n, fderiv ℝ I.ρ 0 v = a * v ⟨n - 1, by omega⟩)
    (A : Fin 2 → E n → Fin n → ℂ) (hA : ∀ j i, ContDiffOn ℝ ∞ (fun x => A j x i) I.U)
    (q : Fin 2 → E n → ℂ) (hq : ∀ j, LInfLoc (I.U : Set (E n)) (q j))
    (f : E n → ℂ) (hf : L2Loc (I.U : Set (E n)) f) (hfW : f =ᵐ[volume.restrict I.W] 0)
    (G H : P n → ℂ) (hG : GreenKernel (magOp g (A 0) (q 0)) I.U G)
    (hH : WeakMixed (magOp g (A 0) (q 0)) (magOp g (A 1) (q 1))
      (fun φ y => (Jg g y : ℂ) * f y * φ y) I.X G H)
    (hvan : I.Vanishes H)
 :
    ∃ (K : ℕ → ℝ) (Kc Cf CJ Cv : ℝ), 0 < Cv ∧ ∀ m : ℕ, ∃ (CG CF : ℝ) (S : Setting n)
      (gd : MetricField n) (A₀ A₁ : E n → Fin n → ℂ) (q₀ q₁ fd vd ud : E n → ℂ),
      CaseIIIOut S m K Kc CG CF Cf CJ Cv gd A₀ A₁ q₀ q₁ fd vd ud ∧
      CaseIIIJetPayload S m Kc CF fd ∧ S.DilOf I G H ∧
      ((∃ V ∈ 𝓝 (0 : E n), fd =ᵐ[volume.restrict V] 0) →
        ∃ V ∈ 𝓝 (0 : E n), f =ᵐ[volume.restrict V] 0) := by
  have hadm (j : Fin 2) : (magOp g (A j) (q j)).Admissible I.U :=
    Global.GP.magOp_admissible I.U.isOpen hg (hA j) (hq j)
  obtain ⟨V, hV₀, hVU, v, u, hv, hu, hv0, hu0, hvsol, husol⟩ :=
    local_caseIII_solutions hn (hadm 0) (hadm 1) I.zero_mem
  exact setupIII_weak_of_normalized_solutions hn I g hg hg0 htan A hA q hq f hf hfW
    G H hG hH hvan V hV₀ hVU v u hv hu hv0 hu0 hvsol husol

/-- Project the original normalized setup from the strengthened weak setup. -/
theorem setupIII_of_normalized_solutions (hn : 2 ≤ n) (I : Interface n)
    (g : MetricField n) (hg : SmoothElliptic I.U g) (hg0 : g 0 = 1)
    (htan : ∃ a > (0 : ℝ), ∀ v : E n, fderiv ℝ I.ρ 0 v = a * v ⟨n - 1, by omega⟩)
    (A : Fin 2 → E n → Fin n → ℂ) (hA : ∀ j i, ContDiffOn ℝ ∞ (fun x => A j x i) I.U)
    (q : Fin 2 → E n → ℂ) (hq : ∀ j, LInfLoc (I.U : Set (E n)) (q j))
    (f : E n → ℂ) (hf : L2Loc (I.U : Set (E n)) f) (hfW : f =ᵐ[volume.restrict I.W] 0)
    (G H : P n → ℂ) (hG : GreenKernel (magOp g (A 0) (q 0)) I.U G)
    (hH : WeakMixed (magOp g (A 0) (q 0)) (magOp g (A 1) (q 1))
      (fun φ y => (Jg g y : ℂ) * f y * φ y) I.X G H)
    (hvan : I.Vanishes H)
    (Usol : Opens (E n)) (hsol₀ : (0 : E n) ∈ Usol) (hsolU : Usol ≤ I.U)
    (v u : E n → ℂ) (hv : ContDiffOn ℝ 1 v Usol) (hu : ContDiffOn ℝ 1 u Usol)
    (hv0 : ∀ x ∈ Usol, v x ≠ 0) (hu0 : ∀ x ∈ Usol, u x ≠ 0)
    (hsolv : ∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Usol →
      ∫ x, v x * (magOp g (A 0) (q 0)).app φ x = 0)
    (hsolu : ∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Usol →
      ∫ x, u x * (magOp g (A 1) (q 1)).appT φ x = 0) :
    ∃ (K : ℕ → ℝ) (Kc Cf CJ Cv : ℝ), 0 < Cv ∧ ∀ m : ℕ, ∃ (CG CF : ℝ) (S : Setting n)
      (gd : MetricField n) (A₀ A₁ : E n → Fin n → ℂ) (q₀ q₁ fd vd ud : E n → ℂ),
      CaseIIIOut S m K Kc CG CF Cf CJ Cv gd A₀ A₁ q₀ q₁ fd vd ud ∧ S.DilOf I G H ∧
      ((∃ V ∈ 𝓝 (0 : E n), fd =ᵐ[volume.restrict V] 0) →
        ∃ V ∈ 𝓝 (0 : E n), f =ᵐ[volume.restrict V] 0) := by
  obtain ⟨K, Kc, Cf, CJ, Cv, hCv, hSetup⟩ := setupIII_weak_of_normalized_solutions hn I g hg hg0 htan
    A hA q hq f hf hfW G H hG hH hvan Usol hsol₀ hsolU v u hv hu hv0 hu0 hsolv hsolu
  refine ⟨K, Kc, Cf, CJ, Cv, hCv, fun m => ?_⟩
  obtain ⟨CG, CF, S, gd, A₀, A₁, q₀, q₁, fd, vd, ud, hOut, _, hDil, hback⟩ := hSetup m
  exact ⟨CG, CF, S, gd, A₀, A₁, q₀, q₁, fd, vd, ud, hOut, hDil, hback⟩

/-- The original normalized setup interface follows from the checked weak setup. -/
theorem setupIII_normalized (hn : 2 ≤ n) (I : Interface n)
    (g : MetricField n) (hg : SmoothElliptic I.U g) (hg0 : g 0 = 1)
    (htan : ∃ a > (0 : ℝ), ∀ v : E n, fderiv ℝ I.ρ 0 v = a * v ⟨n - 1, by omega⟩)
    (A : Fin 2 → E n → Fin n → ℂ) (hA : ∀ j i, ContDiffOn ℝ ∞ (fun x => A j x i) I.U)
    (q : Fin 2 → E n → ℂ) (hq : ∀ j, LInfLoc (I.U : Set (E n)) (q j))
    (f : E n → ℂ) (hf : L2Loc (I.U : Set (E n)) f) (hfW : f =ᵐ[volume.restrict I.W] 0)
    (G H : P n → ℂ) (hG : GreenKernel (magOp g (A 0) (q 0)) I.U G)
    (hH : WeakMixed (magOp g (A 0) (q 0)) (magOp g (A 1) (q 1))
      (fun φ y => (Jg g y : ℂ) * f y * φ y) I.X G H)
    (hvan : I.Vanishes H)
 :
    ∃ (K : ℕ → ℝ) (Kc Cf CJ Cv : ℝ), 0 < Cv ∧ ∀ m : ℕ, ∃ (CG CF : ℝ) (S : Setting n)
      (gd : MetricField n) (A₀ A₁ : E n → Fin n → ℂ) (q₀ q₁ fd vd ud : E n → ℂ),
      CaseIIIOut S m K Kc CG CF Cf CJ Cv gd A₀ A₁ q₀ q₁ fd vd ud ∧ S.DilOf I G H ∧
      ((∃ V ∈ 𝓝 (0 : E n), fd =ᵐ[volume.restrict V] 0) →
        ∃ V ∈ 𝓝 (0 : E n), f =ᵐ[volume.restrict V] 0) := by
  obtain ⟨K, Kc, Cf, CJ, Cv, hCv, hSetup⟩ :=
    setupIII_weak_normalized hn I g hg hg0 htan A hA q hq f hf hfW G H hG hH hvan
  refine ⟨K, Kc, Cf, CJ, Cv, hCv, fun m => ?_⟩
  obtain ⟨CG, CF, S, gd, A₀, A₁, q₀, q₁, fd, vd, ud, hOut, _, hDil, hback⟩ := hSetup m
  exact ⟨CG, CF, S, gd, A₀, A₁, q₀, q₁, fd, vd, ud, hOut, hDil, hback⟩

end LocalCalderon.Thm21.Geom
