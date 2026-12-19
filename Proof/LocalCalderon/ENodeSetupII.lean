module

public import Proof.LocalCalderon.ENodeSetupIIIMagNormalized
public import Proof.LocalCalderon.ENodeSetupIIDilation
public import Proof.LocalCalderon.ENodeSetupIIISolutions
public import Proof.LocalCalderon.ENodeSetupIIIBasics
public import Proof.LocalCalderon.ENodeSetupIIIConeScale
public import Proof.LocalCalderon.CollarD1Std
public import Proof.LocalCalderon.ENodeSetupIIINearOne
import Proof.LocalCalderon.PropGermC2
import Proof.LocalCalderon.GlobalPatchG3Alg
import Proof.LocalCalderon.ENodeGlueTubeGeometry
import Mathlib

@[expose] public section
noncomputable section

namespace LocalCalderon.Thm21.Geom
open Set _root_.Metric Filter MeasureTheory TopologicalSpace
open scoped ContDiff Topology ENNReal
open C8

variable {n : ℕ}

private theorem Setting.caseII_bSize (S : Setting n)
    {T : E n → Matrix (Fin n) (Fin n) ℂ}
    (hB : ∀ v y, S.B v y = -(∑ i, ∑ j, T y i j * d2 v i j y))
    (hT : ∀ i j, L2Loc (S.C.Ω : Set (E n)) (fun y => T y i j))
    (hTW : ∀ i j, (fun y => T y i j) =ᵐ[volume.restrict S.C.W] 0) :
    S.BSize 1 (Jsum T) := by
  refine ⟨T, 0, 0, ?_, ?_⟩
  · exact ⟨fun v _ y => by simp [hB], hT, fun _ _ _ _ => MemLp.zero,
      fun _ _ _ => MemLp.zero, hTW, fun _ => Filter.EventuallyEq.rfl, Filter.EventuallyEq.rfl⟩
  · intro y _
    rw [Jsum, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simp

/-- Construct the complete tensor collar after normalization of the root metric
and the interface normal. The source and Green constants follow the collar power. -/
theorem setupII_normalized (hn : 3 ≤ n) (I : Interface n)
    (g : MetricField n) (hg : SmoothElliptic I.U g) (hg0 : g 0 = 1)
    (htan : ∃ a > (0 : ℝ), ∀ v : E n, fderiv ℝ I.ρ 0 v = a * v ⟨n - 1, by omega⟩)
    (hharm : ∀ k, ∀ x ∈ I.U, ∑ i, d1 (fun z => Dg g z i k) i x = 0)
    (T : E n → Matrix (Fin n) (Fin n) ℂ)
    (hTs : ∀ᵐ y ∂volume.restrict (I.U : Set (E n)), (T y).transpose = T y)
    (hT : ∀ i k, L2Loc (I.U : Set (E n)) (fun y => T y i k))
    (hTW : ∀ i k, (fun y => T y i k) =ᵐ[volume.restrict I.W] 0)
    (hdiv : ∀ k, ∀ v : E n → ℂ, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ I.U →
        ∑ i, ∫ y, T y i k * d1 v i y = 0)
    (G H : P n → ℂ) (hG : GreenKernel (divOp g) I.U G)
    (hH : WeakMixed (divOp g) (divOp g)
      (fun φ y => -(∑ i, ∑ k, T y i k * d2 φ i k y)) I.X G H)
    (hvan : I.Vanishes H) :
    ∃ (K : ℕ → ℝ) (Kc Cf CJ : ℝ), ∀ m : ℕ, ∃ (CG CF : ℝ) (S : Setting n)
      (Td : E n → Matrix (Fin n) (Fin n) ℂ),
      CaseIIOut S m K Kc CG CF Cf CJ Td ∧ CaseIIJetPayload S m Kc CF (Jsum Td) ∧
      S.DilOf I G H ∧
      ((∃ V ∈ 𝓝 (0 : E n), ∀ i k, (fun x => Td x i k) =ᵐ[volume.restrict V] 0) →
        ∃ V ∈ 𝓝 (0 : E n), ∀ i k, (fun x => T x i k) =ᵐ[volume.restrict V] 0) := by
  let : NeZero n := ⟨by omega⟩
  have hn2 : 2 ≤ n := by omega
  have hadm := caseII_divOp_admissible hg
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.mp I.U.isOpen 0 I.zero_mem
  let Q := closedBall (0 : E n) (ρ / 2)
  have hQ : IsCompact Q := isCompact_closedBall _ _
  have hQU : Q ⊆ I.U := (closedBall_subset_ball (half_lt_self hρ)).trans hρU
  obtain ⟨Kc, hKc, hCoeffs⟩ := Setting.coeffBounds_of_scale hadm hadm hQ hQU
  obtain ⟨ε, t₀, R₀, R, lam₀, K, hlam₀, hcollar⟩ := collar_exists_std hn2 I g g hg hg ⟨hg0,hg0⟩ htan
  have hK : 0 < K 0 := by
    obtain ⟨C, _, _, _, _, _, hC, _⟩ := hcollar (lam₀/2) ⟨half_pos hlam₀, half_lt_self hlam₀⟩
    exact D4Local.K0_pos C hC
  refine ⟨K, Kc, 1 + (K 0 + 1) + n, 1, fun m => ?_⟩
  let d₀ := ((K 0)⁻¹ / 2) ^ m / 4
  let a₀ := 2 * K 0 / ((K 0)⁻¹ * d₀) + 1
  have hd₀ : 0 < d₀ := by dsimp [d₀]; positivity
  have ha₀ : 0 < a₀ := by dsimp [a₀]; positivity
  obtain ⟨ρ₁, hρ₁, a₁, ha₁, hConeScale⟩ := caseIII_cone_atScale_uniform I hg a₀ ha₀
  obtain ⟨G', hGe, hGc, hG', hH', hGb, UA, hUA, _, O, hO, hCO, hOdiag, H', hHCO, hHagree⟩ :=
    caseII_cone_preparation hn I hg hT hTs hdiv hG hH a₁ ha₁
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
  let S := caseII_setting_of_dilation I C hr hg hT hTs hdiv hG' hGc hH' hmap hgm hW
  let gd := metricAtScale g (0,r)
  let Td := T ∘ GB.affine 0 r
  let c : ℂ := ((r^n * (r^2)⁻¹ : ℝ) : ℂ)
  have hD : S.DilOf I G H := by
    refine ⟨r, c, c, G', hr, hmap, hW, hGe, hGc.of_le (by simp), ?_, ?_⟩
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
  have hgdC (j x) (hx : x ∈ C.Ω) : C.gm j x = gd x := by
    simpa [gd, metricAtScale, GB.affine] using hgm j x hx
  have hTd (i k : Fin n) : L2Loc (C.Ω : Set (E n)) (fun y => Td y i k) := by
    intro Q hQ hQc
    simpa only [Td, Function.comp_apply, one_mul] using
      local_memLp_atScale (hT i k) 0 hr (1 : ℂ) Q (hQ.trans hQmapU) hQc
  have hTds : ∀ᵐ y ∂volume.restrict (C.Ω : Set (E n)), (Td y).transpose = Td y :=
    ae_restrict_of_ae_restrict_of_subset hQmapU (GB.affine_ae_pullback hr hTs)
  have hTdW (i k : Fin n) : (fun y => Td y i k) =ᵐ[volume.restrict C.W] 0 := by
    have hsub : C.W ⊆ GB.affine 0 r ⁻¹' I.W := by
      rw [hW]
      intro x hx
      simpa [GB.affine] using hx.2
    exact ae_restrict_of_ae_restrict_of_subset hsub (GB.affine_ae_pullback hr (hTW i k))
  have hdivd := caseII_tensor_div_atScale hdiv hr hQmapU
  have hharmd (k : Fin n) (x : E n) (hx : x ∈ C.Ω) :
      ∑ i, d1 (fun z => Dg gd z i k) i x = 0 :=
    caseII_div_harmonic_atScale hg hharm 0 r k (hQmapU hx)
  have hCoeff := hCoeffs S 0 r hr hr1 hQmap'
    (fun x hx => caseII_divOp_atScale hg 0 r (hQmapU hx))
    (fun x hx => caseII_divOp_atScale hg 0 r (hQmapU hx))
  have hbsize : S.BSize 1 (Jsum Td) :=
    S.caseII_bSize (fun _ _ => rfl) hTd hTdW
  have hStdS : S.Std K Kc := by
    obtain ⟨c2,c1,c0,hBf,_⟩ := hbsize
    exact ⟨hC, hCoeff.1, hVan, ⟨c2,c1,c0,hBf⟩, hStd, hMarg⟩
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
    apply caseII_setting_extends hr hg hT hTs hdiv hG' hGc hH' hmap hgm hW hO hOdiag hHCO hHagree
    intro p hp
    refine ⟨?_, hp.1, hp.2.1⟩
    have h := hCO (hinc hp)
    simpa [pairAffine, GB.affine] using h
  obtain ⟨CG₀, hCG₀⟩ := hGb Q hQU hQ 0
  obtain ⟨CG₁, hCG₁⟩ := hGb Q hQU hQ 1
  obtain ⟨CG₂, hCG₂⟩ := hGb Q hQU hQ 2
  have hα : alphaN n = 1 := by simp [alphaN, hn]
  have hGb' (x : E n) (hx : x ∈ Q) (y : E n) (hy : y ∈ Q) (hxy : x ≠ y) :
      ‖G' (x,y)‖ + ‖x-y‖ * ‖fderiv ℝ G' (x,y)‖ ≤
        (CG₀ + CG₁) * ‖x-y‖ ^ (2 * alphaN n - n) := by
    have hd := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    have he₀ := hCG₀ x hx y hy hxy
    have he₁ := hCG₁ x hx y hy hxy
    rw [norm_iteratedFDeriv_zero] at he₀
    rw [norm_iteratedFDeriv_one] at he₁
    push_cast at he₀ he₁
    rw [sub_zero] at he₀
    rw [hα, mul_one, add_mul]
    refine add_le_add he₀ ((mul_le_mul_of_nonneg_left he₁ hd.le).trans_eq ?_)
    rw [← mul_assoc, mul_comm ‖x-y‖ CG₁, mul_assoc]
    conv_lhs => enter [2, 1]; rw [← Real.rpow_one ‖x-y‖]
    rw [← Real.rpow_add hd]
    congr 2
    ring
  let CG := max 0 (‖c‖ * (CG₀ + CG₁) * r ^ (2 * alphaN n - n))
  have hGreen₀ := C.greenBd_atScale (hGc.of_le (by simp)) hGb' hQU 0 hr c hQmap'
  have hGreen : C.GreenBd CG S.G := by
    refine ⟨fun x hx y hy hxy => ⟨(hGreen₀.1 x hx y hy hxy).1, ?_⟩, hGreen₀.2⟩
    exact (hGreen₀.1 x hx y hy hxy).2.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _))
  let κ := fun x => (Jg gd x : ℂ)
  obtain ⟨hκ, hκ0⟩ := mag_density_smooth_nonzero hgd
  obtain ⟨hκr, hκr0⟩ := mag_density_smooth_nonzero hg
  obtain ⟨M, hM⟩ := hQ.exists_bound_of_continuousOn ((hκr.inv hκr0).continuousOn.mono hQU)
  have hκM (y : E n) (hy : y ∈ C.Y) : ‖(κ y)⁻¹‖ ≤ max 0 M :=
    (hM _ (hQmap' (C.Y_sub_Ω hy))).trans (le_max_right _ _)
  let D := ‖c‖ * r^2 * max 0 CG₂ * r ^ (-(n : ℝ))
  have hDG (x : E n) (hx : x ∈ C.Ω) (y : E n) (hy : y ∈ C.Ω)
      (hxy : x ≠ y) (i k : Fin n) :
      ‖d2 (fun z => S.G (x,z)) i k y‖ ≤ D * ‖x-y‖ ^ (-(n : ℝ)) := by
    let X := GB.affine 0 r x
    let Y := GB.affine 0 r y
    have hXY : X ≠ Y := (GB.affine_measurableEmbedding (0 : E n) hr.ne').injective.ne hxy
    have hX := hQmap' hx
    have hY := hQmap' hy
    have hp : pairAffine 0 r (x,y) ∈ Src.UU I.U := ⟨⟨hQU hX, hQU hY⟩, hXY⟩
    change ‖d2 (fun z => c * G' (pairAffine 0 r (x,z))) i k y‖ ≤ _
    rw [caseII_snd_hessian_atScale hGc 0 r c hp i k]
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le]
    have hg2 : ‖d2 (fun z => G' (X,z)) i k Y‖ ≤
        max 0 CG₂ * ‖X-Y‖ ^ ((2 : ℝ) - n - (2 : ℕ)) :=
      (caseII_snd_hessian_le (Src.UU_open I.U) hGc hp i k).trans
        ((hCG₂ X hX Y hY hXY).trans (mul_le_mul_of_nonneg_right
          (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _)))
    have hscale : ‖X - Y‖ = r * ‖x-y‖ := by
      simp [X, Y, GB.affine, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le]
    have hc' : 0 ≤ ‖c‖ * r ^ 2 := by positivity
    refine (mul_le_mul_of_nonneg_left hg2 hc').trans_eq ?_
    rw [show (2 : ℝ) - n - (2 : ℕ) = -(n : ℝ) by push_cast; ring, hscale,
      Real.mul_rpow hr.le (norm_nonneg _)]
    dsimp [D]
    ring
  obtain ⟨CF, _, hF⟩ := C.caseII_trace_source_bound (Cd := Td) (G := S.G)
    (κ := κ) (D := D) (M := max 0 M) (by dsimp [D]; positivity) (le_max_left _ _) hκM hDG
  have hF' : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ᵐ p ∂(volume.restrict (S.C.Tube m s)),
      ‖S.src p * (κ p.2)⁻¹‖ ≤ CF * S.C.d p.1 p.2 ^ (-(n : ℝ)) * ‖Jsum Td p.2‖ := by
    intro s hs
    filter_upwards [ae_restrict_mem (C.enode_tube_open m s).measurableSet] with p hp
    exact hF m s hs.1 p hp
  have had₁ := PG.nrm_admissible S.adm₁ hκ hκ0
  have had₂ := PG.nrm_admissible (PU.Lt_admissible C.Ω.isOpen S.adm₂) hκ hκ0
  have hn₁ : C.NormOp 0 Kc (PU.Nrm κ S.L₁) := by
    intro x hx
    refine ⟨PG.nrm_a S.pr₁ hκ0 x hx, fun i => ?_, ?_⟩
    · change ‖(κ x)⁻¹ * (divOp gd).b x i‖ ≤ Kc
      rw [caseII_divOp_drift_zero hgd hharmd hx, mul_zero, norm_zero]
      exact hKc
    · change ‖(κ x)⁻¹ * 0‖ ≤ Kc
      simpa using hKc
  have hn₂ : C.NormOp 1 Kc (PU.Nrm κ (PU.Lt S.L₂)) := by
    intro x hx
    have ht := caseII_divOp_self_transpose hgd hx
    refine ⟨PG.nrm_a (L := PU.Lt S.L₂) S.pr₂ hκ0 x hx, fun i => ?_, ?_⟩
    · change ‖(κ x)⁻¹ * (PU.Lt (divOp gd)).b x i‖ ≤ Kc
      rw [ht.1, caseII_divOp_drift_zero hgd hharmd hx, mul_zero, norm_zero]
      exact hKc
    · change ‖(κ x)⁻¹ * (PU.Lt (divOp gd)).c x‖ ≤ Kc
      simpa [ht.2] using hKc
  have hInv (j : Fin 2) : SmoothElliptic C.Ω (fun x => (C.gm j x)⁻¹) := by
    refine ⟨fun i k => ?_, fun x hx => ?_⟩
    · exact (Global.GP.contDiffOn_inv_entry hgd i k).congr (fun x hx => by
        change (C.gm j x)⁻¹ i k = (gd x)⁻¹ i k
        rw [hgdC j x hx])
    · change ((C.gm j x)⁻¹).PosDef
      rw [hgdC j x hx]
      exact (hgd.2 x hx).inv
  have hRest := S.caseII_jet_payload hn2 hStd.Yconn hDepth hCone hVan hκ hκ0 hn₁ hn₂
    had₁ had₂ hInv hF'
  refine ⟨CG, CF, S, Td, ?_, hRest, hD, ?_⟩
  · refine {
      std := hStdS
      cb2 := hCoeff.2
      green := hGreen
      geq := fun x hx => (hgdC 1 x hx).trans (hgdC 0 x hx).symm
      cone := ⟨a₀, hDepth, hCone⟩
      bdef := fun _ _ => rfl
      l2 := hTd
      zeroW := hTdW
      symm := hTds
      aff := S.caseII_affine_sol hgd hharmd rfl rfl (fun _ _ => rfl) hTd hTds hdivd
      jet := C.caseII_affine_jet (R := K 0 + 1) (by positivity) (fun x hx => by
        have hh := mem_ball_zero_iff.mp (hC.2.2.2.2.2.1 hx)
        linarith)
      bsize := hbsize
      rest := fun N H' hU => ?_ }
    obtain ⟨L₁n,L₂n,F₀,DH,D2H,Cprep,hN₁,hN₂,ht⟩ := hRest N H' hU
    exact ⟨L₁n,L₂n,F₀,DH,D2H,Cprep,hN₁,hN₂,fun s hs => (ht s hs).1⟩
  · rintro ⟨V, hV, hzero⟩
    let W := GB.affine (0 : E n) r⁻¹ ⁻¹' V
    have hWn : W ∈ 𝓝 (0 : E n) := by
      have h : ContinuousAt (GB.affine (0 : E n) r⁻¹) 0 :=
        (GB.affine_contDiff 0 r⁻¹).continuous.continuousAt
      exact h.preimage_mem_nhds (by simpa [GB.affine] using hV)
    refine ⟨W, hWn, fun i k => ?_⟩
    have h := GB.affine_ae_pullback (x := (0 : E n)) (inv_pos.mpr hr) (hzero i k)
    filter_upwards [h] with y hy
    change T (GB.affine (0 : E n) r (GB.affine 0 r⁻¹ y)) i k = 0 at hy
    simpa [GB.affine, smul_smul, hr.ne'] using hy

/-- Case II preparation on an arbitrary root chart. The tensor is pulled back
as a contravariant density, and invertibility transports its vanishing germ. -/
theorem setupII_root : SetupIIWeakStmt n := by
  intro hn I g hg hharm T hTs hT hTW hdiv G H hG hH hvan
  let : NeZero n := ⟨by omega⟩
  obtain ⟨e, hg', hg0, htan⟩ := caseIII_root_geometry (by omega) I g hg
  let I' := Interface.linearPull I e
  let g' := linearPullMetric e g
  let T' := caseII_linearPullTensor e T
  let G' := G ∘ pairChart e
  let H' := H ∘ pairChart e
  have hTs' : ∀ᵐ y ∂volume.restrict (I'.U : Set (E n)), (T' y).transpose = T' y :=
    caseII_tensor_linearPull_symm e hTs
  have hT' : ∀ i k, L2Loc (I'.U : Set (E n)) (fun y => T' y i k) :=
    caseII_tensor_linearPull_l2 e hT
  have hTW' : ∀ i k, (fun y => T' y i k) =ᵐ[volume.restrict I'.W] 0 := by
    rw [Interface.linearPull_W]
    exact caseII_tensor_linearPull_zero e hTW
  have hdiv' := caseII_tensor_linearPull_div e hT hdiv
  have hharm' := caseII_harmonic_linearPull e hg hharm
  have hG' : GreenKernel (divOp g') I'.U G' := caseII_greenKernel_linearPull e hg hG
  have hH' := caseII_mixed_linearPull I e g hg T hH
  have hvan' := linearPull_vanishes I e hvan
  obtain ⟨K, Kc, Cf, CJ, hSetup⟩ :=
    setupII_normalized hn I' g' hg' hg0 htan hharm' T' hTs' hT' hTW' hdiv' G' H' hG' hH' hvan'
  refine ⟨K, Kc, Cf, CJ, fun m => ?_⟩
  obtain ⟨CG, CF, S, Td, hOut, hJets, _, hback⟩ := hSetup m
  exact ⟨CG, CF, S, Td, hOut, hJets, fun h => caseII_tensor_linearPull_zero_germ e (hback h)⟩

end LocalCalderon.Thm21.Geom
