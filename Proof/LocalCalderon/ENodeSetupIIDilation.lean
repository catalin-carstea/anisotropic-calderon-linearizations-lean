module

public import Proof.LocalCalderon.CollarF2CaseII
public import Proof.LocalCalderon.ENodeSetupIISource
public import Proof.LocalCalderon.ENodeSetupIIIMagNormalized
import Proof.LocalCalderon.ENodeSetupIIIFactorJets
import Proof.LocalCalderon.ENodeGlueTubeGeometry
import Proof.LocalCalderon.ENodeC8WeakScale
import Proof.LocalCalderon.ENodeSetupIIIScale
import Proof.LocalCalderon.ENodeSetupIIIChartMixed
public import Proof.LocalCalderon.ENodeSetupIIRoot
import Proof.LocalCalderon.ENodeSetupIIIGreen
import Proof.LocalCalderon.GlobalPatchBasic
import Proof.LocalCalderon.GreenJoint
import Proof.LocalCalderon.ENodeSetupIIISetting
import Mathlib

@[expose] public section
noncomputable section

namespace LocalCalderon.Thm21.Geom

open Set MeasureTheory Filter TopologicalSpace
open LocalCalderon.Thm21.PU
open scoped ContDiff Topology ENNReal
variable {n : ℕ}

/-- Prepare the normalized trace on each tube from the continued collar source.
The same weak derivatives are used in the transition bound and operator equations. -/
theorem Setting.caseII_jet_payload (S : Setting n) (hn : 2 ≤ n)
    {m : ℕ} {A Kc CF : ℝ} {J κ : E n → ℂ}
    (hY : IsConnected (interior S.C.Y))
    (hA : 2 * S.C.Cdepth / (S.C.c₀ * S.C.dstar m) < A)
    (hCone : S.ExtendsTo (S.cone A)) (hVan : S.Van)
    (hκ : ContDiffOn ℝ ∞ κ S.C.Ω) (hκ0 : ∀ x ∈ S.C.Ω, κ x ≠ 0)
    (hN₁ : S.C.NormOp 0 Kc (Nrm κ S.L₁)) (hN₂ : S.C.NormOp 1 Kc (Nrm κ (Lt S.L₂)))
    (ha₁ : (Nrm κ S.L₁).Admissible S.C.Ω)
    (ha₂ : (Nrm κ (Lt S.L₂)).Admissible S.C.Ω)
    (hm : ∀ j : Fin 2, SmoothElliptic S.C.Ω (fun x => (S.C.gm j x)⁻¹))
    (hF : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ᵐ p ∂(volume.restrict (S.C.Tube m s)),
      ‖S.src p * (κ p.2)⁻¹‖ ≤ CF * S.C.d p.1 p.2 ^ (-(n : ℝ)) * ‖J p.2‖) :
    CaseIIJetPayload S m Kc CF J := by
  intro N H' hU
  obtain ⟨DH, D2H, Cprep, hRest⟩ :=
    S.traceRest_of_unionExt_and_cone hn hY hA hCone hVan hU hκ hκ hκ0 hκ0 hF
  refine ⟨Nrm κ S.L₁, Nrm κ (Lt S.L₂), (fun p => S.src p * (κ p.2)⁻¹), DH, D2H, Cprep, hN₁, hN₂, fun s hs => ?_⟩
  have hT : S.C.Tube m s ⊆ C8.Src.UU S.C.Ω := by
    intro p hp
    have hpN := hU.2.1 (mem_iUnion₂.mpr ⟨s, hs, hp⟩)
    exact ⟨⟨hp.2.1, S.C.Y_sub_Ω (interior_subset hp.1)⟩, hU.2.2.1 hpN⟩
  have hFL : L2LocOn (S.C.Tube m s) (fun p => S.src p * (κ p.2)⁻¹) := by
    intro Q hQT hQ
    have hQΩ : ∀ p ∈ Q, p.2 ∈ S.C.Ω := fun p hp => (hT (hQT hp)).1.2
    have hsrc := S.src_l2 Q (hQT.trans hT) hQ
    have hcont : ContinuousOn (fun p : P n => (κ p.2)⁻¹) Q :=
      (hκ.inv hκ0).continuousOn.comp continuous_snd.continuousOn hQΩ
    obtain ⟨B, hB⟩ := hQ.exists_bound_of_continuousOn hcont
    refine MemLp.of_le_mul (g := S.src) (c := B) hsrc
      (hsrc.aestronglyMeasurable.mul (hcont.aestronglyMeasurable hQ.measurableSet)) ?_
    filter_upwards [ae_restrict_mem hQ.measurableSet] with p hp
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hB p hp) (norm_nonneg _)
  have hRest' := hRest s hs
  obtain ⟨O, hTO, hLp, hDH, hD2H⟩ := hRest'.1
  let T : Opens (P n) := ⟨S.C.Tube m s, S.C.enode_tube_open m s⟩
  exact ⟨hRest', hFL, genuine_factor_jets (O := T) ha₁ ha₂ (hm 0) (hm 1) (fun x hx => (hN₁ x hx).1) (fun x hx => (hN₂ x hx).1)
    (fun p hp => (hT hp).1) (fun Q hQT hQ => hLp Q (hQT.trans hTO) hQ)
    (hDH.mono hTO) (hD2H.mono hTO) hFL hRest'.2.1⟩

/-- The second Green derivatives give the inverse (n)-th power of distance
in the normalized tensor source bound. -/
theorem Collar.caseII_trace_source_bound (C : Collar n) {G : P n → ℂ}
    {Cd : E n → Matrix (Fin n) (Fin n) ℂ} {κ : E n → ℂ} {D M : ℝ}
    (hD : 0 ≤ D) (hM : 0 ≤ M) (hκ : ∀ y ∈ C.Y, ‖(κ y)⁻¹‖ ≤ M)
    (hG : ∀ x ∈ C.Ω, ∀ y ∈ C.Ω, x ≠ y → ∀ i k,
      ‖d2 (fun z => G (x,z)) i k y‖ ≤ D * ‖x-y‖ ^ (-(n : ℝ))) :
    ∃ CF ≥ (0 : ℝ), ∀ (m : ℕ) (s : ℝ), 0 < s →
      ∀ p ∈ C.Tube m s, ‖caseIISource Cd G p * (κ p.2)⁻¹‖ ≤
        CF * C.d p.1 p.2 ^ (-(n : ℝ)) * ‖Jsum Cd p.2‖ := by
  obtain ⟨B, hB, hBd⟩ := C.tube_distance_le_euclid
  refine ⟨M * D * B ^ (n : ℝ), by positivity, fun m s hs p hp => ?_⟩
  have hyY := interior_subset hp.1
  have hy := C.Y_sub_Ω hyY
  have hdstar : 0 < C.dstar m := by unfold Collar.dstar; have := C.t₀_pos; positivity
  have hr : 0 < C.r m s p.2 := BG.Collar_r_pos C hs _
  have hl : 0 < min (C.dstar m) (2 * C.r m s p.2 / 3) := lt_min hdstar (by positivity)
  have he : 0 < C.ed p.1 p.2 := (ENNReal.ofReal_pos.mpr hl).trans hp.2.2.1
  have hfin := hp.2.2.2.trans ENNReal.ofReal_lt_top
  have hd : 0 < C.d p.1 p.2 := ENNReal.toReal_pos he.ne' hfin.ne
  have hne : p.1 ≠ p.2 := by
    intro h
    rw [h, C.enode_ed_self hy] at he
    exact lt_irrefl _ he
  have hu := hBd p.2 hyY p.1 hp.2.2.2.le
  have hpw : ‖p.1 - p.2‖ ^ (-(n : ℝ)) ≤ B ^ (n : ℝ) * C.d p.1 p.2 ^ (-(n : ℝ)) := by
    have hdiv : C.d p.1 p.2 / B ≤ ‖p.1-p.2‖ := (div_le_iff₀ hB).mpr (by simpa [mul_comm] using hu)
    have hm := Real.rpow_le_rpow_of_nonpos (div_pos hd hB) hdiv (neg_nonpos.mpr (Nat.cast_nonneg n))
    rwa [Real.div_rpow hd.le hB.le, div_eq_mul_inv, Real.rpow_neg hB.le, inv_inv, mul_comm] at hm
  let L := D * ‖p.1 - p.2‖ ^ (-(n : ℝ))
  have htet : ‖caseIISource Cd G p‖ ≤ (∑ i, ∑ k, ‖Cd p.2 i k‖) * L := by
    rw [caseIISource, norm_neg, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hG p.1 hp.2.1 p.2 hy hne i k) (norm_nonneg _)
  have hJ : ‖Jsum Cd p.2‖ = ∑ i, ∑ k, ‖Cd p.2 i k‖ := by
    rw [Jsum, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [norm_mul, hJ]
  calc
    _ ≤ ((∑ i, ∑ k, ‖Cd p.2 i k‖) * L) * M :=
      mul_le_mul htet (hκ p.2 hyY) (norm_nonneg _) (by dsimp [L]; positivity)
    _ ≤ ((∑ i, ∑ k, ‖Cd p.2 i k‖) * (D * (B ^ (n : ℝ) * C.d p.1 p.2 ^ (-(n : ℝ))))) * M := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hpw hD) (by positivity)) hM
    _ = _ := by ring

open C8

/-- Scalar dilation multiplies each of the kernel's second derivatives by the
square of the scale, in addition to the chosen amplitude of the kernel. -/
theorem caseII_snd_hessian_atScale {U : Opens (E n)} {G : P n → ℂ}
    (hG : ContDiffOn ℝ ∞ G (Src.UU U)) (a : E n) (r : ℝ) (c : ℂ)
    {p : P n} (hp : pairAffine a r p ∈ Src.UU U) (i k : Fin n) :
    d2 (fun y => c * G (pairAffine a r (p.1,y))) i k p.2 =
      c * (r : ℂ)^2 * d2 (fun z => G ((pairAffine a r p).1,z)) i k (pairAffine a r p).2 := by
  let f := fun z => G ((pairAffine a r p).1,z)
  have hG' : ContDiffAt ℝ 2 G (pairAffine a r p) :=
    (hG.contDiffAt ((Src.UU_open U).mem_nhds hp)).of_le (by simp)
  have hinc : ContDiffAt ℝ 2 (fun z : E n => ((pairAffine a r p).1,z)) (GB.affine a r p.2) :=
    (contDiff_const.prodMk contDiff_id).contDiffAt
  have hf : ContDiffAt ℝ 2 f (GB.affine a r p.2) := hG'.comp (GB.affine a r p.2) hinc
  have ha : ContDiff ℝ 2 (GB.affine a r) := (GB.affine_contDiff a r).of_le (by simp)
  have hfs : ContDiffAt ℝ 2 (f ∘ GB.affine a r) p.2 := hf.comp p.2 ha.contDiffAt
  change d2 (fun y => c * (f ∘ GB.affine a r) y) i k p.2 =
    c * (r : ℂ)^2 * d2 f i k (GB.affine a r p.2)
  rw [PU.d2_mul contDiffAt_const hfs, d2_affine hf]
  simp [d1, d2, Complex.real_smul, mul_assoc]

theorem caseII_source_atScale {U : Opens (E n)} {G : P n → ℂ}
    (hG : ContDiffOn ℝ ∞ G (Src.UU U)) (C : E n → Matrix (Fin n) (Fin n) ℂ)
    (a : E n) (r : ℝ) (c : ℂ) {p : P n} (hp : pairAffine a r p ∈ Src.UU U) :
    caseIISource (C ∘ GB.affine a r) (fun z => c * G (pairAffine a r z)) p =
      c * (r : ℂ)^2 * caseIISource C G (pairAffine a r p) := by
  simp only [caseIISource, caseII_snd_hessian_atScale hG a r c hp, mul_neg,
    Finset.mul_sum, Function.comp_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [show (pairAffine a r p).2 = GB.affine a r p.2 from rfl]
  ring

theorem caseII_tensor_div_atScale {U V : Set (E n)} {C : E n → Matrix (Fin n) (Fin n) ℂ}
    (hdiv : ∀ k, ∀ φ : E n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∑ i, ∫ y, C y i k * d1 φ i y = 0)
    {r : ℝ} (hr : 0 < r) (hVU : V ⊆ GB.affine 0 r ⁻¹' U)
    (k : Fin n) (φ : E n → ℂ) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφV : tsupport φ ⊆ V) :
    ∑ i, ∫ y, C (GB.affine 0 r y) i k * d1 φ i y = 0 := by
  let e : E n ≃L[ℝ] E n :=
    (LinearEquiv.smulOfNeZero ℝ (E n) r hr.ne').toContinuousLinearEquiv
  have he (y : E n) : e y = GB.affine 0 r y := by
    change r • y = r • y + 0
    simp
  let ψ := φ ∘ e.symm
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp e.symm.contDiff
  have hψc : HasCompactSupport ψ := hφc.comp_homeomorph e.symm.toHomeomorph
  have hψU : tsupport ψ ⊆ U := by
    change tsupport (φ ∘ e.symm) ⊆ U
    rw [chart_tsupport e.symm]
    intro y hy
    have h := hVU (hφV hy)
    change GB.affine 0 r (e.symm y) ∈ U at h
    rwa [← he, e.apply_symm_apply] at h
  have hφψ : φ = ψ ∘ GB.affine 0 r := by
    funext y
    simp [ψ, ← he]
  have hd (i : Fin n) (y : E n) : d1 φ i y = (r : ℂ) * d1 ψ i (e y) := by
    have h := d1_affine (a := (0 : E n)) (r := r)
      (z := y) (hψ.differentiable (by simp) _) i
    simpa only [← hφψ, ← he, Complex.real_smul] using h
  have hI (i : Fin n) : (∫ y, C (GB.affine 0 r y) i k * d1 φ i y) =
      (r : ℂ) * ((chartJacobian e)⁻¹ • ∫ y, C y i k * d1 ψ i y) := by
    simp_rw [← he, hd, show ∀ a b : ℂ, a * ((r : ℂ) * b) = (r : ℂ) * (a * b) from
      fun a b => by ring, integral_const_mul]
    rw [chart_integral_univ e volume (fun y => C y i k * d1 ψ i y)]
  simp_rw [hI, ← Finset.mul_sum, ← Finset.smul_sum, hdiv k ψ hψ hψc hψU, smul_zero, mul_zero]

theorem caseII_divOp_atScale {U : Opens (E n)} {g : MetricField n}
    (hg : SmoothElliptic U g) (a : E n) (r : ℝ) {z : E n} (hz : GB.affine a r z ∈ U) :
    let Ld := divOp (metricAtScale g (a,r))
    let L := opAtScale (divOp g) a r
    Ld.a z = L.a z ∧ Ld.b z = L.b z ∧ Ld.c z = L.c z := by
  have h := magOp_atScale hg (A := 0) (fun _ => contDiffOn_const) 0 a r hz
  have hzeroA : (fun _ : E n => fun _ : Fin n => (0 : ℂ)) = 0 := rfl
  have hzeroq : (fun _ : E n => (0 : ℂ)) = 0 := rfl
  simpa only [caseII_divOp_eq_magOp_zero, Pi.zero_apply, mul_zero, ← hzeroA, ← hzeroq] using h

theorem caseII_div_harmonic_atScale {U : Opens (E n)} {g : MetricField n}
    (hg : SmoothElliptic U g)
    (hharm : ∀ k, ∀ x ∈ U, ∑ i, d1 (fun z => Dg g z i k) i x = 0)
    (a : E n) (r : ℝ) (k : Fin n) {z : E n} (hz : GB.affine a r z ∈ U) :
    ∑ i, d1 (fun x => Dg (metricAtScale g (a,r)) x i k) i z = 0 := by
  have h (i : Fin n) :
      d1 (fun x => Dg (metricAtScale g (a,r)) x i k) i z =
        r * d1 (fun x => Dg g x i k) i (GB.affine a r z) :=
    d1_affine (((contDiffOn_Dg hg i k).contDiffAt (U.isOpen.mem_nhds hz)).differentiableAt (by simp)) i
  simp only [h, ← Finset.mul_sum, hharm k _ hz, mul_zero]

/-- Rescale the actual mixed equation, with the same tensor entries in the
dilated coordinates and the second Green derivatives carrying the scale. -/
theorem caseII_mixed_atScale [NeZero n] {U : Opens (E n)} {g : MetricField n}
    (hg : SmoothElliptic U g)
    {C : E n → Matrix (Fin n) (Fin n) ℂ}
    (hC : ∀ i k, L2Loc (U : Set (E n)) (fun y => C y i k))
    (hCs : ∀ᵐ y ∂volume.restrict (U : Set (E n)), (C y).transpose = C y)
    (hdiv : ∀ k, ∀ v : E n → ℂ, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ U →
        ∑ i, ∫ y, C y i k * d1 v i y = 0)
    {G H : P n → ℂ} (hG : ContDiffOn ℝ ∞ G (Src.UU U))
    {D : Set (P n)} (hD : IsOpen D) (hDU : D ⊆ Src.UU U)
    (hH : WeakMixed (divOp g) (divOp g)
      (fun φ y => -(∑ i, ∑ k, C y i k * d2 φ i k y)) D G H)
    {r : ℝ} (hr : 0 < r) (c : ℂ) :
    let gd := metricAtScale g (0,r)
    let Cd := C ∘ GB.affine 0 r
    WeakMixed (divOp gd) (divOp gd)
      (fun φ y => -(∑ i, ∑ k, Cd y i k * d2 φ i k y)) (pairAffine 0 r ⁻¹' D)
      (fun p => c * G (pairAffine 0 r p)) (fun p => c * H (pairAffine 0 r p)) := by
  let L := divOp g
  let A := pairAffine (0 : E n) r
  let gd := metricAtScale g (0,r)
  let Cd := C ∘ GB.affine 0 r
  let Gd := fun p => c * G (A p)
  let Hd := fun p => c * H (A p)
  let M := divOp gd
  let N := opAtScale L 0 r
  let V : Opens (E n) := ⟨GB.affine 0 r ⁻¹' U, U.isOpen.preimage (GB.affine_contDiff 0 r).continuous⟩
  let B := fun (v : E n → ℂ) y => -(∑ i, ∑ k, C y i k * d2 v i k y)
  let Bd := fun (v : E n → ℂ) y => -(∑ i, ∑ k, Cd y i k * d2 v i k y)
  have hAV : A ⁻¹' D ⊆ Src.UU V := by
    intro p hp
    have h : p ∈ pairAffine 0 r ⁻¹' Src.UU U := hDU hp
    rwa [pairAffine_preimage_UU 0 hr.ne'] at h
  have hCd (i k : Fin n) : L2Loc (V : Set (E n)) (fun y => Cd y i k) := by
    intro Q hQ hQc
    simpa only [Cd, Function.comp_apply, one_mul] using
      local_memLp_atScale (hC i k) 0 hr (1 : ℂ) Q hQ hQc
  have hCds : ∀ᵐ y ∂volume.restrict (V : Set (E n)), (Cd y).transpose = Cd y :=
    GB.affine_ae_pullback hr hCs
  have hdivd := caseII_tensor_div_atScale hdiv hr (Subset.rfl : (V : Set (E n)) ⊆ _)
  have hGd : ContDiffOn ℝ ∞ Gd (Src.UU V) :=
    contDiffOn_const.mul (hG.comp (pairAffine_smooth 0 r).contDiffOn (fun p hp =>
      show p ∈ A ⁻¹' Src.UU U by rwa [pairAffine_preimage_UU 0 hr.ne']))
  have hsrc : Src.WeakSrc L L (caseIISource C G) D H :=
    ⟨hH.1, fun φ hφ => ⟨(hH.2 φ hφ).1, (hH.2 φ hφ).2.trans
      (caseII_source_pairing hC hCs hdiv hG (Src.testOn_mono hφ hDU))⟩⟩
  have hw := weakSrc_scale (caseII_divOp_admissible hg) (hDU.trans (Src.UU_sub U))
    hD hsrc 0 hr
  change WeakMixed M M Bd (A ⁻¹' D) Gd Hd
  refine ⟨fun Q hQ hQc => (hw.1 Q hQ hQc).const_mul c, fun φ hφ => ?_⟩
  have hX : ∀ p, inX M.appT φ p = inX N.appT φ p := by
    intro p
    by_cases hp : p ∈ tsupport φ
    · have hx := (hAV (hφ.2.2 hp)).1.1
      have hnear : ∀ᶠ x in 𝓝 p.1, x ∈ V := V.isOpen.mem_nhds hx
      apply Global.Thm21.appT_congr_eventually
      · intro i k
        exact hnear.mono fun x hx =>
          congrArg (fun D : Matrix (Fin n) (Fin n) ℂ => D i k) (caseII_divOp_atScale hg 0 r hx).1
      · intro i
        exact hnear.mono fun x hx => congrFun (caseII_divOp_atScale hg 0 r hx).2.1 i
      · exact (caseII_divOp_atScale hg 0 r hx).2.2
    · simp only [inX, Cross.appT_local _ (Cross.ev_slice_x hp)]
  have hY : ∀ p, inY M.app φ p = inY N.app φ p := by
    intro p
    by_cases hp : p ∈ tsupport φ
    · have h : M.a p.2 = N.a p.2 ∧ M.b p.2 = N.b p.2 ∧ M.c p.2 = N.c p.2 :=
        caseII_divOp_atScale hg 0 r (hAV (hφ.2.2 hp)).1.2
      simp only [inY, Op.app, Op.jet, h.1, h.2.1, h.2.2]
    · simp only [inY, Cross.app_local _ (Cross.ev_slice_y hp)]
  obtain ⟨h0, h1⟩ := hw.2 φ hφ
  constructor
  · simp only [Hd, hX, mul_assoc, integral_const_mul]
    exact mul_eq_zero_of_right _ h0
  · rw [caseII_source_pairing hCd hCds hdivd hGd (Src.testOn_mono hφ hAV)]
    simp only [Hd, hY, mul_assoc, integral_const_mul]
    rw [show (∫ p, H (A p) * inY N.app φ p) =
      ∫ p, ((r : ℂ)^2 * caseIISource C G (A p)) * φ p from h1, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with p
    by_cases hp : p ∈ tsupport φ
    · rw [show caseIISource Cd Gd p = c * (r : ℂ)^2 * caseIISource C G (A p) from
        caseII_source_atScale hG C 0 r c (hDU (hφ.2.2 hp))]
      ring
    · rw [image_eq_zero_of_notMem_tsupport hp, mul_zero, mul_zero, mul_zero]

/-- The concrete setting on a dilated collar for the tensor case. -/
def caseII_setting_of_dilation [NeZero n] (I : Interface n) (C : Collar n)
    {r : ℝ} (hr : 0 < r) {g : MetricField n} (hg : SmoothElliptic I.U g)
    {T : E n → Matrix (Fin n) (Fin n) ℂ}
    (hT : ∀ i k, L2Loc (I.U : Set (E n)) (fun y => T y i k))
    (hTs : ∀ᵐ y ∂volume.restrict (I.U : Set (E n)), (T y).transpose = T y)
    (hdiv : ∀ k, ∀ v : E n → ℂ, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ I.U →
        ∑ i, ∫ y, T y i k * d1 v i y = 0)
    {G H : P n → ℂ} (hG : GreenKernel (divOp g) I.U G)
    (hGc : ContDiffOn ℝ ∞ G (Src.UU I.U))
    (hH : WeakMixed (divOp g) (divOp g)
      (fun φ y => -(∑ i, ∑ k, T y i k * d2 φ i k y)) I.X G H)
    (hmap : ∀ x ∈ C.Ω, r • x ∈ I.U)
    (hgm : ∀ j x, x ∈ C.Ω → C.gm j x = g (r • x))
    (hW : C.W = {x | x ∈ C.Ω ∧ r • x ∈ I.W}) : Setting n := by
  let gd := metricAtScale g (0,r)
  let Td := T ∘ GB.affine 0 r
  let B := fun (φ : E n → ℂ) y => -(∑ i, ∑ k, Td y i k * d2 φ i k y)
  let M := divOp gd
  let c : ℂ := ((r ^ n * (r ^ 2)⁻¹ : ℝ) : ℂ)
  let Gd := fun p => c * G (pairAffine 0 r p)
  let Hd := fun p => c * H (pairAffine 0 r p)
  have hm : (C.Ω : Set (E n)) ⊆ GB.affine 0 r ⁻¹' I.U := fun x hx => by
    simpa [GB.affine] using hmap x hx
  have hgd : SmoothElliptic C.Ω gd := by
    have h := smoothElliptic_metricAtScale hg 0 r
    exact ⟨fun i k => (h.1 i k).mono hm, fun x hx => h.2 x (hm hx)⟩
  have hM := caseII_divOp_admissible hgd
  have hL := caseII_divOp_admissible hg
  have hgM : GreenKernel M C.Ω Gd := by
    refine greenKernel_congr_coeff_on
      (greenKernel_restrict_open hm (greenKernel_atScale hL hG 0 hr)) ?_
    intro x hx
    obtain ⟨ha, hb, hc⟩ := caseII_divOp_atScale hg 0 r (hm hx)
    exact ⟨ha.symm, hb.symm, hc.symm⟩
  have hGdc : ContDiffOn ℝ ∞ Gd (Src.UU C.Ω) :=
    contDiffOn_const.mul (hGc.comp (pairAffine_smooth 0 r).contDiffOn
      (fun p hp => by
        change p ∈ pairAffine 0 r ⁻¹' Src.UU I.U
        rw [pairAffine_preimage_UU 0 hr.ne' (U := I.U)]
        exact ⟨⟨hm hp.1.1, hm hp.1.2⟩, hp.2⟩))
  have hTd (i k : Fin n) : L2Loc (C.Ω : Set (E n)) (fun y => Td y i k) := by
    intro Q hQ hQc
    simpa only [Td, Function.comp_apply, one_mul] using
      local_memLp_atScale (hT i k) 0 hr (1 : ℂ) Q (hQ.trans hm) hQc
  have hTds : ∀ᵐ y ∂volume.restrict (C.Ω : Set (E n)), (Td y).transpose = Td y :=
    ae_restrict_of_ae_restrict_of_subset hm (GB.affine_ae_pullback hr hTs)
  have hdivd := caseII_tensor_div_atScale hdiv hr hm
  have hmix : WeakMixed M M B (cross (C.Ω : Set (E n)) C.W) Gd Hd := by
    have hIs : IsOpen I.X :=
      (((W_isOpen I).prod I.U.isOpen).union (I.U.isOpen.prod (W_isOpen I))).inter
        isClosed_diagonal.isOpen_compl
    have hIX : I.X ⊆ Src.UU I.U := by
      rintro _ ⟨h | h, hd⟩
      · exact ⟨⟨h.1.1, h.2⟩, hd⟩
      · exact ⟨⟨h.1, h.2.1⟩, hd⟩
    exact weakMixed_mono_atScale (caseII_mixed_atScale hg hT hTs hdiv hGc hIs hIX hH hr c)
      (cross_atScale I C hr hmap hW)
  have hpr (j : Fin 2) (x : E n) (hx : x ∈ C.Ω) :
      M.a x = (Jg gd x : ℂ) • cplx (C.gm j x)⁻¹ := by
    have hgdx : C.gm j x = gd x := by simpa [gd, metricAtScale, GB.affine] using hgm j x hx
    rw [hgdx]
    ext i k
    simp [M, divOp, Dg, cplx, Matrix.smul_apply]
  exact {
    C := C
    L₁ := M
    L₂ := M
    κ := fun _ x => (Jg gd x : ℂ)
    B := B
    G := Gd
    H := Hd
    src := caseIISource Td Gd
    adm₁ := hM
    adm₂ := hM
    pr₁ := hpr 0
    pr₂ := hpr 1
    green := hgM
    src_l2 := caseIISource_l2 hTd hGdc
    src_eq := fun φ hφ => caseII_source_pairing hTd hTds hdivd hGdc hφ
    src_joint := caseII_source_weak_x hM contDiffOn_const hGdc (green_joint hM hgM) hTd
    mixed := hmix }

theorem caseII_setting_extends [NeZero n] {I : Interface n} {C : Collar n} {r : ℝ} (hr : 0 < r)
    {g : MetricField n} (hg : SmoothElliptic I.U g)
    {T : E n → Matrix (Fin n) (Fin n) ℂ}
    (hT : ∀ i k, L2Loc (I.U : Set (E n)) (fun y => T y i k))
    (hTs : ∀ᵐ y ∂volume.restrict (I.U : Set (E n)), (T y).transpose = T y)
    (hdiv : ∀ k, ∀ v : E n → ℂ, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ I.U →
        ∑ i, ∫ y, T y i k * d1 v i y = 0)
    {G H : P n → ℂ} (hG : GreenKernel (divOp g) I.U G)
    (hGc : ContDiffOn ℝ ∞ G (Src.UU I.U))
    (hH : WeakMixed (divOp g) (divOp g)
      (fun φ y => -(∑ i, ∑ k, T y i k * d2 φ i k y)) I.X G H)
    (hmap : ∀ x ∈ C.Ω, r • x ∈ I.U)
    (hgm : ∀ j x, x ∈ C.Ω → C.gm j x = g (r • x))
    (hW : C.W = {x | x ∈ C.Ω ∧ r • x ∈ I.W})
    {O : Set (P n)} (hO : IsOpen O) (hOdiag : O ⊆ offDiag)
    {H' : P n → ℂ} (hH' : WeakMixed (divOp g) (divOp g)
      (fun φ y => -(∑ i, ∑ k, T y i k * d2 φ i k y)) (I.X ∪ O) G H')
    (hagree : H' =ᵐ[volume.restrict I.X] H)
    {Z : Set (P n)} (hZ : Z ⊆ pairAffine 0 r ⁻¹' O ∩ ((C.Ω : Set (E n)) ×ˢ C.Ω)) :
    (caseII_setting_of_dilation I C hr hg hT hTs hdiv hG hGc hH hmap hgm hW).ExtendsTo Z := by
  let Pmap := pairAffine (0 : E n) r
  let N := Pmap ⁻¹' O ∩ ((C.Ω : Set (E n)) ×ˢ C.Ω)
  let D := (I.X ∪ O) ∩ ((I.U : Set (E n)) ×ˢ I.U)
  let c : ℂ := ((r ^ n * (r ^ 2)⁻¹ : ℝ) : ℂ)
  have hN : IsOpen N := (hO.preimage (pairAffine_smooth 0 r).continuous).inter
    (C.Ω.isOpen.prod C.Ω.isOpen)
  have hD : IsOpen D := ((((W_isOpen I).prod I.U.isOpen).union
    (I.U.isOpen.prod (W_isOpen I))).inter isClosed_diagonal.isOpen_compl).union hO |>.inter
    (I.U.isOpen.prod I.U.isOpen)
  have hDU : D ⊆ Src.UU I.U := by
    rintro p ⟨hp | hp, hU⟩
    · exact ⟨hU, hp.2⟩
    · exact ⟨hU, hOdiag hp⟩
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
      (caseII_mixed_atScale hg hT hTs hdiv hGc hD hDU
        (weakMixed_mono_atScale hH' inter_subset_left) hr c) hPre
  · have h := (pairAffine_ae_iff (a := (0 : E n)) hr (D := I.X)).mpr hagree
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hCross h] with p hp
    exact congrArg (c * ·) hp

end LocalCalderon.Thm21.Geom
