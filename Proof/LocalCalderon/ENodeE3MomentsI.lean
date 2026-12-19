module
public import Proof.LocalCalderon.ENodeE3Moments
import Mathlib

/-! E3 `moments_i`: in case (i) the moments annihilate `1` and the frames `(1, V₁)`, `(1, U₂)`. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Topology ENNReal
variable {n : ℕ}

/-- Integration by parts against a function smooth on `U` only. -/
theorem e3_ibp_on (L : Op n) {U : Set (E n)} (hU : IsOpen U) (hL : L.Admissible U)
    {w : E n → ℂ} (hw : ContDiffOn ℝ ∞ w U) {φ : E n → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    ∫ x, w x * L.appT φ x = ∫ x, L.app w x * φ x := by
  obtain ⟨v, hv, hvc, hvU, V, hV, hKV, hvV⟩ := e3_cut_ext hφc hU hφU hw
  have h2 : ∫ x, w x * L.appT φ x = ∫ x, v x * L.appT φ x := by
    congr 1; funext x
    by_cases hx : x ∈ tsupport φ
    · rw [hvV x (hKV hx)]
    · simp [Cross.appT_local L (Cross.ev_zero_of_notMem hx)]
  have h3 := e3_ibp_op L hU hL.1 hL.2.1 hv hφ hφc hφU
  have h4 : ∫ x, L.app v x * φ x = ∫ x, L.app w x * φ x := by
    congr 1; funext x
    by_cases hx : x ∈ tsupport φ
    · rw [e3_app_local_eq L (Filter.eventually_of_mem (hV.mem_nhds (hKV hx)) hvV)]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  rw [h2, h3, h4]

/-- Integration by parts, transposed form. -/
theorem e3_ibpT_on (L : Op n) {U : Set (E n)} (hU : IsOpen U) (hL : L.Admissible U)
    {w : E n → ℂ} (hw : ContDiffOn ℝ ∞ w U) {φ : E n → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    ∫ x, w x * L.app φ x = ∫ x, L.appT w x * φ x := by
  have e1 : ∀ x, L.app φ x = (PU.Lt L).appT φ x := fun x =>
    (PU.Op.appT_Lt L hU hL.1 hL.2.1 hφ hφU x).symm
  simp only [e1]
  rw [e3_ibp_on (PU.Lt L) hU (PU.Lt_admissible hU hL) hw hφ hφc hφU]
  congr 1; funext x
  by_cases hx : x ∈ U
  · rw [PU.Op.appT_eq L hU hL.1 hL.2.1 ((hw.contDiffAt (hU.mem_nhds hx)).of_le (by simp)) hx]
  · simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hφU h))]

theorem e3_bal_app_one (D : E n → Matrix (Fin n) (Fin n) ℂ) (b : E n → Fin n → ℂ) (x : E n) :
    (balancedOp D b).app (fun _ => (1 : ℂ)) x = 0 := by
  simp [Op.app, Op.jet, balancedOp]

theorem e3_bal_appT_one {D : E n → Matrix (Fin n) (Fin n) ℂ} {b : E n → Fin n → ℂ}
    {U : Set (E n)} (hU : IsOpen U) (hD : ∀ i k, ContDiffOn ℝ ∞ (fun x => D x i k) U)
    (hb : ∀ i, ContDiffOn ℝ ∞ (fun x => b x i) U) {x : E n} (hx : x ∈ U)
    (hdiv : ∑ i, d1 (fun z => b z i) i x = 0) :
    (balancedOp D b).appT (fun _ => 1) x = 0 := by
  have hDa : ∀ i k, ContDiffAt ℝ ∞ (fun x => D x i k) x := fun i k =>
    (hD i k).contDiffAt (hU.mem_nhds hx)
  have hba : ∀ i, DifferentiableAt ℝ (fun x => b x i) x := fun i =>
    ((hb i).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hd1 : ∀ i k, DifferentiableAt ℝ (fun z => d1 (fun z => D z i k) i z) x := fun i k =>
    (((hDa i k).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt
      (by simp)
  have hsum : ∀ k, DifferentiableAt ℝ (fun z => ∑ i, d1 (fun z => D z i k) i z) x := fun k =>
    DifferentiableAt.fun_sum fun i _ => hd1 i k
  have hbk : ∀ k, d1 (fun z => -(∑ i, d1 (fun z => D z i k) i z) + b z k) k x =
      -(∑ i, d2 (fun z => D z i k) i k x) + d1 (fun z => b z k) k x := by
    intro k
    have hF : HasFDerivAt (fun z => -(∑ i, d1 (fun z => D z i k) i z) + b z k)
        (-(∑ i, fderiv ℝ (fun z => d1 (fun z => D z i k) i z) x) + fderiv ℝ (fun z => b z k) x)
        x :=
      ((HasFDerivAt.fun_sum fun i _ => (hd1 i k).hasFDerivAt).neg).add (hba k).hasFDerivAt
    calc d1 (fun z => -(∑ i, d1 (fun z => D z i k) i z) + b z k) k x
        = fderiv ℝ (fun z => -(∑ i, d1 (fun z => D z i k) i z) + b z k) x (axis k) := rfl
      _ = _ := by
        rw [hF.fderiv]
        simp only [IsAddApply.add_apply, IsNegApply.neg_apply, _root_.sum_apply]
        congr 2
        refine Finset.sum_congr rfl fun i _ => ?_
        exact PU.d2_symm ((hDa i k).of_le (by simp)) k i
  simp only [Op.appT, mul_one, balancedOp, add_zero]
  rw [Finset.sum_congr rfl fun k _ => hbk k]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, hdiv, Finset.sum_comm]
  ring

/-- Case (i), first moment: `R₁ᵀv + Sv` vanishes when `v + Sv = V₁` with `A₁ᵀv = A₂ᵀV₁ = 0`. -/
theorem e3_ci_mom1 (hn : 2 ≤ n) (F : CaseI n) (θ₀ : ℝ → ℝ) (m : ℕ) (s Cc : ℝ)
    (H R₁ R₂ : P n → ℂ) (h : F.S.Errors θ₀ m s Cc H R₁ R₂) (hI : F.S.Inner θ₀ m s H R₁ R₂)
    (hsmall : ∀ y ∈ F.S.C.Y, 3 * F.S.C.r m s y < F.S.C.R)
    (hcut : ContDiffOn ℝ ∞ (F.S.C.cut θ₀ m s) {p : P n | p.2 ∈ interior F.S.C.Y})
    {c2 : E n → Matrix (Fin n) (Fin n) ℂ} {c1 : E n → Fin n → ℂ} {c0 : E n → ℂ}
    (hB : F.S.BForm c2 c1 c0) (hconn : IsConnected (interior F.S.C.Y))
    (v V₁ : E n → ℂ) (hv : ContDiffOn ℝ ∞ v F.S.C.Ω) (hV₁ : ContDiffOn ℝ ∞ V₁ F.S.C.Ω)
    (hvT : ∀ x ∈ F.S.C.Ω, F.S.L₁.appT v x = 0) (hV₁T : ∀ x ∈ F.S.C.Ω, F.S.L₂.appT V₁ x = 0)
    (hSop : ∀ x ∈ F.S.C.Ω, F.Sop v x = V₁ x - v x)
    (hW : ∀ x ∈ F.S.C.W, x ∈ F.S.C.Ω → V₁ x = v x) :
    (fun y => mom1 R₁ v y + F.Sop v y) =ᵐ[volume.restrict (interior F.S.C.Y)] 0 := by
  have hΩo : IsOpen (F.S.C.Ω : Set (E n)) := F.S.C.Ω.isOpen
  have gA := Cross.goodOp_app F.S.adm₂ hΩo
  have gA1 := Cross.goodOp_app F.S.adm₁ hΩo
  have hYΩ : interior F.S.C.Y ⊆ F.S.C.Ω := fun y hy => F.S.C.Y_sub_Ω (interior_subset hy)
  have hzT : ∀ (L : Op n) (w : E n → ℂ), L.Admissible F.S.C.Ω → ContDiffOn ℝ ∞ w F.S.C.Ω →
      (∀ x ∈ F.S.C.Ω, L.appT w x = 0) → ∀ φ : E n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ F.S.C.Ω → ∫ x, w x * L.app φ x = 0 := by
    intro L w hL hw hz φ hφ hφc hφΩ
    rw [e3_ibpT_on L hΩo hL hw hφ hφc hφΩ]
    refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ F.S.C.Ω
    · simp [hz x hx]
    · simp [image_eq_zero_of_notMem_tsupport (fun h' => hx (hφΩ h'))]
  have hvs : F.S.SolT v := hzT F.S.L₁ v F.S.adm₁ hv hvT
  have hV₁s := hzT F.S.L₂ V₁ F.S.adm₂ hV₁ hV₁T
  have hm := e3_mom1_l2 F.S θ₀ m s Cc H R₁ R₂ h hsmall v hv.continuousOn
  have hvL : L2Loc F.S.C.Ω v := fun K hK hKc => e3_memLp_contOn hv.continuousOn hKc hK
  have hVv : L2Loc F.S.C.Ω (fun x => V₁ x - v x) := fun K hK hKc =>
    e3_memLp_contOn (hV₁.continuousOn.sub hv.continuousOn) hKc hK
  have hSopL : L2Loc (interior F.S.C.Y) (F.Sop v) := fun K hK hKc =>
    (hVv K (hK.trans hYΩ) hKc).ae_eq ((ae_restrict_iff' hKc.measurableSet).2
      (ae_of_all _ fun x hx => (hSop x (hYΩ (hK hx))).symm))
  have hwL : L2Loc (interior F.S.C.Y) (fun y => mom1 R₁ v y + F.Sop v y) := fun K hK hKc =>
    (hm K hK hKc).add (hSopL K hK hKc)
  obtain ⟨b, ρ, hρ, hbW, -⟩ := F.S.C.near_W
  refine e3_equal_of_common_source (⟨interior F.S.C.Y, isOpen_interior⟩ : Opens (E n)) hconn hn
    F.S.L₂ (e3_admissible_mono F.S.adm₂ hYΩ) false _ _ hwL (fun K _ _ => MemLp.zero)
    (fun φ hφ hφc hφY => ?_) (Metric.ball b ρ) Metric.isOpen_ball (Metric.nonempty_ball.2 hρ)
    (fun x hx => F.S.C.Y₀_sub_int (hbW hx).1) ?_
  · have hφT : Cross.TestFn (F.S.C.Ω : Set (E n)) φ := ⟨hφ, hφc, hφY.trans hYΩ⟩
    simp only [Bool.false_eq_true, ite_false, Pi.zero_apply, zero_mul, integral_zero]
    have i1 := e3_int_test_mul hm gA hφT hφY
    have i2 := e3_int_test_mul hSopL gA hφT hφY
    refine ⟨(i1.add i2).congr (ae_of_all _ fun x => by simp only [Pi.add_apply]; ring),
      by simp, ?_⟩
    have hb := e3_mass_b hn F.S θ₀ m s Cc H R₁ R₂ h hI hsmall hcut hB v hv.continuousOn hvs
      φ hφ hφc hφY
    have e1 : ∫ x, (mom1 R₁ v x + F.Sop v x) * F.S.L₂.app φ x =
        (∫ x, mom1 R₁ v x * F.S.L₂.app φ x) + ∫ x, F.Sop v x * F.S.L₂.app φ x := by
      rw [← integral_add i1 i2]; congr 1; funext x; ring
    have iv2 := e3_int_test_mul hvL gA hφT (hφY.trans hYΩ)
    have iv1 := e3_int_test_mul hvL gA1 hφT (hφY.trans hYΩ)
    have e2 : ∫ x, v x * F.S.B φ x =
        (∫ x, v x * F.S.L₂.app φ x) - ∫ x, v x * F.S.L₁.app φ x := by
      rw [← integral_sub iv2 iv1]; congr 1; funext x; rw [F.B_eq]; ring
    have e3 : (∫ x, v x * F.S.L₂.app φ x) + ∫ x, F.Sop v x * F.S.L₂.app φ x =
        ∫ x, V₁ x * F.S.L₂.app φ x := by
      rw [← integral_add iv2 i2]; congr 1; funext x
      by_cases hx : x ∈ tsupport φ
      · rw [hSop x (hYΩ (hφY hx))]; ring
      · simp [gA.zero φ hφT x hx]
    rw [e1, hb, e2, hvs φ hφ hφc (hφY.trans hYΩ), sub_zero, e3,
      hV₁s φ hφ hφc (hφY.trans hYΩ)]
  · refine (ae_restrict_iff' Metric.isOpen_ball.measurableSet).2 (ae_of_all _ fun x hx => ?_)
    have hxΩ : x ∈ F.S.C.Ω := hYΩ (F.S.C.Y₀_sub_int (hbW hx).1)
    simp only [Pi.zero_apply]
    rw [e3_mom1_vanishes_on_W F.S θ₀ m s Cc H R₁ R₂ h v x (hbW hx).2, hSop x hxΩ,
      hW x (hbW hx).2 hxΩ]
    ring

/-- Case (i), second moment: `R₂u - Tu` vanishes when `u - Tu = U₀` with `A₂u = A₁U₀ = 0`. -/
theorem e3_ci_mom2 (hn : 2 ≤ n) (F : CaseI n) (θ₀ : ℝ → ℝ) (m : ℕ) (s Cc : ℝ)
    (H R₁ R₂ : P n → ℂ) (h : F.S.Errors θ₀ m s Cc H R₁ R₂) (hI : F.S.Inner θ₀ m s H R₁ R₂)
    (hsmall : ∀ y ∈ F.S.C.Y, 3 * F.S.C.r m s y < F.S.C.R)
    (hcut : ContDiffOn ℝ ∞ (F.S.C.cut θ₀ m s) {p : P n | p.2 ∈ interior F.S.C.Y})
    {c2 : E n → Matrix (Fin n) (Fin n) ℂ} {c1 : E n → Fin n → ℂ} {c0 : E n → ℂ}
    (hB : F.S.BForm c2 c1 c0)
    (u U₀ : E n → ℂ) (hu : ContDiffOn ℝ ∞ u F.S.C.Ω) (hU₀ : ContDiffOn ℝ ∞ U₀ F.S.C.Ω)
    (huA : ∀ x ∈ F.S.C.Ω, F.S.L₂.app u x = 0) (hU₀A : ∀ x ∈ F.S.C.Ω, F.S.L₁.app U₀ x = 0)
    (hT : ∀ x ∈ F.S.C.Ω, F.T u x = u x - U₀ x)
    (hW : ∀ x ∈ F.S.C.W, x ∈ F.S.C.Ω → u x = U₀ x) :
    (fun x => F.S.mom2 θ₀ m s R₂ u x - F.T u x) =ᵐ[volume.restrict F.S.C.Y₀] 0 := by
  have hΩo : IsOpen (F.S.C.Ω : Set (E n)) := F.S.C.Ω.isOpen
  have gT := Cross.goodOp_appT F.S.adm₁ hΩo
  have hYΩ : interior F.S.C.Y ⊆ F.S.C.Ω := fun y hy => F.S.C.Y_sub_Ω (interior_subset hy)
  have hY₀Ω : F.S.C.Y₀ ⊆ F.S.C.Ω := fun y hy => hYΩ (F.S.C.Y₀_sub_int hy)
  have hzA : ∀ (L : Op n) (w : E n → ℂ), (∀ x ∈ F.S.C.Ω, L.app w x = 0) →
      ∀ φ : E n → ℂ, tsupport φ ⊆ F.S.C.Ω → ∫ x, L.app w x * φ x = 0 := by
    intro L w hz φ hφΩ
    refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ F.S.C.Ω
    · simp [hz x hx]
    · simp [image_eq_zero_of_notMem_tsupport (fun h' => hx (hφΩ h'))]
  have hus : F.S.Sol u := fun φ hφ hφc hφΩ => by
    rw [e3_ibp_on F.S.L₂ hΩo F.S.adm₂ hu hφ hφc hφΩ]
    exact hzA F.S.L₂ u huA φ hφΩ
  have hd := e3_mass_d hn F.S θ₀ m s Cc H R₁ R₂ h hsmall hcut hB u hu.continuousOn (Or.inl hu)
  obtain ⟨b, ρ, hρ, hbW, hbz⟩ :=
    e3_mass_f F.S θ₀ m s Cc H R₁ R₂ h hsmall hcut hB u hu.continuousOn (Or.inl hu)
  have huL : L2Loc F.S.C.Ω u := fun K hK hKc => e3_memLp_contOn hu.continuousOn hKc hK
  have hU₀L : L2Loc F.S.C.Ω U₀ := fun K hK hKc => e3_memLp_contOn hU₀.continuousOn hKc hK
  have hTL : L2Loc F.S.C.Y₀ (F.T u) := fun K hK hKc =>
    ((huL K (hK.trans hY₀Ω) hKc).sub (hU₀L K (hK.trans hY₀Ω) hKc)).ae_eq
      ((ae_restrict_iff' hKc.measurableSet).2
        (ae_of_all _ fun x hx => (hT x (hY₀Ω (hK hx))).symm))
  have hwL : L2Loc F.S.C.Y₀ (fun x => F.S.mom2 θ₀ m s R₂ u x - F.T u x) := fun K hK hKc =>
    (hd K hK hKc).sub (hTL K hK hKc)
  refine e3_equal_of_common_source (⟨F.S.C.Y₀, F.S.C.Y₀_open⟩ : Opens (E n)) F.S.C.Y₀_conn hn
    F.S.L₁ (e3_admissible_mono F.S.adm₁ hY₀Ω) true _ _ hwL (fun K _ _ => MemLp.zero)
    (fun ψ hψ hψc hψY => ?_) (Metric.ball b ρ) Metric.isOpen_ball (Metric.nonempty_ball.2 hρ)
    (fun x hx => (hbW hx).1) ?_
  · have hψΩ : tsupport ψ ⊆ F.S.C.Ω := hψY.trans hY₀Ω
    have hψT : Cross.TestFn (F.S.C.Ω : Set (E n)) ψ := ⟨hψ, hψc, hψΩ⟩
    simp only [ite_true, Pi.zero_apply, zero_mul, integral_zero]
    have i1 := e3_int_test_mul hd gT hψT hψY
    have i2 := e3_int_test_mul hTL gT hψT hψY
    refine ⟨(i1.sub i2).congr (ae_of_all _ fun x => by simp only [Pi.sub_apply]; ring),
      by simp, ?_⟩
    have e1 : ∫ x, (F.S.mom2 θ₀ m s R₂ u x - F.T u x) * F.S.L₁.appT ψ x =
        (∫ x, F.S.mom2 θ₀ m s R₂ u x * F.S.L₁.appT ψ x) - ∫ x, F.T u x * F.S.L₁.appT ψ x := by
      rw [← integral_sub i1 i2]; congr 1; funext x; ring
    have he := e3_mass_e_smooth hn F.S θ₀ m s Cc H R₁ R₂ h hI hsmall hcut hB u hu hus
      ψ hψ hψc hψY
    have hBe : -∫ x, ψ x * F.S.B (fun y => (F.S.C.χ y : ℂ) * u y) x =
        ∫ x, F.S.L₁.app u x * ψ x := by
      rw [← integral_neg]; congr 1; funext x
      by_cases hx : x ∈ tsupport ψ
      · have hx0 := hψY hx
        rw [F.B_eq, e3_app_local_eq _ (e3_chi_near F.S hx0 u),
          e3_app_local_eq _ (e3_chi_near F.S hx0 u), huA x (hY₀Ω hx0)]
        ring
      · simp [image_eq_zero_of_notMem_tsupport hx]
    have iu := e3_int_test_mul huL gT hψT hψΩ
    have iU := e3_int_test_mul hU₀L gT hψT hψΩ
    have hTe : ∫ x, F.T u x * F.S.L₁.appT ψ x = ∫ x, F.S.L₁.app u x * ψ x := by
      have e : ∫ x, F.T u x * F.S.L₁.appT ψ x =
          (∫ x, u x * F.S.L₁.appT ψ x) - ∫ x, U₀ x * F.S.L₁.appT ψ x := by
        rw [← integral_sub iu iU]; congr 1; funext x
        by_cases hx : x ∈ tsupport ψ
        · rw [hT x (hψΩ hx)]; ring
        · simp [gT.zero ψ hψT x hx]
      rw [e, e3_ibp_on F.S.L₁ hΩo F.S.adm₁ hu hψ hψc hψΩ,
        e3_ibp_on F.S.L₁ hΩo F.S.adm₁ hU₀ hψ hψc hψΩ, hzA F.S.L₁ U₀ hU₀A ψ hψΩ, sub_zero]
    rw [e1, he, hBe, hTe, sub_self]
  · refine (ae_restrict_iff' Metric.isOpen_ball.measurableSet).2 (ae_of_all _ fun x hx => ?_)
    have hxΩ : x ∈ F.S.C.Ω := hY₀Ω (hbW hx).1
    simp only [Pi.zero_apply]
    rw [hbz x hx, hT x hxΩ, hW x (hbW hx).2 hxΩ]
    ring

/-- **E3 (i)** (affine_moment in case (i)). -/
theorem moments_i : MomentsIStmt n := by
  intro hn K Kc θ₀ hθ
  obtain ⟨m₀, hm₀⟩ := e3_threshold hn K hθ
  refine ⟨m₀, fun m hm s hs F hS N H' Cc R₁ R₂c _ h hI => ?_⟩
  obtain ⟨hcut, hsm⟩ := hm₀ m hm s hs F.S.C hS.bounded
  obtain ⟨c2, c1, c0, hB⟩ := hS.bform
  have hΩo : IsOpen (F.S.C.Ω : Set (E n)) := F.S.C.Ω.isOpen
  have hT1 : ∀ (j : Fin 2), ∀ x ∈ F.S.C.Ω,
      (balancedOp (F.D j) (F.bb j)).appT (fun _ => 1) x = 0 := fun j x hx =>
    e3_bal_appT_one hΩo (F.smooth.1 j) (F.smooth.2.1 j) hx (F.divb j x hx)
  have hL1T1 : ∀ x ∈ F.S.C.Ω, F.S.L₁.appT (fun _ => 1) x = 0 := fun x hx => by
    rw [F.L₁_eq]; exact hT1 0 x hx
  have hL2T1 : ∀ x ∈ F.S.C.Ω, F.S.L₂.appT (fun _ => 1) x = 0 := fun x hx => by
    rw [F.L₂_eq]; exact hT1 1 x hx
  have hL1A1 : ∀ x, F.S.L₁.app (fun _ => 1) x = 0 := fun x => by
    rw [F.L₁_eq]; exact e3_bal_app_one _ _ x
  have hL2A1 : ∀ x, F.S.L₂.app (fun _ => 1) x = 0 := fun x => by
    rw [F.L₂_eq]; exact e3_bal_app_one _ _ x
  have hSop1 : ∀ x, F.Sop (fun _ => 1) x = 0 := fun x => by simp [CaseI.Sop, d1]
  have hTT1 : ∀ x, F.T (fun _ => 1) x = 0 := fun x => by simp [CaseI.T, d1]
  have hV : ∀ k, (fun y => mom1 R₁ (F.Vfam k) y + F.Sop (F.Vfam k) y)
      =ᵐ[volume.restrict (interior F.S.C.Y)] 0 := by
    intro k
    refine Fin.cases ?_ (fun l => ?_) k
    · simp only [CaseI.Vfam, Fin.cons_zero]
      exact e3_ci_mom1 hn F θ₀ m s Cc H' R₁ R₂c h hI hsm hcut hB hS.cstd.Yconn
        (fun _ => 1) (fun _ => 1) contDiffOn_const contDiffOn_const hL1T1 hL2T1
        (fun x _ => by rw [hSop1]; ring) (fun _ _ _ => rfl)
    · simp only [CaseI.Vfam, Fin.cons_succ]
      exact e3_ci_mom1 hn F θ₀ m s Cc H' R₁ R₂c h hI hsm hcut hB hS.cstd.Yconn
        (F.V 0 l) (F.V 1 l) (F.smooth.2.2.2.1 0 l) (F.smooth.2.2.2.1 1 l)
        (fun x hx => by rw [F.L₁_eq]; exact F.Veq 0 l x hx)
        (fun x hx => by rw [F.L₂_eq]; exact F.Veq 1 l x hx)
        (fun x hx => F.Ydef l x hx) (fun x hW _ => (F.VW l x hW).symm)
  refine ⟨?_, hV, fun k => ?_⟩
  · filter_upwards [hV 0] with y hy
    simp only [CaseI.Vfam, Fin.cons_zero, hSop1, add_zero] at hy
    exact hy
  · refine Fin.cases ?_ (fun l => ?_) k
    · simp only [CaseI.Ufam, Fin.cons_zero]
      exact e3_ci_mom2 hn F θ₀ m s Cc H' R₁ R₂c h hI hsm hcut hB
        (fun _ => 1) (fun _ => 1) contDiffOn_const contDiffOn_const
        (fun x _ => hL2A1 x) (fun x _ => hL1A1 x) (fun x _ => by rw [hTT1]; ring)
        (fun _ _ _ => rfl)
    · simp only [CaseI.Ufam, Fin.cons_succ]
      exact e3_ci_mom2 hn F θ₀ m s Cc H' R₁ R₂c h hI hsm hcut hB
        (F.U 1 l) (F.U 0 l) (F.smooth.2.2.1 1 l) (F.smooth.2.2.1 0 l)
        (fun x hx => by rw [F.L₂_eq]; exact F.Ueq 1 l x hx)
        (fun x hx => by rw [F.L₁_eq]; exact F.Ueq 0 l x hx)
        (fun x hx => F.Xdef l x hx) (fun x hW _ => (F.UW l x hW).symm)

end LocalCalderon.Thm21.Geom
