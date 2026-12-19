module
public import Proof.LocalCalderon.ENodeE6Weak
public import Proof.LocalCalderon.CollarD1Tools
public import Proof.LocalCalderon.Thm21LeavesMag
import Mathlib
import TauCeti.Analysis.Sobolev.Leibniz

/-! # E6 (iii): the linearized problem in case (iii) (TeX 1304–1320). -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter TopologicalSpace Topology
open scoped ContDiff Topology ENNReal
open LocalCalderon.Thm21
set_option linter.unusedVariables false
variable {n : ℕ}

namespace ENodeE6

theorem memLp_of_mul_eq {K : Set (E n)} (hKm : MeasurableSet K) {w a v : E n → ℂ} {C : ℝ}
    (hC : 0 < C) (hw : MemLp w 2 (volume.restrict K)) (hv : ContinuousOn v K)
    (hvb : ∀ x ∈ K, C⁻¹ ≤ ‖v x‖) (h : (fun y => a y * v y) =ᵐ[volume.restrict K] w) :
    MemLp a 2 (volume.restrict K) := by
  have hv0 : ∀ x ∈ K, v x ≠ 0 := fun x hx h0 => by
    have := hvb x hx; rw [h0, norm_zero] at this
    exact absurd this (not_le.2 (inv_pos.2 hC))
  have hae : a =ᵐ[volume.restrict K] fun x => w x * (v x)⁻¹ := by
    filter_upwards [h, ae_restrict_mem hKm] with x hx hxK
    rw [← hx]; field_simp [hv0 x hxK]
  have hmeas : AEStronglyMeasurable (fun x => w x * (v x)⁻¹) (volume.restrict K) :=
    hw.aestronglyMeasurable.mul ((hv.inv₀ hv0).aestronglyMeasurable hKm)
  refine MemLp.of_le_mul (c := C) hw (hmeas.congr hae.symm) ?_
  filter_upwards [h, ae_restrict_mem hKm] with x hx hxK
  have h1 : ‖a x‖ * ‖v x‖ = ‖w x‖ := by rw [← norm_mul, hx]
  have h2 := hvb x hxK
  have hvpos : 0 < ‖v x‖ := norm_pos_iff.2 (hv0 x hxK)
  have : ‖a x‖ * C⁻¹ ≤ ‖w x‖ := by
    rw [← h1]; exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  calc ‖a x‖ = (‖a x‖ * C⁻¹) * C := by field_simp
    _ ≤ ‖w x‖ * C := mul_le_mul_of_nonneg_right this hC.le
    _ = C * ‖w x‖ := by ring

theorem exists_neg_near (C : Collar n) (h : C.StdFacts) {r : ℝ} (hr : 0 < r) :
    ∃ x ∈ Metric.ball (0 : E n) r, x ∈ (C.Ωc : Set (E n)) ∧ C.ψ x < 0 := by
  have h0Y : (0 : E n) ∈ C.Y := interior_subset (C.Y₀_sub (subset_closure (C.Yh_sub C.zero_mem)))
  have h0Ω : (0 : E n) ∈ (C.Ωc : Set (E n)) := by
    have := h0Y; rw [C.Y_def] at this; exact this.1
  have hdiff : DifferentiableAt ℝ C.ψ 0 :=
    ((C.ψ_smooth.contDiffAt (C.Ωc.isOpen.mem_nhds h0Ω)).differentiableAt (by simp))
  have hne : fderiv ℝ C.ψ 0 ≠ 0 := by
    intro hz
    have h1 := C.eikonal 0 h0Ω
    have hd : ∀ l, d1 C.ψ l (0 : E n) = 0 := fun l => by simp [d1, hz]
    have : gradVec (fun z => Real.exp (-2 * (C.ε * z C.vert)) • C.gm 0 z) C.ψ 0 = 0 := by
      funext k; simp [gradVec, hd]
    rw [this] at h1
    simp [gInner] at h1
  by_contra hcon
  push Not at hcon
  have hmin : IsLocalMin C.ψ 0 := by
    have hnb : Metric.ball (0 : E n) r ∩ (C.Ωc : Set (E n)) ∈ 𝓝 (0 : E n) :=
      Filter.inter_mem (Metric.ball_mem_nhds 0 hr) (C.Ωc.isOpen.mem_nhds h0Ω)
    filter_upwards [hnb] with x hx
    rw [h.psi0]; exact hcon x hx.1 hx.2
  exact hne hmin.fderiv_eq_zero


theorem Jg_pos {U : Set (E n)} {g : E n → Matrix (Fin n) (Fin n) ℝ} (hg : SmoothElliptic U g)
    {x : E n} (hx : x ∈ U) : 0 < Jg g x := by
  unfold Jg
  exact Real.sqrt_pos.2 (hg.2 x hx).det_pos

theorem Dg_det_ne {U : Set (E n)} {g : E n → Matrix (Fin n) (Fin n) ℝ} (hg : SmoothElliptic U g)
    {x : E n} (hx : x ∈ U) : (Dg g x).det ≠ 0 := by
  have h1 : (g x).det ≠ 0 := (hg.2 x hx).det_pos.ne'
  have h2 : Jg g x ≠ 0 := (Jg_pos hg hx).ne'
  simp only [Dg, Matrix.det_smul, Matrix.det_nonsing_inv]
  refine mul_ne_zero (pow_ne_zero _ h2) ?_
  simp [Ring.inverse_eq_inv', h1]

theorem Dg_diag_pos {U : Set (E n)} {g : E n → Matrix (Fin n) (Fin n) ℝ}
    (hg : SmoothElliptic U g) {x : E n} (hx : x ∈ U) (a : Fin n) : 0 < Dg g x a a := by
  have h1 : (g x)⁻¹.PosDef := (hg.2 x hx).inv
  have := h1.diag_pos (i := a)
  simp only [Dg, Matrix.smul_apply, smul_eq_mul]
  exact mul_pos (Jg_pos hg hx) this

theorem Dg_mul_inv {U : Set (E n)} {g : E n → Matrix (Fin n) (Fin n) ℝ}
    (hg : SmoothElliptic U g) {x : E n} (hx : x ∈ U) (k l : Fin n) :
    ∑ j, Dg g x k j * (Dg g x)⁻¹ j l = if k = l then 1 else 0 := by
  have : Dg g x * (Dg g x)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (Ne.isUnit (Dg_det_ne hg hx))
  have h := congrFun (congrFun this k) l
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

theorem contDiffOn_Dginv {U : Set (E n)} {g : E n → Matrix (Fin n) (Fin n) ℝ}
    (hg : SmoothElliptic U g) (i j : Fin n) : ContDiffOn ℝ ∞ (fun x => (Dg g x)⁻¹ i j) U :=
  Construct.contDiffOn_inv_entry (contDiffOn_Dg hg) (fun z hz => Dg_det_ne hg hz) i j

end ENodeE6

theorem linearized_iii : LinIIIStmt n := by
  intro hn K Kc
  refine ⟨1, fun m hm Cm' S hS gd A₀ A₁ q₀ q₁ f hgd hA₀ hA₁ hq₀ hq₁ hL₁ hL₂ hB hfL2 hfW
    a₀ b₀ v u wa wb Cv hCv hv hu hSolT hSol hwaL2 hwaId hwaW hwaEq hwbL2 hwbId hwbEq hTB => ?_⟩
  have hstd := hS.cstd
  have hYΩ : S.C.Y ⊆ (S.C.Ω : Set (E n)) := by
    intro x hx
    rw [S.C.Y_def] at hx
    exact S.C.Ωc_sub hx.1
  have hY₀Y : closure S.C.Y₀ ⊆ interior S.C.Y := S.C.Y₀_sub
  have hY₀Ω : S.C.Y₀ ⊆ (S.C.Ω : Set (E n)) := fun x hx =>
    hYΩ (interior_subset (hY₀Y (subset_closure hx)))
  have hχK : IsCompact (tsupport S.C.χ) :=
    S.C.Y_compact.of_isClosed_subset (isClosed_tsupport _)
      (S.C.χ_supp.trans interior_subset)
  have hχΩ : tsupport S.C.χ ⊆ (S.C.Ω : Set (E n)) := S.C.χ_supp.trans (interior_subset.trans hYΩ)
  have hvc : ContinuousOn v S.C.Ω := hv.1.continuousOn
  have huc : ContinuousOn u S.C.Ω := hu.1.continuousOn
  -- `a₀ ∈ L²_loc(interior Y)` and `b₀ ∈ L²_loc(Y₀)`
  have ha₀ : L2Loc (interior S.C.Y) a₀ := by
    intro K' hK' hKc
    have hKm : MeasurableSet K' := hKc.isClosed.measurableSet
    refine ENodeE6.memLp_of_mul_eq hKm hCv (hwaL2 K' hK' hKc)
      (hvc.mono (hK'.trans (interior_subset.trans hYΩ)))
      (fun x hx => (hv.2 x (hYΩ (interior_subset (hK' hx)))).1)
      (ae_restrict_of_ae_restrict_of_subset hK' hwaEq)
  have hb₀ : L2Loc S.C.Y₀ b₀ := by
    intro K' hK' hKc
    have hKm : MeasurableSet K' := hKc.isClosed.measurableSet
    refine ENodeE6.memLp_of_mul_eq hKm hCv (hwbL2 K' hK' hKc)
      (huc.mono (hK'.trans hY₀Ω))
      (fun x hx => (hu.2 x (hY₀Ω (hK' hx))).1)
      (ae_restrict_of_ae_restrict_of_subset hK' hwbEq)
  -- the scaling argument
  have hf2 := hfL2 _ hχΩ hχK
  have ha2 := ha₀ _ S.C.χ_supp hχK
  have hfin : ∫⁻ y in tsupport S.C.χ, (‖f y‖ₑ ^ 2 + ‖a₀ y‖ₑ ^ 2) ≠ ⊤ := by
    rw [lintegral_add_left' (hf2.aestronglyMeasurable.eNorm.pow_const 2)]
    exact ENNReal.add_ne_top.2 ⟨(ENodeE6.lintegral_enorm_sq_lt_top hf2).ne,
      (ENodeE6.lintegral_enorm_sq_lt_top ha2).ne⟩
  have hvan : ∀ᵐ y ∂(volume.restrict (tsupport S.C.χ)), y ∈ S.C.W → f y = 0 ∧ a₀ y = 0 := by
    have h1 : ∀ᵐ y ∂(volume : Measure (E n)), y ∈ S.C.W → f y = 0 :=
      (ae_restrict_iff' S.C.W_open.measurableSet).1 hfW
    have h2 : ∀ᵐ y ∂(volume : Measure (E n)), y ∈ interior S.C.Y → a₀ y * v y = wa y :=
      (ae_restrict_iff' isOpen_interior.measurableSet).1 hwaEq
    filter_upwards [ae_restrict_of_ae h1, ae_restrict_of_ae h2,
      ae_restrict_mem hχK.isClosed.measurableSet] with y h1 h2 hy hyW
    refine ⟨h1 hyW, ?_⟩
    have hyI := S.C.χ_supp hy
    have := h2 hyI
    rw [hwaW y hyW] at this
    have hvy : v y ≠ 0 :=
      norm_pos_iff.1 (lt_of_lt_of_le (inv_pos.2 hCv) (hv.2 y (S.C.W_sub hyW)).1)
    exact (mul_eq_zero.1 this).resolve_right hvy
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨ρ, hρ, hball, hzero⟩ := ENodeE6.epair_eq_zero_near S (by omega : 1 ≤ m)
    (T := fun F x => b₀ x * F x) (Sop := fun F x => -(a₀ x * F x)) (l := 0) (θ := 1 / 4)
    (Adom := tsupport S.C.χ) (J := f) (a := a₀) (Cm' := Cm')
    (by push_cast; linarith) (by linarith) (by norm_num) (S.C.χ_supp.trans interior_subset)
    hχK.isClosed.measurableSet hfin hvan hstd hTB
  set ball : Set (E n) := Metric.ball (0 : E n) ρ with hballdef
  have hVΩ : ball ⊆ (S.C.Ω : Set (E n)) := hball.trans hY₀Ω
  have hballI : ball ⊆ interior S.C.Y := hball.trans (subset_closure.trans hY₀Y)
  set Jf : E n → ℂ := fun x => (Jg gd x : ℂ) * f x with hJfdef
  have hJgc : ContinuousOn (Jg gd) S.C.Ω := (contDiffOn_Jg hgd).continuousOn
  have hJf : ∀ K' ⊆ ball, IsCompact K' → MemLp Jf 2 (volume.restrict K') := by
    intro K' hK' hKc
    have hKm : MeasurableSet K' := hKc.isClosed.measurableSet
    obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn (hJgc.mono (hK'.trans hVΩ))
    refine MemLp.of_le_mul (c := C) (hfL2 K' (hK'.trans hVΩ) hKc) ?_ ?_
    · exact ((Complex.continuous_ofReal.comp_continuousOn (hJgc.mono (hK'.trans hVΩ)))
        |>.aestronglyMeasurable hKm).mul (hfL2 K' (hK'.trans hVΩ) hKc).aestronglyMeasurable
    · refine (ae_restrict_iff' hKm).2 (Eventually.of_forall fun x hx => ?_)
      simp only [hJfdef, norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)
  have core : ENodeE6.Core S.L₁ S.L₂ S.C.Ω ball Jf b₀ a₀ :=
    ⟨S.adm₁, S.adm₂, hVΩ, hJf, fun K' hK' hKc => hb₀ K' (hK'.trans hball) hKc,
      fun K' hK' hKc => ha₀ K' (hK'.trans hballI) hKc⟩
  have hEgen : ∀ (F : E n → ℂ), ContDiff ℝ ∞ F → ∀ ν : Fin n → ℕ, ∑ i, ν i ≤ 3 → mono ν = F →
      ∀ φ, ENodeE6.Tst ball φ → ∫ x, ENodeE6.Gint S.L₁ S.L₂ Jf b₀ a₀ F φ x = 0 := by
    intro F hF ν hν hm φ hφ
    have h0 := hzero φ hφ.1 hφ.2.1 hφ.2.2 ν hν
    rw [hm] at h0
    rw [core.integral_G hF hφ]
    simp only [Setting.Epair, hB] at h0
    exact h0
  have hE0 : ∀ φ, ENodeE6.Tst ball φ →
      ∫ x, ENodeE6.Gint S.L₁ S.L₂ Jf b₀ a₀ (fun _ => (1 : ℂ)) φ x = 0 := fun φ hφ =>
    hEgen _ contDiff_const 0 (by simp) ENodeE6.mono_zero φ hφ
  have hE1 : ∀ j φ, ENodeE6.Tst ball φ →
      ∫ x, ENodeE6.Gint S.L₁ S.L₂ Jf b₀ a₀ (fun z => ENodeE6.lin j z) φ x = 0 := fun j φ hφ =>
    hEgen _ (ENodeE6.contDiff_lin j) (Pi.single j 1) (by simp) (ENodeE6.mono_lin j) φ hφ
  have hE2 : ∀ a b φ, ENodeE6.Tst ball φ →
      ∫ x, ENodeE6.Gint S.L₁ S.L₂ Jf b₀ a₀ (ENodeE6.quad a b) φ x = 0 := fun a b φ hφ =>
    hEgen _ (ENodeE6.contDiff_quad a b) _ (ENodeE6.sum_single_le a b) (ENodeE6.mono_quad a b) φ hφ
  -- the coefficients
  have hLa : ∀ x i k, S.L₁.a x i k = S.L₂.a x i k := fun x i k => by
    rw [hL₁, hL₂]; rfl
  have haL : ∀ x i k, S.L₁.a x i k = ((Dg gd x i k : ℝ) : ℂ) := fun x i k => by
    rw [hL₁]; rfl
  have hsymL : ∀ x ∈ (S.C.Ω : Set (E n)), ∀ i j, S.L₁.a x i j = S.L₁.a x j i := fun x hx i j => by
    rw [haL, haL, Dg_symm hgd hx]
  have hDiag : ∀ x ∈ ball, ∀ a, S.L₁.a x a a ≠ 0 := fun x hx a => by
    rw [haL]; exact_mod_cast (ENodeE6.Dg_diag_pos hgd (hVΩ hx) a).ne'
  have hba := core.b_eq_a Metric.isOpen_ball (by omega) hLa hE0 hE1 hE2 hDiag
  -- the connection
  set Ad : E n → Fin n → ℂ := fun x i => A₀ x i - A₁ x i with hAddef
  have hAdS : ∀ i, ContDiffOn ℝ ∞ (fun x => Ad x i) (S.C.Ω : Set (E n)) := fun i =>
    (hA₀ i).sub (hA₁ i)
  have hAdc : ∀ i, ContinuousOn (fun x => Ad x i) (S.C.Ω : Set (E n)) := fun i =>
    (hAdS i).continuousOn
  have hAdeq : ∀ x j, S.L₁.b x j - S.L₂.b x j =
      -(2 * Complex.I) * ∑ i, S.L₁.a x i j * Ad x i := by
    intro x j
    have h1 : ∑ i, S.L₁.a x i j * Ad x i =
        ∑ i, ((Dg gd x i j : ℝ) : ℂ) * A₀ x i - ∑ i, ((Dg gd x i j : ℝ) : ℂ) * A₁ x i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [haL, hAddef]; ring
    rw [h1, hL₁, hL₂]
    simp only [magOp]
    ring
  set Dinv : E n → Fin n → Fin n → ℂ := fun x i j => (((Dg gd x)⁻¹ i j : ℝ) : ℂ) with hDinvdef
  have hDinv : ∀ i j, ContDiffOn ℝ ∞ (fun x => Dinv x i j) (S.C.Ω : Set (E n)) := fun i j =>
    Complex.ofRealCLM.contDiff.comp_contDiffOn (ENodeE6.contDiffOn_Dginv hgd i j)
  have hDI : ∀ x ∈ (S.C.Ω : Set (E n)), ∀ k l, ∑ j, S.L₁.a x k j * Dinv x j l =
      if k = l then 1 else 0 := by
    intro x hx k l
    have h := ENodeE6.Dg_mul_inv hgd hx k l
    simp only [haL, hDinvdef]
    by_cases hkl : k = l
    · simp only [hkl, ite_true] at h ⊢
      exact_mod_cast h
    · simp only [hkl, ite_false] at h ⊢
      exact_mod_cast h
  have hid : ∀ (l : Fin n) (ψ : E n → ℂ), ENodeE6.Tst ball ψ →
      ∫ x, a₀ x * d1 ψ l x = Complex.I * ∫ x, a₀ x * (ψ x * Ad x l) :=
    fun l ψ hψ => core.weak_deriv hE0 hE1 hba hsymL Ad hAdc hAdeq Dinv hDinv hDI l hψ
  let Vb : Opens (E n) := ⟨ball, Metric.isOpen_ball⟩
  have hH := ENodeE6.h1loc_of_identity Vb (fun i => (hAdS i).mono hVΩ)
    (fun K' hK' hKc => ha₀ K' (hK'.trans hballI) hKc) hid
  have hconn : IsConnected (Vb : Set (E n)) :=
    (convex_ball (0 : E n) ρ).isConnected ⟨0, Metric.mem_ball_self hρ⟩
  -- an open set in the ball on which `a₀` vanishes
  set O : Set (E n) := ball ∩ ((S.C.Ωc : Set (E n)) ∩ S.C.ψ ⁻¹' Iio 0) with hOdef
  have hO : IsOpen O :=
    Metric.isOpen_ball.inter (S.C.ψ_smooth.continuousOn.isOpen_inter_preimage S.C.Ωc.isOpen
      isOpen_Iio)
  have hOne : O.Nonempty := by
    obtain ⟨x, hx1, hx2, hx3⟩ := ENodeE6.exists_neg_near S.C hstd hρ
    exact ⟨x, hx1, hx2, hx3⟩
  have hOW : O ⊆ S.C.W := fun y hy =>
    hstd.negW y (interior_subset (hballI hy.1)) hy.2.2
  have hO0 : a₀ =ᵐ[volume.restrict O] 0 := by
    have h1 : (fun y => a₀ y * v y) =ᵐ[volume.restrict O] wa :=
      ae_restrict_of_ae_restrict_of_subset (fun y hy => hballI hy.1) hwaEq
    filter_upwards [h1, ae_restrict_mem hO.measurableSet] with y hy hyO
    rw [hwaW y (hOW hyO)] at hy
    have hvy : v y ≠ 0 :=
      norm_pos_iff.1 (lt_of_lt_of_le (inv_pos.2 hCv) (hv.2 y (hVΩ hyO.1)).1)
    exact (mul_eq_zero.1 hy).resolve_right hvy
  have ha0 : a₀ =ᵐ[volume.restrict (Vb : Set (E n))] 0 :=
    connection_zero Vb hconn Ad (fun i => (hAdS i).mono hVΩ) a₀ _ hH.1
      (Eventually.of_forall hH.2) O hO hOne (fun y hy => hy.1) hO0
  -- conclusion
  have ha0' : ∀ᵐ x ∂(volume : Measure (E n)), x ∈ ball → a₀ x = 0 :=
    (ae_restrict_iff' Metric.isOpen_ball.measurableSet).1 ha0
  have hJfL2 : L2Loc ball Jf := hJf
  have hJ0 : ∀ φ, ENodeE6.Tst ball φ → ∫ x, Jf x * φ x = 0 := by
    intro φ hφ
    have h0 := hE0 φ hφ
    rw [← h0]
    refine integral_congr_ae ?_
    filter_upwards [ha0', hba] with x hx1 hx2
    by_cases hxb : x ∈ ball
    · have h1 := hx1 hxb
      have h2 := hx2 hxb
      simp [ENodeE6.Gint, h1, h2]
    · have hxs : x ∉ tsupport φ := fun h' => hxb (hφ.2.2 h')
      have hz : φ x = 0 := image_eq_zero_of_notMem_tsupport hxs
      have hz2 := ENodeE6.appT_eq_zero_off S.L₁ S.adm₁ hφ.1 (hφ.2.2.trans hVΩ) hxs
      simp [ENodeE6.Gint, hz, hz2]
  have hJae := ENodeE6.ae_zero_of_Tst Metric.isOpen_ball
    (ENodeE6.locInt_of_L2Loc Metric.isOpen_ball subset_rfl hJfL2) hJ0
  refine ⟨ball, Metric.ball_mem_nhds 0 hρ, ?_⟩
  rw [Filter.EventuallyEq, ae_restrict_iff' Metric.isOpen_ball.measurableSet]
  filter_upwards [hJae] with x hx hxb
  have h1 := hx hxb
  have hJ : (Jg gd x : ℂ) ≠ 0 := by exact_mod_cast (ENodeE6.Jg_pos hgd (hVΩ hxb)).ne'
  exact (mul_eq_zero.1 h1).resolve_left hJ

end LocalCalderon.Thm21.Geom
