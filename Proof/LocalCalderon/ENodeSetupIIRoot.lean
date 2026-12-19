module

public import Proof.LocalCalderon.ENodeSetupIISource
public import Proof.LocalCalderon.ENodeSetupIIIChartGreen
import Proof.LocalCalderon.ENodeE3Ibp
import Proof.LocalCalderon.ENodeE3Moments
import Proof.LocalCalderon.ENodeE7Jet
import Proof.LocalCalderon.ENodeE1Pair1
import Proof.LocalCalderon.CollarBridge
import Proof.LocalCalderon.InteriorH2Calc
import Proof.LocalCalderon.GlobalPatchG5Adm
import Proof.LocalCalderon.GreenBdSmoothBounds
import Proof.LocalCalderon.ENodeC8Prep
import Proof.LocalCalderon.GlobalG11Readout
import Proof.LocalCalderon.GreenJoint
import Proof.LocalCalderon.ENodeSetupIIIChartMag
import Proof.LocalCalderon.ENodeSetupIIIChartMixed
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib

@[expose] public section
noncomputable section

namespace LocalCalderon.Thm21.Geom

open Set MeasureTheory Filter TopologicalSpace Matrix
open scoped ContDiff Topology
variable {n : ℕ}

theorem caseII_divOp_eq_magOp_zero (g : MetricField n) : divOp g = magOp g 0 0 := by
  simp [divOp, magOp, d1]

theorem caseII_divOp_admissible {U : Opens (E n)} {g : MetricField n}
    (hg : SmoothElliptic U g) : (divOp g).Admissible U := by
  rw [caseII_divOp_eq_magOp_zero]
  exact Global.GP.magOp_admissible U.isOpen hg (fun _ => contDiffOn_const)
    (fun _ _ _ => MemLp.zero)

theorem caseII_divOp_drift_zero {U : Opens (E n)} {g : MetricField n}
    (hg : SmoothElliptic U g)
    (hharm : ∀ k, ∀ x ∈ U, ∑ i, d1 (fun z => Dg g z i k) i x = 0)
    {x : E n} (hx : x ∈ U) (k : Fin n) : (divOp g).b x k = 0 := by
  have hcast (i : Fin n) :
      d1 (fun z => (Dg g z i k : ℂ)) i x =
        ((d1 (fun z => Dg g z i k) i x : ℝ) : ℂ) :=
    IH.d1_ofReal (((contDiffOn_Dg hg i k).contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp)) i
  simp only [divOp, hcast, ← Complex.ofReal_sum, hharm k x hx, Complex.ofReal_zero, neg_zero]

theorem caseII_divOp_self_transpose {U : Opens (E n)} {g : MetricField n}
    (hg : SmoothElliptic U g) {x : E n} (hx : x ∈ U) :
    (PU.Lt (divOp g)).b x = (divOp g).b x ∧ (PU.Lt (divOp g)).c x = 0 := by
  let a (i k : Fin n) := fun z => (divOp g).a z i k
  have hsymm (i k : Fin n) : a i k =ᶠ[𝓝 x] a k i := by
    filter_upwards [U.isOpen.mem_nhds hx] with y hy
    have hs := (hg.2 y hy).inv.isHermitian.eq
    have he : (g y)⁻¹ i k = (g y)⁻¹ k i := by
      simpa only [Matrix.conjTranspose_apply, star_trivial] using
        (congrFun (congrFun hs i) k).symm
    change (↑(Dg g y i k) : ℂ) = ↑(Dg g y k i)
    simp only [Dg, Matrix.smul_apply, smul_eq_mul, he]
  have hb_eq (k : Fin n) : (divOp g).b x k = -(∑ i, d1 (a i k) i x) := rfl
  constructor
  · funext k
    have e (i : Fin n) : d1 (a k i) i x = d1 (a i k) i x :=
      congrArg (fun L : E n →L[ℝ] ℂ => L (axis i)) (hsymm k i).fderiv_eq
    change -(∑ i, (d1 (a i k) i x + d1 (a k i) i x)) - (divOp g).b x k = _
    simp only [e, Finset.sum_add_distrib, hb_eq]
    ring
  · have ha (i k : Fin n) : ContDiffOn ℝ ∞ (a i k) U :=
      (caseII_divOp_admissible hg).1 i k
    have e (i : Fin n) :
        d1 (fun z => (divOp g).b z i) i x = -(∑ k, d2 (a k i) i k x) := by
      have e₁ : (fun z => (divOp g).b z i) = fun z => -(∑ k, d1 (a k i) k z) := rfl
      have ei (k : Fin n) : DifferentiableAt ℝ (d1 (a k i) k) x :=
        PU.differentiableAt_d1
          (((ha k i).contDiffAt (U.isOpen.mem_nhds hx)).of_le (by simp)) k
      rw [e₁]
      change fderiv ℝ (fun z => -(∑ k, d1 (a k i) k z)) x (axis i) = _
      rw [fderiv_fun_neg]
      change -(d1 (fun z => ∑ k, d1 (a k i) k z) i x) = _
      rw [Thm21.d1_sum Finset.univ (fun k _ => ei k)]
      rfl
    have e₂ (i k : Fin n) : d2 (a k i) i k x = d2 (a i k) i k x :=
      congrArg (fun L : E n →L[ℝ] ℂ => L (axis i))
        ((hsymm k i).fderiv (𝕜 := ℝ) |>.fun_comp (fun L => L (axis k))).fderiv_eq
    change 0 - ∑ i, ∑ k, d2 (a i k) i k x - ∑ i, d1 (fun z => (divOp g).b z i) i x = 0
    simp only [e, e₂, Finset.sum_neg_distrib]
    ring

private theorem caseII_affine_fderiv_constant (k : Fin (n + 1)) :
    ∃ L : E n →L[ℝ] ℂ, ∀ x, fderiv ℝ (affFam k) x = L := by
  refine Fin.cases ?_ (fun l => ?_) k
  · exact ⟨0, fun x => fderiv_const_apply (𝕜 := ℝ) (x := x) (1 : ℂ)⟩
  · let L := Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) l)
    exact ⟨L, fun x => L.hasFDerivAt.fderiv⟩

theorem caseII_affine_hessian_zero (k : Fin (n + 1)) (i j : Fin n) (x : E n) :
    d2 (affFam k) i j x = 0 := by
  obtain ⟨L, hL⟩ := caseII_affine_fderiv_constant k
  have he : d1 (affFam k) j = fun _ => L (axis j) := funext fun y =>
    congrArg (fun L : E n →L[ℝ] ℂ => L (axis j)) (hL y)
  change fderiv ℝ (d1 (affFam k) j) x (axis i) = 0
  rw [he]
  simp

theorem Setting.caseII_affine_sol (S : Setting n) {g : MetricField n}
    (hg : SmoothElliptic S.C.Ω g)
    (hharm : ∀ k, ∀ x ∈ S.C.Ω, ∑ i, d1 (fun z => Dg g z i k) i x = 0)
    (hL₁ : S.L₁ = divOp g) (hL₂ : S.L₂ = divOp g)
    {C : E n → Matrix (Fin n) (Fin n) ℂ}
    (hB : ∀ v y, S.B v y = -(∑ i, ∑ j, C y i j * d2 v i j y))
    (hC : ∀ i j, L2Loc (S.C.Ω : Set (E n)) (fun x => C x i j))
    (hCs : ∀ᵐ y ∂volume.restrict (S.C.Ω : Set (E n)), (C y).transpose = C y)
    (hdiv : ∀ j, ∀ φ : E n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ S.C.Ω → ∑ i, ∫ y, C y i j * d1 φ i y = 0)
    [NeZero n] : S.AffineSol := by
  intro k
  have hv : ContDiff ℝ ∞ (affFam k : E n → ℂ) := e3_affFam_smooth k
  have hadm := caseII_divOp_admissible hg
  have hweak (φ : E n → ℂ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
      (hφΩ : tsupport φ ⊆ S.C.Ω) : (∫ x, affFam k x * (divOp g).appT φ x) = 0 := by
    rw [e3_ibp_op _ S.C.Ω.isOpen hadm.1 hadm.2.1 hv hφ hφc hφΩ]
    refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
    change (divOp g).app (affFam k) x * φ x = 0
    by_cases hx : x ∈ tsupport φ
    · rw [PU.Op.app_eq_d _ (hv.contDiffAt.of_le (by simp))]
      simp only [caseII_affine_hessian_zero, caseII_divOp_drift_zero hg hharm (hφΩ hx),
        zero_mul, mul_zero, Finset.sum_const_zero, neg_zero, zero_add, show (divOp g).c x = 0 from rfl]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  refine ⟨?_, ?_, ?_, fun x => by simp [hB, caseII_affine_hessian_zero]⟩
  · intro φ hφ hφc hφΩ
    change ∫ x, affFam k x * S.L₁.app φ x = 0
    rw [hL₁, ← hweak φ hφ hφc hφΩ]
    apply integral_congr_ae
    filter_upwards with x
    congr 1
    by_cases hx : x ∈ tsupport φ
    · have ht := caseII_divOp_self_transpose hg (hφΩ hx)
      rw [PU.Op.appT_eq _ S.C.Ω.isOpen hadm.1 hadm.2.1 (hφ.contDiffAt.of_le (by simp)) (hφΩ hx)]
      have hp : (PU.Lt (divOp g)).a x = (divOp g).a x := rfl
      have hc : (divOp g).c x = 0 := rfl
      simp only [Op.app, Op.jet, hp, ht.1, ht.2, hc]
    · rw [Cross.app_local _ (notMem_tsupport_iff_eventuallyEq.mp hx),
        Cross.appT_local _ (notMem_tsupport_iff_eventuallyEq.mp hx)]
  · intro φ hφ hφc hφΩ
    change ∫ x, affFam k x * S.L₂.appT φ x = 0
    rw [hL₂]
    exact hweak φ hφ hφc hφΩ
  · intro φ hφ hφc hφΩ
    simp_rw [hB]
    rw [caseII_tensor_ibp hC hCs hdiv hv hφ hφc hφΩ]
    simp [caseII_affine_hessian_zero]

/-- Uniform affine interpolation on a bounded collar. -/
theorem Collar.caseII_affine_jet (C : Collar n) {R : ℝ} (hR : 0 ≤ R)
    (hΩ : ∀ x ∈ C.Ω, ‖x‖ ≤ R) : C.JetFamily 1 (1 + R + n) affFam := by
  constructor
  · intro k
    refine ⟨(e3_affFam_smooth k).contDiffOn.of_le (by simp), fun x hx j hj => ?_⟩
    refine (E7.norm_le_jn hj _ _).trans ?_
    refine Fin.cases ?_ (fun l => ?_) k
    · simp only [affFam, Fin.cons_zero, E7.jn_const, norm_one]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    · simp only [affFam, Fin.cons_succ]
      exact (E7.jn_coord 2 l x).trans (by linarith [hΩ x hx, Nat.cast_nonneg (α := ℝ) n])
  · intro z hz c₀ c₁
    let c : Fin (n + 1) → ℂ := Fin.cons (c₀ - c₁ z) (fun k => c₁ (axis k))
    have hc (x : E n) : ∑ k, c k * affFam k x = (c₀ - c₁ z) + c₁ x := by
      rw [Fin.sum_univ_succ]
      simp only [c, affFam, Fin.cons_zero, Fin.cons_succ, mul_one]
      congr 1
      rw [BG.apply_eq_sum_axis' c₁ x]
      exact Finset.sum_congr rfl fun i _ => by simp [Complex.real_smul, mul_comm]
    refine ⟨c, ?_, by rw [hc]; ring, fun _ => ?_⟩
    · rw [Fin.sum_univ_succ]
      simp only [c, Fin.cons_zero, Fin.cons_succ]
      have hz' := (c₁.le_opNorm z).trans (mul_le_mul_of_nonneg_left (hΩ z hz) (norm_nonneg _))
      have hsum := E12.e12_norm_sum_axis_le c₁
      have hc' := norm_sub_le c₀ (c₁ z)
      nlinarith [mul_nonneg hR (norm_nonneg c₀),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (norm_nonneg c₀), norm_nonneg c₁]
    · simp_rw [hc]
      exact (c₁.hasFDerivAt.const_add _).fderiv

/-- Take the smooth Green representative and run the cone preparation for the
actual tensor source. -/
theorem caseII_cone_preparation (hn : 3 ≤ n) (I : Interface n)
    {g : MetricField n} (hg : SmoothElliptic I.U g)
    {C : E n → Matrix (Fin n) (Fin n) ℂ}
    (hC : ∀ i k, L2Loc (I.U : Set (E n)) (fun y => C y i k))
    (hCs : ∀ᵐ y ∂volume.restrict (I.U : Set (E n)), (C y).transpose = C y)
    (hdiv : ∀ k, ∀ v : E n → ℂ, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ I.U →
        ∑ i, ∫ y, C y i k * d1 v i y = 0)
    {G H : P n → ℂ} (hG : GreenKernel (divOp g) I.U G)
    (hH : WeakMixed (divOp g) (divOp g)
      (fun v y => -(∑ i, ∑ k, C y i k * d2 v i k y)) I.X G H)
    (a : ℝ) (ha : 1 < a) :
    ∃ G' : P n → ℂ,
      G' =ᵐ[volume.restrict ((I.U : Set (E n)) ×ˢ (I.U : Set (E n)))] G ∧
      ContDiffOn ℝ ∞ G' (C8.Src.UU I.U) ∧
      GreenKernel (divOp g) I.U G' ∧
      WeakMixed (divOp g) (divOp g)
        (fun v y => -(∑ i, ∑ k, C y i k * d2 v i k y)) I.X G' H ∧
      (∀ Q ⊆ (I.U : Set (E n)), IsCompact Q → ∀ j : ℕ, ∃ D : ℝ,
        ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y →
          ‖iteratedFDeriv ℝ j G' (x,y)‖ ≤ D * ‖x-y‖ ^ ((2 : ℝ) - n - j)) ∧
      ∃ UA ∈ 𝓝 (0 : E n), UA ⊆ I.U ∧ ∃ O : Set (P n), IsOpen O ∧
        coneSet I.U I.W g UA a ⊆ O ∧ O ⊆ offDiag ∧
        ∃ H' : P n → ℂ, WeakMixed (divOp g) (divOp g)
          (fun v y => -(∑ i, ∑ k, C y i k * d2 v i k y)) (I.X ∪ O) G' H' ∧
          H' =ᵐ[volume.restrict I.X] H := by
  let L := divOp g
  let B := fun (v : E n → ℂ) y => -(∑ i, ∑ k, C y i k * d2 v i k y)
  let : NeZero n := ⟨by omega⟩
  have hL : L.Admissible I.U := caseII_divOp_admissible hg
  have hc : ContDiffOn ℝ ∞ L.c I.U := contDiffOn_const
  obtain ⟨G', hGe, hGsm, hGb⟩ := greenBounds_smooth hn hL hc hG
  have hG' : GreenKernel L I.U G' := Global.G11.greenKernel_congr_ae hG hGe.symm
  have hH' : WeakMixed L L B I.X G' H := by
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
    · have hz (i k : Fin n) : d2 (fun y => φ (p.1,y)) i k p.2 = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        exact fun hm => h (tsupport_slice_snd_subset p.1
          ((IH.tsupport_d1_subset k) ((IH.tsupport_d1_subset i) hm)))
      simp [inY, B, hz]
  have hpr (x : E n) : L.a x = (Jg g x : ℂ) • cplx (g x)⁻¹ := by
    ext i k
    simp [L, divOp, Dg, cplx, Matrix.smul_apply]
  refine ⟨G', hGe, hGsm, hG', hH', hGb, ?_⟩
  exact C8.lem_preparation (by omega) I L L hL hL g g hg hg rfl
    (fun x => (Jg g x : ℂ)) (fun x => (Jg g x : ℂ))
    (fun x _ => hpr x) (fun x _ => hpr x)
    B G' H (caseIISource C G') hG' (caseIISource_l2 hC hGsm)
    (fun φ hφ => caseII_source_pairing hC hCs hdiv hGsm hφ)
    (caseII_source_weak_x hL hc hGsm (green_joint hL hG') hC) hH' a ha

/-- The pullback of the contravariant tensor density in Case II. -/
def caseII_linearPullTensor (e : E n ≃L[ℝ] E n)
    (T : E n → Matrix (Fin n) (Fin n) ℂ) (x : E n) :
    Matrix (Fin n) (Fin n) ℂ :=
  (chartJacobian e : ℂ) •
    (cplx (chartMatrix e.symm) * T (e x) * (cplx (chartMatrix e.symm))ᵀ)

private theorem caseII_chart_hessian (e : E n ≃L[ℝ] E n)
    {f : E n → ℂ} {x : E n} (hf : ContDiffAt ℝ 2 f (e x)) :
    Matrix.of (fun i k => d2 (f ∘ e) i k x) =
      (cplx (chartMatrix e))ᵀ * Matrix.of (fun i k => d2 f i k (e x)) *
        cplx (chartMatrix e) := by
  ext i k
  have hh : d1 (f ∘ e) k =ᶠ[𝓝 x]
      (fun t => ∑ j, (chartMatrix e j k : ℂ) * d1 f j (e t)) := by
    filter_upwards [e.continuous.continuousAt.eventually (hf.eventually (by simp))] with t ht
    exact chart_d1 e (ht.differentiableAt (by norm_num)) k
  change fderiv ℝ (d1 (f ∘ e) k) x (axis i) = _
  rw [hh.fderiv_eq]
  change d1 (fun t => ∑ j, (chartMatrix e j k : ℂ) * (d1 f j ∘ e) t) i x = _
  have hd (j : Fin n) : DifferentiableAt ℝ (d1 f j) (e x) := PU.differentiableAt_d1 hf j
  refine (Thm21.d1_sum Finset.univ
    (f := fun j t => (chartMatrix e j k : ℂ) * (d1 f j ∘ e) t)
    (fun j _ => (differentiableAt_const _).mul
      ((hd j).comp x e.toContinuousLinearMap.differentiableAt)) i).trans ?_
  simp_rw [Thm21.d1_const_mul, chart_d1 e (hd _), Matrix.mul_apply, Matrix.transpose_apply,
    cplx, Matrix.map_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  change (chartMatrix e j k : ℂ) * ((chartMatrix e l i : ℂ) * d2 f l j (e x)) = _
  simp only [Matrix.of_apply]
  ring

private theorem caseII_contract_trace (T H : Matrix (Fin n) (Fin n) ℂ) :
    (∑ i, ∑ k, T i k * H i k) = Matrix.trace (T * Hᵀ) := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]

/-- Tensor and Hessian transformations cancel, leaving the volume density. -/
theorem caseII_tensor_hessian_pull (e : E n ≃L[ℝ] E n)
    (T : E n → Matrix (Fin n) (Fin n) ℂ) {f : E n → ℂ} {x : E n}
    (hf : ContDiffAt ℝ 2 f (e x)) :
    (∑ i, ∑ k, caseII_linearPullTensor e T x i k * d2 (f ∘ e) i k x) =
      (chartJacobian e : ℂ) * (∑ i, ∑ k, T (e x) i k * d2 f i k (e x)) := by
  let M := cplx (chartMatrix e)
  let N := cplx (chartMatrix e.symm)
  let Q : Matrix (Fin n) (Fin n) ℂ := fun i k => d2 f i k (e x)
  have hMN : M * N = 1 := chart_cplx_mul_symm e
  have hNM : N * M = 1 := by simpa [M,N] using chart_cplx_mul_symm e.symm
  have hNT : Nᵀ * Mᵀ = 1 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_one] using congrArg Matrix.transpose hMN
  have hQ : Matrix.of (fun i k => d2 (f ∘ e) i k x) = Mᵀ * Q * M :=
    caseII_chart_hessian e hf
  change (∑ i, ∑ k, caseII_linearPullTensor e T x i k *
    Matrix.of (fun i k => d2 (f ∘ e) i k x) i k) =
      (chartJacobian e : ℂ) * (∑ i, ∑ k, T (e x) i k * Q i k)
  rw [caseII_contract_trace _ (Matrix.of _), caseII_contract_trace _ Q, hQ]
  change Matrix.trace (((chartJacobian e : ℂ) • (N * T (e x) * Nᵀ)) * (Mᵀ * Q * M)ᵀ) =
    (chartJacobian e : ℂ) * Matrix.trace (T (e x) * Qᵀ)
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  congr 1
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  have h₁ : (N * T (e x) * Nᵀ) * (Mᵀ * (Qᵀ * M)) = N * (T (e x) * Qᵀ) * M := by
    calc
      _ = N * T (e x) * (Nᵀ * Mᵀ) * (Qᵀ * M) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hNT, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [h₁, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hMN, Matrix.one_mul]

private theorem caseII_divOp_appT_linearPull (e : E n ≃L[ℝ] E n) {U : Opens (E n)}
    {g : MetricField n} (hg : SmoothElliptic U g) {u : E n → ℂ} (hu : ContDiff ℝ ∞ u)
    {x : E n} (hx : e x ∈ U) :
    (divOp (linearPullMetric e g)).appT (u ∘ e) x =
      ((|(chartMatrix e).det| : ℝ) : ℂ) * (divOp g).appT u (e x) := by
  rw [caseII_divOp_eq_magOp_zero, caseII_divOp_eq_magOp_zero]
  have h := magOp_appT_linearPull e U.isOpen hg
    (A := 0) (fun _ => contDiffOn_const) 0 hu hx
  have hA : linearPullPotential e 0 = 0 := by
    ext y i
    simp [linearPullPotential_apply]
  have hq : (0 : E n → ℂ) ∘ e = 0 := rfl
  rwa [hA, hq] at h

private theorem caseII_divOp_app_linearPull (e : E n ≃L[ℝ] E n) {U : Opens (E n)}
    {g : MetricField n} (hg : SmoothElliptic U g) {u : E n → ℂ} (hu : ContDiff ℝ ∞ u)
    {x : E n} (hx : e x ∈ U) :
    (divOp (linearPullMetric e g)).app (u ∘ e) x =
      ((|(chartMatrix e).det| : ℝ) : ℂ) * (divOp g).app u (e x) := by
  rw [caseII_divOp_eq_magOp_zero, caseII_divOp_eq_magOp_zero]
  have h := magOp_app_linearPull e U.isOpen hg
    (A := 0) (fun _ => contDiffOn_const) 0 hu.contDiffOn hx
  have hA : linearPullPotential e 0 = 0 := by
    ext y i
    simp [linearPullPotential_apply]
  have hq : (0 : E n → ℂ) ∘ e = 0 := rfl
  rwa [hA, hq] at h

theorem caseII_mixed_linearPull (I : Interface n) (e : E n ≃L[ℝ] E n)
    (g : MetricField n) (hg : SmoothElliptic I.U g)
    (T : E n → Matrix (Fin n) (Fin n) ℂ) {G H : P n → ℂ}
    (hH : WeakMixed (divOp g) (divOp g)
      (fun φ y => -(∑ i, ∑ k, T y i k * d2 φ i k y)) I.X G H) :
    WeakMixed (divOp (linearPullMetric e g)) (divOp (linearPullMetric e g))
      (fun φ y => -(∑ i, ∑ k, caseII_linearPullTensor e T y i k * d2 φ i k y))
      (Interface.linearPull I e).X (G ∘ pairChart e) (H ∘ pairChart e) := by
  rw [linearPull_X]
  refine ⟨chart_l2 (pairChart e) hH.1, fun φ hφ => ?_⟩
  let F := pairChart e
  let ψ := φ ∘ F.symm
  let c : ℂ := (chartJacobian e : ℂ)
  have hψ : TestOn I.X ψ := by
    refine ⟨hφ.1.comp F.symm.contDiff, hφ.2.1.comp_homeomorph F.symm.toHomeomorph, ?_⟩
    change tsupport (φ ∘ F.symm) ⊆ _
    rw [chart_tsupport F.symm]
    intro p hp
    have h := hφ.2.2 hp
    change F (F.symm p) ∈ I.X at h
    simpa using h
  have hφψ (p : P n) : φ p = ψ (F p) := by simp [ψ]
  have hs (p : P n) (hp : p ∈ tsupport φ) :
      e p.1 ∈ I.U ∧ e p.2 ∈ I.U := by
    have h := hφ.2.2 hp
    change F p ∈ ((I.W ×ˢ (I.U : Set (E n)) ∪ I.U ×ˢ I.W) ∩ offDiag : Set (P n)) at h
    rcases h.1 with h | h
    · exact ⟨h.1.1, h.2⟩
    · exact ⟨h.1, h.2.1⟩
  have hgerm (p : P n) (hp : p ∉ tsupport φ) : F p ∉ tsupport ψ := by
    change F p ∉ tsupport (φ ∘ F.symm)
    rw [chart_tsupport F.symm]
    simpa using hp
  have hXt (p : P n) :
      inX (divOp (linearPullMetric e g)).appT φ p =
      c * inX (divOp g).appT ψ (F p) := by
    by_cases hp : p ∈ tsupport φ
    · let u := fun z : E n => ψ (z, e p.2)
      have hu : ContDiff ℝ ∞ u := hψ.1.comp (contDiff_id.prodMk contDiff_const)
      have heq : (fun z => φ (z, p.2)) = u ∘ e := funext fun z => hφψ (z, p.2)
      unfold inX
      rw [heq, caseII_divOp_appT_linearPull e hg hu (hs p hp).1,
        ← chartJacobian_eq]
      rfl
    · unfold inX
      rw [Cross.appT_local _ (Cross.ev_slice_x hp), Cross.appT_local _ (Cross.ev_slice_x (hgerm p hp)),
        mul_zero]
  have hY (p : P n) :
      inY (divOp (linearPullMetric e g)).app φ p =
      c * inY (divOp g).app ψ (F p) := by
    by_cases hp : p ∈ tsupport φ
    · let u := fun z : E n => ψ (e p.1, z)
      have hu : ContDiff ℝ ∞ u := hψ.1.comp (contDiff_const.prodMk contDiff_id)
      have heq : (fun z => φ (p.1, z)) = u ∘ e := funext fun z => hφψ (p.1, z)
      unfold inY
      rw [heq, caseII_divOp_app_linearPull e hg hu (hs p hp).2,
        ← chartJacobian_eq]
      rfl
    · unfold inY
      rw [Cross.app_local _ (Cross.ev_slice_y hp), Cross.app_local _ (Cross.ev_slice_y (hgerm p hp)),
        mul_zero]
  let B := fun (v : E n → ℂ) y => -(∑ i, ∑ k, T y i k * d2 v i k y)
  let Bd := fun (v : E n → ℂ) y => -(∑ i, ∑ k, caseII_linearPullTensor e T y i k * d2 v i k y)
  have hsource (p : P n) : inY Bd φ p = c * inY B ψ (F p) := by
    let u := fun z : E n => ψ (e p.1, z)
    have hu : ContDiff ℝ ∞ u := hψ.1.comp (contDiff_const.prodMk contDiff_id)
    have heq : (fun z => φ (p.1, z)) = u ∘ e := funext fun z => hφψ (p.1, z)
    change -(∑ i, ∑ k, caseII_linearPullTensor e T p.2 i k * d2 (fun z => φ (p.1,z)) i k p.2) =
      c * (-(∑ i, ∑ k, T (e p.2) i k * d2 u i k (e p.2)))
    rw [heq, caseII_tensor_hessian_pull e T (hu.contDiffAt.of_le (by simp)), mul_neg]
  obtain ⟨h₁, h₂⟩ := hH.2 ψ hψ
  have transfer (u v : P n → ℂ) :
      (∫ p, (u ∘ F) p * (c * v (F p))) =
        c * ((chartJacobian F)⁻¹ • ∫ p, u p * v p) := by
    simp only [Function.comp_apply, show ∀ a b : ℂ, a * (c * b) = c * (a * b) from fun a b => by ring]
    rw [integral_const_mul, chart_integral_univ F volume (fun p => u p * v p)]
  constructor
  · simp only [hXt]
    rw [transfer H (inX (divOp g).appT ψ), h₁, smul_zero, mul_zero]
  · change (∫ p, (H ∘ F) p * inY (divOp (linearPullMetric e g)).app φ p) =
      ∫ p, (G ∘ F) p * inY Bd φ p
    simp only [hY, hsource]
    rw [transfer H (inY (divOp g).app ψ), transfer G (inY B ψ), h₂]

theorem caseII_tensor_linearPull_l2 (e : E n ≃L[ℝ] E n) {U : Set (E n)}
    {T : E n → Matrix (Fin n) (Fin n) ℂ}
    (hT : ∀ i k, L2Loc U (fun y => T y i k)) (i k : Fin n) :
    L2Loc (e ⁻¹' U) (fun y => caseII_linearPullTensor e T y i k) := by
  intro Q hQ hQc
  let N := cplx (chartMatrix e.symm)
  have hT' (j l : Fin n) : MemLp (fun x => T (e x) j l) 2 (volume.restrict Q) :=
    chart_l2 e (hT j l) Q hQ hQc
  simp only [caseII_linearPullTensor, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
    smul_eq_mul]
  apply MemLp.const_mul
  apply memLp_finsetSum
  intro l _
  simp only [Finset.sum_mul]
  apply memLp_finsetSum
  intro j _
  simpa only [mul_assoc, mul_comm (T _ _ _)] using
    ((hT' j l).const_mul (N k l)).const_mul (N i j)

theorem caseII_tensor_linearPull_symm (e : E n ≃L[ℝ] E n) {U : Set (E n)}
    {T : E n → Matrix (Fin n) (Fin n) ℂ}
    (hTs : ∀ᵐ y ∂volume.restrict U, (T y).transpose = T y) :
    ∀ᵐ x ∂volume.restrict (e ⁻¹' U), (caseII_linearPullTensor e T x).transpose =
      caseII_linearPullTensor e T x := by
  filter_upwards [chart_ae e hTs] with x hx
  simp [caseII_linearPullTensor, Matrix.transpose_smul, Matrix.transpose_mul, hx, Matrix.mul_assoc]

theorem caseII_tensor_linearPull_zero (e : E n ≃L[ℝ] E n) {U : Set (E n)}
    {T : E n → Matrix (Fin n) (Fin n) ℂ}
    (hTW : ∀ i k, (fun y => T y i k) =ᵐ[volume.restrict U] 0) :
    ∀ i k, (fun y => caseII_linearPullTensor e T y i k) =ᵐ[volume.restrict (e ⁻¹' U)] 0 := by
  have hz : ∀ᵐ y ∂volume.restrict U, T y = 0 := by
    filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (hTW i)] with y hy
    exact Matrix.ext hy
  intro i k
  filter_upwards [chart_ae e hz] with x hx
  simp [caseII_linearPullTensor, hx]

theorem caseII_tensor_linearPull_zero_germ (e : E n ≃L[ℝ] E n)
    {T : E n → Matrix (Fin n) (Fin n) ℂ}
    (h : ∃ V ∈ 𝓝 (0 : E n), ∀ i k,
      (fun y => caseII_linearPullTensor e T y i k) =ᵐ[volume.restrict V] 0) :
    ∃ V ∈ 𝓝 (0 : E n), ∀ i k, (fun y => T y i k) =ᵐ[volume.restrict V] 0 := by
  obtain ⟨V, hV, hzero⟩ := h
  have hh : ∀ᵐ y ∂volume.restrict V, caseII_linearPullTensor e T y = 0 := by
    filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (hzero i)] with y hy
    exact Matrix.ext hy
  have he : ∀ᵐ y ∂volume.restrict (e.symm ⁻¹' V), T y = 0 := by
    filter_upwards [chart_ae e.symm hh] with y hy
    let N := cplx (chartMatrix e.symm)
    let M := cplx (chartMatrix e)
    have hMN : M * N = 1 := chart_cplx_mul_symm e
    have hNT : Nᵀ * Mᵀ = 1 := by
      simpa only [Matrix.transpose_mul, Matrix.transpose_one] using congrArg Matrix.transpose hMN
    have hc : (chartJacobian e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (chartJacobian_pos e).ne'
    have hp : (chartJacobian e : ℂ) • (N * T y * Nᵀ) = 0 := by
      simpa only [caseII_linearPullTensor, e.apply_symm_apply] using hy
    have hp' := (smul_eq_zero.mp hp).resolve_left hc
    have hprod := congrArg (fun D : Matrix (Fin n) (Fin n) ℂ => M * D * Mᵀ) hp'
    calc
      T y = M * (N * T y * Nᵀ) * Mᵀ := by
        calc
          _ = (M * N) * T y * (Nᵀ * Mᵀ) := by rw [hMN, hNT, Matrix.one_mul, Matrix.mul_one]
          _ = _ := by simp only [Matrix.mul_assoc]
      _ = 0 := by simpa using hprod
  refine ⟨e.symm ⁻¹' V, ?_, fun i k => he.mono fun y hy => ?_⟩
  · refine e.symm.continuous.continuousAt (x := 0) |>.preimage_mem_nhds ?_
    simpa using hV
  · exact congrArg (fun D : Matrix (Fin n) (Fin n) ℂ => D i k) hy

theorem caseII_tensor_linearPull_div [NeZero n] (e : E n ≃L[ℝ] E n) {U : Set (E n)}
    {T : E n → Matrix (Fin n) (Fin n) ℂ}
    (hT : ∀ i j, L2Loc U (fun y => T y i j))
    (hdiv : ∀ k, ∀ φ : E n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∑ i, ∫ y, T y i k * d1 φ i y = 0)
    (k : Fin n) (v : E n → ℂ) (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v)
    (hvU : tsupport v ⊆ e ⁻¹' U) :
    ∑ i, ∫ y, caseII_linearPullTensor e T y i k * d1 v i y = 0 := by
  let ψ := v ∘ e.symm
  have hψ : ContDiff ℝ ∞ ψ := hv.comp e.symm.contDiff
  have hψc : HasCompactSupport ψ := hvc.comp_homeomorph e.symm.toHomeomorph
  have hψU : tsupport ψ ⊆ U := by
    change tsupport (v ∘ e.symm) ⊆ U
    rw [chart_tsupport e.symm]
    intro y hy
    have h := hvU hy
    change e (e.symm y) ∈ U at h
    simpa using h
  let N := cplx (chartMatrix e.symm)
  let J := (chartJacobian e : ℂ)
  have hd (x : E n) : (fun j => d1 ψ j (e x)) = (fun i => d1 v i x) ᵥ* N := by
    funext j
    rw [chart_d1 e.symm (hv.differentiable (by simp) _) j]
    simp [N, Matrix.vecMul, dotProduct, cplx, mul_comm]
  have hpoint (x : E n) : (∑ i, caseII_linearPullTensor e T x i k * d1 v i x) =
      J * ∑ l, N k l * ∑ j, T (e x) j l * d1 ψ j (e x) := by
    have h₀ : (∑ i, caseII_linearPullTensor e T x i k * d1 v i x) =
        ((fun i => d1 v i x) ᵥ* caseII_linearPullTensor e T x) k := by
      simp only [Matrix.vecMul, dotProduct, mul_comm]
    rw [h₀]
    change ((fun i => d1 v i x) ᵥ* (J • (N * T (e x) * Nᵀ))) k = _
    rw [Matrix.vecMul_smul, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, ← hd]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct, Matrix.transpose_apply, mul_comm]
  have ii (i : Fin n) : Integrable (fun y => caseII_linearPullTensor e T y i k * d1 v i y) :=
    integrable_caseII_mul (caseII_tensor_linearPull_l2 e hT i k) (e3_d1_smooth hv i).continuous
      (e3_d1_cpt hvc i) ((IH.tsupport_d1_subset i).trans hvU)
  have iψ (j l : Fin n) : Integrable (fun y => T y j l * d1 ψ j y) :=
    integrable_caseII_mul (hT j l) (e3_d1_smooth hψ j).continuous
      (e3_d1_cpt hψc j) ((IH.tsupport_d1_subset j).trans hψU)
  rw [← integral_finsetSum _ (fun i _ => ii i)]
  simp only [hpoint, integral_const_mul]
  rw [chart_integral_univ e volume (fun y => ∑ l, N k l * ∑ j, T y j l * d1 ψ j y),
    integral_finsetSum _ (fun l _ => (integrable_finsetSum _ (fun j _ => iψ j l)).const_mul _)]
  simp_rw [integral_const_mul, integral_finsetSum _ (fun j _ => iψ j _),
    hdiv _ ψ hψ hψc hψU, mul_zero]
  simp

private theorem caseII_divOp_app_clm (g : MetricField n) (u : E n →L[ℝ] ℂ) (x : E n) :
    (divOp g).app u x = ∑ i, (divOp g).b x i * u (axis i) := by
  have hd : fderiv ℝ (u : E n → ℂ) = fun _ => u := funext fun y => u.hasFDerivAt.fderiv
  have hc : (divOp g).c x = 0 := rfl
  simp [Op.app, Op.jet, hc, hd]

/-- A constant linear chart change preserves the harmonic-coordinate condition. -/
theorem caseII_harmonic_linearPull (e : E n ≃L[ℝ] E n) {U : Opens (E n)} {g : MetricField n}
    (hg : SmoothElliptic U g)
    (hharm : ∀ k, ∀ x ∈ U, ∑ i, d1 (fun z => Dg g z i k) i x = 0)
    (k : Fin n) (x : E n) (hx : e x ∈ U) :
    ∑ i, d1 (fun z => Dg (linearPullMetric e g) z i k) i x = 0 := by
  let u := (E7.coordC k).comp e.symm.toContinuousLinearMap
  let v := E7.coordC k
  have huv : ((u : E n → ℂ) ∘ e) = v := funext fun y => by simp [u, v]
  have hu : (divOp g).app u (e x) = 0 := by
    rw [caseII_divOp_app_clm]
    simp only [caseII_divOp_drift_zero hg hharm hx, zero_mul, Finset.sum_const_zero]
  have hv := caseII_divOp_app_linearPull e hg u.contDiff hx
  rw [huv, hu, mul_zero, caseII_divOp_app_clm] at hv
  have he (i : Fin n) : v (axis i) = if i = k then 1 else 0 := by
    by_cases h : i = k <;> simp [v, E7.coordC_apply, axis, h]
  simp only [he, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hv
  have hgd := linearPullMetric_elliptic hg e
  have hcast (i : Fin n) :
      d1 (fun z => (Dg (linearPullMetric e g) z i k : ℂ)) i x =
        ((d1 (fun z => Dg (linearPullMetric e g) z i k) i x : ℝ) : ℂ) :=
    IH.d1_ofReal (((contDiffOn_Dg hgd i k).contDiffAt
      ((U.isOpen.preimage e.continuous).mem_nhds hx)).differentiableAt (by simp)) i
  change -(∑ i, d1 (fun z => (Dg (linearPullMetric e g) z i k : ℂ)) i x) = 0 at hv
  simp only [hcast, ← Complex.ofReal_sum, neg_eq_zero, Complex.ofReal_eq_zero] at hv
  exact hv

theorem caseII_greenKernel_linearPull [NeZero n] (e : E n ≃L[ℝ] E n) {U : Opens (E n)}
    {g : MetricField n} (hg : SmoothElliptic U g) {G : P n → ℂ}
    (hG : GreenKernel (divOp g) U G) :
    GreenKernel (divOp (linearPullMetric e g))
      ⟨e ⁻¹' (U : Set (E n)), U.isOpen.preimage e.continuous⟩ (G ∘ pairChart e) := by
  rw [caseII_divOp_eq_magOp_zero] at hG ⊢
  have h := greenKernel_linearPull e hg (A := 0) (q := 0) (fun _ => contDiffOn_const)
    (fun _ _ _ => MemLp.zero) hG
  have hA : linearPullPotential e 0 = 0 := by
    ext y i
    simp [linearPullPotential_apply]
  have hq : (0 : E n → ℂ) ∘ e = 0 := rfl
  rwa [hA, hq] at h

end LocalCalderon.Thm21.Geom
