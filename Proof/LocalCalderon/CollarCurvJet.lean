module

public import Proof.LocalCalderon.CollarCurvBound
import Mathlib

/-! # D4 support: uniform jet bounds for the convexified collar metric `g = γ₁` -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter TopologicalSpace Bundle
open scoped ContDiff Topology ENNReal Manifold Matrix
open LocalCalderon.Thm21
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {n : ℕ}

namespace D1

theorem cc_abs_d1d1_le (f : E n → ℝ) (x : E n) (c e : Fin n) (hf : ContDiffAt ℝ 2 f x) :
    |d1 (fun z => d1 f c z) e x| ≤ ‖iteratedFDeriv ℝ 2 f x‖ := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold d1
  rw [fderiv_clm_apply h1 (differentiableAt_const _)]
  simp
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
  have hk : ∀ k : Fin n, ‖(axis k : E n)‖ = 1 := by simp [axis]
  calc |fderiv ℝ (fderiv ℝ f) x (axis e) (axis c)|
        ≤ ‖fderiv ℝ (fderiv ℝ f) x (axis e)‖ * ‖(axis c : E n)‖ := by
        rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖fderiv ℝ (fderiv ℝ f) x‖ * ‖(axis e : E n)‖ * ‖(axis c : E n)‖ := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ = _ := by simp [hk]

theorem cc_abs_d1_le_one (f : E n → ℝ) (x : E n) (c : Fin n) :
    |d1 f c x| ≤ ‖iteratedFDeriv ℝ 1 f x‖ := by
  rw [norm_iteratedFDeriv_one]; exact cc_abs_d1_le f x c

theorem cc_abs_apply_le (v : E n) (i : Fin n) : |v i| ≤ ‖v‖ := by
  rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le v i

/-- Entries of the inverse of a coercive matrix. -/
theorem cc_inv_entry_bound (A : Matrix (Fin n) (Fin n) ℝ) (hdet : A.det ≠ 0) {lam : ℝ}
    (hlam : 0 < lam) (h : ∀ v : E n, lam * ‖v‖ ^ 2 ≤ ∑ i, ∑ j, A i j * v i * v j)
    (i j : Fin n) : |A⁻¹ i j| ≤ lam⁻¹ := by
  set w : E n := ∑ k, (A⁻¹ k j) • axis k with hw
  have hwk : ∀ k, w k = A⁻¹ k j := fun k => by rw [hw, cc_vec_apply]
  have hq : ∑ a, ∑ b, A a b * w a * w b = w j := by
    have e : ∀ a, ∑ b, A a b * w a * w b = w a * ∑ b, A a b * A⁻¹ b j := by
      intro a; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by rw [hwk b]; ring
    simp_rw [e]
    have hm := cc_mul_inv_entry (fun _ : E n => A) w hdet
    simp [hm]
  have h1 := h w
  rw [hq] at h1
  have h2 : w j ≤ ‖w‖ := (le_abs_self _).trans (cc_abs_apply_le w j)
  have h3 : ‖w‖ ≤ lam⁻¹ := by
    rcases (norm_nonneg w).lt_or_eq with hpos | hzero
    · rw [inv_eq_one_div, le_div_iff₀ hlam]
      nlinarith
    · rw [← hzero]; positivity
  rw [← hwk i]
  exact (cc_abs_apply_le w i).trans h3

/-- Second derivatives of a product. -/
theorem cc_d2_mul_bound {φ u : E n → ℝ} {x : E n} (hφ : ContDiffAt ℝ 2 φ x)
    (hu : ContDiffAt ℝ 2 u x) {P Q : ℝ} (hφ0 : |φ x| ≤ P) (hφ1 : ∀ c, |d1 φ c x| ≤ P)
    (hφ2 : ∀ c e, |d1 (fun z => d1 φ c z) e x| ≤ P) (hu0 : |u x| ≤ Q)
    (hu1 : ∀ c, |d1 u c x| ≤ Q) (hu2 : ∀ c e, |d1 (fun z => d1 u c z) e x| ≤ Q) (c e : Fin n) :
    |d1 (fun z => d1 (fun z => φ z * u z) c z) e x| ≤ 4 * (P * Q) := by
  have hφe : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 φ y := hφ.eventually (by simp)
  have hue : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 u y := hu.eventually (by simp)
  have hev : (fun z => d1 (fun z => φ z * u z) c z) =ᶠ[𝓝 x]
      fun z => d1 φ c z * u z + φ z * d1 u c z := by
    filter_upwards [hφe, hue] with y hy1 hy2
    exact cc_d1_mul (hy1.differentiableAt (by norm_num)) (hy2.differentiableAt (by norm_num)) c
  have hd1 : DifferentiableAt ℝ φ x := hφ.differentiableAt (by norm_num)
  have hd2 : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  have hd3 := cc_differentiableAt_d1 hφ c
  have hd4 := cc_differentiableAt_d1 hu c
  have e1 : d1 (fun z => d1 (fun z => φ z * u z) c z) e x =
      d1 (fun z => d1 φ c z * u z + φ z * d1 u c z) e x := by
    have h := hev.fderiv_eq (𝕜 := ℝ)
    unfold d1 at h ⊢
    rw [h]
  have hm1 : DifferentiableAt ℝ (fun z => d1 φ c z * u z) x := hd3.mul hd2
  have hm2 : DifferentiableAt ℝ (fun z => φ z * d1 u c z) x := hd1.mul hd4
  rw [e1, cc_d1_add hm1 hm2, cc_d1_mul hd3 hd2, cc_d1_mul hd1 hd4]
  have t1 := cc_abs_mul_le (hφ2 c e) hu0
  have t2 := cc_abs_mul_le (hφ1 c) (hu1 e)
  have t3 := cc_abs_mul_le (hφ1 e) (hu1 c)
  have t4 := cc_abs_mul_le hφ0 (hu2 c e)
  rw [abs_le] at t1 t2 t3 t4 ⊢
  constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2]

theorem cc_d1_lin (ε : ℝ) (v c : Fin n) (z : E n) :
    d1 (fun z : E n => ε * z v) c z = ε * (axis c : E n) v := by
  have h : HasFDerivAt (fun z : E n => ε * z v) (ε • (EuclideanSpace.proj v : E n →L[ℝ] ℝ)) z :=
    ((EuclideanSpace.proj v : E n →L[ℝ] ℝ).hasFDerivAt (x := z)).const_mul ε
  unfold d1; rw [h.fderiv]; simp

theorem cc_contDiff_lin (ε : ℝ) (v : Fin n) : ContDiff ℝ ∞ (fun z : E n => ε * z v) := by
  have : (fun z : E n => ε * z v) = fun z => ε * (EuclideanSpace.proj v : E n →L[ℝ] ℝ) z := by
    funext z; simp
  rw [this]
  exact contDiff_const.mul (EuclideanSpace.proj v : E n →L[ℝ] ℝ).contDiff

/-- The convexification factor `φ = e^{-2 ε z^{vert}}`. -/
def ccPhi (ε : ℝ) (v : Fin n) : E n → ℝ := fun z => Real.exp (-2 * (ε * z v))

theorem cc_contDiff_phi (ε : ℝ) (v : Fin n) : ContDiff ℝ ∞ (ccPhi ε v) :=
  Real.contDiff_exp.comp (contDiff_const.mul (cc_contDiff_lin ε v))

theorem cc_d1_phi (ε : ℝ) (v c : Fin n) (z : E n) :
    d1 (ccPhi ε v) c z = ccPhi ε v z * (-2 * (ε * (axis c : E n) v)) := by
  have h := cc_d1_exp (ϱ := fun z : E n => ε * z v)
    ((cc_contDiff_lin ε v).differentiable (by simp) z) (-2) c
  simp only at h
  unfold ccPhi
  rw [h, cc_d1_lin]

theorem cc_d1d1_phi (ε : ℝ) (v c e : Fin n) (z : E n) :
    d1 (fun z => d1 (ccPhi ε v) c z) e z =
      ccPhi ε v z * (-2 * (ε * (axis e : E n) v)) * (-2 * (ε * (axis c : E n) v)) := by
  have hf : (fun z => d1 (ccPhi ε v) c z) = fun z => ccPhi ε v z * (-2 * (ε * (axis c : E n) v)) := by
    funext z; exact cc_d1_phi ε v c z
  rw [hf, cc_d1_mul_const ((cc_contDiff_phi ε v).differentiable (by simp) z), cc_d1_phi]

theorem cc_axis_abs_le (c v : Fin n) : |(axis c : E n) v| ≤ 1 := by
  have := cc_abs_apply_le (axis c : E n) v
  have hk : ‖(axis c : E n)‖ = 1 := by simp [axis]
  linarith

/-- Constants. -/
def ccE0 (K : ℕ → ℝ) : ℝ := Real.exp (2 * K 0 ^ 2)
def ccP (K : ℕ → ℝ) : ℝ := ccE0 K * (1 + 2 * K 0) ^ 2
def ccQ (K : ℕ → ℝ) : ℝ := |K 0| + |K 1| + |K 2|
def ccΛ (K : ℕ → ℝ) : ℝ := K 0 * ccE0 K
def ccBK (K : ℕ → ℝ) : ℝ := 4 * (ccP K * ccQ K) + ccΛ K + 1

theorem cc_g_entry (C : Collar n) (z : E n) (a b : Fin n) :
    C.g z a b = ccPhi C.ε C.vert z * C.gm 0 z a b := by
  simp [Collar.g, Collar.gam, ccPhi]

theorem cc_gam_entry (C : Collar n) (j : Fin 2) (z : E n) (a b : Fin n) :
    C.gam j z a b = ccPhi C.ε C.vert z * C.gm j z a b := by
  simp [Collar.gam, ccPhi]

section collar
variable {K : ℕ → ℝ} (C : Collar n) (hB : C.Bounded K) {x : E n} (hx : x ∈ C.Ω)
include hB hx
variable (jj : Fin 2)

theorem cc_K0_pos : 0 < K 0 := by
  have h := hB.2.2.2.2.2.1 hx
  rw [Metric.mem_ball, dist_zero_right] at h
  exact (norm_nonneg x).trans_lt h

theorem cc_phi_bounds :
    Real.exp (-(2 * K 0 ^ 2)) ≤ ccPhi C.ε C.vert x ∧ ccPhi C.ε C.vert x ≤ ccE0 K := by
  have hK := cc_K0_pos C hB hx
  have hε : C.ε ≤ K 0 := hB.2.2.2.2.2.2.1
  have hxv : |x C.vert| ≤ K 0 := by
    have h := hB.2.2.2.2.2.1 hx
    rw [Metric.mem_ball, dist_zero_right] at h
    exact (cc_abs_apply_le x C.vert).trans h.le
  have hm : |C.ε * x C.vert| ≤ K 0 ^ 2 := by
    rw [abs_mul, abs_of_pos C.ε_pos, sq]
    exact mul_le_mul hε hxv (abs_nonneg _) hK.le
  rw [abs_le] at hm
  unfold ccPhi ccE0
  constructor
  · exact Real.exp_le_exp.mpr (by linarith [hm.1, hm.2])
  · exact Real.exp_le_exp.mpr (by linarith [hm.1, hm.2])

theorem cc_phi_jet :
    |ccPhi C.ε C.vert x| ≤ ccP K ∧ (∀ c, |d1 (ccPhi C.ε C.vert) c x| ≤ ccP K) ∧
      (∀ c e, |d1 (fun z => d1 (ccPhi C.ε C.vert) c z) e x| ≤ ccP K) := by
  have hK := cc_K0_pos C hB hx
  have hε : C.ε ≤ K 0 := hB.2.2.2.2.2.2.1
  obtain ⟨hl, hu⟩ := cc_phi_bounds C hB hx
  have hφpos : 0 < ccPhi C.ε C.vert x := Real.exp_pos _
  have hE0 : 0 < ccE0 K := Real.exp_pos _
  have hκ : ∀ c, |-2 * (C.ε * (axis c : E n) C.vert)| ≤ 2 * K 0 := by
    intro c
    rw [abs_mul, abs_mul, abs_of_pos C.ε_pos]
    have := cc_axis_abs_le c C.vert
    have h2 : |(-2 : ℝ)| = 2 := by norm_num
    rw [h2]
    nlinarith [abs_nonneg ((axis c : E n) C.vert), C.ε_pos]
  have hP1 : ccE0 K ≤ ccP K := by
    unfold ccP; nlinarith [sq_nonneg (K 0)]
  have hP2 : ccE0 K * (2 * K 0) ≤ ccP K := by
    unfold ccP; nlinarith [sq_nonneg (K 0)]
  have hP3 : ccE0 K * (2 * K 0) * (2 * K 0) ≤ ccP K := by
    unfold ccP; nlinarith [sq_nonneg (K 0)]
  have habs : |ccPhi C.ε C.vert x| ≤ ccE0 K := by rw [abs_of_pos hφpos]; exact hu
  refine ⟨habs.trans hP1, fun c => ?_, fun c e => ?_⟩
  · rw [cc_d1_phi]
    exact (cc_abs_mul_le habs (hκ c)).trans hP2
  · rw [cc_d1d1_phi]
    exact (cc_abs_mul_le (cc_abs_mul_le habs (hκ e)) (hκ c)).trans hP3

theorem cc_gm_jet (a b : Fin n) :
    ContDiffAt ℝ 2 (fun z => C.gm jj z a b) x ∧ |C.gm jj x a b| ≤ ccQ K ∧
      (∀ c, |d1 (fun z => C.gm jj z a b) c x| ≤ ccQ K) ∧
      (∀ c e, |d1 (fun z => d1 (fun z => C.gm jj z a b) c z) e x| ≤ ccQ K) := by
  have hD := hB.1
  have hc : ContDiffAt ℝ 2 (fun z => C.gm jj z a b) x :=
    ((C.gm_smooth jj a b).contDiffAt (C.Ω.isOpen.mem_nhds hx)).of_le (by norm_cast)
  have q0 : |K 0| ≤ ccQ K := by unfold ccQ; linarith [abs_nonneg (K 1), abs_nonneg (K 2)]
  have q1 : |K 1| ≤ ccQ K := by unfold ccQ; linarith [abs_nonneg (K 0), abs_nonneg (K 2)]
  have q2 : |K 2| ≤ ccQ K := by unfold ccQ; linarith [abs_nonneg (K 1), abs_nonneg (K 0)]
  refine ⟨hc, ?_, fun c => ?_, fun c e => ?_⟩
  · have h := hD 0 jj a b x hx
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    exact h.trans ((le_abs_self _).trans q0)
  · exact ((cc_abs_d1_le_one _ x c).trans (hD 1 jj a b x hx)).trans ((le_abs_self _).trans q1)
  · exact ((cc_abs_d1d1_le _ x c e hc).trans (hD 2 jj a b x hx)).trans ((le_abs_self _).trans q2)

theorem cc_g_coercive (v : E n) :
    (ccΛ K)⁻¹ * ‖v‖ ^ 2 ≤ ∑ i, ∑ j, C.gam jj x i j * v i * v j := by
  have hK := cc_K0_pos C hB hx
  obtain ⟨hl, hu⟩ := cc_phi_bounds C hB hx
  have hell := hB.2.1 jj x hx v
  have e : ∑ i, ∑ j, C.gam jj x i j * v i * v j = ccPhi C.ε C.vert x * gIn (C.gm jj) x v v := by
    unfold gIn gInner
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cc_gam_entry]; ring
  rw [e]
  have h1 : (ccΛ K)⁻¹ = Real.exp (-(2 * K 0 ^ 2)) * (K 0)⁻¹ := by
    unfold ccΛ ccE0
    rw [mul_inv, Real.exp_neg, mul_comm]
  rw [h1]
  have h2 : 0 ≤ (K 0)⁻¹ * ‖v‖ ^ 2 := by positivity
  calc Real.exp (-(2 * K 0 ^ 2)) * (K 0)⁻¹ * ‖v‖ ^ 2
      = Real.exp (-(2 * K 0 ^ 2)) * ((K 0)⁻¹ * ‖v‖ ^ 2) := by ring
    _ ≤ ccPhi C.ε C.vert x * gIn (C.gm jj) x v v :=
        mul_le_mul hl hell h2 (Real.exp_pos _).le

theorem cc_Λ_pos : 0 < ccΛ K := by
  have hK := cc_K0_pos C hB hx
  unfold ccΛ ccE0; positivity

theorem cc_g_det : (C.gam jj x).det ≠ 0 := by
  have h := C.gm_posDef jj x hx
  exact (h.smul (Real.exp_pos (-2 * (C.ε * x C.vert)))).det_pos.ne'

theorem cc_collar_jet : ccJet (C.gam jj) x (ccBK K) := by
  have hK := cc_K0_pos C hB hx
  have hΛ := cc_Λ_pos C hB hx
  obtain ⟨φ0, φ1, φ2⟩ := cc_phi_jet C hB hx
  have hP : 0 ≤ ccP K := (abs_nonneg _).trans φ0
  have hQ : 0 ≤ ccQ K := by unfold ccQ; positivity
  have hPQ : 0 ≤ ccP K * ccQ K := mul_nonneg hP hQ
  have b1 : ccP K * ccQ K ≤ ccBK K := by unfold ccBK; linarith
  have b2 : 2 * (ccP K * ccQ K) ≤ ccBK K := by unfold ccBK; linarith
  have b4 : 4 * (ccP K * ccQ K) ≤ ccBK K := by unfold ccBK; linarith
  have bΛ : ccΛ K ≤ ccBK K := by unfold ccBK; linarith
  have hφc : ContDiffAt ℝ 2 (ccPhi C.ε C.vert) x :=
    ((cc_contDiff_phi C.ε C.vert).contDiffAt).of_le (by norm_cast)
  have hfun : ∀ a b, (fun z => C.gam jj z a b) = fun z => ccPhi C.ε C.vert z * C.gm jj z a b := by
    intro a b; funext z; exact cc_gam_entry C jj z a b
  refine ⟨fun a b => ?_, cc_g_det C hB hx jj, fun a b => ?_, fun a b => ?_, fun a b c => ?_,
    fun a b c e => ?_⟩
  · rw [hfun]; exact hφc.mul (cc_gm_jet C hB hx jj a b).1
  · rw [cc_gam_entry]; exact (cc_abs_mul_le φ0 (cc_gm_jet C hB hx jj a b).2.1).trans b1
  · have h := cc_inv_entry_bound (C.gam jj x) (cc_g_det C hB hx jj) (inv_pos.mpr hΛ)
      (cc_g_coercive C hB hx jj) a b
    rw [inv_inv] at h
    exact h.trans bΛ
  · obtain ⟨hc, h0, h1, h2⟩ := cc_gm_jet C hB hx jj a b
    rw [hfun, cc_d1_mul (hφc.differentiableAt (by norm_num)) (hc.differentiableAt (by norm_num))]
    have t1 := cc_abs_mul_le (φ1 c) h0
    have t2 := cc_abs_mul_le φ0 (h1 c)
    have : |d1 (ccPhi C.ε C.vert) c x * C.gm jj x a b + ccPhi C.ε C.vert x *
        d1 (fun z => C.gm jj z a b) c x| ≤ 2 * (ccP K * ccQ K) := by
      rw [abs_le] at t1 t2 ⊢
      constructor <;> linarith [t1.1, t1.2, t2.1, t2.2]
    exact this.trans b2
  · obtain ⟨hc, h0, h1, h2⟩ := cc_gm_jet C hB hx jj a b
    rw [hfun]
    exact (cc_d2_mul_bound hφc hc φ0 φ1 φ2 h0 h1 h2 c e).trans b4

theorem cc_collar_unit (e : E n) (he : gIn C.g x e e = 1) (i : Fin n) : |e i| ≤ ccBK K := by
  have hΛ := cc_Λ_pos C hB hx
  have h := cc_g_coercive C hB hx 0 e
  have h1 : (ccΛ K)⁻¹ * ‖e‖ ^ 2 ≤ 1 := by
    rw [← he]; exact h
  have h2 : ‖e‖ ^ 2 ≤ ccΛ K := by
    rwa [inv_mul_le_iff₀ hΛ, mul_one] at h1
  have h3 : ‖e‖ ≤ ccΛ K + 1 := by nlinarith [norm_nonneg e]
  obtain ⟨φ0, -, -⟩ := cc_phi_jet C hB hx
  have hP : 0 ≤ ccP K := (abs_nonneg _).trans φ0
  have hQ : 0 ≤ ccQ K := by unfold ccQ; positivity
  have b : ccΛ K + 1 ≤ ccBK K := by unfold ccBK; nlinarith [mul_nonneg hP hQ]
  exact (cc_abs_apply_le e i).trans (h3.trans b)

end collar

end D1
end LocalCalderon.Thm21.Geom
