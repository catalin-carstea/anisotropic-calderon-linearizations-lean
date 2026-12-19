module

public import Proof.LocalCalderon.CollarCurvMetricAux
import Mathlib

/-! # D4 support for `metric_error`: entrywise bounds on the collar -/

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

theorem cc_gam_posDef (C : Collar n) (j : Fin 2) {z : E n} (hz : z ∈ C.Ω) :
    (C.gam j z).PosDef :=
  (C.gm_posDef j z hz).smul (Real.exp_pos _)

theorem cc_h_conf' (C : Collar n) (m : ℕ) {s : ℝ} (hs : 0 < s) (j : Fin 2) :
    C.h m s j = ccConf (C.gam j) (C.vr m s) := by
  funext z
  have hr := cc_r_pos C m hs z
  have e : Real.exp (-2 * Real.log (C.r m s z)) = (C.r m s z ^ 2)⁻¹ := by
    have : -2 * Real.log (C.r m s z) = Real.log ((C.r m s z ^ 2)⁻¹) := by
      rw [Real.log_inv, Real.log_pow]; push_cast; ring
    rw [this, Real.exp_log (by positivity)]
  simp only [Collar.h, ccConf, Collar.vr, e]

theorem cc_exp_two_vr (C : Collar n) (m : ℕ) {s : ℝ} (hs : 0 < s) (z : E n) :
    Real.exp (2 * C.vr m s z) = C.r m s z ^ 2 := by
  have hr := cc_r_pos C m hs z
  unfold Collar.vr
  rw [show 2 * Real.log (C.r m s z) = Real.log (C.r m s z ^ 2) by
    rw [Real.log_pow]; push_cast; ring]
  exact Real.exp_log (by positivity)

theorem cc_r_mono (C : Collar n) (m : ℕ) {s σ : ℝ} (hs : 0 < s) (hsσ : s ≤ σ) (z : E n) :
    C.r m s z ≤ C.r m σ z := by
  have hσ : 0 < σ := lt_of_lt_of_le hs hsσ
  have hw := (RadiusAux.strictMonoOn_wS_delta (C.t z)).monotoneOn
    (show s ∈ Ioi (0 : ℝ) from hs) (show σ ∈ Ioi (0 : ℝ) from hσ) hsσ
  have hp := RadiusAux.wS_pos s (C.t z) hs
  simp only [Collar.r, rS, hs.ne', hσ.ne', ite_false]
  exact pow_le_pow_left₀ hp.le hw m

section ent
variable {K : ℕ → ℝ} (C : Collar n) (hB : C.Bounded K) {m : ℕ} {σ : ℝ} (hσ : 0 < σ)
  {y : E n} (hy : y ∈ C.Ωc) {u β1 : ℝ} (hu0 : 0 ≤ u) (hβ1 : 0 ≤ β1)
  (hΔ0 : ∀ i k, |((C.gam 1 y)⁻¹ - (C.gam 0 y)⁻¹) i k| ≤ u)
  (hΔ1 : ∀ i k, ‖fderiv ℝ (fun x => ((C.gam 1 x)⁻¹ - (C.gam 0 x)⁻¹) i k) y‖ ≤ u)
  (hdv : ∀ k, |d1 (C.vr m σ) k y| ≤ β1)
include hB hσ hy

theorem cc_hh_entry (a b : Fin n) :
    |C.h m σ 0 y a b| ≤ (C.r m σ y ^ 2)⁻¹ * ccBK K := by
  have hJ := cc_collar_jet C hB (C.Ωc_sub hy) 0
  have hr := cc_r_pos C m hσ y
  simp only [Collar.h, Matrix.smul_apply, smul_eq_mul]
  rw [abs_mul, abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (hJ.2.2.1 a b) (by positivity)

theorem cc_inv_h (j : Fin 2) {z : E n} (hz : z ∈ C.Ω) :
    (C.h m σ j z)⁻¹ = C.r m σ z ^ 2 • (C.gam j z)⁻¹ := by
  rw [cc_h_conf' C m hσ j, cc_conf_inv _ _ _ (cc_gam_posDef C j hz).det_pos.ne',
    cc_exp_two_vr C m hσ]

theorem cc_hh_inv_entry (a b : Fin n) :
    |(C.h m σ 0 y)⁻¹ a b| ≤ C.r m σ y ^ 2 * ccBK K := by
  have hJ := cc_collar_jet C hB (C.Ωc_sub hy) 0
  rw [cc_inv_h C hB hσ hy 0 (C.Ωc_sub hy), Matrix.smul_apply, smul_eq_mul, abs_mul,
    abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (hJ.2.2.2.1 a b) (by positivity)

include hΔ0 in
theorem cc_D_entry (i j : Fin n) :
    |((C.h m σ 1 y)⁻¹ - (C.h m σ 0 y)⁻¹) i j| ≤ C.r m σ y ^ 2 * u := by
  rw [cc_inv_h C hB hσ hy 1 (C.Ωc_sub hy), cc_inv_h C hB hσ hy 0 (C.Ωc_sub hy), ← smul_sub,
    Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (hΔ0 i j) (by positivity)

theorem cc_vr_contDiffAt : ContDiffAt ℝ ∞ (C.vr m σ) y := by
  have h : ContDiffOn ℝ ∞ (C.vr m σ) C.Ωc := by
    rw [vr_eq C m hσ]
    exact (contDiff_fprof m hσ C.t₀).comp_contDiffOn C.ψ_smooth
  exact h.contDiffAt (C.Ωc.isOpen.mem_nhds hy)

theorem cc_Δ_diff (i k : Fin n) :
    DifferentiableAt ℝ (fun x => ((C.gam 1 x)⁻¹ - (C.gam 0 x)⁻¹) i k) y := by
  have hyΩ := C.Ωc_sub hy
  have hG : ∀ j : Fin 2, ∀ a b, DifferentiableAt ℝ (fun z => C.gam j z a b) y :=
    fun j a b => ((cc_collar_jet C hB hyΩ j).1 a b).differentiableAt (by norm_num)
  exact (differentiableAt_inv_entry (hG 1) (cc_gam_posDef C 1 hyΩ).det_pos.ne' i k).sub
    (differentiableAt_inv_entry (hG 0) (cc_gam_posDef C 0 hyΩ).det_pos.ne' i k)

include hΔ0 hΔ1 hdv in
theorem cc_d1D_entry (i j k : Fin n) :
    |d1 (fun z => ((C.h m σ 1 z)⁻¹ - (C.h m σ 0 z)⁻¹) i j) k y| ≤
      C.r m σ y ^ 2 * u * (1 + 2 * β1) := by
  have hev : (fun z => ((C.h m σ 1 z)⁻¹ - (C.h m σ 0 z)⁻¹) i j) =ᶠ[𝓝 y]
      fun z => Real.exp (2 * C.vr m σ z) * ((C.gam 1 z)⁻¹ - (C.gam 0 z)⁻¹) i j := by
    filter_upwards [C.Ωc.isOpen.mem_nhds hy] with z hz
    rw [cc_inv_h C hB hσ hy 1 (C.Ωc_sub hz), cc_inv_h C hB hσ hy 0 (C.Ωc_sub hz), ← smul_sub,
      Matrix.smul_apply, smul_eq_mul, cc_exp_two_vr C m hσ]
  have e1 : d1 (fun z => ((C.h m σ 1 z)⁻¹ - (C.h m σ 0 z)⁻¹) i j) k y =
      d1 (fun z => Real.exp (2 * C.vr m σ z) * ((C.gam 1 z)⁻¹ - (C.gam 0 z)⁻¹) i j) k y := by
    have h := hev.fderiv_eq (𝕜 := ℝ)
    unfold d1; rw [h]
  have hϱ : DifferentiableAt ℝ (C.vr m σ) y :=
    (cc_vr_contDiffAt C hB hσ hy).differentiableAt (by simp)
  have hE : DifferentiableAt ℝ (fun z => Real.exp (2 * C.vr m σ z)) y :=
    (hϱ.const_mul 2).exp
  rw [e1, cc_d1_mul hE (cc_Δ_diff C hB hσ hy i j), cc_d1_exp hϱ 2, cc_exp_two_vr C m hσ]
  have hr := cc_r_pos C m hσ y
  have h1 : |d1 (fun x => ((C.gam 1 x)⁻¹ - (C.gam 0 x)⁻¹) i j) k y| ≤ u :=
    (cc_abs_d1_le _ y k).trans (hΔ1 i j)
  have t1 : |C.r m σ y ^ 2 * (2 * d1 (C.vr m σ) k y) * ((C.gam 1 y)⁻¹ - (C.gam 0 y)⁻¹) i j| ≤
      C.r m σ y ^ 2 * (2 * β1) * u := by
    refine cc_abs_mul_le (cc_abs_mul_le (le_of_eq (abs_of_pos (by positivity))) ?_) (hΔ0 i j)
    rw [abs_mul, abs_two]; linarith [hdv k]
  have t2 : |C.r m σ y ^ 2 * d1 (fun x => ((C.gam 1 x)⁻¹ - (C.gam 0 x)⁻¹) i j) k y| ≤
      C.r m σ y ^ 2 * u :=
    cc_abs_mul_le (le_of_eq (abs_of_pos (by positivity))) h1
  have e : C.r m σ y ^ 2 * u * (1 + 2 * β1) =
      C.r m σ y ^ 2 * (2 * β1) * u + C.r m σ y ^ 2 * u := by ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add t1 t2)

/-- Bound for the Christoffel symbols of `h = h₁`. -/
def ccΓh (n : ℕ) (K : ℕ → ℝ) (β1 : ℝ) : ℝ :=
  ccΓB n (ccBK K) + 2 * β1 + ccBK K * (n * (ccBK K * β1))

include hdv hβ1 in
theorem cc_Γh_entry (k i j : Fin n) : |christoffel (C.h m σ 0) y k i j| ≤ ccΓh n K β1 := by
  have hyΩ := C.Ωc_sub hy
  have hJ := cc_collar_jet C hB hyΩ 0
  have hG : ∀ a b, DifferentiableAt ℝ (fun z => C.gam 0 z a b) y :=
    fun a b => (hJ.1 a b).differentiableAt (by norm_num)
  have hϱ : DifferentiableAt ℝ (C.vr m σ) y :=
    (cc_vr_contDiffAt C hB hσ hy).differentiableAt (by simp)
  rw [cc_h_conf' C m hσ 0, cc_christoffel_conf (cc_gam_posDef C 0 hyΩ).det_pos.ne'
    (cc_gam_posDef C 0 hyΩ).isHermitian hG hϱ]
  have t1 := cc_christoffel_bound hJ k i j
  have hif : ∀ (p : Prop) [Decidable p] (a : Fin n), |(if p then d1 (C.vr m σ) a y else 0)| ≤ β1 := by
    intro p _ a; split_ifs
    · exact hdv a
    · simpa using hβ1
  have t2 := hif (k = j) i
  have t3 := hif (k = i) j
  have t4 : |C.gam 0 y i j * ∑ l, (C.gam 0 y)⁻¹ k l * d1 (C.vr m σ) l y| ≤
      ccBK K * (n * (ccBK K * β1)) :=
    cc_abs_mul_le (hJ.2.2.1 i j) (cc_abs_sum_le fun l => cc_abs_mul_le (hJ.2.2.2.1 k l) (hdv l))
  unfold ccΓh
  rw [abs_le] at t1 t2 t3 t4 ⊢
  constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2]

include hΔ0 hΔ1 hdv hu0 hβ1 in
theorem cc_covD2_entry (k i j : Fin n) :
    |covD2 (C.h m σ 0) (fun x => (C.h m σ 1 x)⁻¹ - (C.h m σ 0 x)⁻¹) y k i j| ≤
      C.r m σ y ^ 2 * u * (1 + 2 * β1) +
        n * (ccΓh n K β1 * (C.r m σ y ^ 2 * u) + ccΓh n K β1 * (C.r m σ y ^ 2 * u)) := by
  unfold covD2
  have t1 := cc_d1D_entry C hB hσ hy hΔ0 hΔ1 hdv i j k
  have t2 : |∑ l, (christoffel (C.h m σ 0) y i k l *
      ((C.h m σ 1 y)⁻¹ - (C.h m σ 0 y)⁻¹) l j + christoffel (C.h m σ 0) y j k l *
      ((C.h m σ 1 y)⁻¹ - (C.h m σ 0 y)⁻¹) i l)| ≤
      n * (ccΓh n K β1 * (C.r m σ y ^ 2 * u) + ccΓh n K β1 * (C.r m σ y ^ 2 * u)) := by
    refine cc_abs_sum_le fun l => (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · exact cc_abs_mul_le (cc_Γh_entry C hB hσ hy hβ1 hdv i k l)
        (cc_D_entry C hB hσ hy hΔ0 l j)
    · exact cc_abs_mul_le (cc_Γh_entry C hB hσ hy hβ1 hdv j k l)
        (cc_D_entry C hB hσ hy hΔ0 i l)
  exact (abs_add_le _ _).trans (add_le_add t1 t2)

theorem cc_gam_diff_eq (a b : Fin n) {z : E n} (hz : z ∈ C.Ω) :
    C.gam 0 z a b - C.gam 1 z a b =
      ∑ q, ∑ p, C.gam 1 z a p * ((C.gam 1 z)⁻¹ - (C.gam 0 z)⁻¹) p q * C.gam 0 z q b := by
  have h1 : IsUnit (C.gam 1 z).det := isUnit_iff_ne_zero.mpr (cc_gam_posDef C 1 hz).det_pos.ne'
  have h0 : IsUnit (C.gam 0 z).det := isUnit_iff_ne_zero.mpr (cc_gam_posDef C 0 hz).det_pos.ne'
  have hM : C.gam 1 z * ((C.gam 1 z)⁻¹ - (C.gam 0 z)⁻¹) * C.gam 0 z = C.gam 0 z - C.gam 1 z := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_nonsing_inv _ h1, Matrix.one_mul,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h0, Matrix.mul_one]
  have := congrFun (congrFun hM a) b
  rw [← Matrix.sub_apply, ← this, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]

/-- Bound for the derivative difference of `γ₂, γ₁`. -/
def ccDd (n : ℕ) (K : ℕ → ℝ) (u : ℝ) : ℝ := n * (n * (3 * (ccBK K * u * ccBK K)))

include hΔ0 hΔ1 in
theorem cc_d1_gam_diff (a b c : Fin n) :
    |d1 (fun z => C.gam 1 z a b) c y - d1 (fun z => C.gam 0 z a b) c y| ≤ ccDd n K u := by
  have hyΩ := C.Ωc_sub hy
  have hJ := fun j => cc_collar_jet C hB hyΩ j
  have hG : ∀ (j : Fin 2) a b, DifferentiableAt ℝ (fun z => C.gam j z a b) y :=
    fun j a b => ((hJ j).1 a b).differentiableAt (by norm_num)
  have hsub : d1 (fun z => C.gam 1 z a b) c y - d1 (fun z => C.gam 0 z a b) c y =
      -d1 (fun z => C.gam 0 z a b - C.gam 1 z a b) c y := by
    rw [cc_d1_sub (hG 0 a b) (hG 1 a b)]; ring
  rw [hsub, abs_neg]
  have hev : (fun z => C.gam 0 z a b - C.gam 1 z a b) =ᶠ[𝓝 y] fun z => ∑ q, ∑ p,
      C.gam 1 z a p * ((C.gam 1 z)⁻¹ - (C.gam 0 z)⁻¹) p q * C.gam 0 z q b := by
    filter_upwards [C.Ω.isOpen.mem_nhds hyΩ] with z hz
    exact cc_gam_diff_eq C hB hσ hy a b hz
  have e1 : d1 (fun z => C.gam 0 z a b - C.gam 1 z a b) c y = d1 (fun z => ∑ q, ∑ p,
      C.gam 1 z a p * ((C.gam 1 z)⁻¹ - (C.gam 0 z)⁻¹) p q * C.gam 0 z q b) c y := by
    have h := hev.fderiv_eq (𝕜 := ℝ)
    unfold d1; rw [h]
  have hΔd := cc_Δ_diff C hB hσ hy
  have hP : ∀ q p, DifferentiableAt ℝ (fun z => C.gam 1 z a p *
      ((C.gam 1 z)⁻¹ - (C.gam 0 z)⁻¹) p q * C.gam 0 z q b) y :=
    fun q p => ((hG 1 a p).mul (hΔd p q)).mul (hG 0 q b)
  rw [e1, cc_d1_sum _ fun q _ => DifferentiableAt.fun_sum fun p _ => hP q p]
  unfold ccDd
  refine cc_abs_sum_le fun q => ?_
  rw [cc_d1_sum _ fun p _ => hP q p]
  refine cc_abs_sum_le fun p => ?_
  exact cc_d1_mul3_bound (hG 1 a p) (hΔd p q) (hG 0 q b) ((hJ 1).2.2.1 a p)
    ((hJ 1).2.2.2.2.1 a p) (hΔ0 p q) (fun c => (cc_abs_d1_le _ y c).trans (hΔ1 p q))
    ((hJ 0).2.2.1 q b) ((hJ 0).2.2.2.2.1 q b) c

include hΔ0 in
theorem cc_gam_diff_entry (a b : Fin n) :
    |C.gam 1 y a b - C.gam 0 y a b| ≤ n * (n * (ccBK K * u * ccBK K)) := by
  have hyΩ := C.Ωc_sub hy
  have hJ := fun j => cc_collar_jet C hB hyΩ j
  rw [abs_sub_comm, cc_gam_diff_eq C hB hσ hy a b hyΩ]
  exact cc_abs_sum_le fun q => cc_abs_sum_le fun p =>
    cc_abs_mul_le (cc_abs_mul_le ((hJ 1).2.2.1 a p) (hΔ0 p q)) ((hJ 0).2.2.1 q b)

/-- Bound for the Christoffel difference `Γ^{h₂} - Γ^h`. -/
def ccΓd (n : ℕ) (K : ℕ → ℝ) (u β1 : ℝ) : ℝ :=
  n * (u * (3 * ccBK K) + ccBK K * (3 * ccDd n K u)) +
    (n * (n * (ccBK K * u * ccBK K)) * (n * (ccBK K * β1)) + ccBK K * (n * (u * β1)))

include hΔ0 hΔ1 hdv in
theorem cc_Γdiff_entry (i j k : Fin n) :
    |christoffel (C.h m σ 1) y i j k - christoffel (C.h m σ 0) y i j k| ≤ ccΓd n K u β1 := by
  have hyΩ := C.Ωc_sub hy
  have hJ := fun j => cc_collar_jet C hB hyΩ j
  have hG : ∀ (j : Fin 2) a b, DifferentiableAt ℝ (fun z => C.gam j z a b) y :=
    fun j a b => ((hJ j).1 a b).differentiableAt (by norm_num)
  have hϱ : DifferentiableAt ℝ (C.vr m σ) y :=
    (cc_vr_contDiffAt C hB hσ hy).differentiableAt (by simp)
  rw [cc_h_conf' C m hσ 1, cc_h_conf' C m hσ 0,
    cc_christoffel_conf (cc_gam_posDef C 1 hyΩ).det_pos.ne' (cc_gam_posDef C 1 hyΩ).isHermitian
      (hG 1) hϱ,
    cc_christoffel_conf (cc_gam_posDef C 0 hyΩ).det_pos.ne' (cc_gam_posDef C 0 hyΩ).isHermitian
      (hG 0) hϱ]
  have eP : ∑ l, (C.gam 1 y)⁻¹ i l * d1 (C.vr m σ) l y - ∑ l, (C.gam 0 y)⁻¹ i l * d1 (C.vr m σ) l y =
      ∑ l, ((C.gam 1 y)⁻¹ - (C.gam 0 y)⁻¹) i l * d1 (C.vr m σ) l y := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.sub_apply]; ring
  have e : christoffel (C.gam 1) y i j k - (if i = k then d1 (C.vr m σ) j y else 0) -
      (if i = j then d1 (C.vr m σ) k y else 0) +
      C.gam 1 y j k * ∑ l, (C.gam 1 y)⁻¹ i l * d1 (C.vr m σ) l y -
      (christoffel (C.gam 0) y i j k - (if i = k then d1 (C.vr m σ) j y else 0) -
      (if i = j then d1 (C.vr m σ) k y else 0) +
      C.gam 0 y j k * ∑ l, (C.gam 0 y)⁻¹ i l * d1 (C.vr m σ) l y) =
      (christoffel (C.gam 1) y i j k - christoffel (C.gam 0) y i j k) +
      ((C.gam 1 y j k - C.gam 0 y j k) * ∑ l, (C.gam 1 y)⁻¹ i l * d1 (C.vr m σ) l y +
        C.gam 0 y j k * ∑ l, ((C.gam 1 y)⁻¹ - (C.gam 0 y)⁻¹) i l * d1 (C.vr m σ) l y) := by
    rw [← eP]; ring
  rw [e]
  have hΔ' : ∀ k l, |(C.gam 1 y)⁻¹ k l - (C.gam 0 y)⁻¹ k l| ≤ u := by
    intro k l; have := hΔ0 k l; rwa [Matrix.sub_apply] at this
  have t1 := cc_christoffel_diff_bound hΔ' (hJ 1).2.2.2.2.1 (hJ 0).2.2.2.1
    (cc_d1_gam_diff C hB hσ hy hΔ0 hΔ1) i j k
  have t2 := cc_abs_mul_le (cc_gam_diff_entry C hB hσ hy hΔ0 j k)
    (cc_abs_sum_le fun l => cc_abs_mul_le ((hJ 1).2.2.2.1 i l) (hdv l))
  have t3 := cc_abs_mul_le ((hJ 0).2.2.1 j k)
    (cc_abs_sum_le fun l => cc_abs_mul_le (hΔ0 i l) (hdv l))
  unfold ccΓd
  exact (abs_add_le _ _).trans (add_le_add t1 ((abs_add_le _ _).trans (add_le_add t2 t3)))

end ent

end D1
end LocalCalderon.Thm21.Geom
