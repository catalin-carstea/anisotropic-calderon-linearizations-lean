module

public import Proof.LocalCalderon.CollarD4Affine
import Proof.LocalCalderon.CollarD1Radius
import Proof.LocalCalderon.CollarD1Elem
import Mathlib

/-! # D4: uniform bounded geometry of the rescaled collar metric -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.D4Local
open LocalCalderon.Thm21 Set Metric Filter
open scoped ContDiff ENNReal Topology
variable {n : ℕ}

/-- Threshold on `m` making the scaled ball fit in the collar. -/
def m1 (K : ℕ → ℝ) : ℕ := ⌈(K 0 + 1) / cβ⌉₊ + 2

theorem two_le_m1 (K : ℕ → ℝ) : 2 ≤ m1 K := by unfold m1; omega

theorem t_le_of_mem_Y (C : Collar n) {y : E n} (hy : y ∈ C.Y) : C.t y ≤ 1 / 16 := by
  rw [C.Y_def] at hy
  have hψ := hy.2.2
  rw [abs_le] at hψ
  simp only [Collar.t]
  linarith [C.t₀_pos, C.t₀_small]

/-- The scale `b = √Λ_g β(y)` and its basic properties. -/
theorem scale_big (C : Collar n) {K : ℕ → ℝ} (hC : C.Bounded K) {m : ℕ} (hm : m1 K ≤ m)
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) {y : E n} (hy : y ∈ C.Y) :
    (K 0 + 1) * Real.sqrt (Lg n K) ≤ Real.sqrt (Lg n K) * C.β m s y := by
  have hK := K0_pos C hC
  have hm1 : 1 ≤ m := (two_le_m1 K).trans hm |>.trans' (by norm_num)
  have h1 := beta_ge C hm1 hs.1 hs.2 (t_le_of_mem_Y C hy)
  have h2 : K 0 + 1 ≤ (m : ℝ) * cβ := by
    have : (K 0 + 1) / cβ ≤ m := by
      have := Nat.le_ceil ((K 0 + 1) / cβ)
      have h3 : (⌈(K 0 + 1) / cβ⌉₊ : ℝ) ≤ m := by
        have : ⌈(K 0 + 1) / cβ⌉₊ ≤ m := by unfold m1 at hm; omega
        exact_mod_cast this
      linarith
    rwa [div_le_iff₀ cβ_pos] at this
  have h4 := Real.sqrt_nonneg (Lg n K)
  nlinarith


theorem beta_pos_Y (C : Collar n) {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    {y : E n} (hy : y ∈ C.Y) : 0 < C.β m s y := by
  have := beta_ge C hm hs.1 hs.2 (t_le_of_mem_Y C hy)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have := mul_pos hm' cβ_pos
  linarith

/-- Points of the scaled unit ball: in the collar band, with comparable `r` and `β`. -/
theorem scale_point (C : Collar n) {K : ℕ → ℝ} (hC : C.Bounded K) {m : ℕ} (hm : m1 K ≤ m)
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) {y : E n} (hy : y ∈ C.Y) {ξ : E n}
    (hξ : ξ ∈ Metric.ball (0 : E n) 1) :
    y + (Real.sqrt (Lg n K) * C.β m s y)⁻¹ • ξ ∈ (C.Ωc : Set (E n)) ∧
    C.t (y + (Real.sqrt (Lg n K) * C.β m s y)⁻¹ • ξ) < 1 / 16 ∧
    |C.t (y + (Real.sqrt (Lg n K) * C.β m s y)⁻¹ • ξ) - C.t y| ≤ (C.β m s y)⁻¹ ∧
    C.r m s (y + (Real.sqrt (Lg n K) * C.β m s y)⁻¹ • ξ) ≤ Real.exp 2 * C.r m s y ∧
    C.r m s y ≤ Real.exp 2 * C.r m s (y + (Real.sqrt (Lg n K) * C.β m s y)⁻¹ • ξ) ∧
    C.β m s (y + (Real.sqrt (Lg n K) * C.β m s y)⁻¹ • ξ) ≤ 2 * C.β m s y := by
  have hK := K0_pos C hC
  have hm2 : 2 ≤ m := (two_le_m1 K).trans hm
  have hΛ1 := one_le_Lg (n := n) hK
  have hΛ : 0 < Lg n K := by linarith
  have hsq : 0 < Real.sqrt (Lg n K) := Real.sqrt_pos.mpr hΛ
  have hβ := beta_pos_Y C (m := m) (by omega) hs hy
  set b := Real.sqrt (Lg n K) * C.β m s y with hb
  have hbpos : 0 < b := mul_pos hsq hβ
  have hbig := scale_big C hC hm hs hy
  have hR : (K 0)⁻¹ ≤ C.R := hC.2.2.2.2.2.2.2.2.2.2.1
  have hKR : 1 ≤ K 0 * C.R := by
    have := mul_le_mul_of_nonneg_left hR hK.le
    rwa [mul_inv_cancel₀ hK.ne'] at this
  set ρE := C.R / Real.sqrt (Lg n K) with hρE
  have hρE0 : 0 < ρE := div_pos C.R_pos hsq
  have hρ : Real.sqrt (Lg n K) * ρE < 2 * C.R := by
    rw [hρE, mul_div_cancel₀ _ hsq.ne']; linarith [C.R_pos]
  have hbρ : b⁻¹ ≤ ρE := by
    rw [inv_le_comm₀ hbpos hρE0, hρE, inv_div, div_le_iff₀ C.R_pos]
    have h1 := mul_le_mul_of_nonneg_right hbig C.R_pos.le
    have h2 : Real.sqrt (Lg n K) ≤ (K 0 + 1) * Real.sqrt (Lg n K) * C.R := by
      have : Real.sqrt (Lg n K) * 1 ≤ Real.sqrt (Lg n K) * (K 0 * C.R + C.R) := by
        apply mul_le_mul_of_nonneg_left _ hsq.le
        linarith [C.R_pos]
      nlinarith
    linarith
  have hxb : y + b⁻¹ • ξ ∈ Metric.ball y ρE := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_inv, Real.norm_of_nonneg hbpos.le]
    have : ‖ξ‖ < 1 := by simpa using hξ
    calc b⁻¹ * ‖ξ‖ < b⁻¹ * 1 := by gcongr
      _ ≤ ρE := by rw [mul_one]; exact hbρ
  have hball := euclid_ball_in_collar C hΛ (fun x hx v => g_upper C hC hx v) hy hρE0 hρ _ hxb
  have hdiff := t_diff_le C hC hy hρE0 hρ hxb
  have hdiff' : |C.t (y + b⁻¹ • ξ) - C.t y| ≤ (C.β m s y)⁻¹ := by
    refine hdiff.trans ?_
    rw [add_sub_cancel_left, norm_smul, norm_inv, Real.norm_of_nonneg hbpos.le]
    have : ‖ξ‖ < 1 := by simpa using hξ
    have h0 : b⁻¹ * ‖ξ‖ ≤ b⁻¹ := by nlinarith [inv_pos.mpr hbpos, norm_nonneg ξ]
    have h1 : Real.sqrt (Lg n K) * (b⁻¹ * ‖ξ‖) ≤ Real.sqrt (Lg n K) * b⁻¹ :=
      mul_le_mul_of_nonneg_left h0 hsq.le
    refine h1.trans (le_of_eq ?_)
    rw [hb, mul_inv, ← mul_assoc, mul_inv_cancel₀ hsq.ne', one_mul]
  have hrc := BG.r_comparable C hm2 hs.1 (x := y) (x' := y + b⁻¹ • ξ) hdiff'
  have hinv := BG.beta_mul_invBeta C m hs.1 y
  have hbc := BG.beta_comparable C m (by omega) hs.1 (x := y) (x' := y + b⁻¹ • ξ) (by
    refine hdiff'.trans ?_
    have hI : BG.invBeta s (C.t y) = m / C.β m s y := by
      field_simp; linarith
    rw [hI]
    have hm2' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    rw [inv_eq_one_div, div_le_div_iff₀ hβ (by norm_num)]
    nlinarith)
  exact ⟨hball.1, (abs_lt.mp hball.2.1).2, hdiff', hrc.1, hrc.2, hbc.2⟩


theorem norm_iteratedFDeriv_exp (i : ℕ) (u : ℝ) : ‖iteratedFDeriv ℝ i Real.exp u‖ = Real.exp u := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  have := congrFun (iteratedDeriv_exp_const_mul i (1 : ℝ)) u
  simp only [one_pow, one_mul] at this
  rw [this, abs_of_pos (Real.exp_pos _)]

theorem iteratedFDeriv_clm_eq_zero (L : E n →L[ℝ] ℝ) {i : ℕ} (hi : 2 ≤ i) (x : E n) :
    iteratedFDeriv ℝ i (fun z => L z) x = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
  have : fderiv ℝ (fun z => L z) = fun _ => L := by
    funext z; exact L.fderiv
  rw [iteratedFDeriv_succ_eq_comp_right]
  simp only [Function.comp_apply, this]
  have h0 : iteratedFDeriv ℝ (k + 1) (fun _ : E n => L) x = 0 :=
    congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := E n) (n := k + 1) (by omega) L) x
  rw [h0]; exact (continuousMultilinearCurryRightEquiv' ℝ (k + 1) (E n) ℝ).symm.map_zero

theorem vr_contDiffOn (C : Collar n) (m : ℕ) {s : ℝ} (hs : 0 < s) :
    ContDiffOn ℝ ∞ (C.vr m s) (C.Ωc : Set (E n)) := by
  rw [D1.vr_eq C m hs]
  exact (D1.contDiff_fprof m hs C.t₀).comp_contDiffOn C.ψ_smooth

/-- The logarithm of the conformal factor of the scaled metric. -/
def Phi (C : Collar n) (m : ℕ) (s : ℝ) (y : E n) (c : ℝ) (ξ : E n) : ℝ :=
  ((-2 : ℝ) • C.vr m s (y + c • ξ) + (-2 * C.ε * c) * ξ C.vert) +
    (2 * C.vr m s y + (-2 * (C.ε * y C.vert)))

theorem scaled_entry (C : Collar n) {m : ℕ} {s : ℝ} (hs : 0 < s) (y : E n) (b : ℝ) (ξ : E n)
    (i l : Fin n) :
    scaledMetric (C.h m s 0) y (C.r m s y) b ξ i l =
      Real.exp (Phi C m s y b⁻¹ ξ) * C.gm 0 (y + b⁻¹ • ξ) i l := by
  have hry := BG.Collar_r_pos C (m := m) hs y
  have hrx := BG.Collar_r_pos C (m := m) hs (y + b⁻¹ • ξ)
  have e1 : Real.exp (2 * C.vr m s y) = C.r m s y ^ 2 := by
    have := Real.log_pow (C.r m s y) 2
    push_cast at this
    unfold Collar.vr; rw [← this, Real.exp_log (pow_pos hry 2)]
  have e2 : Real.exp (2 * C.vr m s (y + b⁻¹ • ξ)) = C.r m s (y + b⁻¹ • ξ) ^ 2 := by
    have := Real.log_pow (C.r m s (y + b⁻¹ • ξ)) 2
    push_cast at this
    unfold Collar.vr; rw [← this, Real.exp_log (pow_pos hrx 2)]
  have e3 : Phi C m s y b⁻¹ ξ = (2 * C.vr m s y + (-(2 * C.vr m s (y + b⁻¹ • ξ)))) +
      (-2 * (C.ε * (y + b⁻¹ • ξ) C.vert)) := by
    simp only [Phi, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
    ring
  rw [e3, Real.exp_add, Real.exp_add, Real.exp_neg, e1, e2]
  simp only [scaledMetric, Collar.h, Collar.gam, Matrix.smul_apply, smul_eq_mul]
  field_simp


theorem proj_contDiff (i : Fin n) : ContDiff ℝ ∞ (fun ξ : E n => ξ i) :=
  (EuclideanSpace.proj i : E n →L[ℝ] ℝ).contDiff

theorem phi_contDiffOn (C : Collar n) (m : ℕ) {s : ℝ} (hs : 0 < s) (y : E n) (c : ℝ) :
    ContDiffOn ℝ ∞ (Phi C m s y c) {ξ | y + c • ξ ∈ (C.Ωc : Set (E n))} := by
  have h1 : ContDiffOn ℝ ∞ (fun ξ => C.vr m s (y + c • ξ))
      {ξ | y + c • ξ ∈ (C.Ωc : Set (E n))} :=
    (vr_contDiffOn C m hs).comp (contDiffOn_const.add (contDiffOn_id.const_smul c))
      (fun ξ hξ => hξ)
  have h2 : ContDiffOn ℝ ∞ (fun ξ : E n => (-2 * C.ε * c) * ξ C.vert)
      {ξ | y + c • ξ ∈ (C.Ωc : Set (E n))} :=
    (contDiffOn_const.mul (proj_contDiff C.vert).contDiffOn)
  exact ((h1.const_smul (-2 : ℝ)).add h2).add contDiffOn_const

/-- Jets of the phase of the scaled metric. -/
theorem phi_jet_bound (C : Collar n) {K : ℕ → ℝ} (hC : C.Bounded K) {m : ℕ} (hm : m1 K ≤ m)
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) {y : E n} (hy : y ∈ C.Y) {ξ : E n}
    (hξ : ξ ∈ Metric.ball (0 : E n) 1) {i : ℕ} (hi : 1 ≤ i) {CC : ℝ}
    (hCC : ∀ x ∈ (C.Ωc : Set (E n)), C.t x ≤ 1 / 16 →
      ‖iteratedFDeriv ℝ i (C.vr m s) x‖ ≤ CC * C.β m s x ^ i) :
    ‖iteratedFDeriv ℝ i (Phi C m s y (Real.sqrt (Lg n K) * C.β m s y)⁻¹) ξ‖ ≤
      2 * 2 ^ i * |CC| + 2 * K 0 := by
  obtain ⟨hxΩ, htx, -, -, -, hβx⟩ := scale_point C hC hm hs hy hξ
  have hK := K0_pos C hC
  have hΛ1 := one_le_Lg (n := n) hK
  have hsq1 : 1 ≤ Real.sqrt (Lg n K) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hΛ1
  have hβ := beta_pos_Y C (m := m) (by have := two_le_m1 K; omega) hs hy
  have hbig := scale_big C hC hm hs hy
  set b := Real.sqrt (Lg n K) * C.β m s y with hb
  have hb1 : 1 ≤ b := by nlinarith
  have hbpos : 0 < b := by linarith
  set c := b⁻¹ with hc
  have hc0 : 0 ≤ c := inv_nonneg.mpr hbpos.le
  have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ hb1
  have hT : IsOpen {ξ : E n | y + c • ξ ∈ (C.Ωc : Set (E n))} :=
    C.Ωc.isOpen.preimage (by fun_prop)
  have hvr : ContDiffOn ℝ ∞ (fun ξ => C.vr m s (y + c • ξ))
      {ξ | y + c • ξ ∈ (C.Ωc : Set (E n))} :=
    (vr_contDiffOn C m hs.1).comp (contDiffOn_const.add (contDiffOn_id.const_smul c))
      (fun ξ hξ => hξ)
  have hvr' : ContDiffAt ℝ i (fun ξ => C.vr m s (y + c • ξ)) ξ :=
    ((hvr.contDiffAt (hT.mem_nhds hxΩ)).of_le (by exact_mod_cast le_top))
  have hlin : ContDiffAt ℝ i (fun ξ : E n => (-2 * C.ε * c) * ξ C.vert) ξ :=
    ((contDiff_const.mul (proj_contDiff C.vert)).of_le (by exact_mod_cast le_top)).contDiffAt
  have hP : iteratedFDeriv ℝ i (Phi C m s y c) ξ =
      iteratedFDeriv ℝ i (fun ξ => (-2 : ℝ) • C.vr m s (y + c • ξ) +
        (-2 * C.ε * c) * ξ C.vert) ξ :=
    iteratedFDeriv_add_const_apply hi (f := fun ξ => (-2 : ℝ) • C.vr m s (y + c • ξ) +
        (-2 * C.ε * c) * ξ C.vert) _
  rw [hP]
  have hsum : iteratedFDeriv ℝ i (fun ξ => (-2 : ℝ) • C.vr m s (y + c • ξ) +
        (-2 * C.ε * c) * ξ C.vert) ξ =
      iteratedFDeriv ℝ i (fun ξ => (-2 : ℝ) • C.vr m s (y + c • ξ)) ξ +
        iteratedFDeriv ℝ i (fun ξ : E n => (-2 * C.ε * c) * ξ C.vert) ξ :=
    iteratedFDeriv_add_apply (hvr'.const_smul (-2 : ℝ)) hlin
  rw [hsum]
  refine (norm_add_le _ _).trans ?_
  have hA : ‖iteratedFDeriv ℝ i (fun ξ => (-2 : ℝ) • C.vr m s (y + c • ξ)) ξ‖ ≤
      2 * 2 ^ i * |CC| := by
    rw [iteratedFDeriv_const_smul_apply' hvr', norm_smul]
    have h1 := norm_iteratedFDeriv_affine_le C.Ωc.isOpen i ((vr_contDiffOn C m hs.1).of_le (by exact_mod_cast (le_top : (i : ℕ∞) ≤ ⊤))) y hc0 hxΩ
    have h2 := hCC _ hxΩ htx.le
    have hβx0 : 0 ≤ C.β m s (y + c • ξ) := by
      have := beta_ge C (m := m) (by have := two_le_m1 K; omega) hs.1 hs.2 htx.le
      have : 0 < (m : ℝ) * cβ := mul_pos (by exact_mod_cast (by have := two_le_m1 K; omega)) cβ_pos
      linarith
    have h3 : c * C.β m s (y + c • ξ) ≤ 2 := by
      calc c * C.β m s (y + c • ξ) ≤ c * (2 * C.β m s y) := by gcongr
        _ = 2 * (Real.sqrt (Lg n K))⁻¹ := by
              rw [hc, hb, mul_inv]; field_simp
        _ ≤ 2 * 1 := by
              gcongr; exact inv_le_one_of_one_le₀ hsq1
        _ = 2 := by ring
    have h4 : ‖iteratedFDeriv ℝ i (C.vr m s) (y + c • ξ)‖ * c ^ i ≤ |CC| * 2 ^ i := by
      calc ‖iteratedFDeriv ℝ i (C.vr m s) (y + c • ξ)‖ * c ^ i
          ≤ (CC * C.β m s (y + c • ξ) ^ i) * c ^ i := by gcongr
        _ = CC * (c * C.β m s (y + c • ξ)) ^ i := by rw [mul_pow]; ring
        _ ≤ |CC| * 2 ^ i := by
            calc CC * (c * C.β m s (y + c • ξ)) ^ i ≤ |CC| * (c * C.β m s (y + c • ξ)) ^ i :=
                  mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
              _ ≤ |CC| * 2 ^ i := by gcongr
    calc ‖(-2 : ℝ)‖ * ‖iteratedFDeriv ℝ i (fun ξ => C.vr m s (y + c • ξ)) ξ‖
        ≤ 2 * (c ^ i * ‖iteratedFDeriv ℝ i (C.vr m s) (y + c • ξ)‖) := by
          rw [Real.norm_of_nonpos (by norm_num)]; gcongr; norm_num
      _ ≤ 2 * (|CC| * 2 ^ i) := by nlinarith [h4]
      _ = 2 * 2 ^ i * |CC| := by ring
  have hB : ‖iteratedFDeriv ℝ i (fun ξ : E n => (-2 * C.ε * c) * ξ C.vert) ξ‖ ≤ 2 * K 0 := by
    let L : E n →L[ℝ] ℝ := (-2 * C.ε * c) • (EuclideanSpace.proj C.vert : E n →L[ℝ] ℝ)
    have hL : (fun ξ : E n => (-2 * C.ε * c) * ξ C.vert) = fun z => L z := by
      funext z; simp [L]
    rw [hL]
    rcases Nat.lt_or_ge i 2 with h | h
    · have : i = 1 := by omega
      subst this
      rw [norm_iteratedFDeriv_one]
      have : fderiv ℝ (fun z => L z) ξ = L := L.fderiv
      rw [this]
      show ‖(-2 * C.ε * c) • (EuclideanSpace.proj C.vert : E n →L[ℝ] ℝ)‖ ≤ 2 * K 0
      refine (norm_smul_le (-2 * C.ε * c) (EuclideanSpace.proj C.vert : E n →L[ℝ] ℝ)).trans ?_
      have hp : ‖(EuclideanSpace.proj C.vert : E n →L[ℝ] ℝ)‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => ?_)
        simpa using PiLp.norm_apply_le v C.vert
      have hε := hC.2.2.2.2.2.2.1
      calc ‖(-2 * C.ε * c)‖ * ‖(EuclideanSpace.proj C.vert : E n →L[ℝ] ℝ)‖
          ≤ ‖(-2 * C.ε * c)‖ * 1 := by gcongr
        _ = 2 * C.ε * c := by
            rw [mul_one, Real.norm_eq_abs, abs_of_nonpos (by nlinarith [C.ε_pos])]; ring
        _ ≤ 2 * K 0 := by nlinarith [C.ε_pos]
    · rw [iteratedFDeriv_clm_eq_zero L h]; simp; linarith
  linarith


theorem phi_eq (C : Collar n) (m : ℕ) (s : ℝ) (y : E n) (c : ℝ) (ξ : E n) :
    Phi C m s y c ξ = 2 * C.vr m s y - 2 * C.vr m s (y + c • ξ) +
      (-2 * (C.ε * (y + c • ξ) C.vert)) := by
  simp only [Phi, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
  ring

theorem exp_phi_le (C : Collar n) {K : ℕ → ℝ} (hC : C.Bounded K) {m : ℕ} (hm : m1 K ≤ m)
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) {y : E n} (hy : y ∈ C.Y) {ξ : E n}
    (hξ : ξ ∈ Metric.ball (0 : E n) 1) :
    Real.exp (Phi C m s y (Real.sqrt (Lg n K) * C.β m s y)⁻¹ ξ) ≤
      Real.exp (4 + 2 * K 0 ^ 2) := by
  obtain ⟨hxΩ, htx, -, -, hry, -⟩ := scale_point C hC hm hs hy hξ
  have hK := K0_pos C hC
  rw [phi_eq]
  apply Real.exp_le_exp.mpr
  set x := y + (Real.sqrt (Lg n K) * C.β m s y)⁻¹ • ξ with hx
  have h1 : C.vr m s y ≤ 2 + C.vr m s x := by
    have hrx := BG.Collar_r_pos C (m := m) hs.1 x
    have hrypos := BG.Collar_r_pos C (m := m) hs.1 y
    unfold Collar.vr
    have := Real.log_le_log hrypos hry
    rw [Real.log_mul (Real.exp_pos _).ne' hrx.ne', Real.log_exp] at this
    exact this
  have hxv : |x C.vert| ≤ K 0 :=
    Construct.abs_apply_le_of_mem_ball (hC.2.2.2.2.2.1 (C.Ωc_sub hxΩ)) C.vert
  have hε := hC.2.2.2.2.2.2.1
  have h2 : -(C.ε * x C.vert) ≤ K 0 ^ 2 := by
    have : |C.ε * x C.vert| ≤ K 0 ^ 2 := by
      rw [abs_mul, abs_of_pos C.ε_pos, pow_two]
      exact mul_le_mul hε hxv (abs_nonneg _) hK.le
    linarith [neg_abs_le (C.ε * x C.vert)]
  linarith


theorem scale_ball_sub (C : Collar n) {K : ℕ → ℝ} (hC : C.Bounded K) {m : ℕ} (hm : m1 K ≤ m)
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) {y : E n} (hy : y ∈ C.Y) :
    Metric.ball (0 : E n) 1 ⊆
      {ξ | y + (Real.sqrt (Lg n K) * C.β m s y)⁻¹ • ξ ∈ (C.Ωc : Set (E n))} :=
  fun ξ hξ => (scale_point C hC hm hs hy hξ).1

theorem scale_c_le_one (C : Collar n) {K : ℕ → ℝ} (hC : C.Bounded K) {m : ℕ} (hm : m1 K ≤ m)
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) {y : E n} (hy : y ∈ C.Y) :
    1 ≤ Real.sqrt (Lg n K) * C.β m s y := by
  have hK := K0_pos C hC
  have hΛ1 := one_le_Lg (n := n) hK
  have hsq1 : 1 ≤ Real.sqrt (Lg n K) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hΛ1
  have hbig := scale_big C hC hm hs hy
  nlinarith

/-- Uniform bounds on every jet of the entries of the scaled metric on the unit ball. -/
theorem entry_jet_exists (K : ℕ → ℝ) (j : ℕ) :
    ∃ B : ℝ, ∀ (C : Collar n), C.Bounded K → ∀ m : ℕ, m1 K ≤ m → ∀ s ∈ Ioc (0 : ℝ) 1,
      ∀ y ∈ C.Y, ∀ ξ ∈ Metric.ball (0 : E n) 1, ∀ i l : Fin n,
        ‖iteratedFDeriv ℝ j (fun ξ => scaledMetric (C.h m s 0) y (C.r m s y)
          (Real.sqrt (Lg n K) * C.β m s y) ξ i l) ξ‖ ≤ B := by
  have hJ : ∀ i : ℕ, ∃ CC : ℝ, 1 ≤ i → ∀ m : ℕ, 2 ≤ m → ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n,
      C.Bounded K → ∀ x ∈ (C.Ωc : Set (E n)), C.t x ≤ 1 / 16 →
        ‖iteratedFDeriv ℝ i (C.vr m s) x‖ ≤ CC * C.β m s x ^ i := by
    intro i
    by_cases hi : 1 ≤ i
    · obtain ⟨CC, h⟩ := D1.jet_bound (n := n) K i hi
      exact ⟨CC, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose CC hCC using hJ
  set eM := Real.exp (4 + 2 * K 0 ^ 2) with heM
  set D : ℝ := 1 + ∑ i ∈ Finset.range (j + 1), (2 * 2 ^ i * |CC i| + 2 * K 0) with hD
  refine ⟨∑ q ∈ Finset.range (j + 1),
    (j.choose q : ℝ) * ((q.factorial : ℝ) * eM * D ^ q) * |K (j - q)|, ?_⟩
  intro C hC m hm s hs y hy ξ hξ i l
  have hK := K0_pos C hC
  have hm2 : 2 ≤ m := (two_le_m1 K).trans hm
  have hsum0 : 0 ≤ ∑ i ∈ Finset.range (j + 1), (2 * 2 ^ i * |CC i| + 2 * K 0) :=
    Finset.sum_nonneg fun i _ => by positivity
  have hD1 : 1 ≤ D := by rw [hD]; linarith
  have hDi : ∀ i ∈ Finset.range (j + 1), 2 * 2 ^ i * |CC i| + 2 * K 0 ≤ D := by
    intro i hi
    have := Finset.single_le_sum (f := fun i => 2 * 2 ^ i * |CC i| + 2 * K 0)
      (fun i _ => by positivity) hi
    rw [hD]; linarith
  set b := Real.sqrt (Lg n K) * C.β m s y with hb
  have hb1 := scale_c_le_one C hC hm hs hy
  have hbpos : 0 < b := by linarith
  set c := b⁻¹ with hc
  have hc0 : 0 ≤ c := inv_nonneg.mpr hbpos.le
  have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ hb1
  have hfun : (fun ξ => scaledMetric (C.h m s 0) y (C.r m s y) b ξ i l) =
      fun ξ => Real.exp (Phi C m s y c ξ) * C.gm 0 (y + c • ξ) i l :=
    funext fun ξ => scaled_entry C hs.1 y b ξ i l
  rw [hfun, ← iteratedFDerivWithin_of_isOpen j isOpen_ball hξ]
  have hsub : Metric.ball (0 : E n) 1 ⊆ {ξ | y + c • ξ ∈ (C.Ωc : Set (E n))} :=
    scale_ball_sub C hC hm hs hy
  have hPhi : ContDiffOn ℝ ∞ (Phi C m s y c) (Metric.ball (0 : E n) 1) :=
    (phi_contDiffOn C m hs.1 y c).mono hsub
  have hE : ContDiffOn ℝ ∞ (fun ξ => Real.exp (Phi C m s y c ξ)) (Metric.ball (0 : E n) 1) :=
    Real.contDiff_exp.comp_contDiffOn hPhi
  have hG : ContDiffOn ℝ ∞ (fun ξ => C.gm 0 (y + c • ξ) i l) (Metric.ball (0 : E n) 1) :=
    (C.gm_smooth 0 i l).comp (contDiffOn_const.add (contDiffOn_id.const_smul c))
      (fun ξ hξ => C.Ωc_sub (hsub hξ))
  refine (norm_iteratedFDerivWithin_mul_le hE hG isOpen_ball.uniqueDiffOn hξ
    (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))).trans ?_
  refine Finset.sum_le_sum fun q hq => ?_
  have hqj : q ≤ j := by simpa [Nat.lt_succ_iff] using hq
  have hjq : j - q ∈ Finset.range (j + 1) := Finset.mem_range.mpr (by omega)
  have hEb : ‖iteratedFDerivWithin ℝ q (fun ξ => Real.exp (Phi C m s y c ξ))
      (Metric.ball (0 : E n) 1) ξ‖ ≤ (q.factorial : ℝ) * eM * D ^ q := by
    have hcomp := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (g := Real.exp) (f := Phi C m s y c)
      (n := q) (s := Metric.ball (0 : E n) 1) (t := Set.univ) (x := ξ) (N := ∞)
      Real.contDiff_exp.contDiffOn hPhi (by exact_mod_cast (le_top : (q : ℕ∞) ≤ ⊤))
      uniqueDiffOn_univ isOpen_ball.uniqueDiffOn (fun _ _ => Set.mem_univ _) hξ (C := eM) (D := D)
      (fun i _ => by
        rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_exp]
        exact exp_phi_le C hC hm hs hy hξ)
      (fun i hi1 hiq => by
        rw [iteratedFDerivWithin_of_isOpen i isOpen_ball hξ]
        have h1 := phi_jet_bound C hC hm hs hy hξ hi1 (hCC i hi1 m hm2 s hs C hC)
        have h2 : 2 * 2 ^ i * |CC i| + 2 * K 0 ≤ D :=
          hDi i (Finset.mem_range.mpr (by omega))
        exact h1.trans (h2.trans (le_self_pow₀ hD1 (by omega))))
    exact hcomp
  have hGb : ‖iteratedFDerivWithin ℝ (j - q) (fun ξ => C.gm 0 (y + c • ξ) i l)
      (Metric.ball (0 : E n) 1) ξ‖ ≤ |K (j - q)| := by
    rw [iteratedFDerivWithin_of_isOpen (j - q) isOpen_ball hξ]
    have h1 := norm_iteratedFDeriv_affine_le C.Ω.isOpen (j - q) ((C.gm_smooth 0 i l).of_le (natCast_le_infty (j - q))) y hc0
      (C.Ωc_sub (hsub hξ))
    have h2 := hC.1 (j - q) 0 i l _ (C.Ωc_sub (hsub hξ))
    refine h1.trans ?_
    calc c ^ (j - q) * ‖iteratedFDeriv ℝ (j - q) (fun z => C.gm 0 z i l) (y + c • ξ)‖
        ≤ 1 * K (j - q) := by
          apply mul_le_mul (pow_le_one₀ hc0 hc1) h2 (norm_nonneg _) zero_le_one
      _ ≤ |K (j - q)| := by rw [one_mul]; exact le_abs_self _
  calc (j.choose q : ℝ) * ‖iteratedFDerivWithin ℝ q (fun ξ => Real.exp (Phi C m s y c ξ))
        (Metric.ball (0 : E n) 1) ξ‖ * ‖iteratedFDerivWithin ℝ (j - q)
          (fun ξ => C.gm 0 (y + c • ξ) i l) (Metric.ball (0 : E n) 1) ξ‖
      ≤ (j.choose q : ℝ) * ((q.factorial : ℝ) * eM * D ^ q) * |K (j - q)| := by
        gcongr


/-- The uniform bounded-geometry hypotheses of the scaled collar metric on the unit ball. -/
structure ScaledGeom (C : Collar n) (m : ℕ) (s : ℝ) (y : E n) (Λ : ℝ) (B : ℕ → ℝ) (b : ℝ) :
    Prop where
  a_pos : 0 < C.r m s y
  b_pos : 0 < b
  sub : Metric.ball (0 : E n) 1 ⊆ {ξ | y + b⁻¹ • ξ ∈ (C.Ωc : Set (E n))}
  cont : ∀ i l, ContinuousOn (fun ξ => scaledMetric (C.h m s 0) y (C.r m s y) b ξ i l)
    {ξ | y + b⁻¹ • ξ ∈ (C.Ωc : Set (E n))}
  smooth : ∀ i l, ContDiffOn ℝ ∞ (fun ξ => scaledMetric (C.h m s 0) y (C.r m s y) b ξ i l)
    (Metric.ball (0 : E n) 1)
  symm : ∀ ξ ∈ Metric.ball (0 : E n) 1, (scaledMetric (C.h m s 0) y (C.r m s y) b ξ).IsSymm
  ell : ∀ ξ ∈ Metric.ball (0 : E n) 1, ∀ v : E n,
    Λ⁻¹ * ‖v‖ ^ 2 ≤ gIn (scaledMetric (C.h m s 0) y (C.r m s y) b) ξ v v ∧
      gIn (scaledMetric (C.h m s 0) y (C.r m s y) b) ξ v v ≤ Λ * ‖v‖ ^ 2
  jets : ∀ j i l, ∀ ξ ∈ Metric.ball (0 : E n) 1,
    ‖iteratedFDeriv ℝ j (fun ξ => scaledMetric (C.h m s 0) y (C.r m s y) b ξ i l) ξ‖ ≤ B j

theorem entry_contDiffOn (C : Collar n) {m : ℕ} {s : ℝ} (hs : 0 < s) (y : E n) (b : ℝ) (i l : Fin n) :
    ContDiffOn ℝ ∞ (fun ξ => scaledMetric (C.h m s 0) y (C.r m s y) b ξ i l)
      {ξ | y + b⁻¹ • ξ ∈ (C.Ωc : Set (E n))} := by
  have hfun : (fun ξ => scaledMetric (C.h m s 0) y (C.r m s y) b ξ i l) =
      fun ξ => Real.exp (Phi C m s y b⁻¹ ξ) * C.gm 0 (y + b⁻¹ • ξ) i l :=
    funext fun ξ => scaled_entry C hs y b ξ i l
  rw [hfun]
  exact (Real.contDiff_exp.comp_contDiffOn (phi_contDiffOn C m hs y b⁻¹)).mul
    ((C.gm_smooth 0 i l).comp (contDiffOn_const.add (contDiffOn_id.const_smul b⁻¹))
      (fun ξ hξ => C.Ωc_sub hξ))

theorem scaled_metric_eq (C : Collar n) (m : ℕ) (s : ℝ) (y : E n) (b : ℝ) (ξ : E n) :
    scaledMetric (C.h m s 0) y (C.r m s y) b ξ =
      (C.r m s y / C.r m s (y + b⁻¹ • ξ)) ^ 2 • C.g (y + b⁻¹ • ξ) := by
  simp only [scaledMetric, Collar.h, Collar.g, smul_smul, div_eq_mul_inv, mul_pow, inv_pow]

theorem scaled_geom (K : ℕ → ℝ) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∃ B : ℕ → ℝ, ∀ C : Collar n, C.Bounded K → ∀ m : ℕ, m1 K ≤ m →
      ∀ s ∈ Ioc (0 : ℝ) 1, ∀ y ∈ C.Y,
        ScaledGeom C m s y Λ B (Real.sqrt (Lg n K) * C.β m s y) := by
  choose B hB using fun j => entry_jet_exists (n := n) K j
  let ag : ℝ := (K 0)⁻¹ * Real.exp (-2 * K 0 ^ 2)
  refine ⟨Real.exp 4 * (|Lg n K| + |ag⁻¹| + 1), by positivity, B, ?_⟩
  intro C hC m hm s hs y hy
  have hK := K0_pos C hC
  have hb1 := scale_c_le_one C hC hm hs hy
  have hsub := scale_ball_sub C hC hm hs hy
  set b := Real.sqrt (Lg n K) * C.β m s y with hb
  have hbpos : 0 < b := by linarith
  refine ⟨BG.Collar_r_pos C (m := m) hs.1 y, hbpos, hsub, fun i l =>
    (entry_contDiffOn C hs.1 y b i l).continuousOn, fun i l =>
    (entry_contDiffOn C hs.1 y b i l).mono hsub, ?_, ?_, ?_⟩
  · intro ξ hξ
    have hxΩ := C.Ωc_sub (hsub hξ)
    have hg : (C.gm 0 (y + b⁻¹ • ξ)).IsSymm := (C.gm_posDef 0 _ hxΩ).isHermitian
    simp only [scaledMetric, Collar.h, Collar.gam]
    exact ((hg.smul _).smul _).smul _
  · intro ξ hξ v
    obtain ⟨hxΩ', -, -, hrx, hry, -⟩ := scale_point C hC hm hs hy hξ
    have hxΩ := C.Ωc_sub hxΩ'
    have hrxpos := BG.Collar_r_pos C (m := m) hs.1 (y + b⁻¹ • ξ)
    have hrypos := BG.Collar_r_pos C (m := m) hs.1 y
    obtain ⟨hlo, hup⟩ := collar_metric_elliptic K hK C hC hxΩ v
    have hup' := g_upper C hC hxΩ v
    simp only [← hb] at hrx hry hxΩ' hxΩ hlo hup hup'
    have hk : scaledMetric (C.h m s 0) y (C.r m s y) b =
        fun ξ => (C.r m s y / C.r m s (y + b⁻¹ • ξ)) ^ 2 • C.g (y + b⁻¹ • ξ) :=
      funext fun ξ => scaled_metric_eq C m s y b ξ
    rw [hk, BG.gIn_smul_field]
    set q := (C.r m s y / C.r m s (y + b⁻¹ • ξ)) ^ 2 with hq
    have hq1 : q ≤ Real.exp 4 := by
      have : C.r m s y / C.r m s (y + b⁻¹ • ξ) ≤ Real.exp 2 := by
        rw [div_le_iff₀ hrxpos]; exact hry
      calc q ≤ (Real.exp 2) ^ 2 := by
            rw [hq]; gcongr
        _ = Real.exp 4 := by rw [← Real.exp_natCast_mul]; norm_num
    have hq2 : Real.exp (-4) ≤ q := by
      have : Real.exp (-2) ≤ C.r m s y / C.r m s (y + b⁻¹ • ξ) := by
        rw [le_div_iff₀ hrxpos]
        calc Real.exp (-2) * C.r m s (y + b⁻¹ • ξ) ≤ Real.exp (-2) * (Real.exp 2 * C.r m s y) := by
              gcongr
          _ = C.r m s y := by
              rw [← mul_assoc, ← Real.exp_add]; simp
      calc Real.exp (-4) = (Real.exp (-2)) ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
        _ ≤ q := by rw [hq]; gcongr
    have hgpos : 0 ≤ gIn C.g (y + b⁻¹ • ξ) v v :=
      (mul_nonneg (by positivity) (sq_nonneg _)).trans hlo
    have hag : 0 < ag := by positivity
    have hagi : ag⁻¹ ≤ |ag⁻¹| := le_abs_self _
    have hLg : Lg n K ≤ |Lg n K| := le_abs_self _
    constructor
    · -- lower bound
      have h1 : (Real.exp 4 * (|Lg n K| + |ag⁻¹| + 1))⁻¹ ≤ Real.exp (-4) * ag := by
        rw [mul_inv, ← Real.exp_neg]
        have : (|Lg n K| + |ag⁻¹| + 1)⁻¹ ≤ ag := by
          calc (|Lg n K| + |ag⁻¹| + 1)⁻¹ ≤ (ag⁻¹)⁻¹ := by
                apply inv_anti₀ (inv_pos.mpr hag)
                have := abs_nonneg (Lg n K); linarith
            _ = ag := inv_inv ag
        have h2 : Real.exp (-4) * (|Lg n K| + |ag⁻¹| + 1)⁻¹ ≤ Real.exp (-4) * ag := by
          gcongr
        simpa using h2
      calc (Real.exp 4 * (|Lg n K| + |ag⁻¹| + 1))⁻¹ * ‖v‖ ^ 2 ≤ (Real.exp (-4) * ag) * ‖v‖ ^ 2 := by
            gcongr
        _ ≤ q * (ag * ‖v‖ ^ 2) := by nlinarith [mul_nonneg hag.le (sq_nonneg ‖v‖)]
        _ ≤ q * gIn C.g (y + b⁻¹ • ξ) v v := by gcongr
    · calc q * gIn C.g (y + b⁻¹ • ξ) v v ≤ Real.exp 4 * (Lg n K * ‖v‖ ^ 2) := by
            apply mul_le_mul hq1 hup' hgpos (Real.exp_pos _).le
        _ ≤ Real.exp 4 * ((|Lg n K| + |ag⁻¹| + 1) * ‖v‖ ^ 2) := by
            gcongr
            nlinarith [abs_nonneg (Lg n K), abs_nonneg (ag⁻¹)]
        _ = _ := by ring
  · intro j i l ξ hξ
    exact hB j C hC m hm s hs y hy ξ hξ i l

end LocalCalderon.Thm21.Geom.D4Local
