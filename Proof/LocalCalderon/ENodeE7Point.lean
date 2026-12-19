module

public import Proof.LocalCalderon.ENodeE7Test
import Proof.LocalCalderon.Thm21LeavesPoly
import Mathlib

/-! # E7: point evaluation by bumps with vanishing moments -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.E7
open Set Filter Topology Metric MeasureTheory
open scoped ContDiff

variable {n : ℕ}

/-- A smooth bump in the unit ball reproducing polynomials of degree `≤ N` at `0`. -/
structure GoodBump (N : ℕ) (η : E n → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ η
  supp : tsupport η ⊆ ball 0 1
  poly : ∀ P : MvPolynomial (Fin n) ℝ, P.totalDegree ≤ N →
    ∫ x, η x * MvPolynomial.eval (fun i => x i) P = MvPolynomial.eval 0 P

theorem exists_goodBump (N : ℕ) : ∃ η : E n → ℝ, GoodBump N η := by
  obtain ⟨η, h1, h2, h3⟩ := polynomial_test (n := n) N
  exact ⟨η, h1, h2, h3⟩

namespace GoodBump
variable {N : ℕ} {η : E n → ℝ}

theorem hasCompactSupport (hη : GoodBump N η) : HasCompactSupport η :=
  (isCompact_closedBall (0 : E n) 1).of_isClosed_subset (isClosed_tsupport η)
    (hη.supp.trans ball_subset_closedBall)

theorem integrable_mul (hη : GoodBump N η) {f : E n → ℂ} (hf : ContinuousOn f (ball 0 1)) :
    Integrable (fun u => (η u : ℂ) * f u) := by
  have hc : Continuous (fun u => (η u : ℂ) * f u) := by
    refine ContinuousOn.continuous_of_tsupport_subset (s := ball (0 : E n) 1) ?_ isOpen_ball ?_
    · exact ((Complex.continuous_ofReal.comp hη.smooth.continuous).continuousOn).mul hf
    · refine (tsupport_mul_subset_left).trans ?_
      have : tsupport (fun u => (η u : ℂ)) = tsupport η := by simp [tsupport, Function.support]
      rw [this]; exact hη.supp
  have hs : HasCompactSupport (fun u => (η u : ℂ) * f u) := by
    have : HasCompactSupport (fun u => (η u : ℂ)) :=
      hη.hasCompactSupport.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero
    exact this.mul_right
  exact hc.integrable_of_hasCompactSupport hs

theorem totalDegree_prod_X (k : ℕ) (q : Fin k → Fin n) :
    (∏ j, (MvPolynomial.X (q j) : MvPolynomial (Fin n) ℝ)).totalDegree ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 := MvPolynomial.totalDegree_X (R := ℝ) (q 0)
    have h2 := ih (fun j => q j.succ)
    omega

theorem cmm_expand {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k => E n) F) (u : E n) :
    M (fun _ => u) = ∑ q : Fin k → Fin n, (∏ j, u (q j)) • M (fun j => axis (q j)) := by
  classical
  conv_lhs => rw [show (fun _ : Fin k => u) = fun _ => ∑ i, u i • (axis i : E n) from
    funext fun _ => axis_expand u]
  rw [M.map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [M.map_smul_univ]

theorem integral_one (hη : GoodBump N η) : ∫ u, η u = 1 := by
  have := hη.poly 1 (by simp)
  simpa using this

theorem moment (hη : GoodBump N η) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k => E n) ℂ) :
    ∫ u, (η u : ℂ) * M (fun _ => u) = 0 := by
  classical
  have hexp : (fun u => (η u : ℂ) * M (fun _ => u)) = fun u =>
      ∑ q : Fin k → Fin n, ((η u * ∏ j, u (q j) : ℝ) : ℂ) * M (fun j => axis (q j)) := by
    funext u
    rw [cmm_expand M u, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Complex.real_smul]; push_cast; ring
  rw [hexp]
  have hint : ∀ q : Fin k → Fin n, Integrable
      (fun u => ((η u * ∏ j, u (q j) : ℝ) : ℂ) * M (fun j => axis (q j))) := by
    intro q
    have := hη.integrable_mul (f := fun u => ((∏ j, u (q j) : ℝ) : ℂ) * M (fun j => axis (q j)))
      (Continuous.continuousOn (by fun_prop))
    refine this.congr (Eventually.of_forall fun u => ?_)
    simp only; push_cast; ring
  rw [integral_finsetSum _ fun q _ => hint q]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [integral_mul_const, integral_complex_ofReal]
  have hP := hη.poly (∏ j, MvPolynomial.X (q j)) ((totalDegree_prod_X k q).trans hkN)
  simp only [MvPolynomial.eval_prod, MvPolynomial.eval_X] at hP
  rw [hP]
  have : (∏ j : Fin k, (0 : Fin n → ℝ) (q j)) = 0 := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Fin.prod_univ_succ]; simp
  rw [this]; simp

theorem integral_tay (hη : GoodBump N η) (G : E n → ℂ) (y : E n) (ε : ℝ) :
    ∫ u, (η u : ℂ) * tay N G y (ε • u) = G y := by
  have hexp : (fun u => (η u : ℂ) * tay N G y (ε • u)) = fun u =>
      ∑ k ∈ Finset.range (N + 1), (((k.factorial : ℝ)⁻¹ * ε ^ k : ℝ) : ℂ) *
        ((η u : ℂ) * iteratedFDeriv ℝ k G y (fun _ => u)) := by
    funext u
    rw [tay_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.real_smul]; ring
  rw [hexp]
  have hint : ∀ k ∈ Finset.range (N + 1), Integrable (fun u =>
      (((k.factorial : ℝ)⁻¹ * ε ^ k : ℝ) : ℂ) * ((η u : ℂ) * iteratedFDeriv ℝ k G y (fun _ => u))) :=
    fun k _ => (hη.integrable_mul (Continuous.continuousOn (by fun_prop))).const_mul _
  rw [integral_finsetSum _ hint, Finset.sum_range_succ']
  have h0 : ∀ k ∈ Finset.range N, ∫ u, (((((k + 1).factorial : ℝ)⁻¹ * ε ^ (k + 1) : ℝ) : ℂ) *
      ((η u : ℂ) * iteratedFDeriv ℝ (k + 1) G y (fun _ => u))) = 0 := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    rw [integral_const_mul, hη.moment (by omega) (by omega) _, mul_zero]
  rw [Finset.sum_eq_zero h0, zero_add, integral_const_mul]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, Complex.ofReal_one,
    one_mul, iteratedFDeriv_zero_apply]
  rw [integral_mul_const, integral_complex_ofReal, hη.integral_one]; simp

theorem point_eval (hη : GoodBump N η) {G : E n → ℂ} {y : E n} {ρ ε M : ℝ} (hε : 0 < ε)
    (hερ : ε < ρ) (hG : ContDiffOn ℝ ∞ G (ball y ρ))
    (hM : ∀ z ∈ ball y ρ, ‖iteratedFDeriv ℝ (N + 1) G z‖ ≤ M) :
    ‖(∫ x, G x * bumpS η y ε x) - G y‖ ≤ M * ε ^ (N + 1) * ∫ u, |η u| := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM y (mem_ball_self (hε.trans hερ)))
  -- change of variables
  have hcv : ∫ x, G x * bumpS η y ε x = ∫ u, (η u : ℂ) * G (y + ε • u) := by
    have h1 : ∫ x, G x * bumpS η y ε x = ∫ z, G (y + z) * bumpS η y ε (y + z) :=
      (integral_add_left_eq_self (fun x => G x * bumpS η y ε x) y).symm
    have h2 := Measure.integral_comp_smul (μ := (volume : Measure (E n)))
      (fun z => G (y + z) * bumpS η y ε (y + z)) ε
    rw [finrank_euclideanSpace_fin] at h2
    rw [h1]
    have hεn : (ε ^ n) ≠ 0 := pow_ne_zero n hε.ne'
    have h3 : ∫ z, G (y + z) * bumpS η y ε (y + z) =
        (ε ^ n : ℝ) • ∫ u, G (y + ε • u) * bumpS η y ε (y + ε • u) := by
      rw [h2, smul_smul, abs_inv, abs_of_pos (pow_pos hε n), mul_inv_cancel₀ hεn, one_smul]
    rw [h3, ← integral_smul]
    congr 1; funext u
    simp only [bumpS, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
    rw [Complex.real_smul]; push_cast
    field_simp
  rw [hcv]
  have hball : ∀ u ∈ ball (0 : E n) 1, y + ε • u ∈ ball y ρ := by
    intro u hu
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hε]
    rw [mem_ball, dist_zero_right] at hu
    nlinarith
  have hGc : ContinuousOn (fun u => G (y + ε • u)) (ball 0 1) :=
    hG.continuousOn.comp (by fun_prop) hball
  have hI1 := hη.integrable_mul hGc
  have hI2 : Integrable (fun u => (η u : ℂ) * tay N G y (ε • u)) :=
    hη.integrable_mul (Continuous.continuousOn (by unfold tay; fun_prop))
  conv_lhs => rw [← hη.integral_tay G y ε, ← integral_sub hI1 hI2]
  have hb : ∀ u, ‖(η u : ℂ) * G (y + ε • u) - (η u : ℂ) * tay N G y (ε • u)‖ ≤
      M * ε ^ (N + 1) * |η u| := by
    intro u
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hu : η u = 0
    · simp [hu]
    have hu1 : u ∈ ball (0 : E n) 1 := hη.supp (subset_tsupport η hu)
    have hun : ‖u‖ < 1 := by simpa using hu1
    have hεu : ‖ε • u‖ < ρ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]; nlinarith [norm_nonneg u]
    have ht := taylor_bound N hG hM (ε • u) hεu
    have hfac : (1 : ℝ) ≤ (N + 1).factorial := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
    have hle : ‖ε • u‖ ^ (N + 1) ≤ ε ^ (N + 1) := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]; nlinarith [norm_nonneg u]
    have : ‖G (y + ε • u) - tay N G y (ε • u)‖ ≤ M * ε ^ (N + 1) := by
      refine ht.trans ?_
      rw [div_le_iff₀ (by linarith)]
      have h1 := mul_le_mul_of_nonneg_left hle hM0
      have h2 : 0 ≤ M * ε ^ (N + 1) := mul_nonneg hM0 (pow_nonneg hε.le _)
      nlinarith [mul_le_mul_of_nonneg_left hfac h2]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
  refine (norm_integral_le_of_norm_le ?_ (Eventually.of_forall hb)).trans (le_of_eq ?_)
  · exact (hη.smooth.continuous.abs.integrable_of_hasCompactSupport
      hη.hasCompactSupport.abs).const_mul _
  · exact integral_const_mul _ _

/-- Jets at `y` from integral tests against derivatives of a scaled bump. -/
theorem jet_bound (hη : GoodBump N η) {G : E n → ℂ} {y : E n} {ρ ε M A : ℝ} (hε : 0 < ε)
    (hερ : ε < ρ) (hG : ContDiffOn ℝ ∞ G (ball y ρ)) (k : ℕ)
    (hM : ∀ z ∈ ball y ρ, ‖iteratedFDeriv ℝ (N + 1 + k) G z‖ ≤ M)
    (hA : ∀ q : Fin k → Fin n, ‖∫ x, G x * dR k q (bumpS η y ε) x‖ ≤ A) :
    ‖iteratedFDeriv ℝ k G y‖ ≤ (n : ℝ) ^ k * (A + M * ε ^ (N + 1) * ∫ u, |η u|) := by
  have hy : y ∈ ball y ρ := mem_ball_self (hε.trans hερ)
  refine (norm_iteratedFDeriv_le_sum_dL isOpen_ball hG k hy).trans ?_
  have hq : ∀ q : Fin k → Fin n, ‖dL k q G y‖ ≤ A + M * ε ^ (N + 1) * ∫ u, |η u| := by
    intro q
    have hb := contDiff_bumpS hη.smooth y ε
    have hs := tsupport_bumpS hη.supp y hε
    have h1 := ibp_iter hε hερ hG k q hb hs
    have hdl := contDiffOn_dL isOpen_ball hG k q
    have hMq : ∀ z ∈ ball y ρ, ‖iteratedFDeriv ℝ (N + 1) (dL k q G) z‖ ≤ M := fun z hz =>
      (norm_iteratedFDeriv_dL_le isOpen_ball hG k q (N + 1) z hz).trans (hM z hz)
    have h2 := hη.point_eval hε hερ hdl hMq
    have h3 : ‖∫ x, dL k q G x * bumpS η y ε x‖ ≤ A := by
      have := hA q
      rw [h1, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at this
      exact this
    calc ‖dL k q G y‖ ≤ ‖∫ x, dL k q G x * bumpS η y ε x‖ +
          ‖(∫ x, dL k q G x * bumpS η y ε x) - dL k q G y‖ := by
          have := norm_sub_le (∫ x, dL k q G x * bumpS η y ε x)
            ((∫ x, dL k q G x * bumpS η y ε x) - dL k q G y)
          simpa using this
      _ ≤ _ := add_le_add h3 h2
  refine (Finset.sum_le_sum fun q _ => hq q).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast; ring

end GoodBump

end LocalCalderon.Thm21.Geom.E7
