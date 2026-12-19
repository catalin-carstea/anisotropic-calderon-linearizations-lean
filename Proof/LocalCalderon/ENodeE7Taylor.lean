module

public import Proof.LocalCalderon.ENodeE7Jet
import Mathlib

/-! # E7: Taylor's formula with remainder in a ball

`tay N G y h = ∑_{k ≤ N} (1/k!) Dᵏ G(y)(h, …, h)` and
`‖G(y + h) - tay N G y h‖ ≤ M ‖h‖^{N+1} / (N+1)!` when `‖D^{N+1} G‖ ≤ M` on the ball. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.E7
open Set Filter Topology Metric
open scoped ContDiff

universe u
variable {n : ℕ}

/-- The Taylor polynomial of order `N` at `y`, evaluated at the increment `h`. -/
def tay {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] (N : ℕ) (G : E n → F)
    (y h : E n) : F :=
  ∑ k ∈ Finset.range (N + 1), ((k.factorial : ℝ)⁻¹) • iteratedFDeriv ℝ k G y (fun _ => h)

theorem cmm_apply_smul {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k => E n) F) (τ : ℝ) (h : E n) :
    M (fun _ => τ • h) = τ ^ k • M (fun _ => h) := by
  have := M.map_smul_univ (fun _ => τ) (fun _ => h)
  simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using this

theorem tay_smul {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] (N : ℕ) (G : E n → F)
    (y h : E n) (τ : ℝ) :
    tay N G y (τ • h) = ∑ k ∈ Finset.range (N + 1),
      ((k.factorial : ℝ)⁻¹ * τ ^ k) • iteratedFDeriv ℝ k G y (fun _ => h) := by
  unfold tay
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cmm_apply_smul, smul_smul]

theorem tay_zero {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] (N : ℕ) (G : E n → F)
    (y : E n) : tay N G y 0 = G y := by
  have := tay_smul N G y 0 0
  rw [zero_smul] at this
  rw [this, Finset.sum_range_succ']
  simp

theorem taylor_bound (N : ℕ) : ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : E n → F} {y : E n} {ρ M : ℝ}, ContDiffOn ℝ ∞ G (ball y ρ) →
    (∀ z ∈ ball y ρ, ‖iteratedFDeriv ℝ (N + 1) G z‖ ≤ M) → ∀ h : E n, ‖h‖ < ρ →
    ‖G (y + h) - tay N G y h‖ ≤ M * ‖h‖ ^ (N + 1) / (N + 1).factorial := by
  induction N with
  | zero =>
    intro F _ _ G y ρ M hG hM h hh
    have hy : y ∈ ball y ρ := mem_ball_self ((norm_nonneg h).trans_lt hh)
    have hyh : y + h ∈ ball y ρ := by simpa [mem_ball, dist_eq_norm] using hh
    have hd : ∀ z ∈ ball y ρ, DifferentiableAt ℝ G z := fun z hz =>
      (hG.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
    have hb : ∀ z ∈ ball y ρ, ‖fderiv ℝ G z‖ ≤ M := fun z hz => by
      rw [← norm_iteratedFDeriv_one]; exact hM z hz
    have := (convex_ball y ρ).norm_image_sub_le_of_norm_fderiv_le hd hb hy hyh
    have ht : tay 0 G y h = G y := by simp [tay]
    rw [ht]
    simpa using this
  | succ N ih =>
    intro F _ _ G y ρ M hG hM h hh
    have hρ : 0 < ρ := (norm_nonneg h).trans_lt hh
    set G' : E n → E n →L[ℝ] F := fderiv ℝ G
    have hG' : ContDiffOn ℝ ∞ G' (ball y ρ) :=
      hG.fderiv_of_isOpen isOpen_ball (by simp)
    have hM' : ∀ z ∈ ball y ρ, ‖iteratedFDeriv ℝ (N + 1) G' z‖ ≤ M := fun z hz => by
      rw [norm_iteratedFDeriv_fderiv]; exact hM z hz
    have IH := fun h' (hh' : ‖h'‖ < ρ) => ih hG' hM' h' hh'
    -- the coefficients
    set c : ℕ → F := fun k => iteratedFDeriv ℝ k G y (fun _ => h)
    have hc : ∀ k, (iteratedFDeriv ℝ k G' y (fun _ => h)) h = c (k + 1) := by
      intro k
      simp only [c]
      rw [iteratedFDeriv_succ_apply_right]
      rfl
    have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, y + τ • h ∈ ball y ρ := by
      intro τ hτ
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hτ.1]
      calc τ * ‖h‖ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right hτ.2 (norm_nonneg h)
        _ < ρ := by simpa using hh
    let φ : ℝ → F := fun τ => G (y + τ • h) - tay (N + 1) G y (τ • h)
    let φ' : ℝ → F := fun τ => (G' (y + τ • h) - tay N G' y (τ • h)) h
    have hderiv : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' τ) τ := by
      intro τ hτ
      have hGd : HasFDerivAt G (G' (y + τ • h)) (y + τ • h) :=
        ((hG.contDiffAt (isOpen_ball.mem_nhds (hseg τ hτ))).differentiableAt
          (by simp)).hasFDerivAt
      have hline : HasDerivAt (fun τ : ℝ => y + τ • h) h τ := by
        simpa using ((hasDerivAt_id τ).smul_const h).const_add y
      have h1 : HasDerivAt (fun τ : ℝ => G (y + τ • h)) (G' (y + τ • h) h) τ :=
        hGd.comp_hasDerivAt τ hline
      have h2 : HasDerivAt (fun τ : ℝ => tay (N + 1) G y (τ • h))
          (∑ k ∈ Finset.range (N + 1 + 1),
            ((k.factorial : ℝ)⁻¹ * ((k : ℝ) * τ ^ (k - 1))) • c k) τ := by
        have : (fun τ : ℝ => tay (N + 1) G y (τ • h)) = fun τ : ℝ =>
            ∑ k ∈ Finset.range (N + 1 + 1), ((k.factorial : ℝ)⁻¹ * τ ^ k) • c k := by
          funext τ; exact tay_smul _ _ _ _ _
        rw [this]
        refine HasDerivAt.fun_sum fun k _ => ?_
        exact ((hasDerivAt_pow k τ).const_mul _).smul_const (c k)
      have h3 : (∑ k ∈ Finset.range (N + 1 + 1),
            ((k.factorial : ℝ)⁻¹ * ((k : ℝ) * τ ^ (k - 1))) • c k) =
          (tay N G' y (τ • h)) h := by
        rw [Finset.sum_range_succ', tay_smul]
        simp only [Nat.cast_zero, zero_mul, mul_zero, zero_smul, add_zero]
        rw [sum_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_apply, hc k]
        congr 1
        rw [Nat.factorial_succ]
        push_cast
        field_simp
      have := h1.sub h2
      rw [h3] at this
      have e : φ' τ = G' (y + τ • h) h - (tay N G' y (τ • h)) h := sub_apply _ _ _
      rw [e]
      exact this
    have hcont : ContinuousOn φ (Icc 0 1) := fun τ hτ =>
      (hderiv τ hτ).continuousAt.continuousWithinAt
    have hφ0 : φ 0 = 0 := by simp [φ, tay_zero]
    have hbound : ∀ τ ∈ Ico (0 : ℝ) 1, ‖φ' τ‖ ≤
        M * ‖h‖ ^ (N + 2) * τ ^ (N + 1) / (N + 1).factorial := by
      intro τ hτ
      have hτh : ‖τ • h‖ < ρ := by
        have := hseg τ (Ico_subset_Icc_self hτ)
        simpa [mem_ball, dist_eq_norm] using this
      have := IH (τ • h) hτh
      calc ‖φ' τ‖ ≤ ‖G' (y + τ • h) - tay N G' y (τ • h)‖ * ‖h‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (M * ‖τ • h‖ ^ (N + 1) / (N + 1).factorial) * ‖h‖ :=
            mul_le_mul_of_nonneg_right this (norm_nonneg h)
        _ = M * ‖h‖ ^ (N + 2) * τ ^ (N + 1) / (N + 1).factorial := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1]; ring
    let B : ℝ → ℝ := fun τ => M * ‖h‖ ^ (N + 2) * τ ^ (N + 2) / (N + 2).factorial
    let B' : ℝ → ℝ := fun τ => M * ‖h‖ ^ (N + 2) * τ ^ (N + 1) / (N + 1).factorial
    have hB : ∀ τ, HasDerivAt B (B' τ) τ := by
      intro τ
      have := ((hasDerivAt_pow (N + 2) τ).const_mul (M * ‖h‖ ^ (N + 2))).div_const
        ((N + 2).factorial : ℝ)
      convert this using 1
      simp only [B', Nat.factorial_succ (N + 1)]
      push_cast
      field_simp
      ring
    have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := φ) (a := 0) (b := 1)
      hcont (fun τ hτ => (hderiv τ (Ico_subset_Icc_self hτ)).hasDerivWithinAt)
      (B := B) (B' := B') (by simp [hφ0, B]) (fun τ _ => (hB τ).continuousAt.continuousWithinAt)
      (fun τ _ => (hB τ).hasDerivWithinAt) hbound (right_mem_Icc.2 zero_le_one)
    simpa [φ, B] using key

end LocalCalderon.Thm21.Geom.E7
