module

public import Proof.LocalCalderon.CollarDefs
import Proof.LocalCalderon.CollarD1Radius
import Proof.LocalCalderon.CollarD4Scale
import Proof.LocalCalderon.CollarD4Jets
import Proof.LocalCalderon.CutRegRadius
import Mathlib.Tactic

public section

namespace LocalCalderon.Thm21.Geom.Trace

open Set
open LocalCalderon.Thm21
open scoped ContDiff

variable {n : ℕ}

/-- The square root of the transition weight is a fixed power of the inner radius. -/
theorem sqrt_transition_weight (n : ℕ) {r : ℝ} (hr : 0 < r) :
    let z := r ^ (1 / 18 : ℝ)
    let k : ℝ := n - 1 / 2
    Real.sqrt ((z / r) ^ k * z ^ (-2 : ℝ)) = r ^ (((k - 2) / 18 - k) / 2) := by
  dsimp only
  set z := r ^ (1 / 18 : ℝ)
  have hz : 0 < z := Real.rpow_pos_of_pos hr _
  set k : ℝ := n - 1 / 2
  rw [Real.sqrt_eq_rpow, Real.div_rpow hz.le hr.le, div_eq_mul_inv, ← Real.rpow_neg hr.le]
  rw [mul_comm (z ^ k), mul_assoc, ← Real.rpow_add hz]
  rw [show z = r ^ (1 / 18 : ℝ) from rfl, ← Real.rpow_mul hr.le, ← Real.rpow_add hr,
    ← Real.rpow_mul hr.le]
  congr 1
  ring

private theorem hasFDerivAt_rpow_exp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ} {D : X →L[ℝ] ℝ} {x : X} (hf : HasFDerivAt f D x) (q : ℝ) :
    HasFDerivAt (fun y => Real.exp (q * f y)) (Real.exp (q * f x) • (q • D)) x :=
  (hf.const_mul q).exp

/-- The logarithmic derivative of the annulus weight is bounded by the inverse
transition radius, uniformly in the sweep parameter and collar power. -/
theorem sqrt_weight_derivative (K : ℕ → ℝ) (q : ℝ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n, C.Bounded K →
      ∀ y ∈ C.Y, ‖fderiv ℝ (fun y => C.r m s y ^ q) y‖ ≤
        |q| * |K 1| * (C.r m s y ^ q / C.z m s y) := by
  obtain ⟨m₀, hm₀⟩ := D4Local.beta_z_small (n := n) 1 (by norm_num)
  refine ⟨m₀, fun m hm s hs C hC y hy => ?_⟩
  have hyc := CutReg.Y_sub_Ωc C hy
  have hψ := ((C.ψ_smooth.contDiffAt (C.Ωc.isOpen.mem_nhds hyc)).differentiableAt (by simp)).hasFDerivAt
  have hv : HasFDerivAt (C.vr m s) (C.β m s y • fderiv ℝ C.ψ y) y := by
    rw [D1.vr_eq C m hs.1, D1.β_eq C m hs.1]
    exact (D1.hasDerivAt_fprof m hs.1 C.t₀ (C.ψ y)).comp_hasFDerivAt y hψ
  have hf : (fun y => C.r m s y ^ q) = fun y => Real.exp (q * C.vr m s y) := by
    funext y
    rw [Real.rpow_def_of_pos (BG.Collar_r_pos C hs.1 y), mul_comm]
    rfl
  rw [hf, (hasFDerivAt_rpow_exp hv q).fderiv, norm_smul, norm_smul, norm_smul]
  rw [← congrFun hf y, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (BG.Collar_r_pos C hs.1 y) _)]
  have hβz := hm₀ m hm s hs C y hy
  have hβ : 0 ≤ C.β m s y := by
    unfold Collar.β
    positivity [RadiusAux.wS_pos s (C.t y) hs.1]
  have hz : 0 < C.z m s y := Real.rpow_pos_of_pos (BG.Collar_r_pos C hs.1 y) _
  have hA := Real.rpow_nonneg (BG.Collar_r_pos C (m := m) hs.1 y).le q
  have hβ' := (le_div_iff₀ hz).2 hβz
  have hψ' : ‖fderiv ℝ C.ψ y‖ ≤ |K 1| := by
    rw [← norm_iteratedFDeriv_one]
    exact (hC.2.2.1 1 y hyc).trans (le_abs_self _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hβ]
  calc
    _ ≤ C.r m s y ^ q * (|q| * ((1 / C.z m s y) * |K 1|)) := by gcongr
    _ = _ := by ring

/-- Product-rule estimate for the smooth transition multiplier
`χ √w₀ ξ₁`, with the derivative on `χ` isolated. -/
theorem weighted_cutoff_derivative {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {χ a ξ : X → ℝ} {x : X} {z D L : ℝ}
    (hχ : DifferentiableAt ℝ χ x) (ha : DifferentiableAt ℝ a x) (hξ : DifferentiableAt ℝ ξ x)
    (hχ₀ : 0 ≤ χ x) (ha₀ : 0 ≤ a x) (hξ₀ : 0 ≤ ξ x) (hξ₁ : ξ x ≤ 1)
    (hD : ‖fderiv ℝ a x‖ ≤ D * (a x / z))
    (hL : ‖fderiv ℝ ξ x‖ ≤ L / z) :
    ‖fderiv ℝ (fun y => χ y * a y * ξ y) x‖ ≤
      (D + L) * (χ x * a x / z) + a x * ‖fderiv ℝ χ x‖ := by
  have hχa : DifferentiableAt ℝ (fun y => χ y * a y) x := hχ.mul ha
  rw [fderiv_fun_mul hχa hξ, fderiv_fun_mul hχ ha]
  calc
    _ ≤ ‖(χ x * a x) • fderiv ℝ ξ x‖ + ‖ξ x •
        (χ x • fderiv ℝ a x + a x • fderiv ℝ χ x)‖ := norm_add_le _ _
    _ ≤ (χ x * a x) * ‖fderiv ℝ ξ x‖ +
        ξ x * (χ x * ‖fderiv ℝ a x‖ + a x * ‖fderiv ℝ χ x‖) := by
      simp only [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hχ₀ ha₀), abs_of_nonneg hξ₀]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by
        have h := norm_add_le (χ x • fderiv ℝ a x) (a x • fderiv ℝ χ x)
        simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hχ₀, abs_of_nonneg ha₀] using h) hξ₀)
    _ ≤ (χ x * a x) * (L / z) +
        (χ x * (D * (a x / z)) + a x * ‖fderiv ℝ χ x‖) := by
      refine add_le_add (mul_le_mul_of_nonneg_left hL (mul_nonneg hχ₀ ha₀)) ?_
      refine (mul_le_of_le_one_left (by positivity) hξ₁).trans ?_
      exact add_le_add (mul_le_mul_of_nonneg_left hD hχ₀) le_rfl
    _ = _ := by ring


/-- Radius jets at the transition scale. Combining the logarithmic jet bounds
with `β z ≤ 1` gives the dimensionless derivative estimates used in the distance
cutoff. -/
theorem transition_radius_jets (K : ℕ → ℝ) (k : ℕ) :
    ∃ m₀ : ℕ, ∃ A : ℝ, 0 < A ∧ ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1,
      ∀ C : Collar n, C.Bounded K → ∀ y ∈ C.Y, ∀ j : ℕ, 1 ≤ j → j ≤ k →
        ‖iteratedFDeriv ℝ j (C.z m s) y‖ ≤ A ^ j / C.z m s y ^ (j - 1) := by
  obtain ⟨mb, hb⟩ := D4Local.beta_z_small (n := n) 1 (by norm_num)
  choose Ajet hAjet using fun j hj => D1.jet_bound (n := n) K j hj
  let bound (j : ℕ) := if h : 1 ≤ j then |Ajet j h| else 0
  let D : ℝ := 1 + ∑ j ∈ Finset.range (k + 1), bound j
  have hbnd (j : ℕ) : 0 ≤ bound j := by dsimp [bound]; split <;> positivity
  have hD : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hbnd j)
  refine ⟨max mb 2, k.factorial * D, by positivity, ?_⟩
  intro m hm s hs C hC y hy j hj hjk
  let z := C.z m s y
  have hz : 0 < z := Real.rpow_pos_of_pos (BG.Collar_r_pos C hs.1 y) _
  have hβ := hb m ((le_max_left _ _).trans hm) s hs C y hy
  have hβle : C.β m s y ≤ z⁻¹ := by
    rw [← one_div, le_div_iff₀ hz]
    exact hβ
  have hm₂ := (le_max_right mb 2).trans hm
  have hyc := CutReg.Y_sub_Ωc C hy
  let P := fun y => (1 / 18 : ℝ) * C.vr m s y
  have hP : ContDiffOn ℝ ∞ P C.Ωc := by
    dsimp [P]
    rw [D1.vr_eq C m hs.1]
    exact contDiffOn_const.mul
      ((D1.contDiff_fprof m hs.1 C.t₀).comp_contDiffOn C.ψ_smooth)
  have hEq : C.z m s = Real.exp ∘ P := by
    funext y
    rw [Collar.z, Real.rpow_def_of_pos (BG.Collar_r_pos C hs.1 y)]
    simp only [Function.comp_apply, P, Collar.vr, mul_comm]
  have hzEq : Real.exp (P y) = z := (congrFun hEq y).symm
  have hPj (i : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) :
      ‖iteratedFDerivWithin ℝ i P C.Ωc y‖ ≤ (D / z) ^ i := by
    rw [iteratedFDerivWithin_of_isOpen i C.Ωc.isOpen hyc]
    have hv : ContDiffAt ℝ ∞ (C.vr m s) y := by
      rw [D1.vr_eq C m hs.1]
      exact (D1.contDiff_fprof m hs.1 C.t₀).contDiffAt.comp y
        (C.ψ_smooth.contDiffAt (C.Ωc.isOpen.mem_nhds hyc))
    change ‖iteratedFDeriv ℝ i (fun y => (1 / 18 : ℝ) • C.vr m s y) y‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' (hv.of_le (by exact_mod_cast le_top)), norm_smul]
    have hAi := hAjet i hi m hm₂ s hs C hC y hyc (D4Local.t_le_of_mem_Y C hy)
    have hBi : Ajet i hi ≤ D := by
      have hsum := Finset.single_le_sum (fun j _ => hbnd j) (Finset.mem_range.2 (by omega : i < k + 1))
      have hbound : bound i = |Ajet i hi| := dite_eq_left hi
      rw [hbound] at hsum
      dsimp [D]
      linarith [le_abs_self (Ajet i hi)]
    have hhβ : 0 ≤ C.β m s y := by
      unfold Collar.β
      positivity [RadiusAux.wS_pos s (C.t y) hs.1]
    calc
      _ ≤ 1 * ‖iteratedFDeriv ℝ i (C.vr m s) y‖ :=
        mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)
      _ ≤ D * (z⁻¹) ^ i := by
        rw [one_mul]
        refine hAi.trans ?_
        exact mul_le_mul hBi (pow_le_pow_left₀ hhβ hβle _) (by positivity) (by linarith)
      _ ≤ _ := by
        rw [div_eq_mul_inv, mul_pow]
        exact mul_le_mul_of_nonneg_right (le_self_pow₀ hD (by omega)) (by positivity)
  have hcomp := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (g := Real.exp) (f := P)
    (n := j) (s := (C.Ωc : Set (E n))) (t := Set.univ) (x := y) (N := ∞)
    Real.contDiff_exp.contDiffOn hP (by exact_mod_cast le_top)
    uniqueDiffOn_univ C.Ωc.isOpen.uniqueDiffOn (mapsTo_univ _ _) hyc (C := z) (D := D / z)
    (fun i _ => by rw [iteratedFDerivWithin_univ, D4Local.norm_iteratedFDeriv_exp, hzEq]) hPj
  rw [hEq, ← iteratedFDerivWithin_of_isOpen j C.Ωc.isOpen hyc]
  refine hcomp.trans ?_
  rw [Function.comp_apply, hzEq]
  change (j.factorial : ℝ) * z * (D / z) ^ j ≤ (k.factorial * D) ^ j / z ^ (j - 1)
  have hfac : (j.factorial : ℝ) ≤ (k.factorial : ℝ) ^ j :=
    (by exact_mod_cast Nat.factorial_le hjk : (j.factorial : ℝ) ≤ k.factorial).trans
      (le_self_pow₀ (by exact_mod_cast Nat.factorial_pos k) (by omega))
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel, div_pow, mul_pow]
  calc
    _ = (i + 1).factorial * D ^ (i + 1) / z ^ i := by field_simp; ring
    _ ≤ _ := by gcongr

end LocalCalderon.Thm21.Geom.Trace

#print axioms LocalCalderon.Thm21.Geom.Trace.sqrt_transition_weight
#print axioms LocalCalderon.Thm21.Geom.Trace.sqrt_weight_derivative
#print axioms LocalCalderon.Thm21.Geom.Trace.weighted_cutoff_derivative

#print axioms LocalCalderon.Thm21.Geom.Trace.transition_radius_jets
