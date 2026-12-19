module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.Basic

public section

open Set Filter Topology

namespace LocalCalderon.GlobalN1

private theorem taylor_stretch_scale {h s : ℝ} (hh : h ≠ 0) (hs : s ≠ 0)
    (r : ℕ) (z d : ℂ) :
    (((h : ℂ)^r)⁻¹ * z) =
      (s : ℂ)^r * ((((h*s : ℝ) : ℂ)^r)⁻¹ *
        (z - ((r.factorial : ℂ)⁻¹ * (((h*s : ℝ) : ℂ)^r)) * d)) +
        ((s : ℂ)^r / r.factorial) * d := by
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  push_cast
  rw [mul_pow, mul_inv_rev]
  field_simp
  ring

theorem stretched_taylor_convergence {Y : Type*} [TopologicalSpace Y]
    {K : Set Y} {R : ℝ} {r : ℕ} {F : Y → ℝ → ℂ}
    (hK : IsCompact K) (hR : 0 < R)
    (hsm : ∀ y ∈ K, ∀ t ∈ Icc 0 R, ContDiffAt ℝ r (F y) t)
    (hcont : ContinuousOn (fun p : Y × ℝ ↦ iteratedDeriv r (F p.1) p.2)
      (K ×ˢ Icc 0 R))
    (hvan : ∀ y ∈ K, ∀ j < r, iteratedDeriv j (F y) 0 = 0) :
    (∀ y ∈ K, ∀ s ≥ 0, Tendsto (fun h : ℝ ↦ ((h : ℂ)^r)⁻¹ * F y (h*s))
      (𝓝[>] 0) (𝓝 (((s : ℂ)^r / r.factorial) * iteratedDeriv r (F y) 0))) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ∀ h > 0, ∀ s ≥ 0, h*s ≤ R →
      ‖((h : ℂ)^r)⁻¹ * F y (h*s)‖ ≤ C*s^r) := by
  have h0 : (0 : ℝ) ∈ Icc 0 R := ⟨le_rfl, hR.le⟩
  have heq {y t} (hy : y ∈ K) (ht : t ∈ Icc 0 R) {j : ℕ} (hj : j ≤ r) :
      iteratedDerivWithin j (F y) (Icc 0 R) t = iteratedDeriv j (F y) t :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hR)
      ((hsm y hy t ht).of_le (by exact_mod_cast hj)) ht
  have hpoly {y} (hy : y ∈ K) (x : ℝ) :
      taylorWithinEval (F y) r (Icc 0 R) 0 x =
        ((r.factorial : ℂ)⁻¹ * (x : ℂ)^r) * iteratedDeriv r (F y) 0 := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add,
      heq hy h0 le_rfl]
    · simp [Algebra.smul_def]
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [heq hy h0 hj'.le, hvan y hy j hj', smul_zero]
  constructor
  · intro y hy s hs
    rcases eq_or_lt_of_le hs with rfl | hs'
    · cases r with
      | zero => simp
      | succ r =>
        have hv : F y 0 = 0 := by simpa using hvan y hy 0 (Nat.zero_lt_succ r)
        simp [hv]
    have hT := taylor_tendsto (convex_Icc (0 : ℝ) R) h0
      (fun t ht ↦ (hsm y hy t ht).contDiffWithinAt)
    have ht0 : Tendsto (fun h : ℝ ↦ h*s) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun h : ℝ ↦ h*s) 0 :=
        (continuous_id.mul continuous_const).continuousAt
      simpa only [zero_mul] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hpos : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
    have ht : Tendsto (fun h : ℝ ↦ h*s) (𝓝[>] 0) (𝓝[Icc 0 R] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht0, by
        filter_upwards [hpos, ht0.eventually (gt_mem_nhds hR)] with h hp hlt
        exact ⟨mul_nonneg hp.le hs'.le, hlt.le⟩⟩
    have herr := hT.comp ht
    have hlim := (herr.const_mul ((s : ℂ)^r)).add
      (tendsto_const_nhds (x := ((s : ℂ)^r / r.factorial) * iteratedDeriv r (F y) 0))
    simp only [mul_zero, zero_add] at hlim
    apply hlim.congr'
    filter_upwards [hpos] with h hp
    have hmap (x : ℝ) : algebraMap ℝ ℂ x = (x : ℂ) := rfl
    simp only [Function.comp_apply, sub_zero, hpoly hy, Algebra.smul_def, hmap, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul]
    symm
    simpa only [Complex.ofReal_mul] using
      taylor_stretch_scale hp.ne' hs'.ne' r (F y (h*s)) (iteratedDeriv r (F y) 0)
  · obtain ⟨B, hB⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn hcont
    let C := max B 0
    have hC : 0 ≤ C := le_max_right _ _
    have hder {y t} (hy : y ∈ K) (ht : t ∈ Icc 0 R) :
        ‖iteratedDeriv r (F y) t‖ ≤ C :=
      (hB (y,t) ⟨hy, ht⟩).trans (le_max_left _ _)
    refine ⟨C, hC, ?_⟩
    intro y hy h hh s hs hslab
    have hmem : h*s ∈ Icc 0 R := ⟨mul_nonneg hh.le hs, hslab⟩
    have hb : ‖F y (h*s)‖ ≤ C*(h*s)^r := by
      cases r with
      | zero =>
        simpa using hder hy hmem
      | succ n =>
        have hP : taylorWithinEval (F y) n (Icc 0 R) 0 (h*s) = 0 := by
          rw [taylor_within_apply]
          apply Finset.sum_eq_zero
          intro j hj
          have hj' := Finset.mem_range.mp hj
          rw [heq hy h0 hj'.le, hvan y hy j hj', smul_zero]
        have hrem := taylor_mean_remainder_bound
          (fun t ht ↦ (hsm y hy t ht).contDiffWithinAt) hmem
          (fun t ht ↦ by rw [heq hy ht le_rfl]; exact hder hy ht)
        rw [hP, sub_zero, sub_zero] at hrem
        refine hrem.trans ?_
        apply div_le_self (mul_nonneg hC (pow_nonneg hmem.1 _))
        exact_mod_cast Nat.factorial_pos n
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
    calc
      (h^r)⁻¹ * ‖F y (h*s)‖ ≤ (h^r)⁻¹ * (C*(h*s)^r) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = C*s^r := by
        rw [mul_pow]
        field_simp

end LocalCalderon.GlobalN1

#print axioms LocalCalderon.GlobalN1.stretched_taylor_convergence
