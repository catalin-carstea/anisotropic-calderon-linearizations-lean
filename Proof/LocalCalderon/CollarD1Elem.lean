module

public import Proof.LocalCalderon.CollarD1Core
import Mathlib

/-! # D1 construction: elementary lemmas -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter TopologicalSpace Bundle
open scoped ContDiff Topology ENNReal Manifold Matrix
open LocalCalderon.Thm21
set_option linter.unusedVariables false
variable {n : ℕ}

namespace Construct

theorem Core.gIn_g (c : Core n) (x v : E n) :
    gIn c.g x v v = Real.exp (-2 * (c.ε * x c.vert)) * gIn (c.gm 0) x v v := by
  simp only [gIn, gInner, Core.g, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem abs_apply_le_of_mem_ball {x : E n} {B : ℝ} (hx : x ∈ Metric.ball (0 : E n) B)
    (i : Fin n) : |x i| ≤ B := by
  have h1 : ‖x‖ < B := by simpa using hx
  have h2 : ‖x i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
  rw [Real.norm_eq_abs] at h2
  linarith

/-- Elementary: ellipticity of the convexified metric `g` from that of `gm 0` on `Ω`. -/
theorem Core.g_elliptic (c : Core n) {K : ℕ → ℝ} (h : c.Bd K) (hK0 : 0 < K 0) :
    ∀ x ∈ c.Ω, ∀ v : E n,
      (K 0)⁻¹ * Real.exp (-2 * c.ε * K 0) * ‖v‖ ^ 2 ≤ gIn c.g x v v := by
  intro x hx v
  rw [c.gIn_g]
  have hq := h.2.1 0 x hx v
  have hxv : |x c.vert| ≤ K 0 := abs_apply_le_of_mem_ball (h.2.2.2.2.2.1 hx) c.vert
  have hexp : Real.exp (-2 * c.ε * K 0) ≤ Real.exp (-2 * (c.ε * x c.vert)) := by
    apply Real.exp_le_exp.mpr
    have := (abs_le.mp hxv).2
    nlinarith [c.ε_pos]
  have hnn : 0 ≤ (K 0)⁻¹ * ‖v‖ ^ 2 := by positivity
  calc (K 0)⁻¹ * Real.exp (-2 * c.ε * K 0) * ‖v‖ ^ 2
      = Real.exp (-2 * c.ε * K 0) * ((K 0)⁻¹ * ‖v‖ ^ 2) := by ring
    _ ≤ Real.exp (-2 * (c.ε * x c.vert)) * ((K 0)⁻¹ * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hexp hnn
    _ ≤ _ := mul_le_mul_of_nonneg_left hq (Real.exp_pos _).le

/-- Elementary: continuity of the entries of `g` on `Ω`. -/
theorem Core.g_continuousOn (c : Core n) : ∀ i k, ContinuousOn (fun x => c.g x i k) c.Ω := by
  intro i k
  have h1 : ContinuousOn (fun x : E n => Real.exp (-2 * (c.ε * x c.vert))) c.Ω :=
    Continuous.continuousOn (by fun_prop)
  have h2 := (c.gm_smooth 0 i k).continuousOn
  refine (h1.mul h2).congr ?_
  intro x hx
  simp [Core.g, Matrix.smul_apply]

/-- The length integrand is continuous along an admissible curve. -/
theorem curve_gNorm_continuousOn {g : MetricField n} {Ω : Set (E n)}
    (hg : ∀ i k, ContinuousOn (fun x => g x i k) Ω) {γ : ℝ → E n} (hγ : ContDiff ℝ 1 γ)
    (hΩ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Ω) :
    ContinuousOn (fun t => gNorm g (γ t) (deriv γ t)) (Icc (0 : ℝ) 1) := by
  have hd : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  unfold gNorm gIn gInner
  refine ContinuousOn.sqrt (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _
    fun j _ => ?_)
  have h1 : ContinuousOn (fun t => g (γ t) i j) (Icc (0 : ℝ) 1) :=
    (hg i j).comp hγ.continuous.continuousOn hΩ
  have h2 : Continuous fun t => (deriv γ t) i := by fun_prop
  have h3 : Continuous fun t => (deriv γ t) j := by fun_prop
  exact (h1.mul h2.continuousOn).mul h3.continuousOn

/-- (L1) A curve of `g`-length `< ρ` in `Ω` has Euclidean endpoint distance `< ρ/√a`. -/
theorem cedist_lt_dist {g : MetricField n} {Ω : Set (E n)} {a : ℝ} (ha : 0 < a)
    (hg : ∀ i k, ContinuousOn (fun x => g x i k) Ω)
    (hell : ∀ x ∈ Ω, ∀ v : E n, a * ‖v‖ ^ 2 ≤ gIn g x v v) {y x : E n} {ρ : ℝ}
    (h : cedist g Ω y x < ENNReal.ofReal ρ) : dist y x < ρ / Real.sqrt a := by
  have hsa := Real.sqrt_pos.mpr ha
  unfold cedist at h
  simp only [iInf_lt_iff] at h
  obtain ⟨γ, hγ, hlt⟩ := h
  obtain ⟨hc1, h0, h1, hmem⟩ := hγ
  have hL : curveLen g γ < ρ := (ENNReal.ofReal_lt_ofReal_iff'.mp hlt).1
  have hd : Continuous (deriv γ) := hc1.continuous_deriv le_rfl
  have hint1 : IntervalIntegrable (deriv γ) MeasureTheory.volume 0 1 := hd.intervalIntegrable _ _
  have hftc : ∫ t in (0 : ℝ)..1, deriv γ t = γ 1 - γ 0 :=
    intervalIntegral.integral_deriv_eq_sub (fun t _ => (hc1.differentiable one_ne_zero) t) hint1
  have hgn := curve_gNorm_continuousOn hg hc1 hmem
  have hnorm_int : IntervalIntegrable (fun t => ‖deriv γ t‖) MeasureTheory.volume 0 1 :=
    hd.norm.intervalIntegrable _ _
  have hgn_int : IntervalIntegrable (fun t => gNorm g (γ t) (deriv γ t))
      MeasureTheory.volume 0 1 := hgn.intervalIntegrable_of_Icc zero_le_one
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
      Real.sqrt a * ‖deriv γ t‖ ≤ gNorm g (γ t) (deriv γ t) := by
    intro t ht
    unfold gNorm
    have := Real.sqrt_le_sqrt (hell _ (hmem t ht) (deriv γ t))
    rwa [Real.sqrt_mul ha.le, Real.sqrt_sq (norm_nonneg _)] at this
  have hmono : ∫ t in (0 : ℝ)..1, Real.sqrt a * ‖deriv γ t‖ ≤
      ∫ t in (0 : ℝ)..1, gNorm g (γ t) (deriv γ t) :=
    intervalIntegral.integral_mono_on zero_le_one (hnorm_int.const_mul _) hgn_int hpt
  rw [intervalIntegral.integral_const_mul] at hmono
  have hnx : ‖γ 1 - γ 0‖ ≤ ∫ t in (0 : ℝ)..1, ‖deriv γ t‖ := by
    rw [← hftc]; exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
  rw [dist_eq_norm, ← h0, ← h1, norm_sub_rev, lt_div_iff₀ hsa]
  have : curveLen g γ = ∫ t in (0 : ℝ)..1, gNorm g (γ t) (deriv γ t) := rfl
  nlinarith [mul_le_mul_of_nonneg_left hnx hsa.le]

/-- (L2) `d_{g₁} ≥ e^{-εB} d_g`, `γ = e^{-2εx^n} g₁`, `|x^n| ≤ B` on `Ω`. -/
theorem compare_exists (c : Core n) {B : ℝ} (hB : (c.Ω : Set (E n)) ⊆ Metric.ball 0 B)
    (y x : E n) :
    ENNReal.ofReal (Real.exp (-(c.ε * B))) * cedist c.g c.Ω y x ≤ cedist (c.gm 0) c.Ω y x := by
  have hk : 0 ≤ Real.exp (-(c.ε * B)) := (Real.exp_pos _).le
  have hcont0 : ∀ i k, ContinuousOn (fun x => c.gm 0 x i k) c.Ω := fun i k =>
    (c.gm_smooth 0 i k).continuousOn
  unfold cedist
  refine le_iInf fun γ => le_iInf fun hγ => ?_
  have hle : (⨅ γ ∈ Adm (c.Ω : Set (E n)) y x, ENNReal.ofReal (curveLen c.g γ)) ≤
      ENNReal.ofReal (curveLen c.g γ) := iInf₂_le γ hγ
  obtain ⟨hc1, -, -, hmem⟩ := hγ
  have hreal : Real.exp (-(c.ε * B)) * curveLen c.g γ ≤ curveLen (c.gm 0) γ := by
    unfold curveLen
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((curve_gNorm_continuousOn c.g_continuousOn hc1 hmem).intervalIntegrable_of_Icc
        zero_le_one |>.const_mul _)
      ((curve_gNorm_continuousOn hcont0 hc1 hmem).intervalIntegrable_of_Icc zero_le_one)
      fun t ht => ?_
    set v := deriv γ t
    have hx := abs_apply_le_of_mem_ball (hB (hmem t ht)) c.vert
    have hxv : |γ t c.vert| ≤ B := by simpa using hx
    unfold gNorm
    rw [c.gIn_g]
    by_cases hq : gIn (c.gm 0) (γ t) v v ≤ 0
    · rw [Real.sqrt_eq_zero_of_nonpos hq,
        Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hq)]
      simp
    · push Not at hq
      have he : Real.exp (-2 * (c.ε * γ t c.vert)) = (Real.exp (-(c.ε * γ t c.vert))) ^ 2 := by
        rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
      rw [Real.sqrt_mul (Real.exp_pos _).le, he, Real.sqrt_sq (Real.exp_pos _).le]
      have h1 : Real.exp (-(c.ε * B)) * Real.exp (-(c.ε * γ t c.vert)) ≤ 1 := by
        rw [← Real.exp_add]
        apply Real.exp_le_one_iff.mpr
        have := (abs_le.mp hxv).1
        nlinarith [c.ε_pos]
      calc Real.exp (-(c.ε * B)) * (Real.exp (-(c.ε * γ t c.vert)) * Real.sqrt (gIn (c.gm 0) (γ t) v v))
          = (Real.exp (-(c.ε * B)) * Real.exp (-(c.ε * γ t c.vert))) *
              Real.sqrt (gIn (c.gm 0) (γ t) v v) := by ring
        _ ≤ 1 * Real.sqrt (gIn (c.gm 0) (γ t) v v) :=
            mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
        _ = _ := one_mul _
  calc ENNReal.ofReal (Real.exp (-(c.ε * B))) * (⨅ γ ∈ Adm (c.Ω : Set (E n)) y x,
        ENNReal.ofReal (curveLen c.g γ))
      ≤ ENNReal.ofReal (Real.exp (-(c.ε * B))) * ENNReal.ofReal (curveLen c.g γ) := by gcongr
    _ = ENNReal.ofReal (Real.exp (-(c.ε * B)) * curveLen c.g γ) := (ENNReal.ofReal_mul hk).symm
    _ ≤ ENNReal.ofReal (curveLen (c.gm 0) γ) := ENNReal.ofReal_le_ofReal hreal

theorem gIn_le (c : Core n) {K : ℕ → ℝ} (h : c.Bd K) {x : E n} (hx : x ∈ c.Ω) (v : E n) :
    gIn (c.gm 0) x v v ≤ ((n : ℝ) ^ 2 * K 0) * ‖v‖ ^ 2 := by
  unfold gIn gInner
  have hterm : ∀ i j : Fin n, c.gm 0 x i j * v i * v j ≤ K 0 * ‖v‖ ^ 2 := by
    intro i j
    have h1 : |c.gm 0 x i j| ≤ K 0 := by
      have := h.1 0 0 i j x hx
      rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    have h2 : |v i| ≤ ‖v‖ := by
      have := PiLp.norm_apply_le v i; rwa [Real.norm_eq_abs] at this
    have h3 : |v j| ≤ ‖v‖ := by
      have := PiLp.norm_apply_le v j; rwa [Real.norm_eq_abs] at this
    calc c.gm 0 x i j * v i * v j ≤ |c.gm 0 x i j * v i * v j| := le_abs_self _
      _ = |c.gm 0 x i j| * |v i| * |v j| := by rw [abs_mul, abs_mul]
      _ ≤ K 0 * ‖v‖ * ‖v‖ :=
          mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (le_trans (abs_nonneg _) h1)) h3
            (abs_nonneg _) (mul_nonneg (le_trans (abs_nonneg _) h1) (norm_nonneg _))
      _ = K 0 * ‖v‖ ^ 2 := by ring
  calc ∑ i, ∑ j, c.gm 0 x i j * v i * v j ≤ ∑ _i : Fin n, ∑ _j : Fin n, K 0 * ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = ((n : ℝ) ^ 2 * K 0) * ‖v‖ ^ 2 := by simp [Finset.sum_const]; ring

/-- (L3) The depth bound: `sdist ≤ D` with `D` depending only on `n, K`, on a convex chart. -/
theorem depth_bound (n : ℕ) (K : ℕ → ℝ) (hK0 : 0 < K 0) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ c : Core n, c.Bd K → Convex ℝ (c.Ω : Set (E n)) →
      ∀ y ∈ c.Ω, sdist (c.gm 0) c.Ω c.W y ≤ D := by
  refine ⟨Real.sqrt ((n : ℝ) ^ 2 * K 0) * (2 * K 0), by positivity, ?_⟩
  intro c h hconv y hy
  set D : ℝ := Real.sqrt ((n : ℝ) ^ 2 * K 0) * (2 * K 0) with hD
  have hD0 : 0 ≤ D := by positivity
  unfold sdist
  split_ifs with hyW
  · rw [neg_mul, one_mul]; exact (neg_nonpos.mpr ENNReal.toReal_nonneg).trans hD0
  · rw [one_mul]
    by_cases hne : (frontier c.W ∩ (c.Ω : Set (E n))).Nonempty
    · obtain ⟨z, hz⟩ := hne
      refine ENNReal.toReal_le_of_le_ofReal hD0 ((iInf₂_le z hz).trans ?_)
      unfold cedist
      let γ : ℝ → E n := fun t => y + t • (z - y)
      have hγ : γ ∈ Adm (c.Ω : Set (E n)) y z := by
        refine ⟨by fun_prop, by simp [γ], by simp [γ], fun t ht => ?_⟩
        exact hconv.add_smul_sub_mem hy hz.2 ht
      refine (iInf₂_le γ hγ).trans (ENNReal.ofReal_le_ofReal ?_)
      have hderiv : ∀ t, deriv γ t = z - y := fun t => by
        have h1 := ((hasDerivAt_id t).smul_const (z - y)).const_add y
        have h2 : HasDerivAt γ (z - y) t := by simpa [γ] using h1
        exact h2.deriv
      have hcont0 : ∀ i k, ContinuousOn (fun x => c.gm 0 x i k) c.Ω := fun i k =>
        (c.gm_smooth 0 i k).continuousOn
      have hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ (c.Ω : Set (E n)) := fun t ht =>
        hconv.add_smul_sub_mem hy hz.2 ht
      have hdist : ‖z - y‖ ≤ 2 * K 0 := by
        have h1 : ‖z‖ < K 0 := by simpa using h.2.2.2.2.2.1 hz.2
        have h2 : ‖y‖ < K 0 := by simpa using h.2.2.2.2.2.1 hy
        linarith [norm_sub_le z y]
      unfold curveLen
      calc ∫ t in (0 : ℝ)..1, gNorm (c.gm 0) (γ t) (deriv γ t)
          ≤ ∫ _t in (0 : ℝ)..1, D := by
            refine intervalIntegral.integral_mono_on zero_le_one
              ((curve_gNorm_continuousOn hcont0 (by fun_prop) hmem).intervalIntegrable_of_Icc
                zero_le_one) intervalIntegrable_const fun t ht => ?_
            rw [hderiv]
            unfold gNorm
            calc Real.sqrt (gIn (c.gm 0) (γ t) (z - y) (z - y))
                ≤ Real.sqrt (((n : ℝ) ^ 2 * K 0) * ‖z - y‖ ^ 2) :=
                  Real.sqrt_le_sqrt (gIn_le c h (hmem t ht) _)
              _ = Real.sqrt ((n : ℝ) ^ 2 * K 0) * ‖z - y‖ := by
                  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
              _ ≤ D := by rw [hD]; gcongr
        _ = D := by simp
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      simpa [hne] using hD0

end Construct
end LocalCalderon.Thm21.Geom
