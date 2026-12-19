module

public import Proof.LocalCalderon.CollarD4XPack
import Proof.LocalCalderon.CollarBGUHessianTaylor
import Mathlib

/-! # D4: eikonal, Hessian and Laplacian of a rescaled distance at one endpoint -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.D4X
open LocalCalderon.Thm21 Set Filter Metric
open scoped ContDiff Topology ENNReal
variable {n : ℕ}

theorem lap_congr {g : MetricField n} {f φ : E n → ℝ} {x : E n} (hf : f =ᶠ[𝓝 x] φ) :
    lap g f x = lap g φ x := by
  unfold lap
  simp only [BG.covHess_congr_germs (EventuallyEq.refl _ g) hf]

theorem d1_congr {f φ : E n → ℝ} {x : E n} (hf : f =ᶠ[𝓝 x] φ) (i : Fin n) :
    d1 f i x = d1 φ i x := DFunLike.congr_fun hf.fderiv_eq (axis i)

theorem gradVec_congr {g : MetricField n} {f φ : E n → ℝ} {x : E n} (hf : f =ᶠ[𝓝 x] φ) :
    gradVec g f x = gradVec g φ x := by
  funext k; simp only [gradVec, d1_congr hf]

/-- Endpoint calculus for a rescaled distance-like function. -/
theorem endpoint_calc {h k : MetricField n} {y : E n} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : IsRescale h k y a b) {x₀ : E n}
    (hk : ∀ i l, DifferentiableAt ℝ (fun ξ => k ξ i l) (aff y b x₀))
    (hkpd : (k (aff y b x₀)).PosDef)
    {D : E n → ℝ} (hD : ContDiffAt ℝ 2 D (aff y b x₀))
    {f : E n → ℝ} (hf : f =ᶠ[𝓝 x₀] fun z => (a * b)⁻¹ * D (aff y b z))
    (hpos : 0 < D (aff y b x₀))
    (heik : gInner k (aff y b x₀) (gradVec k D (aff y b x₀)) (gradVec k D (aff y b x₀)) = 1)
    {c₀ : ℝ}
    (hhess : ∀ v : Fin n → ℝ, |covHess k (fun ξ => D ξ ^ 2 / 2) (aff y b x₀) v v -
      gInner k (aff y b x₀) v v| ≤ c₀ * D (aff y b x₀) ^ 2 * gInner k (aff y b x₀) v v) :
    gInner h x₀ (gradVec h f x₀) (gradVec h f x₀) = 1 ∧
    (∀ v : Fin n → ℝ, |covHess h (fun z => f z ^ 2 / 2) x₀ v v - gInner h x₀ v v| ≤
      c₀ * (a * b * f x₀) ^ 2 * gInner h x₀ v v) ∧
    |lap h f x₀ - (n - 1) / f x₀| ≤ n * c₀ * (a * b) ^ 2 * f x₀ := by
  set ξ₀ := aff y b x₀
  have ha2 : 0 < a ^ 2 := by positivity
  have hfx : f x₀ = (a * b)⁻¹ * D ξ₀ := hf.self_of_nhds
  have hDx : D ξ₀ = a * b * f x₀ := by rw [hfx]; field_simp
  have hfpos : 0 < f x₀ := by rw [hfx]; positivity
  have hhpd : (h x₀).PosDef := by
    rw [hr x₀]; exact hkpd.smul (inv_pos.mpr ha2)
  have hhinv : (h x₀)⁻¹ = (a ^ 2) • (k ξ₀)⁻¹ := by
    rw [hr x₀, inv_smul_field _ (inv_ne_zero ha2.ne'), inv_inv]
  set φ : E n → ℝ := fun z => (a * b)⁻¹ * D (aff y b z) with hφ
  have hFφ : φ = fun z => (fun ξ => (a * b)⁻¹ * D ξ) (aff y b z) := rfl
  have hF2 : ContDiffAt ℝ 2 (fun ξ => (a * b)⁻¹ * D ξ) ξ₀ := contDiffAt_const.mul hD
  have hD1 : DifferentiableAt ℝ D ξ₀ := hD.differentiableAt (by norm_num)
  -- first derivatives
  have hd1 : ∀ i, d1 φ i x₀ = a⁻¹ * d1 D i ξ₀ := by
    intro i
    rw [hFφ, d1_aff (hF2.differentiableAt (by norm_num))]
    unfold d1
    rw [fderiv_const_mul hD1]
    simp
    field_simp
  have hsum : ∑ i, ∑ j, (h x₀)⁻¹ i j * (d1 φ i x₀ * d1 φ j x₀) = 1 := by
    rw [← heik, gradNorm_eq k D ξ₀ hkpd, hhinv]
    simp only [hd1, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have heikh : gInner h x₀ (gradVec h f x₀) (gradVec h f x₀) = 1 := by
    rw [gradVec_congr hf, gradNorm_eq h φ x₀ hhpd]
    exact hsum
  -- Hessian
  have hS : (fun z => f z ^ 2 / 2) =ᶠ[𝓝 x₀]
      fun z => (fun ξ => ((a * b)⁻¹) ^ 2 • (D ξ ^ 2 / 2)) (aff y b z) := by
    filter_upwards [hf] with z hz
    rw [hz]; simp only [smul_eq_mul]; ring
  have hD22 : ContDiffAt ℝ 2 (fun ξ => D ξ ^ 2 / 2) ξ₀ := (hD.pow 2).div_const 2
  have hSc : ContDiffAt ℝ 2 (fun ξ => ((a * b)⁻¹) ^ 2 • (D ξ ^ 2 / 2)) ξ₀ :=
    contDiffAt_const.mul hD22
  have hcov : ∀ v, covHess h (fun z => f z ^ 2 / 2) x₀ v v =
      (a ^ 2)⁻¹ * covHess k (fun ξ => D ξ ^ 2 / 2) ξ₀ v v := by
    intro v
    rw [BG.covHess_congr_germs (EventuallyEq.refl _ h) hS,
      covHess_rescale ha.ne' hr hk hSc,
      BG.covHess_const_smul k (fun ξ => D ξ ^ 2 / 2) _ ξ₀ hD22]
    field_simp
  have hhessh : ∀ v : Fin n → ℝ, |covHess h (fun z => f z ^ 2 / 2) x₀ v v - gInner h x₀ v v| ≤
      c₀ * (a * b * f x₀) ^ 2 * gInner h x₀ v v := by
    intro v
    rw [hcov, gInner_rescale hr, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr ha2), ← hDx]
    calc (a ^ 2)⁻¹ * |covHess k (fun ξ => D ξ ^ 2 / 2) ξ₀ v v - gInner k ξ₀ v v|
        ≤ (a ^ 2)⁻¹ * (c₀ * D ξ₀ ^ 2 * gInner k ξ₀ v v) :=
          mul_le_mul_of_nonneg_left (hhess v) (inv_pos.mpr ha2).le
      _ = _ := by ring
  refine ⟨heikh, hhessh, ?_⟩
  -- Laplacian
  have hφ2 : ContDiffAt ℝ 2 φ x₀ := by
    rw [hFφ]
    exact ContDiffAt.comp (g := fun ξ => (a * b)⁻¹ * D ξ) x₀ hF2 (by unfold aff; fun_prop)
  have hφx : φ x₀ = f x₀ := hfx.symm
  have hQ : (fun z => f z ^ 2 / 2) =ᶠ[𝓝 x₀] fun z => φ z ^ 2 / 2 := by
    filter_upwards [hf] with z hz; rw [hz]
  have hlapQ : lap h (fun z => φ z ^ 2 / 2) x₀ = f x₀ * lap h φ x₀ + 1 := by
    rw [lap_eq, lap_eq, hessMat_sq h hφ2, ← hsum, hφx, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have htr := trace_bound (hessMat h (fun z => φ z ^ 2 / 2) x₀) (h x₀) hhpd
    (c₀ * (a * b * f x₀) ^ 2) (fun v => by
      rw [← covHess_eq_qf, ← gInner_eq_qf, ← BG.covHess_congr_germs (EventuallyEq.refl _ h) hQ]
      exact hhessh v)
  rw [← lap_eq, hlapQ] at htr
  rw [lap_congr hf]
  change |lap h φ x₀ - (n - 1) / f x₀| ≤ _
  have hkey : lap h φ x₀ - (n - 1) / f x₀ = (f x₀ * lap h φ x₀ + 1 - n) / f x₀ := by
    field_simp; ring
  rw [hkey, abs_div, abs_of_pos hfpos, div_le_iff₀ hfpos]
  calc |f x₀ * lap h φ x₀ + 1 - n| ≤ n * (c₀ * (a * b * f x₀) ^ 2) := htr
    _ = _ := by ring

end LocalCalderon.Thm21.Geom.D4X
