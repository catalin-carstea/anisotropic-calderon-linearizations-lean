module

public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib

/-! Numerical bookkeeping for `crossExtension`: squares and square roots of extended reals,
and passage to the limit in weak equations. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Cross
open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

theorem sq_le_ofReal {a : ℝ≥0∞} {X : ℝ} (hX : 0 ≤ X) (h : a ≤ ENNReal.ofReal X) :
    a ^ (2 : ℝ) ≤ ENNReal.ofReal (X ^ 2) := by
  calc a ^ (2 : ℝ) ≤ ENNReal.ofReal X ^ (2 : ℝ) := ENNReal.rpow_le_rpow h (by norm_num)
    _ = ENNReal.ofReal (X ^ 2) := by
      rw [ENNReal.ofReal_rpow_of_nonneg hX (by norm_num)]; norm_cast

theorem le_ofReal_of_sq {a : ℝ≥0∞} {X : ℝ} (hX : 0 ≤ X)
    (h : a ^ (2 : ℝ) ≤ ENNReal.ofReal (X ^ 2)) : a ≤ ENNReal.ofReal X := by
  have e : ENNReal.ofReal (X ^ 2) = ENNReal.ofReal X ^ (2 : ℝ) := by
    rw [ENNReal.ofReal_rpow_of_nonneg hX (by norm_num)]; norm_cast
  rw [e] at h
  exact (ENNReal.rpow_le_rpow_iff (by norm_num)).mp h

/-- Interpolation inequality in numerical form. -/
theorem interp_num {K a b c : ℝ≥0∞} {σ : ℝ} (hK : K ≠ ⊤) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (h : a ^ (2 : ℝ) ≤ K * ((b ^ (2 : ℝ)) ^ σ * (c ^ (2 : ℝ)) ^ (1 - σ)))
    {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hb : b ≤ ENNReal.ofReal β)
    (hc : c ≤ ENNReal.ofReal γ) :
    a ≤ ENNReal.ofReal (Real.sqrt K.toReal * (β ^ σ * γ ^ (1 - σ))) := by
  refine le_ofReal_of_sq (by positivity) (h.trans ?_)
  have h1 := ENNReal.rpow_le_rpow (sq_le_ofReal hβ hb) hσ0.le
  have h2 := ENNReal.rpow_le_rpow (sq_le_ofReal hγ hc) (by linarith : (0 : ℝ) ≤ 1 - σ)
  calc K * ((b ^ (2 : ℝ)) ^ σ * (c ^ (2 : ℝ)) ^ (1 - σ))
      ≤ ENNReal.ofReal K.toReal * (ENNReal.ofReal (β ^ 2) ^ σ * ENNReal.ofReal (γ ^ 2) ^ (1 - σ)) := by
        rw [ENNReal.ofReal_toReal hK]; gcongr
    _ = ENNReal.ofReal (K.toReal * ((β ^ 2) ^ σ * (γ ^ 2) ^ (1 - σ))) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hσ0.le,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    _ = ENNReal.ofReal ((Real.sqrt K.toReal * (β ^ σ * γ ^ (1 - σ))) ^ 2) := by
        congr 1
        rw [mul_pow, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, Real.rpow_pow_comm hβ,
          Real.rpow_pow_comm hγ]

/-- The chain inequality in numerical form. -/
theorem chain_num {K a : ℝ≥0∞} {ε M s : ℝ} (hK : K ≠ ⊤) (hε : 0 < ε) (hM : 0 ≤ M) (hs : 0 ≤ s)
    (h : a ^ (2 : ℝ) ≤ K * (ENNReal.ofReal (ε ^ 2) ^ s * ENNReal.ofReal (9 * M ^ 2))) :
    a ≤ ENNReal.ofReal (3 * Real.sqrt K.toReal * M * ε ^ s) := by
  refine le_ofReal_of_sq (by positivity) (h.trans (le_of_eq ?_))
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hs, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_toReal hK, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  congr 1
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, Real.rpow_pow_comm hε.le,
    ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  ring

theorem eq_zero_of_le_tendsto {a : ℝ≥0∞} {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ k, a ≤ ENNReal.ofReal (δ k)) : a = 0 := by
  have ht : Tendsto (fun k => ENNReal.ofReal (δ k)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]; exact ENNReal.tendsto_ofReal hδ
  exact le_antisymm (ge_of_tendsto' ht h) zero_le

/-- Weak equations pass to `L²` limits. -/
theorem integral_limit_eq_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {G : ℕ → α → ℂ} (hG : ∀ k, MemLp (G k) 2 μ) {F w : α → ℂ} (hF : MemLp F 2 μ)
    (hw : MemLp w 2 μ) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (hδ0 : ∀ k, 0 ≤ δ k)
    (hb : ∀ k, eLpNorm (G k - F) 2 μ ≤ ENNReal.ofReal (δ k))
    (h0 : ∀ k, ∫ p, G k p * w p ∂μ = 0) : ∫ p, F p * w p ∂μ = 0 := by
  have hw' : MemLp (fun p => conj (w p)) 2 μ :=
    hw.congr_norm (Complex.continuous_conj.comp_aestronglyMeasurable hw.aestronglyMeasurable)
      (Eventually.of_forall fun _ => (RCLike.norm_conj _).symm)
  set g := hw'.toLp _
  have key : ∀ (H : α → ℂ) (hH : MemLp H 2 μ), inner ℂ g (hH.toLp H) = ∫ p, H p * w p ∂μ := by
    intro H hH
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hw'.coeFn_toLp, hH.coeFn_toLp] with p h1 h2
    rw [h1, h2, RCLike.inner_apply, Complex.conj_conj]
  have hle : ∀ k, ‖∫ p, F p * w p ∂μ‖ ≤ ‖g‖ * δ k := fun k => by
    rw [← key F hF]
    have e : inner ℂ g (hF.toLp F) = - inner ℂ g ((hG k).toLp (G k) - hF.toLp F) := by
      rw [inner_sub_right, key _ (hG k), h0 k, zero_sub, neg_neg]
    rw [e, norm_neg]
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [← MemLp.toLp_sub, Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal (hδ0 k) (hb k)
  have ht : Tendsto (fun k => ‖g‖ * δ k) atTop (𝓝 0) := by
    simpa using hδ.const_mul ‖g‖
  exact norm_eq_zero.mp (le_antisymm (ge_of_tendsto' ht hle) (norm_nonneg _))

/-- Two approximations converging to `F'` and to `F₀` force `F' = F₀` almost everywhere. -/
theorem ae_eq_of_approx {α : Type*} [MeasurableSpace α] {μ : Measure α} {G : ℕ → α → ℂ}
    {F' F₀ : α → ℂ} {δ₁ δ₂ : ℕ → ℝ} (h1 : Tendsto δ₁ atTop (𝓝 0)) (h2 : Tendsto δ₂ atTop (𝓝 0))
    (hδ1 : ∀ k, 0 ≤ δ₁ k) (hδ2 : ∀ k, 0 ≤ δ₂ k)
    (b1 : ∀ k, eLpNorm (G k - F') 2 μ ≤ ENNReal.ofReal (δ₁ k))
    (b2 : ∀ k, eLpNorm (G k - F₀) 2 μ ≤ ENNReal.ofReal (δ₂ k)) : F' =ᵐ[μ] F₀ := by
  have h0 : eLpNorm (F' - F₀) 2 μ = 0 := by
    refine eq_zero_of_le_tendsto (δ := fun k => δ₂ k + δ₁ k) (by simpa using h2.add h1) fun k => ?_
    have e : F' - F₀ = (G k - F₀) - (G k - F') := by funext p; simp
    rw [e, ENNReal.ofReal_add (hδ2 k) (hδ1 k)]
    exact (eLpNorm_sub_le one_le_two).trans (add_le_add (b2 k) (b1 k))
  filter_upwards [(eLpNorm_eq_zero_iff two_ne_zero).mp h0] with p hp
  simpa [sub_eq_zero] using hp

end LocalCalderon.Thm21.Cross
