module

public import Proof.LocalCalderon.Geometry
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib

/-! B0, mollifiers: the normalized bumps `ρₖ` of radius `1/(k+1)` and their translates. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GK0
open Set MeasureTheory Filter TopologicalSpace LocalCalderon.Thm21 Metric
open scoped ContDiff Topology ENNReal NNReal Convolution

variable {n : ℕ}

/-- The bump of outer radius `1/(k+1)`, inner radius half of it. -/
def bumpK (n : ℕ) (k : ℕ) : ContDiffBump (0 : E n) where
  rIn := 1 / (2 * (k + 1))
  rOut := 1 / (k + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have h : (0 : ℝ) < k + 1 := by positivity
    exact one_div_lt_one_div_of_lt h (by linarith)

/-- The normalized real mollifier. -/
def rhoK (n : ℕ) (k : ℕ) : E n → ℝ := (bumpK n k).normed volume

/-- Translated complex mollifier `z ↦ ρₖ(z - y)`. -/
def moll (k : ℕ) (y : E n) : E n → ℂ := fun z => ((rhoK n k (z - y) : ℝ) : ℂ)

theorem rhoK_contDiff (k : ℕ) : ContDiff ℝ ∞ (rhoK n k) := (bumpK n k).contDiff_normed

theorem rhoK_continuous (k : ℕ) : Continuous (rhoK n k) := (bumpK n k).continuous_normed

theorem rhoK_nonneg (k : ℕ) (z : E n) : 0 ≤ rhoK n k z := (bumpK n k).nonneg_normed z

theorem rhoK_neg (k : ℕ) (z : E n) : rhoK n k (-z) = rhoK n k z := (bumpK n k).normed_neg z

theorem rhoK_integral (k : ℕ) : ∫ z, rhoK n k z = 1 := (bumpK n k).integral_normed

theorem rhoK_hasCompactSupport (k : ℕ) : HasCompactSupport (rhoK n k) :=
  (bumpK n k).hasCompactSupport_normed

theorem rhoK_eq_zero {k : ℕ} {z : E n} (hz : (1 : ℝ) / (k + 1) ≤ ‖z‖) : rhoK n k z = 0 := by
  have h : z ∉ Function.support (rhoK n k) := by
    rw [rhoK, (bumpK n k).support_normed_eq]
    simp only [mem_ball, dist_zero_right, not_lt]
    exact hz
  simpa using h

theorem moll_contDiff (k : ℕ) (y : E n) : ContDiff ℝ ∞ (moll k y) :=
  Complex.ofRealCLM.contDiff.comp ((rhoK_contDiff k).comp (contDiff_id.sub contDiff_const))

theorem moll_continuous (k : ℕ) (y : E n) : Continuous (moll k y) :=
  (moll_contDiff k y).continuous

theorem moll_eq_zero {k : ℕ} {y z : E n} (hz : (1 : ℝ) / (k + 1) ≤ dist z y) :
    moll k y z = 0 := by
  simp only [moll, Complex.ofReal_eq_zero]
  exact rhoK_eq_zero (by rwa [← dist_eq_norm])

theorem moll_support_subset (k : ℕ) (y : E n) :
    Function.support (moll k y) ⊆ ball y (1 / (k + 1)) := by
  intro z hz
  by_contra h
  exact hz (moll_eq_zero (not_lt.mp h))

theorem tsupport_moll_subset (k : ℕ) (y : E n) :
    tsupport (moll k y) ⊆ closedBall y (1 / (k + 1)) :=
  closure_minimal ((moll_support_subset k y).trans ball_subset_closedBall) isClosed_closedBall

theorem moll_hasCompactSupport (k : ℕ) (y : E n) : HasCompactSupport (moll k y) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y _)
    ((moll_support_subset k y).trans ball_subset_closedBall)

theorem norm_moll_le (k : ℕ) : ∃ M : ℝ, ∀ y z : E n, ‖moll k y z‖ ≤ M := by
  obtain ⟨M, hM⟩ := (rhoK_continuous (n := n) k).bounded_above_of_compact_support
    (rhoK_hasCompactSupport k)
  exact ⟨M, fun y z => by simpa [moll] using hM (z - y)⟩

/-- Uniform continuity of the translates. -/
theorem moll_uniform (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y y' : E n, dist y y' < δ → ∀ z, ‖moll k y z - moll k y' z‖ ≤ ε := by
  have hu : UniformContinuous (rhoK n k) :=
    (rhoK_hasCompactSupport k).uniformContinuous_of_continuous (rhoK_continuous k)
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp hu ε hε
  refine ⟨δ, hδ, fun y y' hyy z => ?_⟩
  have hd : dist (z - y) (z - y') < δ := by
    rw [dist_sub_left]; exact hyy
  have := h hd
  rw [Real.dist_eq] at this
  simp only [moll, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact this.le

/-- `∫ g(z) ρₖ(z - y) dz` is the convolution `(ρₖ ⋆ g)(y)`. -/
theorem integral_mul_moll (g : E n → ℂ) (k : ℕ) (y : E n) :
    ∫ z, g z * moll k y z = (rhoK n k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) y := by
  rw [convolution_def, ← integral_sub_left_eq_self _ volume y]
  congr 1
  funext t
  simp only [moll, sub_sub_cancel_left, rhoK_neg, ContinuousLinearMap.lsmul_apply,
    Complex.real_smul]
  ring

/-- **Approximate identity.** -/
theorem ae_tendsto_integral_mul_moll {g : E n → ℂ} (hg : LocallyIntegrable g volume) :
    ∀ᵐ y, Tendsto (fun k => ∫ z, g z * moll k y z) atTop (𝓝 (g y)) := by
  have hφ : Tendsto (fun k => (bumpK n k).rOut) atTop (𝓝 0) := by
    simp only [bumpK]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have h'φ : ∀ᶠ k in atTop, (bumpK n k).rOut ≤ 2 * (bumpK n k).rIn := by
    refine Eventually.of_forall fun k => ?_
    simp only [bumpK]
    have : (0 : ℝ) < k + 1 := by positivity
    rw [mul_one_div, div_mul_cancel_left₀ (two_ne_zero' ℝ)]
    simp
  filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hφ h'φ hg]
    with y hy
  simp only [integral_mul_moll]
  exact hy

end LocalCalderon.Thm21.GK0
