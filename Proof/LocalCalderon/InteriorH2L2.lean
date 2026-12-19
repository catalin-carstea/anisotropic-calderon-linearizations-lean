module

public import Proof.LocalCalderon.InteriorH2Data
import Mathlib

/-! Generic `L²` facts. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.IH
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

variable {n : ℕ}

theorem int_sq_eq {μ : Measure (E n)} {f : E n → ℂ} (hf : MemLp f 2 μ) :
    ∫ x, ‖f x‖ ^ 2 ∂μ = (eLpNorm f 2 μ).toReal ^ 2 := by
  have h := hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  have h0 : (0 : ℝ) ≤ ∫ x, ‖f x‖ ^ (2 : ℝ≥0∞).toReal ∂μ := integral_nonneg fun x => by positivity
  rw [h, ENNReal.toReal_ofReal (Real.rpow_nonneg h0 _)]
  have h0' : (0 : ℝ) ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := integral_nonneg fun x => by positivity
  have e : ((2 : ℝ≥0∞).toReal) = 2 := by norm_num
  simp only [e] at h0 ⊢
  have e2 : ∀ x, ‖f x‖ ^ (2 : ℝ) = ‖f x‖ ^ 2 := fun x => by norm_cast
  simp only [e2] at h0 ⊢
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num

theorem tendsto_int_sq {μ : Measure (E n)} {f : ℕ → E n → ℂ} {g : E n → ℂ}
    (hf : ∀ j, MemLp (f j) 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun j => eLpNorm (f j - g) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, ‖f j x‖ ^ 2 ∂μ) atTop (𝓝 (∫ x, ‖g x‖ ^ 2 ∂μ)) := by
  rw [int_sq_eq hg]
  simp_rw [int_sq_eq (hf _)]
  have h1 : Tendsto (fun j => (eLpNorm (f j - g) 2 μ).toReal) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    exact this
  have h2 : Tendsto (fun j => (eLpNorm (f j) 2 μ).toReal) atTop (𝓝 (eLpNorm g 2 μ).toReal) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun j => dist_nonneg) (fun j => ?_) h1
    rw [Real.dist_eq]
    have e1 : eLpNorm (f j) 2 μ ≤ eLpNorm (f j - g) 2 μ + eLpNorm g 2 μ := by
      calc eLpNorm (f j) 2 μ = eLpNorm ((f j - g) + g) 2 μ := by simp
        _ ≤ _ := eLpNorm_add_le (by norm_num)
    have e2 : eLpNorm g 2 μ ≤ eLpNorm (f j - g) 2 μ + eLpNorm (f j) 2 μ := by
      calc eLpNorm g 2 μ = eLpNorm (-(f j - g) + f j) 2 μ := by congr 1; funext x; simp
        _ ≤ eLpNorm (-(f j - g)) 2 μ + eLpNorm (f j) 2 μ := eLpNorm_add_le (by norm_num)
        _ = _ := by rw [eLpNorm_neg]
    have hfin : eLpNorm (f j - g) 2 μ ≠ (⊤ : ℝ≥0∞) := ((hf j).sub hg).eLpNorm_ne_top
    have hf1 : eLpNorm (f j) 2 μ ≠ (⊤ : ℝ≥0∞) := (hf j).eLpNorm_ne_top
    have hg1 : eLpNorm g 2 μ ≠ (⊤ : ℝ≥0∞) := hg.eLpNorm_ne_top
    have t1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, hg1⟩) e1
    have t2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, hf1⟩) e2
    rw [ENNReal.toReal_add hfin hg1] at t1
    rw [ENNReal.toReal_add hfin hf1] at t2
    rw [abs_le]; constructor <;> linarith
  exact (h2.pow 2)

theorem exists_L2_limit {μ : Measure (E n)} {f : ℕ → E n → ℂ} (hf : ∀ j, MemLp (f j) 2 μ)
    (hc : ∀ ε > 0, ∃ N, ∀ j ≥ N, ∀ l ≥ N, (eLpNorm (f j - f l) 2 μ).toReal < ε) :
    ∃ g : E n → ℂ, MemLp g 2 μ ∧ Tendsto (fun j => eLpNorm (f j - g) 2 μ) atTop (𝓝 0) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  set u : ℕ → Lp ℂ 2 μ := fun j => (hf j).toLp (f j) with hu
  have hcs : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hc ε hε
    refine ⟨N, fun j hj l hl => ?_⟩
    rw [Lp.dist_def]
    have : eLpNorm (⇑(u j) - ⇑(u l)) 2 μ = eLpNorm (f j - f l) 2 μ := by
      apply eLpNorm_congr_ae
      filter_upwards [(hf j).coeFn_toLp, (hf l).coeFn_toLp] with x h1 h2
      simp [hu, h1, h2]
    rw [this]; exact hN j hj l hl
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨L, Lp.memLp L, ?_⟩
  have := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' u L).1 hL
  refine this.congr fun j => ?_
  apply eLpNorm_congr_ae
  filter_upwards [(hf j).coeFn_toLp] with x h1
  simp [hu, h1]

end LocalCalderon.Thm21.IH
