module

public import Proof.LocalCalderon.GreenBdRestriction
public import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open MeasureTheory Metric TopologicalSpace Set TauCeti
open scoped ENNReal NNReal

variable {n : ℕ}

private theorem restriction_exponent_exists (hn : 2 ≤ n) :
    ∃ q : ℝ≥0, 2 ≤ q ∧ (2 : ℝ)⁻¹ - (q : ℝ)⁻¹ ≤ (n : ℝ)⁻¹ ∧
      1 / (q : ℝ) = if 3 ≤ n then ((n : ℝ) - 2) / (2 * n) else 1 / 4 := by
  by_cases hn3 : 3 ≤ n
  · have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have hn0 : 0 < (n : ℝ) := by linarith
    have hden : 0 < (n : ℝ) - 2 := by linarith
    let q := (2 * (n : ℝ)) / ((n : ℝ) - 2)
    have hq : 0 ≤ q := by dsimp [q]; positivity
    refine ⟨⟨q, hq⟩, ?_, ?_, ?_⟩
    · change (2 : ℝ) ≤ q
      exact (le_div_iff₀ hden).mpr (by linarith)
    · change (2 : ℝ)⁻¹ - q⁻¹ ≤ (n : ℝ)⁻¹
      dsimp [q]
      have he : ((2 * (n : ℝ)) / ((n : ℝ) - 2))⁻¹ = ((n : ℝ) - 2) / (2 * n) := by
        rw [inv_div]
      rw [he]
      have hcalc : (2 : ℝ)⁻¹ - ((n : ℝ) - 2) / (2 * n) = (n : ℝ)⁻¹ := by
        field_simp
        <;> ring
      exact hcalc.le
    · rw [if_pos hn3]
      change 1 / q = _
      dsimp [q]
      rw [one_div, inv_div]
  · have he : n = 2 := by omega
    refine ⟨4, by norm_num, ?_, ?_⟩
    · norm_num [he]
    · norm_num [if_neg hn3]

/-- Small-ball restriction of a real (H^1) function, with the endpoint
exponents needed for both dimension regimes of the Green kernel bound. -/
theorem h1_ball_restriction (hn : 2 ≤ n) {Ω : Opens (E n)} {S : Set (E n)}
    (hS : IsCompact S) (hSΩ : S ⊆ Ω) :
    ∃ C ≥ (0 : ℝ), ∀ x : E n, ∀ {r : ℝ}, 0 < r → ball x r ⊆ S →
      ∀ w : W1p (volume : Measure (E n)) Ω 2,
        lpNorm (W1p.value w) 2 (volume.restrict (ball x r)) ≤ C * r ^ alpha n * ‖w‖ := by
  obtain ⟨q, hq, hgap, he⟩ := restriction_exponent_exists hn
  have hdim : Module.finrank ℝ (E n) = n := finrank_euclideanSpace_fin
  have hSc : IsCompact (closure S) := by rwa [hS.isClosed.closure_eq]
  have hsub : closure S ⊆ Ω := by rwa [hS.isClosed.closure_eq]
  have : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨D, hD⟩ := W1p.exists_eLpNorm_value_le_of_inv_sub_inv_le
    (μ := volume) (Ω := Ω) hq (by rwa [hdim]) hSc hsub
  let a : ℝ := 1 / 2 - 1 / (q : ℝ≥0∞).toReal
  have ha : (n : ℝ) * a = alpha n := by
    apply restriction_power_eq_alpha hn
    simpa only [ENNReal.coe_toReal] using he
  let m := ((volume : Measure (E n)).real (ball 0 1)) ^ a
  refine ⟨m * D, by dsimp [m]; positivity, ?_⟩
  intro x r hr hB w
  let w' : W1p (volume : Measure (E n)) Ω ((2 : ℝ≥0) : ℝ≥0∞) := w
  have hw := hD w'
  have hwf : eLpNorm (W1p.value w) (q : ℝ≥0∞) (volume.restrict S) < ⊤ :=
    hw.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top enorm_lt_top)
  have hwm : MemLp (W1p.value w) (q : ℝ≥0∞) (volume.restrict S) := by
    apply (memLp_iff_eLpNorm_of_ne_zero (show (q : ℝ≥0∞) ≠ 0 by
      exact ne_of_gt (lt_of_lt_of_le (by norm_num) (show (2 : ℝ≥0∞) ≤ q by exact_mod_cast hq)))).mpr
    exact hwf
  have hwr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top enorm_ne_top) hw
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at hwr
  change _ ≤ (D : ℝ) * ‖w'‖ at hwr
  have h := ball_l2_le_lp (show 0 < n by omega) (show (2 : ℝ≥0∞) ≤ q by exact_mod_cast hq)
    hr hB hwm
  change _ ≤ m * r ^ ((n : ℝ) * a) * _ at h
  rw [ha] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hwr (by dsimp [m]; positivity)).trans_eq (by
    change m * r ^ alpha n * ((D : ℝ) * ‖w‖) = m * (D : ℝ) * r ^ alpha n * ‖w‖
    ring))

end LocalCalderon.Thm21.GB
