module

public import Proof.LocalCalderon.Geometry
import Mathlib

/-! Elementary `L²` convergence tools used in the Carleman density argument. -/

@[expose] public section

noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace LocalCalderon.Carleman

variable {d : ℕ}

/-- Convergence in `L²` implies convergence of the integrals of squares. -/
theorem tendsto_integral_sq_of_eLpNorm {ι : Type*} {l : Filter ι} {G : ι → E d → ℝ}
    {G₀ : E d → ℝ} (hG : ∀ i, MemLp (G i) 2 volume) (hG₀ : MemLp G₀ 2 volume)
    (h : Tendsto (fun i => eLpNorm (G i - G₀) 2 volume) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, G i x ^ 2) l (𝓝 (∫ x, G₀ x ^ 2)) := by
  have hlim : Tendsto (fun i => (hG i).toLp (G i)) l (𝓝 (hG₀.toLp G₀)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine h.congr fun i => eLpNorm_congr_ae ?_
    filter_upwards [(hG i).coeFn_toLp, hG₀.coeFn_toLp] with x h1 h2
    simp [h1, h2]
  have hc := (Tendsto.inner (𝕜 := ℝ) hlim hlim)
  have e : ∀ (g : E d → ℝ) (hg : MemLp g 2 volume),
      inner ℝ (hg.toLp g) (hg.toLp g) = ∫ x, g x ^ 2 := by
    intro g hg
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with x hx
    simp [hx, sq]
  simpa only [e] using hc

/-- Multiplying an `L²` error supported in `K` by a weight bounded on `K`. -/
theorem eLpNorm_weight_le {K : Set (E d)} {W F : E d → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hWm : AEStronglyMeasurable W volume) (hFm : AEStronglyMeasurable F volume)
    (hW : ∀ x ∈ K, |W x| ≤ M) (hF : ∀ x ∉ K, F x = 0) :
    eLpNorm (fun x => W x * F x) 2 volume ≤ ENNReal.ofReal M * eLpNorm F 2 volume := by
  have h1 : eLpNorm (fun x => W x * F x) 2 volume ≤ eLpNorm (M • F) 2 volume := by
    refine eLpNorm_mono_ae (hWm.mul hFm) (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ K
    · simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs]
      rw [abs_of_nonneg hM]
      exact mul_le_mul_of_nonneg_right (hW x hx) (abs_nonneg _)
    · simp [hF x hx]
  refine h1.trans (le_of_eq ?_)
  rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hM]

end LocalCalderon.Carleman
