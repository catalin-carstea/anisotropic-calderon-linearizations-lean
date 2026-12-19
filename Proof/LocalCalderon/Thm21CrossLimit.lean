module

public import Mathlib

/-! Geometric series step of `crossExtension` (TeX 2534–2536): a sequence in `L²(μ)` whose
consecutive differences decay geometrically converges, with quantitative bounds. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Cross
open MeasureTheory Filter
open scoped ENNReal Topology

theorem geom_limit {α : Type*} [MeasurableSpace α] {μ : Measure α} (G : ℕ → α → ℂ)
    (hG : ∀ k, MemLp (G k) 2 μ) {B r : ℝ} (hB : 0 ≤ B) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hstep : ∀ k, eLpNorm (G k - G (k + 1)) 2 μ ≤ ENNReal.ofReal (B * r ^ k)) :
    ∃ F : α → ℂ, MemLp F 2 μ ∧
      ∀ k, eLpNorm (G k - F) 2 μ ≤ ENNReal.ofReal (B * r ^ k / (1 - r)) := by
  set f : ℕ → Lp ℂ 2 μ := fun k => (hG k).toLp (G k) with hf
  have hd : ∀ k, dist (f k) (f (k + 1)) ≤ B * r ^ k := fun k => by
    rw [dist_eq_norm, hf]
    simp only
    rw [← MemLp.toLp_sub, Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hstep k)
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r B hr1 hd)
  refine ⟨⇑g, Lp.memLp g, fun k => ?_⟩
  have h1 := dist_le_of_le_geometric_of_tendsto r B hr1 hd hg k
  have h2 : eLpNorm (G k - ⇑g) 2 μ = ENNReal.ofReal (dist (f k) g) := by
    rw [dist_eq_norm, Lp.norm_def]
    have : eLpNorm (G k - ⇑g) 2 μ = eLpNorm (⇑(f k - g)) 2 μ := by
      apply eLpNorm_congr_ae
      filter_upwards [Lp.coeFn_sub (f k) g, MemLp.coeFn_toLp (hG k)] with x hx hx2
      rw [hx, Pi.sub_apply, Pi.sub_apply]
      simp only [hf] at hx2 ⊢
      rw [hx2]
    rw [this, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  rw [h2]
  exact ENNReal.ofReal_le_ofReal h1

end LocalCalderon.Thm21.Cross
