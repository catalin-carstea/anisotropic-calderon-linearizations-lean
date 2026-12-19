module
public import Proof.LocalCalderon.H10Assembly

/-! Absorption of the lower-order term in the existing H¹₀ form. -/
@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Inhom
open MeasureTheory
open scoped InnerProductSpace Manifold ContDiff

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M]
  [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {𝒜 : FinAtlas (m + 1) M} {μ : Measure M} [IsFiniteMeasure μ]
  {g : Metric (m + 1) M} {A : Form (m + 1) M} {q : M → ℂ} {Λ Q : ℝ}

/-- A quadratic value estimate on smooth zero-trace jets extends to their closure. -/
theorem poincare_of_smooth {p : ℝ}
    (hp : ∀ v : testSub m M,
      ‖FinAtlas.KH 𝒜 μ ⟨𝒜.ι μ v, 𝒜.ι_mem_H μ v⟩‖ ^ 2 ≤
        p * ‖(𝒜.ι μ v : Lp (Jet (m + 1)) 2 μ)‖ ^ 2) :
    ∀ z : 𝒜.H μ, ‖FinAtlas.KH 𝒜 μ z‖ ^ 2 ≤ p * ‖z‖ ^ 2 := by
  intro z
  let S : Set (Lp (Jet (m + 1)) 2 μ) :=
    {w | ‖FinAtlas.valLp μ w‖ ^ 2 ≤ p * ‖w‖ ^ 2}
  have hS : IsClosed S := isClosed_le ((FinAtlas.valLp μ).continuous.norm.pow 2)
    (continuous_const.mul (continuous_norm.pow 2))
  have hbase : (LinearMap.range (𝒜.ι μ) : Set _) ⊆ S := by
    rintro _ ⟨v, rfl⟩
    exact hp v
  have hz : (z : Lp (Jet (m + 1)) 2 μ) ∈ closure (LinearMap.range (𝒜.ι μ) : Set _) := by
    rw [← Submodule.topologicalClosure_coe]
    exact z.2
  exact closure_minimal hbase hS hz

/-- A Poincaré estimate small enough to absorb the Gårding defect makes the form operator
invertible. -/
theorem garding_absorption (hc : 𝒜.Coeffs g μ A q Λ Q) {p : ℝ}
    (hp : ∀ z : 𝒜.H μ, ‖FinAtlas.KH 𝒜 μ z‖ ^ 2 ≤ p * ‖z‖ ^ 2)
    (hsmall : FinAtlas.CG (m := m) Λ Q * p < FinAtlas.cG (m := m) Λ) :
    (bilinOp (𝒜.σ μ) hc.BH).IsInvertible := by
  apply ContinuousLinearMap.isInvertible_of_coercive _ (sub_pos.mpr hsmall)
  intro z
  rw [inner_bilinOp]
  change (FinAtlas.cG (m := m) Λ - FinAtlas.CG (m := m) Λ Q * p) * ‖z‖ ^ 2 ≤
    (hc.BH z (𝒜.σ μ z)).re
  have hg := hc.garding (z : Lp (Jet (m + 1)) 2 μ)
  have hb := mul_le_mul_of_nonneg_left (hp z) hc.CG_nonneg
  change FinAtlas.CG (m := m) Λ Q * ‖FinAtlas.KH 𝒜 μ z‖ ^ 2 ≤
    FinAtlas.CG (m := m) Λ Q * (p * ‖z‖ ^ 2) at hb
  change FinAtlas.cG (m := m) Λ * ‖z‖ ^ 2 ≤
    (hc.BH z (𝒜.σ μ z)).re + FinAtlas.CG (m := m) Λ Q * ‖FinAtlas.KH 𝒜 μ z‖ ^ 2 at hg
  nlinarith
end LocalCalderon.Thm21.Inhom
