module

public import Proof.LocalCalderon.GlobalN1TrialJetBound
public import Proof.LocalCalderon.GlobalN1Principal

public section
noncomputable section

namespace LocalCalderon.GlobalN1

open Set MeasureTheory Global.Cap Global.ElectricCap
open scoped ContDiff Manifold

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (d + 1)) M] [IsManifold (𝓡∂ (d + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

/-- Construct the signed trial lifts with the prescribed boundary support and
bound their trace jets at the reciprocal-frequency scale. -/
theorem traceLiftJets_of_signed_trial_bound (𝒜 : FinAtlas (d + 1) M) (μ : Measure M)
    [IsFiniteMeasure μ] (D : ProductBoundaryChart (d + 1) M)
    {Γ : Set M} {K : Set (E (d + 1))} {U : ℕ → E (d + 1) → ℂ} {B : ℝ}
    (hΓ : ∀ z : Zt (d + 1), (z, (0 : ℝ)) ∈ D.coord.target → D.coord.symm (z, 0) ∈ Γ)
    (hK : IsCompact K) (hKD : K ⊆ splitL (d + 1) ⁻¹' D.ambient)
    (hU : ∀ k, ContDiff ℝ ∞ (U k)) (hUs : ∀ k, tsupport (U k) ⊆ K)
    (hbound : ∀ k y, y ∈ K →
      reciprocalFrequency k * ‖U k y‖ ≤ B ∧
      reciprocalFrequency k * ‖fderiv ℝ (U k) y‖ ≤ B) :
    ∃ (v : ℕ → traceLifts (m := d) Γ) (C : ℝ),
      (∀ k, tsupport (v k : M → ℂ) ⊆ D.coord.source) ∧
      (∀ k, EqOn (U k) ((v k : M → ℂ) ∘ modelChartInverse D) (modelChartTarget D)) ∧
      ∀ k, reciprocalFrequency k * ‖traceLiftJets 𝒜 μ Γ (v k)‖ ≤ C := by
  have hlift (k : ℕ) := exists_testTrace_of_modelChart (D := D) hΓ (hU k)
    (hK.of_isClosed_subset (isClosed_tsupport _) (hUs k)) ((hUs k).trans hKD)
  choose w hw hs he using hlift
  let v : ℕ → traceLifts (m := d) Γ := fun k => ⟨w k, hw k⟩
  obtain ⟨C, hC⟩ := traceLiftJets_scaled_bound 𝒜 μ D hK hKD hU hUs
    (v := v) hs he (fun k => (reciprocalFrequency_pos k).le) hbound
  exact ⟨v, C, hs, he, hC⟩

end LocalCalderon.GlobalN1
