module

public import Proof.LocalCalderon.GlobalG11Inverse
public import Proof.LocalCalderon.GlobalCapPotential
import Mathlib

@[expose] public section
noncomputable section

namespace LocalCalderon.Global.CapPotential

open Set MeasureTheory
open scoped ContDiff Manifold ENNReal

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]

/-- One cap perturbation yields inverse operators for both magnetic operators. -/
theorem cap_inverse_pair
    (hn : 2 ≤ n) {g : Metric n M} {μ : Measure M}
    (hμ : MetricVolume g μ) {A₁ A₂ : Form n M}
    (h₁ : SmoothForm A₁) (h₂ : SmoothForm A₂)
    {q₁ q₂ : M → ℂ} (hq₁ : MemLp q₁ ⊤ μ) (hq₂ : MemLp q₂ ⊤ μ)
    {S : Set M} (hS : IsOpen S) (hne : S.Nonempty) (hSi : S ⊆ (𝓡∂ n).interior M) :
    ∃ η : M → ℝ, ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ η ∧ tsupport η ⊆ S ∧
      ∀ i : Bool, ∃ R : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ,
        ∀ F : M → ℂ, ∀ hF : MemLp F 2 μ, ∀ v Dv,
          WeakDirichlet g μ (if i then A₁ else A₂)
            (fun x => (if i then q₁ else q₂) x + η x) v Dv F →
          (R (hF.toLp F) : M → ℂ) =ᵐ[μ] v := by
  obtain ⟨η, hη, hs, hi₁, hi₂⟩ := exists_capPotential n M hn hμ h₁ h₂ hq₁ hq₂ hS hne hSi
  let : IsFiniteMeasure μ := hμ.isFiniteMeasure
  have hc : Continuous (fun x => (η x : ℂ)) :=
    Complex.continuous_ofReal.comp hη.continuous
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hηTop : MemLp (fun x => (η x : ℂ)) ⊤ μ :=
    memLp_top_of_bound hc.aestronglyMeasurable C (Filter.Eventually.of_forall fun x => hC x (mem_univ x))
  have topAdd (q : M → ℂ) (hq : MemLp q ⊤ μ) : MemLp (fun x => q x + η x) ⊤ μ := by
    exact hq.add hηTop
  refine ⟨η, hη, hs, fun i => ?_⟩
  cases i
  · exact G11.exists_dirichletInverse hμ h₂ (topAdd q₂ hq₂) hi₂
  · exact G11.exists_dirichletInverse hμ h₁ (topAdd q₁ hq₁) hi₁

end LocalCalderon.Global.CapPotential

#print axioms LocalCalderon.Global.CapPotential.cap_inverse_pair
