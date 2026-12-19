module

public import Proof.LocalCalderon.H10Density
public import Proof.LocalCalderon.H10Compact
public import Proof.LocalCalderon.H10Inject
import Mathlib

/-! # The Fredholm alternative for the magnetic Dirichlet problem

Assembly on `H = H¹₀(M; ℂ)`: forward and injectivity properties of `H`, compactness from
Rellich, Gårding and the abstract Fredholm alternative. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon
open Set MeasureTheory Filter
open scoped ContDiff Manifold Topology ENNReal

section Coeffs

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M]

theorem FinAtlas.exists_coeffs (𝒜 : FinAtlas (m + 1) M) (g : Metric (m + 1) M) {μ : Measure M}
    {A : Form (m + 1) M} (hA : SmoothForm A) {q : M → ℂ} (hq : MemLp q ⊤ μ) :
    ∃ Λ, 𝒜.Coeffs g μ A q Λ (eLpNorm q ⊤ μ).toReal := by
  obtain ⟨Λ, hΛ1, hΛ⟩ := 𝒜.exists_bounds g hA
  refine ⟨Λ, ⟨hA, hq.aestronglyMeasurable, ?_, ENNReal.toReal_nonneg, hΛ1, hΛ⟩⟩
  filter_upwards [ae_le_eLpNormEssSup (f := q) (μ := μ)] with x hx
  have he := eLpNorm_exponent_top (μ := μ) hq.aestronglyMeasurable
  rw [← toReal_enorm, he]
  exact ENNReal.toReal_mono (by rw [← he]; exact hq.eLpNorm_lt_top.ne) hx

end Coeffs

/-- **Fredholm alternative, conditional on density of smooth zero-trace functions.** -/
theorem dirichletFredholm_of_rellich_of_density {n : ℕ} [NeZero n] {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
    (g : Metric n M) {μ : Measure M} (hμ : MetricVolume g μ) (hR : ManifoldRellich g μ)
    (hden : SmoothDensity g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : MemLp q ⊤ μ) :
    DirichletFredholm g μ A q := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne n)).symm⟩
  haveI : IsFiniteMeasure μ := hμ.isFiniteMeasure
  obtain ⟨𝒜⟩ := exists_finAtlas (n := m + 1) (M := M)
  obtain ⟨Λ, hc⟩ := 𝒜.exists_coeffs g hA hq
  have hG : ∀ x i j, |𝒜.Gm g x i j| ≤ Λ := fun x i j => (hc.hΛ x i j).2.1
  exact FinAtlas.dirichletFredholm_of_premises hc
    (fun a ha => 𝒜.h1Zero_of_mem_H hμ hG ha)
    (fun a ha h0 => 𝒜.eq_zero_of_mem_H hμ hG ha h0)
    (fun u Du h => 𝒜.exists_mem_H_of_density hμ (fun x i j => (hc.hΛ x i j).1) hden h)
    (𝒜.isCompactOperator_KH hμ hR hG)

end LocalCalderon
