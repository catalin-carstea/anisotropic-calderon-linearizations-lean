module

public import Proof.LocalCalderon.Geometry
public import Proof.LocalCalderon.Divergence
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import Mathlib
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Conformal
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Isometry

/-! # Integration along a conformal diffeomorphism -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon
open Bundle Set MeasureTheory Filter
open scoped ContDiff Manifold Topology ENNReal

section Volume

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

/-- Integration against Tau Ceti's volume of `g`, read on the copy of `M` carrying `g`. -/
theorem integral_tauCetiVolume (g : Metric (m + 1) M) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (φ : M → F) :
    ∫ x, φ x ∂tauCetiVolume g =
      ∫ x, φ x.ofWithMetric ∂TauCeti.riemannianVolume (𝓡∂ (m + 1)) (TauCeti.WithMetric g) := by
  letI inst : RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (m + 1)) x) :=
    ⟨g.toRiemannianMetric⟩
  haveI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (m + 1)))
    (fun y : M => TangentSpace (𝓡∂ (m + 1)) y) := g.isContinuousRiemannianBundle
  have h := (TauCeti.WithMetric.riemannianIsometry g).measurePreserving_riemannianVolume
  have hcoe : ⇑(TauCeti.WithMetric.riemannianIsometry g) =
      (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g → M) :=
    TauCeti.WithMetric.coe_riemannianIsometry g
  have hemb : MeasurableEmbedding (TauCeti.WithMetric.riemannianIsometry g) := by
    rw [hcoe]; exact TauCeti.WithMetric.measurableEmbedding_ofWithMetric g
  have := h.integral_comp hemb φ
  rw [hcoe] at this
  exact this.symm

/-- Conformal rescaling multiplies the volume by `f ^ ((m+1)/2)`. -/
theorem integral_tauCetiVolume_rescale (g : Metric (m + 1) M) {f : M → ℝ}
    (hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : M → F) :
    ∫ x, φ x ∂tauCetiVolume (g.rescale f hf hf_pos) =
      ∫ x, f x ^ (((m + 1 : ℕ) : ℝ) / 2) • φ x ∂tauCetiVolume g := by
  rw [integral_tauCetiVolume (g.rescale f hf hf_pos) φ,
    TauCeti.WithMetric.integral_riemannianVolume_rescale φ,
    integral_tauCetiVolume g (fun x => f x ^ (((m + 1 : ℕ) : ℝ) / 2) • φ x)]
  simp

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace (m + 1)) N]
  [IsManifold (𝓡∂ (m + 1)) ∞ N] [MeasurableSpace N] [BorelSpace N] [LindelofSpace N]

/-- Integration is invariant under a diffeomorphism that is an isometry between the metrics. -/
theorem integral_tauCetiVolume_diffeo (g₁ : Metric (m + 1) M) (g' : Metric (m + 1) N)
    (Φ : M ≃ₘ⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ N)
    (h : ∀ x (v w : TangentSpace (𝓡∂ (m + 1)) x),
      g'.inner (Φ x) (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) Φ x v)
        (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) Φ x w) = g₁.inner x v w)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (G : N → F) :
    ∫ x, G (Φ x) ∂tauCetiVolume g₁ = ∫ y, G y ∂tauCetiVolume g' := by
  letI := g₁.rb
  haveI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (m + 1)))
    (fun y : M => TangentSpace (𝓡∂ (m + 1)) y) := g₁.isContinuousRiemannianBundle
  letI := g'.rb
  haveI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (m + 1)))
    (fun y : N => TangentSpace (𝓡∂ (m + 1)) y) := g'.isContinuousRiemannianBundle
  have hmp := (Φ.toHomeomorph).measurePreserving_riemannianVolume (I := 𝓡∂ (m + 1))
    (I' := 𝓡∂ (m + 1)) (fun x v w => by
      rw [Diffeomorph.coe_toHomeomorph]
      exact (Metric.rb_inner g' _ _ _).trans ((h x v w).trans (Metric.rb_inner g₁ x v w).symm))
  have := hmp.integral_comp Φ.toHomeomorph.measurableEmbedding G
  exact this

theorem integral_conformal_diffeo {g : Metric (m + 1) M} {g' : Metric (m + 1) N}
    {μ : Measure M} {ν : Measure N} (hμ : MetricVolume g μ) (hν : MetricVolume g' ν)
    (Φ : M ≃ₘ⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ N) {c : M → ℝ}
    (hc : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ) ∞ c) (hcpos : ∀ x, 0 < c x)
    (hconf : ∀ x (v w : TangentSpace (𝓡∂ (m + 1)) x),
      g'.inner (Φ x) (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) Φ x v)
        (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) Φ x w) =
        c x ^ (4 / (((m + 1 : ℕ) : ℝ) - 2)) * g.inner x v w)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (G : N → F) :
    ∫ y, G y ∂ν = ∫ x, c x ^ (2 * ((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) - 2)) • G (Φ x) ∂μ := by
  rw [hν.eq_tauCetiVolume, hμ.eq_tauCetiVolume]
  set r : ℝ := 4 / (((m + 1 : ℕ) : ℝ) - 2) with hr
  have hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ) ∞ (fun x => c x ^ r) := by
    intro x
    exact (((contDiffAt_id.rpow_const_of_ne (hcpos x).ne') : ContDiffAt ℝ ∞
      (fun t : ℝ => t ^ r) (c x)).contMDiffAt).comp x (hc x)
  have hfpos : ∀ x, 0 < c x ^ r := fun x => Real.rpow_pos_of_pos (hcpos x) r
  have h1 := integral_tauCetiVolume_diffeo (g.rescale (fun x => c x ^ r) hf hfpos) g' Φ
    (fun x v w => by
      rw [hconf x v w]
      simp [ContMDiffRiemannianMetric.rescale_inner]) G
  rw [← h1, integral_tauCetiVolume_rescale g hf hfpos (fun x => G (Φ x))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [← Real.rpow_mul (hcpos x).le, hr]
  congr 2
  ring

end Volume
end LocalCalderon
