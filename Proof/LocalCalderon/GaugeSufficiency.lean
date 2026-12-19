module

public import Proof.LocalCalderon.Magnetic
public import Proof.LocalCalderon.TransportDefs
public import Proof.LocalCalderon.Divergence
public import Proof.LocalCalderon.WeakGreen
public import Proof.LocalCalderon.GaugeSufficiencyVolume
public import Proof.LocalCalderon.GaugeSufficiencyLaplace
public import Proof.LocalCalderon.GaugeSufficiencyAlg
public import Proof.LocalCalderon.GaugeSufficiencyDeriv
public import Proof.LocalCalderon.GaugeSufficiencyPoint
public import Proof.LocalCalderon.GaugeSufficiencyInt
public import Proof.LocalCalderon.GaugeSufficiencyBdry
public import Proof.LocalCalderon.GaugeSufficiencyTransfer
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon
open Set MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} [NeZero n]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  {N : Type*} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanHalfSpace n) N] [IsManifold (𝓡∂ n) ∞ N]
  [MeasurableSpace N] [BorelSpace N]

/-- The easy direction of Theorem 1.1: gauge equivalence implies inclusion of Neumann data,
given the transport of `H²` traces by diffeomorphisms. -/
theorem dataInclusion_of_gauges (hn : 3 ≤ n)
    (g : Metric n M) (g' : Metric n N) (μ : Measure M) (ν : Measure N)
    (hμ : MetricVolume g μ) (hν : MetricVolume g' ν)
    (Γ : Set M) (Δ : Set N) (hΓ : Patch n Γ) (hΔ : Patch n Δ)
    (ι : M → N) (hι : PatchMap n Γ Δ ι)
    (A : Form n M) (A' : Form n N) (hA : SmoothForm A) (hA' : SmoothForm A')
    (q : M → ℂ) (q' : N → ℂ)
    (hq : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℂ) ∞ q) (hq' : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℂ) ∞ q')
    (hT : ∀ Φ : M ≃ₘ⟮𝓡∂ n, 𝓡∂ n⟯ N, H2TraceTransport Φ) :
    Gauges g g' Γ ι A A' q q' → DataInclusion g g' μ ν Γ Δ ι A A' q q' := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rintro ⟨Φ, c, κ, hΦι, hc, hκ, hpos, hc1, hκ1, hflux, hall⟩
  have hcpos : ∀ x, 0 < c x := fun x => (hpos x).1
  have hκne : ∀ x, κ x ≠ 0 := fun x => (hpos x).2
  have conf := fun x => (hall x).1
  have gA := fun x => (hall x).2.1
  have pq := fun x => (hall x).2.2
  have hcC := contMDiff_ofReal_C hc
  have hcne : ∀ z, ((c z : ℝ) : ℂ) ≠ 0 := fun z => by exact_mod_cast (hcpos z).ne'
  have hρ : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ (fun z => ((c z : ℝ) : ℂ)⁻¹ * (κ z)⁻¹) :=
    contMDiff_mul_C (contMDiff_inv_C hcC hcne) (contMDiff_inv_C hκ hκne)
  have hΦΓ : Φ '' Γ = Δ := by
    rw [image_congr (fun x hx => hΦι hx)]
    exact hι.1.image_eq
  have hpre := Φ.preimage_boundary (n := ∞) (by simp)
  have hbd : ∀ z, z ∈ (𝓡∂ (m + 1)).boundary M → Φ z ∈ (𝓡∂ (m + 1)).boundary N := fun z hz => by
    rw [← hpre] at hz; exact hz
  intro u Du h ⟨⟨hh, hsupp⟩, hu, hsol⟩
  have hwsm : ∀ {w' : N → ℂ}, ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ w' →
      ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ (fun z => ((c z : ℝ) : ℂ) * (κ z)⁻¹ * w' (Φ z)) :=
    fun hw' => contMDiff_mul_C (contMDiff_mul_C hcC (contMDiff_inv_C hκ hκne))
      (hw'.comp Φ.contMDiff)
  refine ⟨fun y => (((c (Φ.symm y) : ℝ) : ℂ)⁻¹ * (κ (Φ.symm y))⁻¹) * u (Φ.symm y),
    transportForm Φ (fun z => ((c z : ℝ) : ℂ)⁻¹ * (κ z)⁻¹) u Du,
    fun y => (((c (Φ.symm y) : ℝ) : ℂ)⁻¹ * (κ (Φ.symm y))⁻¹) * h (Φ.symm y),
    ⟨⟨?_, supported_transport Φ hΦΓ hsupp (fun z => ((c z : ℝ) : ℂ)⁻¹ * (κ z)⁻¹)⟩, hT Φ _ hρ u Du h hh hu, ?_⟩, ?_, ?_⟩
  · exact contMDiff_mul_C (hρ.comp Φ.symm.contMDiff) (hh.comp Φ.symm.contMDiff)
  · intro w' hw' hw0
    rw [greenPair_transfer hn g g' hμ hν Φ hc hκ hcpos hκne conf gA pq hflux hh hsupp hu hw']
    refine hsol _ (hwsm hw') fun z hz => ?_
    have : w' (Φ z) = 0 := hw0 (hbd z hz)
    simp [this]
  · intro x hx
    have h1 : Φ.symm (ι x) = x := by rw [← hΦι hx]; exact Φ.symm_apply_apply x
    have h2 : c x = 1 := hc1 hx
    have h3 : κ x = 1 := hκ1 hx
    simp [h1, h2, h3]
  · rintro a b ⟨ha, hasupp⟩ ⟨hb, hbsupp⟩ hab
    rw [greenPair_transfer hn g g' hμ hν Φ hc hκ hcpos hκne conf gA pq hflux hh hsupp hu hb]
    have hd : greenPair g μ A q u Du
        (fun z => (((c z : ℝ) : ℂ) * (κ z)⁻¹ * b (Φ z)) - a z) = 0 := by
      refine hsol _ ((hwsm hb).sub ha) fun z hz => ?_
      by_cases hzΓ : z ∈ Γ
      · have h2 : c z = 1 := hc1 hzΓ
        have h3 : κ z = 1 := hκ1 hzΓ
        have h4 : a z = b (ι z) := hab hzΓ
        simp [h2, h3, h4, ← hΦι hzΓ]
      · have h5 : a z = 0 := supported_zero hasupp hz hzΓ
        have h6 : b (Φ z) = 0 := by
          refine supported_zero hbsupp (hbd z hz) fun hΔz => hzΓ ?_
          rw [← hΦΓ] at hΔz
          obtain ⟨z', hz', hzz⟩ := hΔz
          rwa [← Φ.injective hzz]
        simp [h5, h6]
    rw [greenPair_eq_integral] at hd
    rw [greenPair_eq_integral, greenPair_eq_integral]
    rw [integral_congr_ae (Filter.Eventually.of_forall fun x =>
      gI_sub g A q u Du (hwsm hb) ha x)] at hd
    rw [integral_sub (integrable_gI g hμ hA hu hq (hwsm hb)) (integrable_gI g hμ hA hu hq ha)] at hd
    exact (sub_eq_zero.mp hd).symm

end LocalCalderon
