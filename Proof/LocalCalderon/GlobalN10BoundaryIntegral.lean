module

public import Proof.LocalCalderon.GlobalN10WeakTransfer
import Proof.LocalCalderon.GlobalN10BoundaryGauge
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.Riemannian.Boundary.OutwardUnitNormal
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import Mathlib

/-! # N10: smooth boundary tests determine a continuous conormal density -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.N10

open Filter Set MeasureTheory Bundle
open scoped ContDiff Manifold Topology InnerProductSpace

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

local notation "J" => 𝓡∂ (m + 1)
local notation "Ib" => 𝓘(ℝ, E m)
local notation "Rr" => 𝓘(ℝ, ℝ)
local notation "Cc" => 𝓘(ℝ, ℂ)

def normalDerivative (g : Metric (m + 1) M) (c : M → ℝ) (x : (J).boundary M) : ℝ :=
  let := g.rb
  have := g.isContinuousRiemannianBundle
  ⟪grad g c (x : M), TauCeti.outwardUnitNormal x⟫_ℝ

theorem continuous_normalDerivative (g : Metric (m + 1) M) {c : M → ℝ}
    (hc : ContMDiff J Rr ∞ c) : Continuous (normalDerivative g c) := by
  letI := g.rb
  haveI := g.isContinuousRiemannianBundle
  haveI := g.isContMDiffRiemannianBundle
  haveI := TauCeti.isManifold_boundary (n := m) (k := ∞) M
  have ht : ContMDiff Ib J ∞ (Subtype.val : (J).boundary M → M) :=
    (TauCeti.isSmoothEmbedding_subtypeVal_boundary (n := m) (k := ∞) M).contMDiff
  haveI : IsManifold J ((1 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  exact ((((contMDiff_grad g hc).comp ht).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).inner_bundle
    (TauCeti.contMDiff_outwardUnitNormal (n := m) (k := 1))).continuous

theorem boundary_integral_localizes (g : Metric (m + 1) M)
    {Γ : Set M} (hΓ : Patch (m + 1) Γ) {F : (J).boundary M → ℝ} (hF : Continuous F)
    (h : ∀ v : M → ℝ, ContMDiff J Rr ∞ v → Supported (n := m + 1) Γ v →
      letI := g.rb
      haveI := g.isContinuousRiemannianBundle
      (∫ x : (J).boundary M, v x * F x ∂TauCeti.halfSpaceBoundaryVolume (n := m) (M := M)) = 0) :
    ∀ x : (J).boundary M, (x : M) ∈ Γ → F x = 0 := by
  letI := g.rb
  haveI := g.isContinuousRiemannianBundle
  haveI := TauCeti.isManifold_boundary (n := m) (k := 1) M
  let μ : Measure ((J).boundary M) := TauCeti.halfSpaceBoundaryVolume (n := m) (M := M)
  haveI : μ.IsOpenPosMeasure := by
    dsimp only [μ]
    rw [TauCeti.halfSpaceBoundaryVolume_eq_riemannianVolume]
    infer_instance
  haveI : CompactSpace ((J).boundary M) := isCompact_iff_compactSpace.1
    ((J).isClosed_boundary (n := ∞) (by simp)).isCompact
  intro x hx
  by_contra hx0
  let V : Set ((J).boundary M) := {y | 0 < F x * F y} ∩ Subtype.val ⁻¹' Γ
  have hV : IsOpen V := (isOpen_lt continuous_const (continuous_const.mul hF)).inter hΓ.2.2
  have hxV : x ∈ V := ⟨mul_self_pos.2 hx0, hx⟩
  obtain ⟨O, hO, hEq⟩ := isOpen_induced_iff.1 hV
  have hxO : (x : M) ∈ O := by
    change x ∈ Subtype.val ⁻¹' O
    rwa [hEq]
  obtain ⟨v, hv, hv₁, _, hvO, hvpos⟩ :=
    (isCompact_singleton (x := (x : M))).exists_contMDiff_one_nhds_tsupport_subset J hO
      (singleton_subset_iff.mpr hxO)
  have hvx : v x = 1 := hv₁.self_of_nhdsSet _ (mem_singleton (x : M))
  have hs : Supported (n := m + 1) Γ v := by
    intro y hy
    have hyO : y ∈ Subtype.val ⁻¹' O := hvO (tsupport_comp_subset_preimage v continuous_subtypeVal hy)
    have hyV : y ∈ V := by rwa [← hEq]
    exact hyV.2
  have hzero : (∫ y : (J).boundary M, v y * F y ∂μ) = 0 := h v hv hs
  let f : (J).boundary M → ℝ := fun y => v y * (F x * F y)
  have hf : Continuous f := (hv.continuous.comp continuous_subtypeVal).mul (continuous_const.mul hF)
  have hfi : Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hfn (y : (J).boundary M) : 0 ≤ f y := by
    by_cases hy : (y : M) ∈ O
    · have hyV : y ∈ V := hEq ▸ hy
      exact mul_nonneg (hvpos y).1 hyV.1.le
    · have hz : v y = 0 := image_eq_zero_of_notMem_tsupport (fun hz => hy (hvO hz))
      simp [f, hz]
  have hfx : f x ≠ 0 := by
    dsimp [f]
    rw [hvx, one_mul]
    exact mul_ne_zero hx0 hx0
  have hFpos : 0 < ∫ y, f y ∂μ :=
    integral_pos_of_integrable_nonneg_ne_zero hf hfi hfn hfx
  have hFzero : (∫ y, f y ∂μ) = 0 := by
    have he : f = fun y : (J).boundary M => F x * (v y * F y) := by funext y; simp [f, mul_left_comm]
    rw [he, integral_const_mul, hzero, mul_zero]
  exact hFpos.ne' hFzero

theorem boundary_integral_eq_zero_on (g : Metric (m + 1) M) {Γ : Set M}
    {c : M → ℝ} {h w : M → ℂ} (hw : Supported (n := m + 1) Γ w)
    (hν : ∀ x : (J).boundary M, (x : M) ∈ Γ → normalDerivative g c x = 0) :
    gaugeBoundaryIntegral g c h (fun x => (c x : ℂ)⁻¹ * w x) = 0 := by
  unfold gaugeBoundaryIntegral
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : (x : M) ∈ Γ
  · have hz := hν x hx
    change (h x * ((c x : ℂ)⁻¹ * w x) * (normalDerivative g c x : ℂ)) = 0
    simp [hz]
  · simp [supported_zero hw x.2 hx]

end LocalCalderon.Global.N10
