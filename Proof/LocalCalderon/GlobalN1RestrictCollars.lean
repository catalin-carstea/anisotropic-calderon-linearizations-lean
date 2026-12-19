module

public import Proof.LocalCalderon.GlobalN1NativeJetTransport
public import Proof.LocalCalderon.GlobalN2PairedCharts
import Mathlib

/-! # Restrict aligned collars while preserving all native coefficient reads -/

@[expose] public section
noncomputable section
namespace LocalCalderon.GlobalN1

open Set LocalCalderon.Global LocalCalderon.Global.Cap LocalCalderon.Global.N2
open scoped ContDiff Manifold Topology
set_option backward.isDefEq.respectTransparency false

variable {m : ℕ} {M N : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) N] [IsManifold (𝓡∂ (m + 1)) ∞ N]

local notation "J" => 𝓡∂ (m + 1)
local notation "F" => E (m + 1)
local notation "Ie" => 𝓘(ℝ, F)
local notation "PChart" => ProductBoundaryChart (m + 1)

theorem modelChartTarget_restrict (D : PChart M) {W : Set (Zt (m + 1) × ℝ)}
    (hW : IsOpen W) (hWD : W ⊆ D.ambient) :
    modelChartTarget (restrictAmbient D hW hWD) =
      (splitL (m + 1) ⁻¹' W) ∩ modelChartTarget D := by
  rw [modelChartTarget_eq_range, modelChartTarget_eq_range, ← inter_assoc, ← preimage_inter,
    inter_eq_left.mpr hWD]
  rfl

theorem modelChartMagneticWithin_mono (A : Form (m + 1) M) (D D' : PChart M)
    (hA : D.ambient ⊆ D'.ambient) (hi : modelChartInverse D = modelChartInverse D')
    {y : F} (hy : y ∈ modelChartTarget D) :
    modelChartMagneticWithin D A y = modelChartMagneticWithin D' A y := by
  have hsub : modelChartTarget D ⊆ modelChartTarget D' := by
    rw [modelChartTarget_eq_range, modelChartTarget_eq_range]
    exact inter_subset_inter_left _ (preimage_mono hA)
  have hz := ((modelChartInverse_contMDiffOn D') y (hsub hy)).mdifferentiableWithinAt (by simp)
  unfold modelChartMagneticWithin
  rw [hi, mfderivWithin_subset hsub (modelChartTarget_uniqueMDiffWithinAt D hy) hz]

variable {g : Metric (m + 1) M} {g' : Metric (m + 1) N}
  {Γ : Set M} {ι : M → N} {x : M}

def AlignedNormalCharts.restrict
    (D : AlignedNormalCharts g g' Γ ι x) {W : Set (Zt (m + 1) × ℝ)}
    (hW : IsOpen W) (hWD : W ⊆ D.L.ambient) (hyW : splitL (m + 1) D.y ∈ W) :
    AlignedNormalCharts g g' Γ ι x := by
  let L := restrictAmbient D.L hW hWD
  have hWD' : W ⊆ D.R.ambient := D.ambient_eq ▸ hWD
  let R := restrictAmbient D.R hW hWD'
  have hyL : D.y ∈ modelChartTarget L := by
    rw [modelChartTarget_restrict]
    exact ⟨hyW, D.y_target⟩
  have htL : L.coord.target ⊆ D.L.coord.target := by
    rw [L.target_eq, D.L.target_eq]
    exact inter_subset_inter_left _ hWD
  have htR (z : F) (hz : z ∈ modelChartTarget R) : z ∈ modelChartTarget D.R := by
    rw [modelChartTarget_restrict] at hz
    exact hz.2
  exact ⟨L, R, D.y, rfl, hyL, D.y_face, D.y_point,
    fun z hz => D.footprint z (htL hz), fun z hz => D.face_eq z (htL hz),
    fun z hz => by
      rw [modelChartGramWithin_mono g L D.L hWD rfl hz]
      have h := hz
      rw [modelChartTarget_restrict] at h
      exact D.normal_left z h.2,
    fun z hz => by
      rw [modelChartGramWithin_mono g' R D.R hWD' rfl hz]
      exact D.normal_right z (htR z hz)⟩

end LocalCalderon.GlobalN1
