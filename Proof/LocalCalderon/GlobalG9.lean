module

public import Proof.LocalCalderon.GlobalDefs
public import Proof.LocalCalderon.GlobalG9Local
import Mathlib

/-! # G9: the Seeley extension `halfSpace_h2_extend`

Strategy: a weighted second-order reflection (nodes `1, 2`, weights `3, -2`; the normal
derivative is reflected with weights `-3, 4`) preserves `H²` globally (`GlobalG9Seeley`).
Localization to the open set `V` is done with the smooth weight `θ` of `GlobalG9Theta` and
a gluing over balls (`GlobalG9Glue`). -/

@[expose] public section
noncomputable section
namespace LocalCalderon.G9
open Set MeasureTheory Filter TopologicalSpace TauCeti
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n]

-- Adapted from Proof/LocalCalderon/RellichChart.lean (anisotropic-calderon-linearizations)
theorem volume_face_null : volume {y : E n | y 0 = 0} = 0 := by
  have hne : LinearMap.ker (EuclideanSpace.proj (0 : Fin n) : E n →L[ℝ] ℝ).toLinearMap ≠ ⊤ := by
    intro htop
    have : (axis (0 : Fin n) : E n) ∈ LinearMap.ker
        (EuclideanSpace.proj (0 : Fin n) : E n →L[ℝ] ℝ).toLinearMap := by rw [htop]; trivial
    simp [axis] at this
  have := Measure.addHaar_submodule (volume : Measure (E n)) _ hne
  convert this using 2
  ext y
  simp

/-- The extension theorem without the manifold. -/
theorem extension_core (V : Opens (E n)) (u : E n → ℂ) (d : Fin n → E n → ℂ)
    (dd : Fin n → Fin n → E n → ℂ)
    (hu : LocalL2 ((V : Set (E n)) ∩ range (𝓡∂ n)) u)
    (hd : ∀ i, LocalCalderon.WeakPartial ((V : Set (E n)) ∩ range (𝓡∂ n)) i u (d i))
    (hdd : ∀ i j, LocalCalderon.WeakPartial ((V : Set (E n)) ∩ range (𝓡∂ n)) j (d i) (dd i j)) :
    ∃ (w : E n → ℂ) (Dw : E n → E n →L[ℝ] ℂ) (D2w : E n → E n →L[ℝ] E n →L[ℝ] ℂ),
      H2Loc V w Dw D2w ∧ w =ᵐ[volume.restrict ((V : Set (E n)) ∩ range (𝓡∂ n))] u := by
  have hR : range (𝓡∂ n) = (Hs : Set (E n)) := range_modelWithCornersEuclideanHalfSpace n
  have hI : interior ((V : Set (E n)) ∩ range (𝓡∂ n)) = (V : Set (E n)) ∩ up := by
    rw [interior_inter, V.isOpen.interior_eq, interior_range_modelWithCornersEuclideanHalfSpace]
    rfl
  have e : (⟨interior ((V : Set (E n)) ∩ range (𝓡∂ n)), isOpen_interior⟩ : Opens (E n)) =
      V ⊓ upO n := Opens.ext hI
  rw [hR] at hu hd hdd
  have hd' : ∀ i, LocalL2 ((V : Set (E n)) ∩ Hs) (d i) := fun i => (hd i).1
  have hdd' : ∀ i j, LocalL2 ((V : Set (E n)) ∩ Hs) (dd i j) := fun i j => (hdd i j).1
  have hdata : H2Data V u d dd := by
    refine ⟨hu, hd', hdd', ?_, ?_⟩
    · intro i
      have := (hd i).2
      rw [hR] at e
      rw [← e]; exact this
    · intro i j
      have := (hdd i j).2
      rw [hR] at e
      rw [← e]; exact this
  obtain ⟨θ, hθ, hθ1, hθ0⟩ := exists_theta V
  obtain ⟨D, DD, hH, l2w, l2D, l2DD⟩ := (localH2_of_data hdata hθ hθ1 hθ0).glue
  refine ⟨wdef θ u, jet1 D, jet2 DD, h2loc_of_components hH l2w l2D l2DD, ?_⟩
  have hmeas : MeasurableSet ((V : Set (E n)) ∩ range (𝓡∂ n)) := by
    rw [hR]; exact V.isOpen.measurableSet.inter isClosed_Hs.measurableSet
  rw [Filter.EventuallyEq, ae_restrict_iff' hmeas]
  have hnull : ∀ᵐ z ∂(volume : Measure (E n)), z ∉ {y : E n | y 0 = 0} :=
    measure_eq_zero_iff_ae_notMem.1 volume_face_null
  filter_upwards [hnull] with z hz hzm
  rw [hR] at hzm
  have hz0 : 0 < z 0 := lt_of_le_of_ne hzm.2 (fun h => hz h.symm)
  unfold wdef
  rw [indicator_of_mem (show z ∈ (up : Set (E n)) from hz0), Rr_of_nonneg u hz0.le]
  simp

end LocalCalderon.G9

namespace LocalCalderon.Global
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} [NeZero n]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

/-- G9 (Seeley extension). -/
theorem halfSpace_h2_extend : halfSpace_h2_extendStmt n M := by
  intro _ _ _ _ _ _ V u d dd hu hd hdd
  exact LocalCalderon.G9.extension_core V u d dd hu hd hdd

end LocalCalderon.Global
