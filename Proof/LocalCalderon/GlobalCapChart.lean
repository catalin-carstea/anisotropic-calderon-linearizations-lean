module

public import Proof.LocalCalderon.GlobalDefs
public import Proof.LocalCalderon.GlobalCapVertical
import Mathlib

/-! # Cap construction, part 1: a product boundary chart

The chart at a boundary point is `extChartAt` followed by the linear split
`E n ≃L Z × ℝ`, `x ↦ (x - x₀ e₀, x₀)`, whose second component is the inward height. -/

@[expose] public section
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LocalCalderon.Global.Cap
open Set Filter _root_.Metric
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n]

/-- The boundary hyperplane `x₀ = 0` of `E n`. -/
def bdPlane (n : ℕ) [NeZero n] : Submodule ℝ (LocalCalderon.E n) :=
  LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).toLinearMap

/-- The tangential space as a type. -/
abbrev Zt (n : ℕ) [NeZero n] : Type := ↥(bdPlane n)

theorem mem_bdPlane {x : LocalCalderon.E n} : x ∈ bdPlane n ↔ x 0 = 0 := by
  simp [bdPlane, LinearMap.mem_ker]

/-- Linear split of `E n` into tangential part and inward height. -/
def splitL (n : ℕ) [NeZero n] : LocalCalderon.E n ≃L[ℝ] Zt n × ℝ :=
  ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.prod
      (ContinuousLinearMap.codRestrict
        (ContinuousLinearMap.id ℝ (LocalCalderon.E n) - (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).smulRight (LocalCalderon.axis (0 : Fin n)))
        (bdPlane n) (fun x => by
          rw [mem_bdPlane]
          simp [LocalCalderon.axis]))
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)))
    ((bdPlane n).subtypeL.coprod ((ContinuousLinearMap.id ℝ ℝ).smulRight (LocalCalderon.axis (0 : Fin n))))
    (fun x => by simp [LocalCalderon.axis])
    (fun ⟨z, t⟩ => by
      have hz : (z : LocalCalderon.E n) 0 = 0 := mem_bdPlane.mp z.2
      ext
      · simp [LocalCalderon.axis, hz]
      · simp [LocalCalderon.axis, hz])

theorem splitL_apply_snd (x : LocalCalderon.E n) : (splitL n x).2 = x 0 := rfl

theorem splitL_symm_apply (z : Zt n) (t : ℝ) :
    (splitL n).symm (z, t) = (z : LocalCalderon.E n) + t • LocalCalderon.axis (0 : Fin n) := rfl

theorem splitL_symm_zero (z : Zt n) (t : ℝ) : (splitL n).symm (z, t) 0 = t := by
  have hz : (z : LocalCalderon.E n) 0 = 0 := mem_bdPlane.mp z.2
  simp [splitL_symm_apply, LocalCalderon.axis, hz]


theorem splitL_symm_zero' (q : Zt n × ℝ) : (splitL n).symm q 0 = q.2 := splitL_symm_zero q.1 q.2

section Chart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M]

local notation "J" => 𝓡∂ n
local notation "K" => 𝓘(ℝ, Zt n × ℝ)

-- Adapted from calderon-theorem-1-1 work/Proof/CalderonPatch/CapShift.lean (ProductBoundaryChart)
/-- A boundary chart written as a relatively open subset of a product half space, with
inward height in its second coordinate. -/
structure ProductBoundaryChart (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] where
  coord : PartialEquiv M (Zt n × ℝ)
  open_source : IsOpen coord.source
  ambient : Set (Zt n × ℝ)
  open_ambient : IsOpen ambient
  target_eq : coord.target = ambient ∩ (univ ×ˢ Ici (0 : ℝ))
  smooth : ContMDiffOn (𝓡∂ n) 𝓘(ℝ, Zt n × ℝ) ∞ coord coord.source
  smooth_inverse : ContMDiffOn 𝓘(ℝ, Zt n × ℝ) (𝓡∂ n) ∞ coord.symm coord.target
  interior_iff : ∀ x ∈ coord.source, x ∈ (𝓡∂ n).interior M ↔ 0 < (coord x).2

theorem interior_iff_extChart (p x : M) (hx : x ∈ (extChartAt J p).source) :
    x ∈ (J).interior M ↔ 0 < (extChartAt J p x) 0 := by
  have h₁ := (J).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas _ p)
    (by simpa only [extChartAt_source] using hx)
  change x ∈ (J).interior M ↔ extChartAt J p x ∈ interior (extChartAt J p).target at h₁
  rw [h₁, extChartAt_target]
  have hW : IsOpen ((J).symm ⁻¹' (chartAt (EuclideanHalfSpace n) p).target) :=
    (chartAt (EuclideanHalfSpace n) p).open_target.preimage (J).continuous_symm
  rw [interior_inter, hW.interior_eq, interior_range_modelWithCornersEuclideanHalfSpace]
  constructor
  · intro h; exact h.2
  · intro h
    refine ⟨?_, h⟩
    have := (extChartAt J p).map_source hx
    rw [extChartAt_target] at this
    exact this.1

/-- The product chart at a point. -/
def productChartAt (p : M) : ProductBoundaryChart n M where
  coord := (extChartAt J p).trans (splitL n).toEquiv.toPartialEquiv
  open_source := by
    rw [PartialEquiv.trans_source]
    simpa using isOpen_extChartAt_source (I := J) p
  ambient := (splitL n).symm ⁻¹' ((J).symm ⁻¹' (chartAt (EuclideanHalfSpace n) p).target)
  open_ambient := ((chartAt (EuclideanHalfSpace n) p).open_target.preimage (J).continuous_symm).preimage
    (splitL n).symm.continuous
  target_eq := by
    ext q
    simp only [PartialEquiv.trans_target, extChartAt_target, mem_inter_iff, mem_preimage,
      mem_prod, mem_univ, true_and, mem_Ici]
    simp only [Equiv.toPartialEquiv_target, Equiv.toPartialEquiv_symm_apply, mem_univ, true_and,
      range_modelWithCornersEuclideanHalfSpace, mem_ofPred_eq]
    rw [show ((splitL n).toEquiv.symm q) = (splitL n).symm q from rfl, splitL_symm_zero']
  smooth := by
    have h := ((splitL n).contDiff.contMDiff (n := ∞)).comp_contMDiffOn
      (contMDiffOn_extChartAt (I := J) (x := p))
    exact h.mono (by intro x hx; rw [PartialEquiv.trans_source] at hx; simpa only [extChartAt_source] using hx.1)
  smooth_inverse := by
    refine (contMDiffOn_extChartAt_symm (I := J) p).comp
      ((splitL n).symm.contDiff.contMDiff (n := ∞)).contMDiffOn ?_
    intro q hq
    exact hq.2
  interior_iff := by
    intro x hx
    rw [PartialEquiv.trans_source] at hx
    exact interior_iff_extChart p x hx.1

end Chart

end LocalCalderon.Global.Cap
