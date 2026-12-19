module

public import Proof.LocalCalderon.GlobalG11Converse
import Proof.LocalCalderon.GlobalPatchG3Weak
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables

@[expose] public section
noncomputable section

namespace LocalCalderon.Global.G11
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal
set_option linter.unusedSectionVars false

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

local notation "J" => 𝓡∂ n
local notation "Ie" => 𝓘(ℝ, E n)

/-- The part of a preferred chart's target lying over the interior patch. -/
def chartOverlap (c : CoordPatch n M) (p : M) : Opens (E n) :=
  ⟨interior (extChartAt J p).target ∩ (extChartAt J p).symm ⁻¹' (c.φ '' (c.U : Set (E n))),
    ((continuousOn_extChartAt_symm (I := J) p).mono interior_subset).isOpen_inter_preimage
      isOpen_interior c.isOpen_image⟩

/-- The reverse chart transition to the coordinates of the interior patch. -/
def chartPull (c : CoordPatch n M) (p : M) : E n → E n :=
  c.ψ ∘ (extChartAt J p).symm

theorem chartPull_mem (c : CoordPatch n M) (p : M) {z : E n}
    (hz : z ∈ chartOverlap c p) : chartPull c p z ∈ c.U := by
  obtain ⟨y, hy, he⟩ := hz.2
  change c.ψ ((extChartAt J p).symm z) ∈ (c.U : Set (E n))
  simpa only [← he, c.left_inv y hy] using hy

theorem chartPull_contDiffOn (c : CoordPatch n M) (p : M) :
    ContDiffOn ℝ ∞ (chartPull c p) (chartOverlap c p) := by
  apply contMDiffOn_iff_contDiffOn.mp
  exact c.inv_smooth.comp ((contMDiffOn_extChartAt_symm (I := J) p).mono
    (fun _ hz => interior_subset hz.1)) (fun _ hz => hz.2)

theorem chartPull_right_inv (c : CoordPatch n M) (p : M) {y : E n}
    (hy : y ∈ GP.W c p) : chartPull c p ((extChartAt J p ∘ c.φ) y) = y := by
  unfold chartPull
  simp only [Function.comp_apply, (extChartAt J p).left_inv hy.2, c.left_inv y hy.1]

theorem chartPull_left_inv (c : CoordPatch n M) (p : M) {z : E n}
    (hz : z ∈ chartOverlap c p) : (extChartAt J p ∘ c.φ) (chartPull c p z) = z := by
  obtain ⟨y, hy, he⟩ := hz.2
  have hf : c.φ (chartPull c p z) = (extChartAt J p).symm z := by
    simp only [chartPull, Function.comp_apply, ← he, c.left_inv y hy]
  rw [Function.comp_apply, hf, (extChartAt J p).right_inv (interior_subset hz.1)]

theorem chartPull_mapsTo (c : CoordPatch n M) (p : M) :
    MapsTo (chartPull c p) (chartOverlap c p) (GP.W c p) := by
  intro z hz
  obtain ⟨y, hy, he⟩ := hz.2
  have h : chartPull c p z = y := by
    simp only [chartPull, Function.comp_apply, ← he, c.left_inv y hy]
  rw [h]
  refine ⟨hy, ?_⟩
  change c.φ y ∈ (extChartAt J p).source
  rw [he]
  exact (extChartAt J p).map_target (interior_subset hz.1)

theorem chartPull_det_ne (c : CoordPatch n M) (p : M) {z : E n}
    (hz : z ∈ chartOverlap c p) : (fderiv ℝ (chartPull c p) z).det ≠ 0 := by
  have h₁ := ((chartPull_contDiffOn c p z hz).contDiffAt
    ((chartOverlap c p).isOpen.mem_nhds hz)).differentiableAt (by simp)
  have hy := chartPull_mapsTo c p hz
  have h₂ := ((GP.contDiffOn_chi c p _ hy).contDiffAt
    ((GP.isOpen_W c p).mem_nhds hy)).differentiableAt (by simp)
  have he : (extChartAt J p ∘ c.φ) ∘ chartPull c p =ᶠ[𝓝 z] id := by
    filter_upwards [(chartOverlap c p).isOpen.mem_nhds hz] with y hy
    exact chartPull_left_inv c p hy
  have eq := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ h₂ h₁, fderiv_id] at eq
  have heq := congrArg ContinuousLinearMap.det eq
  change LinearMap.det (_ ∘ₗ _) = LinearMap.det (LinearMap.id : E n →ₗ[ℝ] E n) at heq
  rw [LinearMap.det_comp, LinearMap.det_id] at heq
  exact right_ne_zero_of_mul (heq.trans_ne one_ne_zero)

theorem chartPull_value (c : CoordPatch n M) (p : M) (u : E n → ℂ) {z : E n}
    (hz : z ∈ chartOverlap c p) :
    patchExt c u ((extChartAt J p).symm z) = u (chartPull c p z) := by
  obtain ⟨y, hy, he⟩ := hz.2
  rw [← he, patchExt_apply c u hy]
  simp only [chartPull, Function.comp_apply, ← he, c.left_inv y hy]

theorem chartPull_jet (c : CoordPatch n M) (p : M) (Du : E n → E n →L[ℝ] ℂ)
    {z : E n} (hz : z ∈ chartOverlap c p) (i : Fin n) :
    patchForm c Du ((extChartAt J p).symm z) (frame p z i) =
      Du (chartPull c p z) (fderiv ℝ (chartPull c p) z (axis i)) := by
  let e := extChartAt J p
  have hzT : z ∈ interior e.target := hz.1
  have hx : (extChartAt J p).symm z ∈ c.φ '' (c.U : Set (E n)) := hz.2
  have hT : e.target ∈ 𝓝 z := mem_interior_iff_mem_nhds.mp hzT
  have hR : range J ∈ 𝓝 z := Filter.mem_of_superset hT (extChartAt_target_subset_range p)
  have he : MDifferentiableAt Ie J e.symm z :=
    ((contMDiffOn_extChartAt_symm (I := J) (n := ∞) p z (interior_subset hzT)).contMDiffAt
      hT).mdifferentiableAt (by simp)
  have hψ : MDifferentiableAt J Ie c.ψ (e.symm z) :=
    ((c.inv_smooth _ hx).contMDiffAt (c.isOpen_image.mem_nhds hx)).mdifferentiableAt (by simp)
  have hc := mfderiv_comp z hψ he
  change mfderiv Ie Ie (chartPull c p) z = _ at hc
  have hc' : fderiv ℝ (chartPull c p) z =
      (mfderiv J Ie c.ψ (e.symm z)).comp (mfderiv Ie J e.symm z) := by
    rw [mfderiv_eq_fderiv] at hc
    exact hc
  simp only [patchForm, ite_eq_left hx, frame]
  rw [mfderivWithin_of_mem_nhds hR, hc']
  rfl

end LocalCalderon.Global.G11
