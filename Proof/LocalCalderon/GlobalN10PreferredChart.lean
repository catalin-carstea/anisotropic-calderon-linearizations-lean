module

public import Proof.LocalCalderon.GlobalN10LocalGauge
public import Proof.LocalCalderon.GlobalDefs
public import TauCeti.Geometry.Manifold.PullbackGroupoid
import Proof.LocalCalderon.GlobalN4Response
import Proof.LocalCalderon.GlobalT12DefiningAnalytic
import Proof.LocalCalderon.GaugeSufficiencyLaplace
import Proof.LocalCalderon.GaugeSufficiencyDeriv
import Proof.LocalCalderon.GlobalT1FormLocal
import Proof.LocalCalderon.GlobalPatchMetric
import Mathlib

/-! # N10: read the density identities in the preferred interior chart -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.N10

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open Filter Set MeasureTheory Matrix LocalCalderon.Thm21 TopologicalSpace
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

local notation "J" => 𝓡∂ n
local notation "Ie" => 𝓘(ℝ, E n)
local notation "Cc" => 𝓘(ℝ, ℂ)
local notation "Rr" => 𝓘(ℝ, ℝ)

/-- The translated preferred chart on the full interior of its coordinate image.
The construction follows the centered chart used for electric contact. -/
def preferredPatch (z : M) (p : E n) (hp : p ∈ interior (extChartAt J z).target) :
    CoordPatch n M := by
  let e := extChartAt J z
  let V := interior e.target
  let U : Opens (E n) := ⟨(fun y => y + p) ⁻¹' V, isOpen_interior.preimage
    (continuous_id.add continuous_const)⟩
  have hU : (0 : E n) ∈ U := by simpa [U, V, e] using hp
  have hmap : MapsTo (fun y => y + p) (U : Set (E n)) e.target :=
    fun _ hy => interior_subset hy
  have he : ContMDiffOn J 𝓘(ℝ, E n) ∞ e e.source := by
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt
  have himage : (fun y => e.symm (y + p)) '' (U : Set (E n)) = e.source ∩ e ⁻¹' V := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨e.map_target (hmap hy), by
        change e (e.symm (y + p)) ∈ V
        rw [e.right_inv (hmap hy)]
        exact hy⟩
    · rintro ⟨hx, hxV⟩
      refine ⟨e x - p, ?_, ?_⟩
      · change e x - p + p ∈ V
        simpa using hxV
      · simpa using e.left_inv hx
  refine ⟨U, hU, fun y => e.symm (y + p), fun x => e x - p, ?_, ?_, ?_, ?_, ?_⟩
  · exact (contMDiffOn_extChartAt_symm z).comp
      (contDiff_id.add contDiff_const).contMDiff.contMDiffOn hmap
  · rw [himage]
    exact (contDiff_id.sub contDiff_const).contMDiff.comp_contMDiffOn (he.mono inter_subset_left)
  · intro y hy
    rw [e.right_inv (hmap hy)]
    exact add_sub_cancel_right y p
  · rw [himage]
    exact he.continuousOn.isOpen_inter_preimage (isOpen_extChartAt_source z) isOpen_interior
  · rw [himage]
    rintro x ⟨hx, hxV⟩
    exact ((J).mem_interior_iff_extChartAt_mem_interior_range (n := ∞) (by simp) hx).mpr
      (interior_mono (extChartAt_target_subset_range z) hxV)



theorem preferredPatch_frame (p : M) {z : E n} (hz : z ∈ interior (extChartAt J p).target)
    {y : E n} (hy : y ∈ (preferredPatch p z hz).U) (i : Fin n) :
    (mfderiv Ie J (preferredPatch p z hz).φ y (axis i) : E n) =
      (frame p (y + z) i : E n) := by
  let e := extChartAt J p
  have hT : y + z ∈ interior e.target := hy
  have hr : range J ∈ 𝓝 (y + z) := mem_of_superset
    (isOpen_interior.mem_nhds hT) (interior_subset.trans (extChartAt_target_subset_range p))
  have hs : MDifferentiableAt Ie J e.symm (y + z) :=
    (mdifferentiableWithinAt_chart_symm p (interior_subset hT)).mdifferentiableAt hr
  have ht : HasFDerivAt (fun t : E n => t + z) (ContinuousLinearMap.id ℝ (E n)) y :=
    (hasFDerivAt_id y).add_const z
  have h := mfderiv_comp y hs ht.differentiableAt.mdifferentiableAt
  change (mfderiv Ie J (e.symm ∘ fun t : E n => t + z) y (axis i) : E n) =
    (mfderivWithin Ie J e.symm (range J) (y + z) (axis i) : E n)
  rw [mfderivWithin_of_mem_nhds hr, h, mfderiv_eq_fderiv, ht.fderiv]
  rfl

theorem preferredPatch_metric (g : Metric n M) (p : M) {z : E n}
    (hz : z ∈ interior (extChartAt J p).target) {y : E n}
    (hy : y ∈ (preferredPatch p z hz).U) :
    pullMetric g (preferredPatch p z hz).φ y = coeff g p (y + z) := by
  ext i j
  exact congrArg₂ (fun v w => g.inner ((extChartAt J p).symm (y + z)) v w)
    (preferredPatch_frame p hz hy i) (preferredPatch_frame p hz hy j)

theorem preferred_covFlux (g : Metric n M) (p : M) {z : E n}
    (hz : z ∈ interior (extChartAt J p).target) (c : M → ℝ)
    (hc : ContMDiff J Rr ∞ c) (i : Fin n) {y : E n}
    (hy : y ∈ (preferredPatch p z hz).U) :
    covFlux (pullMetric g (preferredPatch p z hz).φ) 0
      (fun t => (c ((preferredPatch p z hz).φ t) : ℂ)) i y =
      (flux g c p i (y + z) : ℂ) := by
  let e := extChartAt J p
  have hT : y + z ∈ interior e.target := hy
  have hv : DifferentiableAt ℝ (c ∘ e.symm) (y + z) :=
    (((T1Form.contDiffOn_read hc p).mono interior_subset).contDiffAt
      (isOpen_interior.mem_nhds hT)).differentiableAt (by simp)
  have hd1 (j : Fin n) :
      d1 (fun t => (c ((preferredPatch p z hz).φ t) : ℂ)) j y =
        Complex.ofReal (fderiv ℝ (c ∘ e.symm) (y + z) (axis j)) := by
    change fderiv ℝ (fun t => (Complex.ofRealCLM ∘ c ∘ e.symm) (t + z)) y (axis j) = _
    rw [fderiv_comp_add_right, fderiv_comp (y + z) Complex.ofRealCLM.differentiableAt hv,
      Complex.ofRealCLM.fderiv]
    rfl
  unfold covFlux flux
  simp only [covGrad, Pi.zero_apply, mul_zero, zero_mul, add_zero, Dg, Jg,
    preferredPatch_metric g p hz hy, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, hd1, mul_assoc]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [T1Form.fderiv_read_axis hc p hT j]

theorem preferred_flux_differentiable (g : Metric n M) (p : M) {c : M → ℝ}
    (hc : ContMDiff J Rr ∞ c) {z : E n} (hz : z ∈ interior (extChartAt J p).target)
    (i : Fin n) : DifferentiableAt ℝ (flux g c p i) z := by
  let d := preferredPatch p z hz
  have hd : ContDiffOn ℝ ∞ (fun t => (c (d.φ t) : ℂ)) d.U :=
    contMDiffOn_iff_contDiffOn.1 ((contMDiff_ofReal_C hc).comp_contMDiffOn d.smooth)
  have hg : SmoothElliptic d.U (pullMetric g d.φ) :=
    ⟨GP.pullMetric_contDiffOn g d, fun _ hy => GP.pullMetric_posDef g d hy⟩
  have he : covFlux (pullMetric g d.φ) 0 (fun t => (c (d.φ t) : ℂ)) i =ᶠ[𝓝 (0 : E n)]
      fun t => (flux g c p i (t + z) : ℂ) := by
    filter_upwards [d.U.isOpen.mem_nhds d.zero_mem] with y hy
    exact preferred_covFlux g p hz c hc i hy
  have hdiff := (diff_covFlux (d.U.isOpen.mem_nhds d.zero_mem) hg
    (A := 0) (fun _ => contDiffOn_const) hd i).congr_of_eventuallyEq he.symm
  have hreal : DifferentiableAt ℝ (fun t => flux g c p i (t + z)) (0 : E n) := by
    have hcomp := Complex.reCLM.differentiableAt.comp (0 : E n) hdiff
    convert hcomp using 1
    funext t
    exact (Complex.ofReal_re _).symm
  have hsub : HasFDerivAt (fun t : E n => t - z) (ContinuousLinearMap.id ℝ (E n)) z :=
    (hasFDerivAt_id z).sub_const z
  have hread : DifferentiableAt ℝ (fun t => flux g c p i (t + z)) (z - z) := by
    simpa only [sub_self] using hreal
  have hcomp := hread.comp (f := fun t : E n => t - z) z hsub.differentiableAt
  convert hcomp using 1
  funext t
  change flux g c p i t = flux g c p i (t - z + z)
  rw [sub_add_cancel]

theorem preferred_covDiv_laplace (g : Metric n M) (p : M)
    {c : M → ℝ} (hc : ContMDiff J Rr ∞ c)
    (hz : extChartAt J p p ∈ interior (extChartAt J p).target) :
    let d := preferredPatch p (extChartAt J p p) hz
    covDiv 0 (covFlux (pullMetric g d.φ) 0 (fun y => (c (d.φ y) : ℂ))) 0 =
      (Jg (pullMetric g d.φ) 0 : ℂ) * (laplace g c p : ℂ) := by
  let d := preferredPatch p (extChartAt J p p) hz
  change covDiv 0 (covFlux (pullMetric g d.φ) 0 (fun y => (c (d.φ y) : ℂ))) 0 = _
  let z := extChartAt J p p
  have hr : range J ∈ 𝓝 z := mem_of_superset
    (isOpen_interior.mem_nhds hz) (interior_subset.trans (extChartAt_target_subset_range p))
  have hev (i : Fin n) : covFlux (pullMetric g d.φ) 0 (fun y => (c (d.φ y) : ℂ)) i
      =ᶠ[𝓝 (0 : E n)] fun y => (flux g c p i (y + z) : ℂ) := by
    filter_upwards [d.U.isOpen.mem_nhds d.zero_mem] with y hy
    exact preferred_covFlux (n := n) g p hz c hc i (y := y) hy
  have hfluxd := preferred_flux_differentiable g p hc hz
  unfold covDiv laplace
  simp only [Pi.zero_apply, mul_zero, zero_mul, add_zero]
  have hd (i : Fin n) : d1 (covFlux (pullMetric g d.φ) 0 (fun y => (c (d.φ y) : ℂ)) i) i 0 =
      (fderivWithin ℝ (flux g c p i) (range J) z (axis i) : ℂ) := by
    unfold d1
    rw [(hev i).fderiv_eq]
    change fderiv ℝ (fun y => (Complex.ofReal ∘ flux g c p i) (y + z)) 0 (axis i) = _
    rw [fderiv_comp_add_right, zero_add, fderivWithin_of_mem_nhds hr]
    rw [show (Complex.ofReal ∘ flux g c p i) = Complex.ofRealCLM ∘ flux g c p i from rfl,
      fderiv_comp z Complex.ofRealCLM.differentiableAt (hfluxd i), Complex.ofRealCLM.fderiv]
    rfl
  simp_rw [hd]
  rw [← Complex.ofReal_sum, ← Complex.ofReal_mul]
  congr 1
  have hm := preferredPatch_metric g p hz d.zero_mem
  change pullMetric g d.φ 0 = _ at hm
  rw [zero_add] at hm
  rw [Jg, hm, mul_div_cancel₀]
  · exact (Real.sqrt_pos.2 (coeff_det_pos g p (mem_extChartAt_target p))).ne'

end LocalCalderon.Global.N10
