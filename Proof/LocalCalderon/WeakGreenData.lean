module

public import Proof.LocalCalderon.Magnetic
public import Proof.LocalCalderon.WeakGreenHalf
public import Proof.LocalCalderon.WeakGreenChart
public import Proof.LocalCalderon.WeakGreenLp
import Mathlib

/-! Chart data for the zero-trace part `u - h` of an `H2Trace`: `L²` bounds, and the
integration-by-parts identities in all directions (direction `0` from the hypothesis, tangential
directions from the weak derivative via `byParts_tangential`). -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon
open Bundle Set MeasureTheory Filter
open scoped ContDiff Manifold Topology

section HPart

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]

/-- The derivative of `h` along the `k`-th chart frame vector, in chart coordinates. -/
def dhk (h : M → ℂ) (p : M) (k : Fin (m + 1)) (z : E (m + 1)) : ℂ :=
  show ℂ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) h ((extChartAt (𝓡∂ (m + 1)) p).symm z) (frame p z k)

theorem dhk_eq_fderivWithin (h : M → ℂ) (p : M) {z : E (m + 1)}
    (hz : z ∈ (extChartAt (𝓡∂ (m + 1)) p).target) (k : Fin (m + 1)) :
    dhk h p k z = fderivWithin ℝ (h ∘ (extChartAt (𝓡∂ (m + 1)) p).symm) (range (𝓡∂ (m + 1))) z
      (axis k) := by
  have := (stdB m).fderivWithin_comp_extChartAt_symm_apply p hz h k
  rw [stdB_apply] at this
  rw [this, localFrame_stdB p hz k]
  rfl

theorem contDiffOn_comp_symm {h : M → ℂ} (hh : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ h) (p : M) :
    ContDiffOn ℝ ∞ (h ∘ (extChartAt (𝓡∂ (m + 1)) p).symm) (extChartAt (𝓡∂ (m + 1)) p).target := by
  have h1 := hh.contMDiffOn (s := Set.univ)
  have h2 := h1.comp (contMDiffOn_extChartAt_symm (I := 𝓡∂ (m + 1)) p)
    (fun _ _ => mem_univ _)
  exact contMDiffOn_iff_contDiffOn.mp h2

theorem fderivWithin_target_eq (f : E (m + 1) → ℂ) (p : M) {z : E (m + 1)}
    (hz : z ∈ (extChartAt (𝓡∂ (m + 1)) p).target) :
    fderivWithin ℝ f (extChartAt (𝓡∂ (m + 1)) p).target z =
      fderivWithin ℝ f (range (𝓡∂ (m + 1))) z := by
  obtain ⟨O, hO, hOT⟩ := extChartAt_target_eq_inter (m := m) (M := M) p
  have hzO : z ∈ O := by rw [hOT] at hz; exact hz.1
  rw [hOT, inter_comm]
  exact fderivWithin_inter (hO.mem_nhds hzO)

theorem continuousOn_dhk {h : M → ℂ} (hh : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ h) (p : M)
    (k : Fin (m + 1)) : ContinuousOn (dhk h p k) (extChartAt (𝓡∂ (m + 1)) p).target := by
  obtain ⟨O, hO, hOT⟩ := extChartAt_target_eq_inter (m := m) (M := M) p
  have hud : UniqueDiffOn ℝ (extChartAt (𝓡∂ (m + 1)) p).target := by
    rw [hOT, inter_comm]; exact (𝓡∂ (m + 1)).uniqueDiffOn.inter hO
  have hc := (contDiffOn_comp_symm hh p).continuousOn_fderivWithin hud (by simp)
  have hc2 : ContinuousOn (fun z => fderivWithin ℝ (h ∘ (extChartAt (𝓡∂ (m + 1)) p).symm)
      (extChartAt (𝓡∂ (m + 1)) p).target z (axis k)) (extChartAt (𝓡∂ (m + 1)) p).target :=
    hc.clm_apply continuousOn_const
  refine hc2.congr fun z hz => ?_
  beta_reduce
  rw [dhk_eq_fderivWithin h p hz k, fderivWithin_target_eq _ p hz]

theorem localL2_comp_symm {h : M → ℂ} (hh : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ h) (p : M) :
    LocalL2 (extChartAt (𝓡∂ (m + 1)) p).target (fun z => h ((extChartAt (𝓡∂ (m + 1)) p).symm z)) :=
  localL2_of_continuousOn (contDiffOn_comp_symm hh p).continuousOn

theorem hasWeakLineDerivOn_dhk {h : M → ℂ} (hh : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ h) (p : M)
    (k : Fin (m + 1)) :
    TauCeti.HasWeakLineDerivOn volume
      ⟨interior (extChartAt (𝓡∂ (m + 1)) p).target, isOpen_interior⟩
      (fun z => h ((extChartAt (𝓡∂ (m + 1)) p).symm z)) (dhk h p k) (axis k) := by
  have hC : ContDiffOn ℝ 1
      (h ∘ (extChartAt (𝓡∂ (m + 1)) p).symm) (interior (extChartAt (𝓡∂ (m + 1)) p).target) :=
    ((contDiffOn_comp_symm hh p).of_le (by simp)).mono interior_subset
  have hw := (ContDiffOn.hasWeakFDerivOn_fderiv (μ := volume)
    (Ω := ⟨interior (extChartAt (𝓡∂ (m + 1)) p).target, isOpen_interior⟩) hC).hasWeakLineDerivOn (axis k)
  refine hw.congr_ae_deriv ?_
  refine (ae_restrict_iff' isOpen_interior.measurableSet).mpr (Eventually.of_forall fun z hz => ?_)
  have hzT : z ∈ (extChartAt (𝓡∂ (m + 1)) p).target := interior_subset hz
  rw [dhk_eq_fderivWithin h p hzT k, ← fderivWithin_target_eq _ p hzT,
    fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hz)]

/-- Chart data of the zero-trace part `u - h`: its `L²` bounds and the integration-by-parts
identities in every direction. -/
theorem H2Trace.zeroTrace_data {u : M → ℂ} {Du : Form (m + 1) M} {h : M → ℂ}
    (hh : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ h) (hu : H2Trace u Du h) (p : M) :
    LocalL2 (extChartAt (𝓡∂ (m + 1)) p).target
        (fun y => u ((extChartAt (𝓡∂ (m + 1)) p).symm y) - h ((extChartAt (𝓡∂ (m + 1)) p).symm y)) ∧
      (∀ k, LocalL2 (extChartAt (𝓡∂ (m + 1)) p).target
        (fun z => Du ((extChartAt (𝓡∂ (m + 1)) p).symm z) (frame p z k) - dhk h p k z)) ∧
      ∀ k, ByParts (extChartAt (𝓡∂ (m + 1)) p).target k
        (fun y => u ((extChartAt (𝓡∂ (m + 1)) p).symm y) - h ((extChartAt (𝓡∂ (m + 1)) p).symm y))
        (fun z => Du ((extChartAt (𝓡∂ (m + 1)) p).symm z) (frame p z k) - dhk h p k z) := by
  obtain ⟨hL, hW, hB⟩ := hu p
  have hLw : LocalL2 (extChartAt (𝓡∂ (m + 1)) p).target
      (fun y => u ((extChartAt (𝓡∂ (m + 1)) p).symm y) - h ((extChartAt (𝓡∂ (m + 1)) p).symm y)) :=
    hL.sub (localL2_comp_symm hh p)
  have hdw : ∀ k, LocalL2 (extChartAt (𝓡∂ (m + 1)) p).target
      (fun z => Du ((extChartAt (𝓡∂ (m + 1)) p).symm z) (frame p z k) - dhk h p k z) :=
    fun k => (hW k).1.1.sub (localL2_of_continuousOn (continuousOn_dhk hh p k))
  refine ⟨hLw, hdw, fun k => ?_⟩
  by_cases hk : k = 0
  · subst hk; exact hB
  · exact byParts_tangential (extChartAt_target_eq_inter (m := m) (M := M) p) hk hLw (hdw k)
      (((hW k).1.2).sub (hasWeakLineDerivOn_dhk hh p k))

/-- The coordinates of a continuous vector field in the chart frame are continuous on the
chart target. -/
theorem continuousOn_frameCoeff_symm (p : M) {Y : (x : M) → TangentSpace (𝓡∂ (m + 1)) x}
    (hY : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)).tangent 0 (T% Y)) (k : Fin (m + 1)) :
    ContinuousOn (fun z => frameCoeff p Y k ((extChartAt (𝓡∂ (m + 1)) p).symm z))
      (extChartAt (𝓡∂ (m + 1)) p).target := by
  have h1 := contMDiffOn_baseSet_localFrameCoeff (I := 𝓡∂ (m + 1)) (k := 0)
    (e := trivializationAt (E (m + 1)) (TangentSpace (𝓡∂ (m + 1))) p) (stdB m)
    (hY.contMDiffOn (s := (trivializationAt (E (m + 1)) (TangentSpace (𝓡∂ (m + 1))) p).baseSet)) k
  refine h1.continuousOn.comp (continuousOn_extChartAt_symm (I := 𝓡∂ (m + 1)) p) ?_
  intro z hz
  rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (𝓡∂ (m + 1)) p]
  exact (extChartAt (𝓡∂ (m + 1)) p).map_target hz

end HPart

section LpForm

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

theorem LocalL2.congr {n : ℕ} [NeZero n] {F : Type*} [NormedAddCommGroup F] {D : Set (E n)}
    {f g : E n → F} (hf : LocalL2 D f) (h : ∀ y ∈ D, f y = g y) : LocalL2 D g := by
  intro K hK hKc
  refine (hf K hK hKc).ae_eq ?_
  exact ae_restrict_of_forall_mem hKc.measurableSet fun y hy => h y (hK hy)

/-- **`L²` of a form applied to a continuous vector field**, from `L²` of its chart-frame
components. -/
theorem MetricVolume.memLp_form_of_localL2 {g : Metric (m + 1) M} {μ : Measure M}
    (hμ : MetricVolume g μ) {D : Form (m + 1) M}
    (hD : ∀ p : M, ∀ k : Fin (m + 1), LocalL2 (extChartAt (𝓡∂ (m + 1)) p).target
      (fun z => D ((extChartAt (𝓡∂ (m + 1)) p).symm z) (frame p z k)))
    {Y : (x : M) → TangentSpace (𝓡∂ (m + 1)) x}
    (hY : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)).tangent 0 (T% Y)) :
    MemLp (fun x => D x (Y x)) 2 μ := by
  refine hμ.memLp_two_of_localL2 fun p => ?_
  have hs : LocalL2 (extChartAt (𝓡∂ (m + 1)) p).target
      (fun z => ∑ k, (frameCoeff p Y k ((extChartAt (𝓡∂ (m + 1)) p).symm z)) •
        D ((extChartAt (𝓡∂ (m + 1)) p).symm z) (frame p z k)) :=
    LocalL2.sum _ fun k _ =>
      LocalL2.smul_continuousOn (continuousOn_frameCoeff_symm p hY k) (hD p k)
  refine hs.congr fun z hz => ?_
  rw [form_apply_eq_sum_coeff p Y hz D]
  simp [Complex.real_smul]

theorem H2Trace.memLp_two {u : M → ℂ} {Du : Form (m + 1) M} {h : M → ℂ} (hu : H2Trace u Du h)
    {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ) : MemLp u 2 μ :=
  hμ.memLp_two_of_localL2 fun p => (hu p).1

theorem H2Trace.memLp_form {u : M → ℂ} {Du : Form (m + 1) M} {h : M → ℂ} (hu : H2Trace u Du h)
    {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    {X : (x : M) → TangentSpace (𝓡∂ (m + 1)) x}
    (hX : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)).tangent 0 (T% X)) :
    MemLp (fun x => Du x (X x)) 2 μ :=
  hμ.memLp_form_of_localL2 (fun p k => ((hu p).2.1 k).1.1) hX

end LpForm

end LocalCalderon
