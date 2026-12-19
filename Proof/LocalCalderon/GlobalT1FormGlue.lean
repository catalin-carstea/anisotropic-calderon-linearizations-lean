module

public import Proof.LocalCalderon.GlobalT1FormTrans
public import Proof.LocalCalderon.RellichChart
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import Mathlib

/-! # B1: gluing chartwise weak derivatives into a global form

Given a function `w : M → ℂ` and, for each preferred chart `p`, weak partial derivatives
`c p i` of `w ∘ (extChartAt J p).symm` on the interior of the chart target, there is a global
form `Dw` whose chart reading `y ↦ Dw (e_p.symm y) (frame p y i)` agrees with `c p i` almost
everywhere on the target, for every chart `p`. -/

@[expose] public section
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LocalCalderon.Global.T1Form
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal
open LocalCalderon

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

local notation "J" => 𝓡∂ n
local notation "T" => TangentSpace (𝓡∂ n)

theorem mem_interior_target_of_mem {p : M} {y : E n} (hy : y ∈ (extChartAt J p).target)
    (hi : y ∈ interior (range J)) : y ∈ interior (extChartAt J p).target := by
  rw [mem_interior_iff_mem_nhds]
  have h := extChartAt_target_mem_nhdsWithin_of_mem (I := J) hy
  rwa [nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hi)] at h

theorem volume_target_diff_interior (p : M) :
    volume ((extChartAt J p).target \ interior (extChartAt J p).target) = 0 := by
  refine measure_mono_null ?_ (ZeroExtData.volume_face_eq_zero (n := n))
  intro y ⟨hy, hyi⟩
  by_contra h0
  apply hyi
  have hr := extChartAt_target_subset_range (I := J) p hy
  rw [range_modelWithCornersEuclideanHalfSpace] at hr
  refine mem_interior_target_of_mem hy ?_
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  exact lt_of_le_of_ne hr (Ne.symm h0)

theorem axis_eq_basisFun (j : Fin n) :
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis j = (axis j : E n) := by
  simp [axis]

theorem chart_transfer (w : M → ℂ) (c : M → Fin n → E n → ℂ)
    (hc : ∀ p i, WeakPartial (extChartAt J p).target i (w ∘ (extChartAt J p).symm) (c p i))
    (p a : M) (i : Fin n) :
    ∀ᵐ y ∂(volume : Measure (E n)), y ∈ overlap (n := n) p a →
      c p i y = ∑ j, ((dch a ((extChartAt J p).symm y) (frame p y i) j : ℝ) : ℂ) *
        c a j (trans (n := n) p a y) := by
  set b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis with hbdef
  let Va : Opens (E n) := ⟨interior (extChartAt J a).target, isOpen_interior⟩
  let U : Opens (E n) := ⟨overlap p a, isOpen_overlap p a⟩
  let Vp : Opens (E n) := ⟨interior (extChartAt J p).target, isOpen_interior⟩
  have hu : TauCeti.HasWeakFDerivOn volume Va (w ∘ (extChartAt J a).symm)
      (fun z => ∑ j, (b.coord j).toContinuousLinearMap.smulRight (c a j z)) := by
    refine b.hasWeakFDerivOn_sum_smulRight ?_ fun j => ?_
    · exact (hc a ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩).2.locallyIntegrableOn
    · have := (hc a j).2
      rwa [axis_eq_basisFun] 
  have hchain := TauCeti.HasWeakFDerivOn.comp_contDiffOn_diffeo (μ := volume) (U := U) (V := Va)
    (Φ := trans (n := n) p a) hu ((contDiffOn_trans p a).of_le (by simp))
    (fun y hy => det_fderiv_trans_ne p a hy) (fun y hy => trans_mem_interior hy)
  have h1 := hchain.hasWeakLineDerivOn (axis i)
  have hae : (fun x => (w ∘ (extChartAt J a).symm) (trans (n := n) p a x)) =ᵐ[volume.restrict U]
      (w ∘ (extChartAt J p).symm) := by
    refine (ae_restrict_iff' U.isOpen.measurableSet).2 (Eventually.of_forall fun y hy => ?_)
    simp only [Function.comp, trans]
    rw [(extChartAt J a).left_inv hy.2]
  have h2 := h1.congr_ae hae
  have h3 := ((hc p i).2).mono (show U ≤ Vp from fun y hy => hy.1)
  have h4 := h3.ae_eq h2
  have h5 := ae_imp_of_ae_restrict h4
  filter_upwards [h5] with y hy hyU
  rw [hy hyU]
  simp only [ContinuousLinearMap.comp_apply, _root_.sum_apply,
    ContinuousLinearMap.smulRight_apply, fderiv_trans_axis p a hyU]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [hbdef, Complex.real_smul]

variable [CompactSpace M]

/-- The global form obtained by reading the chart-`a` derivatives in the selected chart. -/
def glueForm (𝒜 : FinAtlas n M) (c : M → Fin n → E n → ℂ) : Form n M := fun x =>
  recon (𝒜.pt (𝒜.idx x)) x
    (fun j => c (𝒜.pt (𝒜.idx x)) j (extChartAt J (𝒜.pt (𝒜.idx x)) x))

variable [MeasurableSpace M] [BorelSpace M] [T2Space M]

theorem glueForm_ae (𝒜 : FinAtlas n M) (w : M → ℂ) (c : M → Fin n → E n → ℂ)
    (hc : ∀ p i, WeakPartial (extChartAt J p).target i (w ∘ (extChartAt J p).symm) (c p i))
    (p : M) (i : Fin n) :
    (fun y => glueForm 𝒜 c ((extChartAt J p).symm y) (frame p y i)) =ᵐ[volume.restrict
      (extChartAt J p).target] c p i := by
  have hA : ∀ᵐ y ∂(volume : Measure (E n)), ∀ a : Fin 𝒜.N, y ∈ overlap (n := n) p (𝒜.pt a) →
      c p i y = ∑ j, ((dch (𝒜.pt a) ((extChartAt J p).symm y) (frame p y i) j : ℝ) : ℂ) *
        c (𝒜.pt a) j (trans (n := n) p (𝒜.pt a) y) :=
    ae_all_iff.2 fun a => chart_transfer w c hc p (𝒜.pt a) i
  have hB : ∀ᵐ y ∂(volume : Measure (E n)),
      y ∉ (extChartAt J p).target \ interior (extChartAt J p).target := by
    rw [ae_iff]
    have h := volume_target_diff_interior (n := n) p
    rwa [show {a : E n | ¬ a ∉ (extChartAt J p).target \ interior (extChartAt J p).target} =
      (extChartAt J p).target \ interior (extChartAt J p).target from Set.ext fun y => not_not]
  filter_upwards [ae_restrict_of_ae hA, ae_restrict_of_ae hB,
    ae_restrict_mem (measurableSet_extChartAt_target (n := n) p)] with y hy1 hy2 hy3
  have hyi : y ∈ interior (extChartAt J p).target := by
    by_contra h; exact hy2 ⟨hy3, h⟩
  have hov : y ∈ overlap (n := n) p (𝒜.pt (𝒜.idx ((extChartAt J p).symm y))) :=
    ⟨hyi, 𝒜.idx_source _⟩
  rw [hy1 _ hov]
  simp only [glueForm, recon_apply]
  rfl

end LocalCalderon.Global.T1Form
