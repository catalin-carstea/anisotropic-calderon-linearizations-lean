module

public import Proof.LocalCalderon.TransportGhost
public import Proof.LocalCalderon.TransportZT
public import Proof.LocalCalderon.TransportExt
public import Proof.LocalCalderon.TransportChain
public import Proof.LocalCalderon.TransportGlue
public import Proof.LocalCalderon.WeakGreenLp
import Mathlib
import TauCeti.Analysis.Sobolev.Leibniz

/-! Local transport of a zero-trace datum along a face preserving change of variables. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon
open Set MeasureTheory Filter TopologicalSpace _root_.Metric
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} [NeZero n]

theorem contDiff_fderiv_coeff {g : E n → E n} (hg : ContDiff ℝ ∞ g) (i k : Fin n) :
    ContDiff ℝ ∞ (fun y => (fderiv ℝ g y (axis i)) k) := by
  have h1 : ContDiff ℝ ∞ (fun y => fderiv ℝ g y (axis i)) :=
    (hg.fderiv_right (by simp)).clm_apply contDiff_const
  exact (EuclideanSpace.proj k : E n →L[ℝ] ℝ).contDiff.comp h1

/-- **Local transport.** Let `τ` be a smooth change of variables from the relatively open set
`S` into the relatively open set `T`, preserving the face and with invertible derivative. If
`(w, v)` is a zero-trace datum on `T`, then `(w ∘ τ, ∑ₖ (Dτ ∂ᵢ)ₖ (vₖ ∘ τ))` has the local normal
form near every point of `S`. -/
theorem zt_piece {T S T' : Set (E n)} (hT : RelOpen T) (hS : RelOpen S) (hT' : RelOpen T')
    (hST : S ⊆ T') {τ : E n → E n} (hτ : ContDiffOn ℝ ∞ τ S) (hmapsT : ∀ y ∈ S, τ y ∈ T)
    (hface : ∀ y ∈ S, (τ y 0 = 0 ↔ y 0 = 0))
    (hdet : ∀ y ∈ S, (fderivWithin ℝ τ (range (𝓡∂ n)) y).det ≠ 0)
    {w : E n → ℂ} {v : Fin n → E n → ℂ} (h : ZT T w v)
    {w' : E n → ℂ} {v' : Fin n → E n → ℂ} (hw' : EqOn w' (fun y => w (τ y)) S)
    (hv' : ∀ i, EqOn (v' i)
      (fun y => ∑ k, (fderivWithin ℝ τ (range (𝓡∂ n)) y (axis i) k) • v k (τ y)) S)
    {y₀ : E n} (hy₀ : y₀ ∈ S) : ZTat T' w' v' y₀ := by
  have hmaps0 : ∀ y ∈ S, 0 ≤ τ y 0 := fun y hy => mem_range_iff.mp (hT.subset_range (hmapsT y hy))
  obtain ⟨g, hg, r, hr, hcbS, hgτ, hdetg, hfdg, hpos, hneg⟩ :=
    exists_local_extension hS hτ hmaps0 hface hy₀ (hdet y₀ hy₀)
  have hTT := hT
  obtain ⟨OT, hOT, hTeq⟩ := hT
  subst hTeq
  have hH : IsClosed (range (𝓡∂ n)) := isClosed_range_J
  have hK : IsCompact (closedBall y₀ r ∩ range (𝓡∂ n)) := (isCompact_closedBall y₀ r).inter_right hH
  have hDK : ball y₀ r ∩ range (𝓡∂ n) ⊆ closedBall y₀ r ∩ range (𝓡∂ n) :=
    inter_subset_inter_left _ ball_subset_closedBall
  have hDm : MeasurableSet (ball y₀ r ∩ range (𝓡∂ n)) :=
    isOpen_ball.measurableSet.inter hH.measurableSet
  have hgT : ∀ y ∈ closedBall y₀ r ∩ range (𝓡∂ n), g y ∈ OT ∩ range (𝓡∂ n) := fun y hy => by
    rw [hgτ y hy]; exact hmapsT y (hcbS hy)
  have hdetB : ∀ y ∈ ball y₀ r, (fderiv ℝ g y).det ≠ 0 := fun y hy =>
    hdetg y (ball_subset_closedBall hy)
  have hmapsB : MapsTo g (ball y₀ r) (ghostOpen hOT) := by
    intro y hy
    by_cases hy0 : 0 ≤ y 0
    · exact Or.inl (hgT y ⟨ball_subset_closedBall hy, mem_range_iff.mpr hy0⟩).1
    · exact Or.inr (hneg y (ball_subset_closedBall hy) (not_le.mp hy0))
  -- the local L² facts
  have hLoc : ∀ f : E n → ℂ, LocalL2 (OT ∩ range (𝓡∂ n)) f →
      LocalL2 (closedBall y₀ r ∩ range (𝓡∂ n)) (fun y => f (g y)) := fun f hf =>
    localL2_comp hf hg (fun y hy => hdetg y hy.1) (fun y hy => hgT y hy)
  have hLw : MemLp w' 2 (volume.restrict (ball y₀ r ∩ range (𝓡∂ n))) := by
    have h1 := hLoc w h.localL2 _ subset_rfl hK
    have h2 := h1.mono_measure (Measure.restrict_mono hDK le_rfl)
    refine MemLp.ae_eq ?_ h2
    exact ae_restrict_of_forall_mem hDm fun y hy => by
      beta_reduce
      rw [hgτ y (hDK hy), hw' (hcbS (hDK hy))]
  have hLsum : ∀ i, LocalL2 (closedBall y₀ r ∩ range (𝓡∂ n))
      (fun y => ∑ k, (fderiv ℝ g y (axis i) k) • v k (g y)) := fun i =>
    LocalL2.sum _ fun k _ => LocalL2.smul_continuousOn
      (contDiff_fderiv_coeff hg i k).continuous.continuousOn (hLoc _ (h.localL2_deriv k))
  have hfdD : ∀ y ∈ ball y₀ r ∩ range (𝓡∂ n), ∀ i k,
      fderiv ℝ g y (axis i) k = fderivWithin ℝ τ (range (𝓡∂ n)) y (axis i) k := fun y hy i k => by
    rw [hfdg y hy]
  have hvv : ∀ i, EqOn (v' i) (fun y => ∑ k, (fderiv ℝ g y (axis i) k) • v k (g y))
      (ball y₀ r ∩ range (𝓡∂ n)) := fun i y hy => by
    rw [hv' i (hcbS (hDK hy))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hfdD y hy i k, hgτ y (hDK hy)]
  have hLv : ∀ i, MemLp (v' i) 2 (volume.restrict (ball y₀ r ∩ range (𝓡∂ n))) := by
    intro i
    have h1 := hLsum i _ subset_rfl hK
    have h2 := h1.mono_measure (Measure.restrict_mono hDK le_rfl)
    exact MemLp.ae_eq (ae_restrict_of_forall_mem hDm fun y hy => (hvv i hy).symm) h2
  -- the ghost weak derivatives
  have hsrc : ∀ k, TauCeti.HasWeakLineDerivOn volume (ghostOpen hOT)
      ((OT ∩ range (𝓡∂ n)).indicator w) ((OT ∩ range (𝓡∂ n)).indicator (v k)) (axis k) :=
    fun k => hasWeakLineDerivOn_ghost hOT h.localL2 (h.localL2_deriv k) (h.byParts k)
  have hchain := fun i => hasWeakLineDerivOn_comp_axes (U := ⟨ball y₀ r, isOpen_ball⟩) hsrc hg
    hdetB hmapsB i
  have hBm : MeasurableSet (ball y₀ r) := isOpen_ball.measurableSet
  have hghost : ∀ i, TauCeti.HasWeakLineDerivOn volume ⟨ball y₀ r, isOpen_ball⟩
      (T'.indicator w') (T'.indicator (v' i)) (axis i) := by
    intro i
    refine ((hchain i).congr_ae ?_).congr_ae_deriv ?_
    · refine (ae_restrict_iff' hBm).2 (Eventually.of_forall fun y hy => ?_)
      beta_reduce
      by_cases hy0 : 0 ≤ y 0
      · have hyK : y ∈ closedBall y₀ r ∩ range (𝓡∂ n) :=
          ⟨ball_subset_closedBall hy, mem_range_iff.mpr hy0⟩
        have hyT' : y ∈ T' := hST (hcbS hyK)
        rw [Set.indicator_of_mem hyT', Set.indicator_of_mem (hgT y hyK), hgτ y hyK,
          hw' (hcbS hyK)]
      · have hy0' := not_le.mp hy0
        have h1 : y ∉ T' := fun hyT => absurd (mem_range_iff.mp (hT'.subset_range hyT))
          (not_le.mpr hy0')
        have h2 : g y ∉ OT ∩ range (𝓡∂ n) := fun hm => absurd (mem_range_iff.mp hm.2)
          (not_le.mpr (hneg y (ball_subset_closedBall hy) hy0'))
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    · refine (ae_restrict_iff' hBm).2 (Eventually.of_forall fun y hy => ?_)
      beta_reduce
      by_cases hy0 : 0 ≤ y 0
      · have hyK : y ∈ closedBall y₀ r ∩ range (𝓡∂ n) :=
          ⟨ball_subset_closedBall hy, mem_range_iff.mpr hy0⟩
        have hyT' : y ∈ T' := hST (hcbS hyK)
        rw [Set.indicator_of_mem hyT', hvv i ⟨hy, hyK.2⟩]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Set.indicator_of_mem (hgT y hyK)]
      · have hy0' := not_le.mp hy0
        have h1 : y ∉ T' := fun hyT => absurd (mem_range_iff.mp (hT'.subset_range hyT))
          (not_le.mpr hy0')
        have h2 : g y ∉ OT ∩ range (𝓡∂ n) := fun hm => absurd (mem_range_iff.mp hm.2)
          (not_le.mpr (hneg y (ball_subset_closedBall hy) hy0'))
        rw [Set.indicator_of_notMem h1]
        simp [Set.indicator_of_notMem h2]
  -- second derivatives
  choose zz hzz using h.2.2
  have hLzz : ∀ k l, LocalL2 (closedBall y₀ r ∩ range (𝓡∂ n)) (fun y => zz k l (g y)) :=
    fun k l => hLoc _ (hzz k l).1
  have hint : MapsTo g (ball y₀ r ∩ {y | 0 < y 0}) (interior (OT ∩ range (𝓡∂ n))) := by
    intro y hy
    rw [interior_inter_range hOT]
    have hyK : y ∈ closedBall y₀ r ∩ range (𝓡∂ n) :=
      ⟨ball_subset_closedBall hy.1, mem_range_iff.mpr hy.2.le⟩
    exact ⟨(hgT y hyK).1, hpos y (ball_subset_closedBall hy.1) hy.2⟩
  refine ⟨r, hr, (hDK.trans hcbS).trans hST, hLw, hLv, hghost, fun i j => ?_⟩
  let ψ : Fin n → E n → ℝ := fun k y => (fderiv ℝ g y (axis i) k)
  have hψ : ∀ k, ContDiff ℝ ∞ (ψ k) := fun k => contDiff_fderiv_coeff hg i k
  have hch : ∀ k, TauCeti.HasWeakLineDerivOn volume ⟨ball y₀ r ∩ {y | 0 < y 0},
      isOpen_ball.inter isOpen_pos⟩ (fun y => v k (g y))
      (fun y => ∑ l, (fderiv ℝ g y (axis j) l) • zz k l (g y)) (axis j) := fun k =>
    hasWeakLineDerivOn_comp_axes (V := ⟨interior (OT ∩ range (𝓡∂ n)), isOpen_interior⟩)
      (U := ⟨ball y₀ r ∩ {y | 0 < y 0}, isOpen_ball.inter isOpen_pos⟩) (f := v k) (F := zz k)
      (fun l => (hzz k l).2) hg
      (fun y hy => hdetB y hy.1) hint j
  have hlei := fun k => (hch k).contDiff_smul (hψ k)
  have hsum := TauCeti.HasWeakLineDerivOn.sum (μ := volume) (Finset.univ : Finset (Fin n)) fun k _ =>
    hlei k
  refine ⟨fun y => ∑ k, (ψ k y • (∑ l, (fderiv ℝ g y (axis j) l) • zz k l (g y)) +
      fderiv ℝ (ψ k) y (axis j) • v k (g y)), ?_, ?_⟩
  · have hL : LocalL2 (closedBall y₀ r ∩ range (𝓡∂ n))
        (fun y => ∑ k, (ψ k y • (∑ l, (fderiv ℝ g y (axis j) l) • zz k l (g y)) +
          fderiv ℝ (ψ k) y (axis j) • v k (g y))) := by
      refine LocalL2.sum _ fun k _ => LocalL2.add ?_ ?_
      · refine LocalL2.smul_continuousOn (hψ k).continuous.continuousOn ?_
        exact LocalL2.sum _ fun l _ => LocalL2.smul_continuousOn
          (contDiff_fderiv_coeff hg j l).continuous.continuousOn (hLzz k l)
      · refine LocalL2.smul_continuousOn ?_ (hLoc _ (h.localL2_deriv k))
        exact (((hψ k).continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
    exact (hL _ subset_rfl hK).mono_measure (Measure.restrict_mono hDK le_rfl)
  · refine hsum.congr_ae ?_
    have hBm' : MeasurableSet (ball y₀ r ∩ {y : E n | 0 < y 0}) :=
      (isOpen_ball.inter isOpen_pos).measurableSet
    refine (ae_restrict_iff' hBm').2 (Eventually.of_forall fun y hy => ?_)
    have hyK : y ∈ ball y₀ r ∩ range (𝓡∂ n) := ⟨hy.1, mem_range_iff.mpr hy.2.le⟩
    simp only [ψ]
    rw [hvv i hyK]

end LocalCalderon
