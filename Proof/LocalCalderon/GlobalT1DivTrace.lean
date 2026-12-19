module

public import Proof.LocalCalderon.H10Smooth
public import Proof.LocalCalderon.WeakGreenHalf
public import Proof.LocalCalderon.WeakGreenLp
import Mathlib
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-! # T1, piece B3 (normal trace): `ByParts` up to the face for `ψ w` with `ψ` vanishing on the
face and `w ∈ L²_loc`.

Adapted from `Proof/LocalCalderon/H10Smooth.lean` `byParts_zero` (this project), with the
linear-vanishing hypothesis `‖u‖ ≤ L y₀` replaced by `‖u‖ ≤ L y₀ ‖w‖`, `w ∈ L²_loc`. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon.T1Div
open Set MeasureTheory Filter
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Normal integration by parts up to the face** for `u` vanishing linearly there times an `L²`
factor `w`. -/
theorem byParts_zero_weighted {D : Set (E n)} (hD : ∃ O, IsOpen O ∧ D = O ∩ range (𝓡∂ n))
    {u v : E n → F} (hu : LocalL2 D u) (hv : LocalL2 D v)
    (h : TauCeti.HasWeakLineDerivOn volume ⟨interior D, isOpen_interior⟩ u v (axis 0))
    (w : E n → ℝ) (hw : LocalL2 D w)
    (hlip : ∀ K ⊆ D, IsCompact K → ∃ L, ∀ y ∈ K, ‖u y‖ ≤ L * y 0 * ‖w y‖) :
    ByParts D 0 u v := by
  obtain ⟨O, hO, rfl⟩ := hD
  intro φ hφ hc hsupp
  have hHc : IsClosed (range (𝓡∂ n)) := (𝓡∂ n).isClosed_range
  set K := tsupport φ ∩ range (𝓡∂ n) with hKdef
  have hK : IsCompact K := hc.isCompact.inter_right hHc
  have hKD : K ⊆ O ∩ range (𝓡∂ n) := hsupp
  have hDm : MeasurableSet (O ∩ range (𝓡∂ n)) := hO.measurableSet.inter hHc.measurableSet
  have huK := hu _ hKD hK
  have hvK := hv _ hKD hK
  have hKH : ∀ x ∈ K, 0 ≤ x 0 := fun x hx => by
    have := hx.2; rw [range_modelWithCornersEuclideanHalfSpace] at this; exact this
  haveI : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have hφdc : Continuous (fun x => partialD 0 φ x) := by
    have : Continuous (fun x => fderiv ℝ φ x) := hφ.continuous_fderiv (by simp)
    exact this.clm_apply continuous_const
  -- vanishing off K
  have hnotH : ∀ x, x ∉ range (𝓡∂ n) → x 0 < 0 := fun x hx => by
    rw [range_modelWithCornersEuclideanHalfSpace] at hx; exact not_le.mp hx
  have hvan : ∀ x, x ∉ K → ∀ ε : ℝ, 0 < ε →
      faceCutoff ε x * partialD 0 φ x = 0 ∧ faceCutoff ε x * φ x = 0 ∧ dFace ε x * φ x = 0 := by
    intro x hx ε hε
    by_cases hxH : x ∈ range (𝓡∂ n)
    · have hxs : x ∉ tsupport φ := fun h => hx ⟨h, hxH⟩
      simp [partialD, fderiv_of_notMem_tsupport ℝ hxs, image_eq_zero_of_notMem_tsupport hxs]
    · have h0 := hnotH x hxH
      have : faceCutoff ε x = 0 := faceCutoff_zero hε (by linarith)
      simp [this, dFace_eq_zero hε (Or.inl (by linarith : x 0 < ε))]
  have hvan0 : ∀ x ∈ (O ∩ range (𝓡∂ n)) \ K, partialD 0 φ x = 0 ∧ φ x = 0 := by
    intro x hx
    have hxs : x ∉ tsupport φ := fun h => hx.2 ⟨h, hx.1.2⟩
    exact ⟨by simp [partialD, fderiv_of_notMem_tsupport ℝ hxs],
      image_eq_zero_of_notMem_tsupport hxs⟩
  -- limits
  have hA := tendsto_faceCutoff_integral hK hKH hφdc huK
  have hB := tendsto_faceCutoff_integral hK hKH hφ.continuous hvK
  -- the extra term tends to zero
  obtain ⟨L₀, hL₀⟩ := hlip K hKD hK
  set L := max L₀ 0
  have hL : ∀ y ∈ K, ‖u y‖ ≤ L * y 0 * ‖w y‖ := fun y hy =>
    (hL₀ y hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hKH y hy)) (norm_nonneg _))
  have hwK := hw K hKD hK
  obtain ⟨Cs, hCs0, hCs⟩ := exists_deriv_smoothTransition_bound
  obtain ⟨Φ, hΦ⟩ := hc.isCompact.exists_bound_of_continuousOn hφ.continuous.continuousOn
  have hΦ' : ∀ x, ‖φ x‖ ≤ max Φ 0 := fun x => by
    by_cases hx : x ∈ tsupport φ
    · exact (hΦ x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact le_max_right _ _
  have hT : Tendsto (fun ε : ℝ => ∫ x in K, (dFace ε x * φ x) • u x) (𝓝[>] 0) (𝓝 0) := by
    have h0 : (0 : F) = ∫ x in K, (0 : F) := by simp
    rw [h0]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => 2 * Cs * max Φ 0 * L * ‖w x‖)
      ?_ ?_ ((hwK.integrable one_le_two).norm.const_mul _) ?_
    · refine Eventually.of_forall fun ε => ?_
      exact (((continuous_dFace ε).mul hφ.continuous).aestronglyMeasurable).smul
        huK.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      refine (ae_restrict_iff' hK.measurableSet).mpr (Eventually.of_forall fun x hxK => ?_)
      by_cases hd : dFace ε x = 0
      · rw [hd, zero_mul, zero_smul, norm_zero]
        have : 0 ≤ L := le_max_right _ _
        have : 0 ≤ Cs := hCs0
        positivity
      · have hx2 : x 0 ≤ 2 * ε := by
          by_contra hcon
          exact hd (dFace_eq_zero hε (Or.inr (not_le.mp hcon)))
        rw [norm_smul, norm_mul]
        have hdb : ‖dFace ε x‖ ≤ Cs / ε := by
          unfold dFace
          rw [norm_div, Real.norm_eq_abs ε, abs_of_pos hε]
          exact div_le_div_of_nonneg_right (hCs _) hε.le
        have hLn : 0 ≤ L := le_max_right _ _
        have hub : ‖u x‖ ≤ L * (2 * ε) * ‖w x‖ :=
          (hL x hxK).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hx2 hLn) (norm_nonneg _))
        calc ‖dFace ε x‖ * ‖φ x‖ * ‖u x‖ ≤ Cs / ε * max Φ 0 * (L * (2 * ε) * ‖w x‖) := by
              gcongr
              · exact hΦ' x
          _ = 2 * Cs * max Φ 0 * L * ‖w x‖ := by field_simp
    · have hnull : ∀ᵐ x ∂(volume.restrict K), x 0 ≠ 0 := by
        refine ae_restrict_of_ae ?_
        have := volume_face_eq_zero (n := n)
        rw [ae_iff]; simpa using this
      filter_upwards [hnull, ae_restrict_mem hK.measurableSet] with x hx hxK
      have hpos : 0 < x 0 := lt_of_le_of_ne (hKH x hxK) (Ne.symm hx)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (half_pos hpos)] with ε hε
      rw [dFace_eq_zero hε.1 (Or.inr (by linarith [hε.2])), zero_mul, zero_smul]
  -- the identity for each ε > 0
  have hE : ∀ ε : ℝ, 0 < ε →
      (∫ x in K, (faceCutoff ε x * partialD 0 φ x) • u x) +
        (∫ x in K, (dFace ε x * φ x) • u x) =
        -∫ x in K, (faceCutoff ε x * φ x) • v x := by
    intro ε hε
    have hφε : ContDiff ℝ ∞ (fun y => faceCutoff ε y * φ y) := (contDiff_faceCutoff ε).mul hφ
    have hcε : HasCompactSupport (fun y => faceCutoff ε y * φ y) := hc.mul_left
    have hsε : tsupport (fun y => faceCutoff ε y * φ y) ⊆ interior (O ∩ range (𝓡∂ n)) := by
      intro z hz
      have h1 : z ∈ tsupport φ := tsupport_mul_subset_right hz
      have h2 : ε ≤ z 0 := tsupport_faceCutoff_subset hε (tsupport_mul_subset_left hz)
      have hzH : z ∈ range (𝓡∂ n) := by
        rw [range_modelWithCornersEuclideanHalfSpace]; exact (le_of_lt hε).trans h2
      refine interior_maximal (t := O ∩ {y : E n | 0 < y 0}) ?_ ?_ ?_
      · intro y hy
        refine ⟨hy.1, ?_⟩
        rw [range_modelWithCornersEuclideanHalfSpace]; exact le_of_lt (show 0 < y 0 from hy.2)
      · exact hO.inter (isOpen_lt continuous_const
          (EuclideanSpace.proj (0 : Fin n) : E n →L[ℝ] ℝ).continuous)
      · exact ⟨(hKD ⟨h1, hzH⟩).1, lt_of_lt_of_le hε h2⟩
    have hw : ∫ x, lineDeriv ℝ (fun y => faceCutoff ε y * φ y) x (axis 0) • u x =
        -∫ x, (faceCutoff ε x * φ x) • v x :=
      h.integral_lineDeriv_smul_eq_neg_integral_smul
        ⟨fun y => faceCutoff ε y * φ y, hφε, hcε, hsε⟩
    have e1 : ∀ x, lineDeriv ℝ (fun y => faceCutoff ε y * φ y) x (axis 0) • u x =
        (faceCutoff ε x * partialD 0 φ x) • u x + (dFace ε x * φ x) • u x := fun x => by
      rw [lineDeriv_faceCutoff_mul_zero hφ, add_smul]
    simp only [e1] at hw
    have hi1 : IntegrableOn (fun x => (faceCutoff ε x * partialD 0 φ x) • u x) K :=
      integrable_smul_of_memLp hK ((contDiff_faceCutoff ε).continuous.mul hφdc) huK
    have hi2 : IntegrableOn (fun x => (dFace ε x * φ x) • u x) K :=
      integrable_smul_of_memLp hK ((continuous_dFace ε).mul hφ.continuous) huK
    have h1 : ∫ x, ((faceCutoff ε x * partialD 0 φ x) • u x + (dFace ε x * φ x) • u x) =
        ∫ x in K, ((faceCutoff ε x * partialD 0 φ x) • u x + (dFace ε x * φ x) • u x) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [(hvan x hx ε hε).1, (hvan x hx ε hε).2.2]; simp).symm
    have h2 : ∫ x, (faceCutoff ε x * φ x) • v x =
        ∫ x in K, (faceCutoff ε x * φ x) • v x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [(hvan x hx ε hε).2.1]; simp).symm
    rw [h1, h2, integral_add hi1 hi2] at hw
    exact hw
  have hlim : Tendsto (fun ε : ℝ => (∫ x in K, (faceCutoff ε x * partialD 0 φ x) • u x) +
      (∫ x in K, (dFace ε x * φ x) • u x)) (𝓝[>] 0)
      (𝓝 (-∫ x in K, φ x • v x)) := by
    refine (hB.neg).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hE ε hε).symm
  have hsum := hA.add hT
  rw [add_zero] at hsum
  have := tendsto_nhds_unique hsum hlim
  rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero hDm hKD (fun x hx => by
        rw [(hvan0 x hx).1]; simp),
    setIntegral_eq_of_subset_of_forall_diff_eq_zero hDm hKD (fun x hx => by
        rw [(hvan0 x hx).2]; simp)]
  exact this


end LocalCalderon.T1Div
