module

public import Proof.LocalCalderon.H10Space
import Mathlib
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-! # Normal integration by parts for functions vanishing on the face

A function on a chart domain `D = O ∩ {y 0 ≥ 0}` with an interior weak derivative in the
normal direction satisfies the `ByParts` identity up to the face, provided it vanishes on the
face at a linear rate. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon
open Set MeasureTheory Filter
open scoped ContDiff Manifold Topology

theorem deriv_smoothTransition_eq_zero {t : ℝ} (ht : t < 0 ∨ 1 < t) :
    deriv Real.smoothTransition t = 0 := by
  rcases ht with ht | ht
  · have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
    rw [this.deriv_eq]; simp
  · have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact Real.smoothTransition.one_of_one_le (le_of_lt hs)
    rw [this.deriv_eq]; simp

theorem continuous_deriv_smoothTransition : Continuous (deriv Real.smoothTransition) :=
  (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl

theorem exists_deriv_smoothTransition_bound :
    ∃ C, 0 ≤ C ∧ ∀ t, ‖deriv Real.smoothTransition t‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    continuous_deriv_smoothTransition.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact (hC t ht).trans (le_max_left _ _)
  · have : t < 0 ∨ 1 < t := by
      simp only [mem_Icc, not_and_or, not_le] at ht; exact ht
    rw [deriv_smoothTransition_eq_zero this, norm_zero]; exact le_max_right _ _

variable {n : ℕ} [NeZero n]

/-- The normal derivative of the face cutoff. -/
def dFace (ε : ℝ) (x : E n) : ℝ := deriv Real.smoothTransition (x 0 / ε - 1) / ε

theorem continuous_dFace (ε : ℝ) : Continuous (dFace (n := n) ε) := by
  unfold dFace
  refine (continuous_deriv_smoothTransition.comp ?_).div_const ε
  exact ((EuclideanSpace.proj (0 : Fin n) : E n →L[ℝ] ℝ).continuous.div_const ε).sub
    continuous_const

theorem hasDerivAt_line (x v : E n) :
    HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x

theorem hasDerivAt_faceCutoff_line (ε : ℝ) (x : E n) :
    HasDerivAt (fun t : ℝ => faceCutoff ε (x + t • axis 0)) (dFace ε x) 0 := by
  have h0 : ∀ t : ℝ, (x + t • (axis 0 : E n)) 0 = x 0 + t := fun t => by
    simp [axis]
  have e : (fun t : ℝ => faceCutoff ε (x + t • axis 0)) =
      fun t => Real.smoothTransition ((x 0 + t) / ε - 1) := by
    funext t; unfold faceCutoff; rw [h0]
  rw [e]
  have hin : HasDerivAt (fun t : ℝ => (x 0 + t) / ε - 1) (1 / ε) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_add (x 0)).div_const ε
    simpa using this.sub_const 1
  have hs : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition ((x 0 + 0) / ε - 1))
      ((x 0 + 0) / ε - 1) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) _).hasDerivAt
  have := hs.comp 0 hin
  unfold dFace
  simp only [add_zero] at this
  rw [div_eq_mul_inv, ← one_div]
  exact this

theorem lineDeriv_faceCutoff_mul_zero {ε : ℝ} {φ : E n → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : E n) :
    lineDeriv ℝ (fun y => faceCutoff ε y * φ y) x (axis 0) =
      faceCutoff ε x * partialD 0 φ x + dFace ε x * φ x := by
  have hl := hasDerivAt_line x (axis 0 : E n)
  have hφl : HasDerivAt (fun t : ℝ => φ (x + t • axis 0)) (partialD 0 φ x) 0 := by
    have := ((hφ.differentiable (by simp)) x).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl
      (by simp)
    exact this
  have h := (hasDerivAt_faceCutoff_line ε x).mul hφl
  rw [lineDeriv]
  rw [show (fun t : ℝ => faceCutoff ε (x + t • axis 0) * φ (x + t • axis 0)) =
    ((fun t => faceCutoff ε (x + t • axis 0)) * fun t => φ (x + t • axis 0)) from rfl, h.deriv]
  simp only [zero_smul, add_zero]
  ring

theorem dFace_eq_zero {ε : ℝ} (hε : 0 < ε) {x : E n} (hx : x 0 < ε ∨ 2 * ε < x 0) :
    dFace ε x = 0 := by
  unfold dFace
  rw [deriv_smoothTransition_eq_zero, zero_div]
  rcases hx with hx | hx
  · left
    have : x 0 / ε < 1 := (div_lt_one hε).mpr hx
    linarith
  · right
    have : 2 < x 0 / ε := by rw [lt_div_iff₀ hε]; linarith
    linarith

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Normal integration by parts up to the face** for functions vanishing linearly there. -/
theorem byParts_zero {D : Set (E n)} (hD : ∃ O, IsOpen O ∧ D = O ∩ range (𝓡∂ n))
    {u v : E n → F} (hu : LocalL2 D u) (hv : LocalL2 D v)
    (h : TauCeti.HasWeakLineDerivOn volume ⟨interior D, isOpen_interior⟩ u v (axis 0))
    (hlip : ∀ K ⊆ D, IsCompact K → ∃ L, ∀ y ∈ K, ‖u y‖ ≤ L * y 0) :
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
  have hL : ∀ y ∈ K, ‖u y‖ ≤ L * y 0 := fun y hy =>
    (hL₀ y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hKH y hy))
  obtain ⟨Cs, hCs0, hCs⟩ := exists_deriv_smoothTransition_bound
  obtain ⟨Φ, hΦ⟩ := hc.isCompact.exists_bound_of_continuousOn hφ.continuous.continuousOn
  have hΦ' : ∀ x, ‖φ x‖ ≤ max Φ 0 := fun x => by
    by_cases hx : x ∈ tsupport φ
    · exact (hΦ x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact le_max_right _ _
  have hT : Tendsto (fun ε : ℝ => ∫ x in K, (dFace ε x * φ x) • u x) (𝓝[>] 0) (𝓝 0) := by
    have h0 : (0 : F) = ∫ x in K, (0 : F) := by simp
    rw [h0]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * Cs * max Φ 0 * L)
      ?_ ?_ (integrable_const _) ?_
    · refine Eventually.of_forall fun ε => ?_
      exact (((continuous_dFace ε).mul hφ.continuous).aestronglyMeasurable).smul
        huK.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      refine (ae_restrict_iff' hK.measurableSet).mpr (Eventually.of_forall fun x hxK => ?_)
      by_cases hd : dFace ε x = 0
      · rw [hd, zero_mul, zero_smul, norm_zero]
        have := hL _ hxK
        have : 0 ≤ L := le_max_right _ _
        positivity
      · have hx2 : x 0 ≤ 2 * ε := by
          by_contra hcon
          exact hd (dFace_eq_zero hε (Or.inr (not_le.mp hcon)))
        rw [norm_smul, norm_mul]
        have hdb : ‖dFace ε x‖ ≤ Cs / ε := by
          unfold dFace
          rw [norm_div, Real.norm_eq_abs ε, abs_of_pos hε]
          exact div_le_div_of_nonneg_right (hCs _) hε.le
        have hub : ‖u x‖ ≤ L * (2 * ε) :=
          (hL x hxK).trans (mul_le_mul_of_nonneg_left hx2 (le_max_right _ _))
        calc ‖dFace ε x‖ * ‖φ x‖ * ‖u x‖ ≤ Cs / ε * max Φ 0 * (L * (2 * ε)) := by
              gcongr
              · exact hΦ' x
          _ = 2 * Cs * max Φ 0 * L := by field_simp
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

section Smooth

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]

local notation "J" => 𝓡∂ (m + 1)

/-- Face points of a chart target come from boundary points of `M`. -/
theorem symm_mem_boundary (p : M) {y : E (m + 1)} (hy : y ∈ (extChartAt J p).target)
    (h0 : y 0 = 0) : (extChartAt J p).symm y ∈ (J).boundary M := by
  rw [← ModelWithCorners.compl_interior]
  intro hint
  have hx : (extChartAt J p).symm y ∈ (chartAt (EuclideanHalfSpace (m + 1)) p).source := by
    rw [← extChartAt_source (I := J)]; exact (extChartAt J p).map_target hy
  have h := (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := J) (n := ∞) (by simp)
    (chart_mem_atlas _ p) hx).1 hint
  have e1 : (chartAt (EuclideanHalfSpace (m + 1)) p).extend J = extChartAt J p := rfl
  rw [e1, (extChartAt J p).right_inv hy] at h
  have h2 : y ∈ interior (range J) := interior_mono (extChartAt_target_subset_range p) h
  rw [interior_range_modelWithCornersEuclideanHalfSpace] at h2
  have : (0 : ℝ) < y 0 := h2
  linarith

/-- A smooth function vanishing on `∂M` vanishes linearly at the face in every chart. -/
theorem lip_face {v : M → ℂ} (hv : ContMDiff J 𝓘(ℝ, ℂ) ∞ v) (hb : EqOn v 0 ((J).boundary M))
    (p : M) : ∀ K ⊆ (extChartAt J p).target, IsCompact K →
      ∃ L, ∀ y ∈ K, ‖v ((extChartAt J p).symm y)‖ ≤ L * y 0 := by
  intro K hKT hK
  obtain ⟨O, hO, hOT⟩ := extChartAt_target_eq_inter (m := m) (M := M) p
  have hKO : K ⊆ O := fun y hy => by have := hKT hy; rw [hOT] at this; exact this.1
  obtain ⟨ζ, hζ, hζ1, hζc, hζO, -⟩ :=
    IsCompact.exists_contMDiff_one_nhds_tsupport_subset 𝓘(ℝ, E (m + 1)) hK hO hKO
  have hζ' : ContDiff ℝ ∞ ζ := contMDiff_iff_contDiff.mp hζ
  set w : E (m + 1) → ℂ := fun y => v ((extChartAt J p).symm y) with hw
  have hwc : ContDiffOn ℝ ∞ w (extChartAt J p).target := contDiffOn_comp_symm hv p
  set Φ : E (m + 1) → ℂ := fun y => (ζ y : ℂ) * w y with hΦ
  have hΦc : ContDiffOn ℝ ∞ Φ (range J) := by
    intro y hy
    by_cases hyO : y ∈ O
    · have hyT : y ∈ (extChartAt J p).target := by rw [hOT]; exact ⟨hyO, hy⟩
      have h1 : ContDiffWithinAt ℝ ∞ Φ (extChartAt J p).target y :=
        ((Complex.ofRealCLM.contDiff.comp hζ').contDiffAt.contDiffWithinAt).mul (hwc y hyT)
      rw [hOT, inter_comm] at h1
      exact (contDiffWithinAt_inter (hO.mem_nhds hyO)).1 h1
    · have hys : y ∉ tsupport ζ := fun h => hyO (hζO h)
      have hev : Φ =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport ζ).isOpen_compl.mem_nhds hys] with z hz
        simp [hΦ, image_eq_zero_of_notMem_tsupport hz]
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  obtain ⟨W, hW, hWΦ⟩ := exists_contDiff_eqOn_range hΦc
  -- the projection to the face
  set pr : E (m + 1) → E (m + 1) := fun y => y - (y 0) • axis 0 with hpr
  have hpr0 : ∀ y, pr y 0 = 0 := fun y => by simp [hpr, axis]
  have hprR : ∀ y, pr y ∈ range J := fun y => by
    rw [range_modelWithCornersEuclideanHalfSpace]; simp [hpr0]
  have hWpr : ∀ y, W (pr y) = 0 := by
    intro y
    rw [hWΦ (hprR y)]
    by_cases hyO : pr y ∈ O
    · have hT : pr y ∈ (extChartAt J p).target := by rw [hOT]; exact ⟨hyO, hprR y⟩
      have h0 := hb (symm_mem_boundary p hT (hpr0 y))
      simp only [Pi.zero_apply] at h0
      simp only [hΦ, hw, h0, mul_zero]
    · have hys : pr y ∉ tsupport ζ := fun h => hyO (hζO h)
      simp [hΦ, image_eq_zero_of_notMem_tsupport hys]
  -- the compact set of segments
  set S := (fun q : E (m + 1) × ℝ => q.1 - (q.2 * q.1 0) • axis 0) '' (K ×ˢ Icc 0 1) with hS
  have hSc : IsCompact S := (hK.prod isCompact_Icc).image (by fun_prop)
  obtain ⟨C, hC⟩ := hSc.exists_bound_of_continuousOn
    ((hW.continuous_fderiv (by simp)).continuousOn)
  refine ⟨C, fun y hy => ?_⟩
  have hyR : y ∈ range J := (extChartAt_target_subset_range p) (hKT hy)
  have hy1 : ζ y = 1 := hζ1.self_of_nhdsSet y hy
  have hwy : w y = W y := by rw [hWΦ hyR]; simp [hΦ, hy1]
  have hseg : segment ℝ (pr y) y ⊆ S := by
    intro z hz
    obtain ⟨a, b, ha, hb', hab, rfl⟩ := hz
    refine ⟨(y, a), ⟨hy, ha, by linarith⟩, ?_⟩
    simp only [hpr]
    rw [show b = 1 - a by linarith]
    module
  have hmvt := (convex_segment (pr y) y).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hW.differentiable (by simp)) z) (fun z hz => hC z (hseg hz))
    (left_mem_segment ℝ (pr y) y) (right_mem_segment ℝ (pr y) y)
  rw [hWpr, sub_zero] at hmvt
  have hn : ‖y - pr y‖ = y 0 := by
    have : y - pr y = (y 0) • axis 0 := by simp [hpr]
    rw [this, norm_smul]
    have h0 : 0 ≤ y 0 := by
      have := hyR; rw [range_modelWithCornersEuclideanHalfSpace] at this; exact this
    simp [axis, Real.norm_eq_abs, abs_of_nonneg h0]
  rw [hn] at hmvt
  show ‖w y‖ ≤ C * y 0
  rw [hwy]; exact hmvt

/-- Smooth functions vanishing on the boundary have `H¹₀` data. -/
theorem h1Zero_of_smooth {v : M → ℂ} (hv : ContMDiff J 𝓘(ℝ, ℂ) ∞ v)
    (hb : EqOn v 0 ((J).boundary M)) : H1Zero v (dform (n := m + 1) v) := by
  intro p
  refine ⟨localL2_comp_symm hv p, fun i => ⟨localL2_of_continuousOn (continuousOn_dhk hv p i),
    hasWeakLineDerivOn_dhk hv p i⟩, ?_⟩
  exact byParts_zero (extChartAt_target_eq_inter (m := m) (M := M) p) (localL2_comp_symm hv p)
    (localL2_of_continuousOn (continuousOn_dhk hv p 0)) (hasWeakLineDerivOn_dhk hv p 0)
    (lip_face hv hb p)

end Smooth

end LocalCalderon
