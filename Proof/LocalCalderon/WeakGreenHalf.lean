module

public import Proof.LocalCalderon.Geometry
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib
import TauCeti.Analysis.Sobolev.Trace.Reflection.Seeley
import TauCeti.Geometry.Manifold.Boundary.Model
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-! Half-space level integration by parts for the weak Green formula:
Seeley extension of smooth-up-to-the-face test functions, the tangential cutoff argument
(`ByParts` in every direction `i ≠ 0` from a weak partial derivative in the open interior),
and the combined statement used by `Proof.LocalCalderon.WeakGreen`. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon
open Set MeasureTheory Filter
open scoped ContDiff Manifold Topology

section Extension

/-- A function smooth on the model half-space `range (𝓡∂ (m+1))` is the restriction of an
ambient smooth function (Seeley's extension). -/
theorem exists_contDiff_eqOn_range {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {Φ : E (m + 1) → F} (h : ContDiffOn ℝ ∞ Φ (range (𝓡∂ (m + 1)))) :
    ∃ g : E (m + 1) → F, ContDiff ℝ ∞ g ∧ EqOn g Φ (range (𝓡∂ (m + 1))) := by
  let L := TauCeti.euclideanFinConsEquiv (rfl : m = m)
  have hL0 (y : ℝ × (Fin m → ℝ)) : L y 0 = y.1 := TauCeti.euclideanFinConsEquiv_apply_zero rfl y
  have hLs0 (x : E (m + 1)) : (L.symm x).1 = x 0 := TauCeti.euclideanFinConsEquiv_symm_apply_fst rfl x
  rw [range_modelWithCornersEuclideanHalfSpace] at h ⊢
  have hf : ContDiffOn ℝ ∞ (Φ ∘ L) (TauCeti.HalfSpaceExtension.upperHalfSpace (Fin m → ℝ)) :=
    h.comp L.contDiff.contDiffOn fun y hy => by
      simpa [hL0] using (TauCeti.HalfSpaceExtension.mem_upperHalfSpace.mp hy)
  refine ⟨(TauCeti.HalfSpaceExtension.seeleyExtension (Φ ∘ L)) ∘ L.symm,
    (TauCeti.HalfSpaceExtension.contDiff_seeleyExtension hf).comp L.symm.contDiff, fun x hx => ?_⟩
  have hx' : L.symm x ∈ TauCeti.HalfSpaceExtension.upperHalfSpace (Fin m → ℝ) :=
    TauCeti.HalfSpaceExtension.mem_upperHalfSpace.mpr (by simpa [hLs0] using hx)
  simp only [Function.comp_apply]
  rw [TauCeti.HalfSpaceExtension.seeleyExtension_eqOn_upperHalfSpace _ hx']
  simp

/-- A compactly supported function, smooth on the model half-space with support in an open
set `O`, is the restriction of a compactly supported ambient smooth function with support in `O`. -/
theorem exists_test_of_contDiffOn {m : ℕ} {O : Set (E (m + 1))} (hO : IsOpen O)
    {F : E (m + 1) → ℝ} (hF : ContDiffOn ℝ ∞ F (range (𝓡∂ (m + 1))))
    (hc : HasCompactSupport F) (hs : tsupport F ⊆ O) :
    ∃ Ψ : E (m + 1) → ℝ, ContDiff ℝ ∞ Ψ ∧ HasCompactSupport Ψ ∧ tsupport Ψ ⊆ O ∧
      EqOn Ψ F (range (𝓡∂ (m + 1))) := by
  obtain ⟨g, hg, hgF⟩ := exists_contDiff_eqOn_range hF
  obtain ⟨ζ, hζ, hζ1, hζc, hζO, -⟩ :=
    IsCompact.exists_contMDiff_one_nhds_tsupport_subset 𝓘(ℝ, E (m + 1)) hc hO hs
  have hζ' : ContDiff ℝ ∞ ζ := contMDiff_iff_contDiff.mp hζ
  refine ⟨fun x => ζ x * g x, hζ'.mul hg, hζc.mul_right, ?_, fun x hx => ?_⟩
  · exact (tsupport_mul_subset_left).trans hζO
  · simp only
    rw [hgF hx]
    by_cases hxs : x ∈ tsupport F
    · rw [hζ1.self_of_nhdsSet x hxs, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hxs, mul_zero]

end Extension

section Tangential

variable {n : ℕ} [NeZero n]

/-- The model face `{y 0 = 0}` is Lebesgue null. -/
theorem volume_face_eq_zero : volume {y : E n | y 0 = 0} = 0 := by
  have h : {y : E n | y 0 = 0} = ((LinearMap.ker (EuclideanSpace.proj (0 : Fin n) :
      E n →L[ℝ] ℝ).toLinearMap : Submodule ℝ (E n)) : Set (E n)) := by
    ext y; simp
  rw [h]
  refine Measure.addHaar_submodule volume _ ?_
  intro htop
  have : axis (0 : Fin n) ∈ LinearMap.ker (EuclideanSpace.proj (0 : Fin n) :
      E n →L[ℝ] ℝ).toLinearMap := by rw [htop]; trivial
  simp [axis] at this

/-- A smooth tangential-direction cutoff vanishing near the face and equal to one away from it. -/
def faceCutoff (ε : ℝ) (y : E n) : ℝ := Real.smoothTransition (y 0 / ε - 1)

theorem contDiff_faceCutoff (ε : ℝ) : ContDiff ℝ ∞ (faceCutoff (n := n) ε) := by
  unfold faceCutoff
  exact Real.smoothTransition.contDiff.comp
    (((EuclideanSpace.proj (0 : Fin n) : E n →L[ℝ] ℝ).contDiff.div_const ε).sub contDiff_const)

theorem faceCutoff_zero {ε : ℝ} (hε : 0 < ε) {y : E n} (hy : y 0 ≤ ε) : faceCutoff ε y = 0 := by
  unfold faceCutoff
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : y 0 / ε ≤ 1 := (div_le_one hε).mpr hy
  linarith

theorem faceCutoff_one {ε : ℝ} (hε : 0 < ε) {y : E n} (hy : 2 * ε ≤ y 0) : faceCutoff ε y = 1 := by
  unfold faceCutoff
  refine Real.smoothTransition.one_of_one_le ?_
  have : 2 ≤ y 0 / ε := by rw [le_div_iff₀ hε]; linarith
  linarith

theorem faceCutoff_mem_Icc (ε : ℝ) (y : E n) : faceCutoff ε y ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem tsupport_faceCutoff_subset {ε : ℝ} (hε : 0 < ε) :
    tsupport (faceCutoff (n := n) ε) ⊆ {y | ε ≤ y 0} := by
  refine closure_minimal (fun y hy => ?_) (isClosed_le continuous_const
    (EuclideanSpace.proj (0 : Fin n) : E n →L[ℝ] ℝ).continuous)
  by_contra h
  exact hy (faceCutoff_zero hε (le_of_lt (not_le.mp (by simpa using h))))

theorem lineDeriv_faceCutoff_mul {ε : ℝ} {i : Fin n} (hi : i ≠ 0) (φ : E n → ℝ) (x : E n) :
    lineDeriv ℝ (fun y => faceCutoff ε y * φ y) x (axis i) =
      faceCutoff ε x * lineDeriv ℝ φ x (axis i) := by
  have hax : (axis i : E n) 0 = 0 := by simp [axis, Pi.single_apply, hi.symm]
  have : (fun t : ℝ => faceCutoff ε (x + t • axis i) * φ (x + t • axis i)) =
      fun t : ℝ => faceCutoff ε x * φ (x + t • axis i) := by
    funext t
    simp [faceCutoff, hax]
  simp only [lineDeriv, this]
  exact congrFun (deriv_const_mul_field' (faceCutoff ε x)) 0

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem integrable_smul_of_memLp {K : Set (E n)} (hK : IsCompact K) {a : E n → ℝ}
    (ha : Continuous a) {w : E n → F} (hw : MemLp w 2 (volume.restrict K)) :
    Integrable (fun x => a x • w x) (volume.restrict K) := by
  haveI : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ha.continuousOn
  exact (hw.integrable (by norm_num)).bdd_smul C ha.aestronglyMeasurable
    ((ae_restrict_iff' hK.measurableSet).mpr (Eventually.of_forall hC))

theorem tendsto_faceCutoff_integral {K : Set (E n)} (hK : IsCompact K) (hKH : ∀ x ∈ K, 0 ≤ x 0) {a : E n → ℝ}
    (ha : Continuous a) {w : E n → F} (hw : MemLp w 2 (volume.restrict K)) :
    Tendsto (fun ε : ℝ => ∫ x in K, (faceCutoff ε x * a x) • w x) (𝓝[>] 0)
      (𝓝 (∫ x in K, a x • w x)) := by
  have hint := integrable_smul_of_memLp hK ha hw
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖a x • w x‖) ?_ ?_ hint.norm ?_
  · refine Eventually.of_forall fun ε => ?_
    exact ((((contDiff_faceCutoff ε).continuous.mul ha).aestronglyMeasurable).smul
      hw.aestronglyMeasurable)
  · refine Eventually.of_forall fun ε => Eventually.of_forall fun x => ?_
    rw [mul_smul, norm_smul]
    have := faceCutoff_mem_Icc (n := n) ε x
    rw [Real.norm_eq_abs, abs_of_nonneg this.1]
    calc faceCutoff ε x * ‖a x • w x‖ ≤ 1 * ‖a x • w x‖ := by
          gcongr; exact this.2
      _ = _ := one_mul _
  · have hnull : ∀ᵐ x ∂(volume.restrict K), x 0 ≠ 0 := by
      refine ae_restrict_of_ae ?_
      have := volume_face_eq_zero (n := n)
      rw [ae_iff]; simpa using this
    filter_upwards [hnull, ae_restrict_mem hK.measurableSet] with x hx hxK
    have hpos : 0 < x 0 := lt_of_le_of_ne (hKH x hxK) (Ne.symm hx)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hpos)] with ε hε
    rw [faceCutoff_one hε.1 (by linarith [hε.2]), one_mul]
/-- **Tangential integration by parts up to the face.** If `u` and `v` are `L²` up to the face
of the chart domain `D = O ∩ {y 0 ≥ 0}` and `v` is the weak derivative of `u` in a direction
`i ≠ 0` in the open interior of `D`, then the integration-by-parts identity holds against every
smooth compactly supported test function whose support meets the face inside `D`. -/
theorem byParts_tangential {D : Set (E n)}
    (hD : ∃ O, IsOpen O ∧ D = O ∩ range (𝓡∂ n)) {i : Fin n} (hi : i ≠ 0)
    {u v : E n → F} (hu : LocalL2 D u) (hv : LocalL2 D v)
    (h : TauCeti.HasWeakLineDerivOn volume ⟨interior D, isOpen_interior⟩ u v (axis i)) :
    ByParts D i u v := by
  obtain ⟨O, hO, rfl⟩ := hD
  intro φ hφ hc hsupp
  have hHc : IsClosed (range (𝓡∂ n)) := (𝓡∂ n).isClosed_range
  have hK : IsCompact (tsupport φ ∩ range (𝓡∂ n)) := hc.isCompact.inter_right hHc
  have hKD : tsupport φ ∩ range (𝓡∂ n) ⊆ O ∩ range (𝓡∂ n) := hsupp
  have hDm : MeasurableSet (O ∩ range (𝓡∂ n)) := hO.measurableSet.inter hHc.measurableSet
  have huK := hu _ hKD hK
  have hvK := hv _ hKD hK
  have hKH : ∀ x ∈ tsupport φ ∩ range (𝓡∂ n), 0 ≤ x 0 := fun x hx => by
    have := hx.2; rw [range_modelWithCornersEuclideanHalfSpace] at this; exact this
  have hφd : ∀ x, partialD i φ x = lineDeriv ℝ φ x (axis i) := fun x =>
    ((hφ.differentiable (by simp)) x).lineDeriv_eq_fderiv.symm
  have hφdc : Continuous (fun x => partialD i φ x) := by
    have : Continuous (fun x => fderiv ℝ φ x) := hφ.continuous_fderiv (by simp)
    exact this.clm_apply continuous_const
  -- vanishing off K
  have hvan : ∀ x, x ∉ tsupport φ ∩ range (𝓡∂ n) → ∀ ε : ℝ, 0 < ε →
      faceCutoff ε x * partialD i φ x = 0 ∧ faceCutoff ε x * φ x = 0 := by
    intro x hx ε hε
    by_cases hxH : x ∈ range (𝓡∂ n)
    · have hxs : x ∉ tsupport φ := fun h => hx ⟨h, hxH⟩
      simp [partialD, fderiv_of_notMem_tsupport ℝ hxs, image_eq_zero_of_notMem_tsupport hxs]
    · rw [range_modelWithCornersEuclideanHalfSpace] at hxH
      have : faceCutoff ε x = 0 := faceCutoff_zero hε (by
        have : x 0 < 0 := not_le.mp hxH
        linarith)
      simp [this]
  have hvan0 : ∀ x ∈ (O ∩ range (𝓡∂ n)) \ (tsupport φ ∩ range (𝓡∂ n)),
      partialD i φ x = 0 ∧ φ x = 0 := by
    intro x hx
    have hxs : x ∉ tsupport φ := fun h => hx.2 ⟨h, hx.1.2⟩
    exact ⟨by simp [partialD, fderiv_of_notMem_tsupport ℝ hxs], image_eq_zero_of_notMem_tsupport hxs⟩
  -- the limit statements
  have hA := tendsto_faceCutoff_integral hK hKH hφdc huK
  have hB := tendsto_faceCutoff_integral hK hKH hφ.continuous hvK
  -- the identity for each ε > 0
  have hE : ∀ ε : ℝ, 0 < ε →
      ∫ x in tsupport φ ∩ range (𝓡∂ n), (faceCutoff ε x * partialD i φ x) • u x =
        -∫ x in tsupport φ ∩ range (𝓡∂ n), (faceCutoff ε x * φ x) • v x := by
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
    have hw : ∫ x, lineDeriv ℝ (fun y => faceCutoff ε y * φ y) x (axis i) • u x =
        -∫ x, (faceCutoff ε x * φ x) • v x :=
      h.integral_lineDeriv_smul_eq_neg_integral_smul
        ⟨fun y => faceCutoff ε y * φ y, hφε, hcε, hsε⟩
    have e1 : ∀ x, lineDeriv ℝ (fun y => faceCutoff ε y * φ y) x (axis i) • u x =
        (faceCutoff ε x * partialD i φ x) • u x := fun x => by
      rw [lineDeriv_faceCutoff_mul hi, hφd]
    simp only [e1] at hw
    have h1 : ∫ x, (faceCutoff ε x * partialD i φ x) • u x =
        ∫ x in tsupport φ ∩ range (𝓡∂ n), (faceCutoff ε x * partialD i φ x) • u x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [(hvan x hx ε hε).1]; simp).symm
    have h2 : ∫ x, (faceCutoff ε x * φ x) • v x =
        ∫ x in tsupport φ ∩ range (𝓡∂ n), (faceCutoff ε x * φ x) • v x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [(hvan x hx ε hε).2]; simp).symm
    rw [h1, h2] at hw
    exact hw
  -- conclude
  have hlim : Tendsto (fun ε : ℝ => ∫ x in tsupport φ ∩ range (𝓡∂ n), (faceCutoff ε x * partialD i φ x) • u x) (𝓝[>] 0)
      (𝓝 (-∫ x in tsupport φ ∩ range (𝓡∂ n), φ x • v x)) := by
    refine (hB.neg).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hE ε hε).symm
  have := tendsto_nhds_unique hA hlim
  rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero hDm hKD (fun x hx => by
        rw [(hvan0 x hx).1]; simp),
    setIntegral_eq_of_subset_of_forall_diff_eq_zero hDm hKD (fun x hx => by
        rw [(hvan0 x hx).2]; simp)]
  exact this

end Tangential

section TestPairing

variable {n : ℕ} [NeZero n] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem integrableOn_smul_of_localL2 {D : Set (E n)}
    (hD : ∃ O, IsOpen O ∧ D = O ∩ range (𝓡∂ n)) {a : E n → ℝ} (ha : Continuous a)
    (hc : HasCompactSupport a) (hs : tsupport a ∩ range (𝓡∂ n) ⊆ D) {w : E n → F}
    (hw : LocalL2 D w) : IntegrableOn (fun y => a y • w y) D := by
  obtain ⟨O, hO, rfl⟩ := hD
  have hHc : IsClosed (range (𝓡∂ n)) := (𝓡∂ n).isClosed_range
  have hK : IsCompact (tsupport a ∩ range (𝓡∂ n)) := hc.isCompact.inter_right hHc
  have h1 := integrable_smul_of_memLp hK ha (hw _ hs hK)
  refine IntegrableOn.of_forall_diff_eq_zero (s := tsupport a ∩ range (𝓡∂ n)) h1
    (hO.measurableSet.inter hHc.measurableSet) fun x hx => ?_
  have : x ∉ tsupport a := fun h => hx.2 ⟨h, hx.1.2⟩
  simp [image_eq_zero_of_notMem_tsupport this]

theorem fderivWithin_eq_fderiv_of_eqOn {Ψ G : E n → ℝ} (h : EqOn Ψ G (range (𝓡∂ n))) {z : E n}
    (hz : 0 < z 0) : fderivWithin ℝ G (range (𝓡∂ n)) z = fderiv ℝ Ψ z := by
  have hnhds : range (𝓡∂ n) ∈ 𝓝 z := by
    rw [← mem_interior_iff_mem_nhds, interior_range_modelWithCornersEuclideanHalfSpace]
    exact hz
  rw [fderivWithin_of_mem_nhds hnhds]
  have hev : Ψ =ᶠ[𝓝 z] G := Filter.eventually_of_mem hnhds h
  exact hev.symm.fderiv_eq

theorem ae_pos_of_subset_range {D : Set (E n)} (hD : MeasurableSet D)
    (hDH : D ⊆ range (𝓡∂ n)) : ∀ᵐ z ∂(volume.restrict D), 0 < z 0 := by
  have hnull : ∀ᵐ z ∂(volume : Measure (E n)), z 0 ≠ 0 := by
    rw [ae_iff]; simpa using volume_face_eq_zero (n := n)
  filter_upwards [ae_restrict_of_ae hnull, ae_restrict_mem hD] with z hz hzD
  have := hDH hzD
  rw [range_modelWithCornersEuclideanHalfSpace] at this
  exact lt_of_le_of_ne this (Ne.symm hz)

theorem integrableOn_testPair {D : Set (E n)}
    (hD : ∃ O, IsOpen O ∧ D = O ∩ range (𝓡∂ n)) (i : Fin n) {w dw : E n → F}
    (hw : LocalL2 D w) (hdw : LocalL2 D dw) {Ψ : E n → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hc : HasCompactSupport Ψ) (hs : tsupport Ψ ∩ range (𝓡∂ n) ⊆ D) :
    IntegrableOn (fun y => Ψ y • dw y + partialD i Ψ y • w y) D := by
  have h1 : IntegrableOn (fun y => Ψ y • dw y) D :=
    integrableOn_smul_of_localL2 hD hΨ.continuous hc hs hdw
  have hdc : Continuous (fun y => partialD i Ψ y) :=
    (hΨ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdsupp : tsupport (fun y => partialD i Ψ y) ⊆ tsupport Ψ :=
    tsupport_fderiv_apply_subset ℝ (axis i)
  have h2 : IntegrableOn (fun y => partialD i Ψ y • w y) D :=
    integrableOn_smul_of_localL2 hD hdc (hc.fderiv_apply ℝ (axis i))
      ((inter_subset_inter_left _ hdsupp).trans hs) hw
  exact h1.add h2

/-- The pairing `∫_D (Ψ w' + ∂ᵢΨ w)` of a test function with a function `w` having
`ByParts` derivative `w'` in direction `i` vanishes. -/
theorem integral_testPair_eq_zero {D : Set (E n)}
    (hD : ∃ O, IsOpen O ∧ D = O ∩ range (𝓡∂ n)) {i : Fin n} {w dw : E n → F}
    (hw : LocalL2 D w) (hdw : LocalL2 D dw) (hby : ByParts D i w dw) {Ψ : E n → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hc : HasCompactSupport Ψ) (hs : tsupport Ψ ∩ range (𝓡∂ n) ⊆ D) :
    (∫ y in D, (Ψ y • dw y + partialD i Ψ y • w y)) = 0 := by
  have h1 : IntegrableOn (fun y => Ψ y • dw y) D :=
    integrableOn_smul_of_localL2 hD hΨ.continuous hc hs hdw
  have hdc : Continuous (fun y => partialD i Ψ y) :=
    (hΨ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdsupp : tsupport (fun y => partialD i Ψ y) ⊆ tsupport Ψ :=
    tsupport_fderiv_apply_subset ℝ (axis i)
  have h2 : IntegrableOn (fun y => partialD i Ψ y • w y) D :=
    integrableOn_smul_of_localL2 hD hdc (hc.fderiv_apply ℝ (axis i))
      ((inter_subset_inter_left _ hdsupp).trans hs) hw
  rw [integral_add h1 h2, hby Ψ hΨ hc hs]
  simp

end TestPairing

end LocalCalderon
