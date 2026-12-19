module

public import Proof.LocalCalderon.Geometry
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib

/-! Zero extension across the face of the half-space of a cutoff chart function with zero
face trace, and its weak derivatives on the whole space. -/

@[expose] public section
noncomputable section
namespace LocalCalderon
open Set MeasureTheory Filter Metric
open scoped ContDiff Topology ENNReal

variable {n : ℕ} [NeZero n]

/-- Smooth step in the normal coordinate. -/
def etaM (m : ℕ) (y : E n) : ℝ := Real.smoothTransition ((m : ℝ) * y 0 - 1)

theorem contDiff_etaM (m : ℕ) : ContDiff ℝ ∞ (etaM (n := n) m) := by
  have h0 : ContDiff ℝ ∞ (fun y : E n => y 0) :=
    (EuclideanSpace.proj (0 : Fin n) : E n →L[ℝ] ℝ).contDiff
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.mul h0).sub contDiff_const)

theorem etaM_nonneg (m : ℕ) (y : E n) : 0 ≤ etaM m y := Real.smoothTransition.nonneg _

theorem etaM_le_one (m : ℕ) (y : E n) : etaM m y ≤ 1 := Real.smoothTransition.le_one _

theorem etaM_eq_zero (m : ℕ) {y : E n} (hy : y 0 ≤ 0) : etaM m y = 0 :=
  Real.smoothTransition.zero_of_nonpos (by
    have : (m : ℝ) * y 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) hy
    linarith)

theorem tendsto_etaM {y : E n} (hy : 0 < y 0) : Tendsto (fun m : ℕ => etaM m y) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_ge (2 / y 0)
  filter_upwards [eventually_ge_atTop N] with m hm
  symm
  refine Real.smoothTransition.one_of_one_le ?_
  have : (2 : ℝ) / y 0 ≤ m := hN.trans (by exact_mod_cast hm)
  rw [div_le_iff₀ hy] at this
  linarith

theorem tsupport_etaM_subset (m : ℕ) :
    tsupport (etaM (n := n) m) ⊆ {y | 1 ≤ (m : ℝ) * y 0} := by
  refine closure_minimal (fun y hy => ?_) (isClosed_le continuous_const
    (continuous_const.mul (EuclideanSpace.proj (0 : Fin n) : E n →L[ℝ] ℝ).continuous))
  by_contra h
  apply hy
  simp only [etaM]
  exact Real.smoothTransition.zero_of_nonpos (by simp only [mem_ofPred_eq, not_le] at h; linarith)

theorem lineDeriv_etaM_axis (m : ℕ) {i : Fin n} (hi : i ≠ 0) (y : E n) :
    fderiv ℝ (etaM m) y (axis i) = 0 := by
  have h0 : HasFDerivAt (fun y : E n => y 0) (EuclideanSpace.proj (0 : Fin n) : E n →L[ℝ] ℝ) y :=
    (EuclideanSpace.proj (0 : Fin n) : E n →L[ℝ] ℝ).hasFDerivAt
  have h1 : HasFDerivAt (fun y : E n => (m : ℝ) * y 0 - 1)
      ((m : ℝ) • (EuclideanSpace.proj (0 : Fin n) : E n →L[ℝ] ℝ)) y := by
    simpa using (h0.const_mul (m : ℝ)).sub_const 1
  have h2 := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
    ((m : ℝ) * y 0 - 1)).hasFDerivAt.comp y h1
  have h3 : HasFDerivAt (etaM (n := n) m) _ y := h2
  rw [h3.fderiv]
  simp [axis, hi.symm]


/-- The closed half-space `{y₀ ≥ 0}`. -/
def hs (n : ℕ) [NeZero n] : Set (E n) := {y | 0 ≤ y 0}

theorem isClosed_hs : IsClosed (hs n) :=
  isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin n) : E n →L[ℝ] ℝ).continuous

theorem measurableSet_hs : MeasurableSet (hs n) := isClosed_hs.measurableSet

/-- Hypotheses on chart data for the zero extension. -/
structure ZeroExtData (O : Set (E n)) (χ : E n → ℝ) (v : E n → ℂ) (d : Fin n → E n → ℂ) :
    Prop where
  isOpen : IsOpen O
  contDiff : ContDiff ℝ ∞ χ
  compact : HasCompactSupport χ
  subO : tsupport χ ⊆ O
  memv : MemLp v 2 (volume.restrict (tsupport χ ∩ hs n))
  memd : ∀ i, MemLp (d i) 2 (volume.restrict (tsupport χ ∩ hs n))
  weak : ∀ i, TauCeti.HasWeakLineDerivOn volume ⟨interior (O ∩ hs n), isOpen_interior⟩
    v (d i) (axis i)
  face : ∀ ϑ : E n → ℝ, ContDiff ℝ ∞ ϑ → HasCompactSupport ϑ →
    tsupport ϑ ∩ hs n ⊆ O ∩ hs n →
    ∫ y in O ∩ hs n, fderiv ℝ ϑ y (axis 0) • v y = -∫ y in O ∩ hs n, ϑ y • d 0 y

namespace ZeroExtData

variable {O : Set (E n)} {χ : E n → ℝ} {v : E n → ℂ} {d : Fin n → E n → ℂ}

theorem isCompact_K (h : ZeroExtData O χ v d) : IsCompact (tsupport χ ∩ hs n) :=
  h.compact.inter_right isClosed_hs

theorem measurableSet_K (h : ZeroExtData O χ v d) : MeasurableSet (tsupport χ ∩ hs n) :=
  h.isCompact_K.measurableSet

theorem integrableOn_smul_v (h : ZeroExtData O χ v d) {a : E n → ℝ} (ha : Continuous a) :
    IntegrableOn (fun y => a y • v y) (tsupport χ ∩ hs n) volume := by
  haveI : IsFiniteMeasure (volume.restrict (tsupport χ ∩ hs n)) :=
    ⟨by simpa using h.isCompact_K.measure_lt_top⟩
  have hv : Integrable v (volume.restrict (tsupport χ ∩ hs n)) := h.memv.integrable one_le_two
  obtain ⟨C, hC⟩ := (h.isCompact_K.image ha).isBounded.exists_norm_le
  refine Integrable.bdd_smul hv C ha.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem h.measurableSet_K] with y hy
  exact hC _ ⟨y, hy, rfl⟩

theorem integrableOn_smul_d (h : ZeroExtData O χ v d) (i : Fin n) {a : E n → ℝ}
    (ha : Continuous a) :
    IntegrableOn (fun y => a y • d i y) (tsupport χ ∩ hs n) volume := by
  haveI : IsFiniteMeasure (volume.restrict (tsupport χ ∩ hs n)) :=
    ⟨by simpa using h.isCompact_K.measure_lt_top⟩
  have hv : Integrable (d i) (volume.restrict (tsupport χ ∩ hs n)) :=
    (h.memd i).integrable one_le_two
  obtain ⟨C, hC⟩ := (h.isCompact_K.image ha).isBounded.exists_norm_le
  refine Integrable.bdd_smul hv C ha.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem h.measurableSet_K] with y hy
  exact hC _ ⟨y, hy, rfl⟩


omit [NeZero n] in
/-- Product rule for the derivative of `φ * χ` in a direction. -/
theorem fderiv_mul_apply {φ χ : E n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hχ : ContDiff ℝ ∞ χ)
    (y w : E n) :
    fderiv ℝ (fun y => φ y * χ y) y w = φ y * fderiv ℝ χ y w + χ y * fderiv ℝ φ y w := by
  have := fderiv_fun_mul (c := φ) (d := χ) (x := y)
    ((hφ.differentiable (by simp)) y) ((hχ.differentiable (by simp)) y)
  simpa using congrArg (fun L => L w) this

theorem master_normal (h : ZeroExtData O χ v d) {φ : E n → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ∫ y in tsupport χ ∩ hs n, (χ y * fderiv ℝ φ y (axis 0) + φ y * fderiv ℝ χ y (axis 0)) • v y =
      -∫ y in tsupport χ ∩ hs n, (φ y * χ y) • d 0 y := by
  have hsub : tsupport (fun y => φ y * χ y) ⊆ tsupport χ := tsupport_mul_subset_right
  have hϑc : HasCompactSupport (fun y => φ y * χ y) :=
    IsCompact.of_isClosed_subset h.compact (isClosed_tsupport _) hsub
  have hface := h.face (fun y => φ y * χ y) (hφ.mul h.contDiff) hϑc
    (fun y hy => ⟨h.subO (hsub hy.1), hy.2⟩)
  have hT : MeasurableSet (O ∩ hs n) := h.isOpen.measurableSet.inter measurableSet_hs
  have hKT : tsupport χ ∩ hs n ⊆ O ∩ hs n := fun y hy => ⟨h.subO hy.1, hy.2⟩
  have e1 : ∫ y in O ∩ hs n, fderiv ℝ (fun y => φ y * χ y) y (axis 0) • v y =
      ∫ y in tsupport χ ∩ hs n, fderiv ℝ (fun y => φ y * χ y) y (axis 0) • v y :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hT hKT (fun y hy => by
      have h1 : y ∉ tsupport χ := fun hy' => hy.2 ⟨hy', hy.1.2⟩
      have h2 : y ∉ tsupport (fun y => φ y * χ y) := fun h' => h1 (hsub h')
      simp [fderiv_of_notMem_tsupport ℝ h2])
  have e2 : ∫ y in O ∩ hs n, (φ y * χ y) • d 0 y =
      ∫ y in tsupport χ ∩ hs n, (φ y * χ y) • d 0 y :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hT hKT (fun y hy => by
      have h1 : y ∉ tsupport χ := fun hy' => hy.2 ⟨hy', hy.1.2⟩
      have h2 : y ∉ tsupport (fun y => φ y * χ y) := fun h' => h1 (hsub h')
      simp [image_eq_zero_of_notMem_tsupport h2])
  rw [e1, e2] at hface
  refine Eq.trans ?_ hface
  refine setIntegral_congr_fun h.measurableSet_K fun y _ => ?_
  simp only [fderiv_mul_apply hφ h.contDiff]
  congr 1
  ring


theorem volume_face_eq_zero : volume {y : E n | y 0 = 0} = 0 := by
  have hne : LinearMap.ker (EuclideanSpace.proj (0 : Fin n) : E n →L[ℝ] ℝ).toLinearMap ≠ ⊤ := by
    intro htop
    have : (axis (0 : Fin n) : E n) ∈ LinearMap.ker
        (EuclideanSpace.proj (0 : Fin n) : E n →L[ℝ] ℝ).toLinearMap := by rw [htop]; trivial
    simp [axis] at this
  have := Measure.addHaar_submodule (volume : Measure (E n)) _ hne
  convert this using 2
  ext y
  simp

theorem master_tangential (h : ZeroExtData O χ v d) {φ : E n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {i : Fin n} (hi : i ≠ 0) :
    ∫ y in tsupport χ ∩ hs n, (χ y * fderiv ℝ φ y (axis i) + φ y * fderiv ℝ χ y (axis i)) • v y =
      -∫ y in tsupport χ ∩ hs n, (φ y * χ y) • d i y := by
  set K := tsupport χ ∩ hs n with hK
  let ϑ : ℕ → E n → ℝ := fun m y => φ y * χ y * etaM m y
  have hϑd : ∀ m, ContDiff ℝ ∞ (ϑ m) := fun m => (hφ.mul h.contDiff).mul (contDiff_etaM m)
  have hϑsub : ∀ m, tsupport (ϑ m) ⊆ tsupport χ ∩ {y | 1 ≤ (m : ℝ) * y 0} := fun m y hy =>
    ⟨(tsupport_mul_subset_left.trans tsupport_mul_subset_right) hy,
      tsupport_etaM_subset m (tsupport_mul_subset_right hy)⟩
  have hϑK : ∀ m, tsupport (ϑ m) ⊆ K := fun m y hy => by
    obtain ⟨h1, h2⟩ := hϑsub m hy
    refine ⟨h1, ?_⟩
    by_contra hneg
    have : y 0 < 0 := lt_of_not_ge hneg
    have : (m : ℝ) * y 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) this.le
    simp only [mem_ofPred_eq] at h2
    linarith
  have hϑc : ∀ m, HasCompactSupport (ϑ m) := fun m =>
    IsCompact.of_isClosed_subset h.isCompact_K (isClosed_tsupport _) (hϑK m)
  have hϑint : ∀ m, tsupport (ϑ m) ⊆ interior (O ∩ hs n) := fun m y hy => by
    have hsub' : O ∩ {z : E n | 0 < z 0} ⊆ O ∩ hs n := fun z hz => ⟨hz.1, show 0 ≤ z 0 from le_of_lt hz.2⟩
    have hopen : IsOpen (O ∩ {z : E n | 0 < z 0}) := h.isOpen.inter (isOpen_lt continuous_const
        (EuclideanSpace.proj (0 : Fin n) : E n →L[ℝ] ℝ).continuous)
    obtain ⟨h1, h2⟩ := hϑsub m hy
    have hy0 : 0 < y 0 := by
      simp only [mem_ofPred_eq] at h2
      by_contra hneg
      have : (m : ℝ) * y 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) (not_lt.1 hneg)
      linarith
    exact interior_maximal hsub' hopen ⟨h.subO h1, hy0⟩
  have hwk : ∀ m, ∫ y, lineDeriv ℝ (ϑ m) y (axis i) • v y = -∫ y, ϑ m y • d i y := fun m =>
    (TauCeti.hasWeakLineDerivOn_iff (h.weak i).locallyIntegrableOn
      (h.weak i).locallyIntegrableOn_deriv).1 (h.weak i) (ϑ m) (hϑd m) (hϑc m) (hϑint m)
  have hcont : ∀ (g : E n → ℝ), ContDiff ℝ ∞ g → Continuous fun y => fderiv ℝ g y (axis i) :=
    fun g hg => (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  let a : E n → ℝ := fun y => χ y * fderiv ℝ φ y (axis i) + φ y * fderiv ℝ χ y (axis i)
  have ha : Continuous a :=
    (h.contDiff.continuous.mul (hcont φ hφ)).add (hφ.continuous.mul (hcont χ h.contDiff))
  have hlin : ∀ m y, lineDeriv ℝ (ϑ m) y (axis i) = etaM m y * a y := fun m y => by
    rw [((hϑd m).differentiable (by simp) y).lineDeriv_eq_fderiv]
    have := fderiv_mul_apply (hφ.mul h.contDiff) (contDiff_etaM m) y (axis i)
    simp only [ϑ]
    rw [this, fderiv_mul_apply hφ h.contDiff, lineDeriv_etaM_axis m hi]
    simp only [a]; ring
  have hvK : ∀ m, ∀ y, y ∉ K → lineDeriv ℝ (ϑ m) y (axis i) • v y = 0 := fun m y hy => by
    rw [((hϑd m).differentiable (by simp) y).lineDeriv_eq_fderiv,
      fderiv_of_notMem_tsupport ℝ (fun h' => hy (hϑK m h'))]
    simp
  have hdK : ∀ m, ∀ y, y ∉ K → ϑ m y • d i y = 0 := fun m y hy => by
    rw [image_eq_zero_of_notMem_tsupport (fun h' => hy (hϑK m h'))]
    simp
  have hA : ∀ m, ∫ y in K, (etaM m y * a y) • v y = -∫ y in K, (φ y * χ y * etaM m y) • d i y :=
    fun m => by
    have h1 := hwk m
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (hvK m),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (hdK m)] at h1
    simpa only [hlin m] using h1
  have hae : ∀ᵐ y ∂(volume.restrict K), 0 < y 0 := by
    have h0 : ∀ᵐ y ∂(volume : Measure (E n)), y 0 ≠ 0 := by
      rw [ae_iff]; simpa using volume_face_eq_zero (n := n)
    filter_upwards [ae_restrict_of_ae h0, ae_restrict_mem h.measurableSet_K] with y hy1 hy2
    exact lt_of_le_of_ne hy2.2 (Ne.symm hy1)
  have hmeasA : ∀ m, AEStronglyMeasurable (fun y => (etaM m y * a y) • v y)
      (volume.restrict K) := fun m =>
    (h.integrableOn_smul_v ((contDiff_etaM m).continuous.mul ha)).aestronglyMeasurable
  have hmeasB : ∀ m, AEStronglyMeasurable (fun y => (φ y * χ y * etaM m y) • d i y)
      (volume.restrict K) := fun m =>
    (h.integrableOn_smul_d i (((hφ.continuous.mul h.contDiff.continuous)).mul
      (contDiff_etaM m).continuous)).aestronglyMeasurable
  have hlimA : Tendsto (fun m : ℕ => ∫ y in K, (etaM m y * a y) • v y) atTop
      (𝓝 (∫ y in K, (a y) • v y)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => ‖(a y) • v y‖) hmeasA
      (h.integrableOn_smul_v ha).norm (fun m => ?_) ?_
    · refine Eventually.of_forall fun y => ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (etaM_nonneg m y)]
      have h1 := etaM_le_one m y
      have h2 := mul_nonneg (abs_nonneg (a y)) (norm_nonneg (v y))
      nlinarith
    · filter_upwards [hae] with y hy
      simpa using ((tendsto_etaM hy).mul_const (a y)).smul_const (v y)
  have hlimB : Tendsto (fun m : ℕ => ∫ y in K, (φ y * χ y * etaM m y) • d i y) atTop
      (𝓝 (∫ y in K, (φ y * χ y) • d i y)) := by
    have hb : Continuous fun y => φ y * χ y := hφ.continuous.mul h.contDiff.continuous
    refine tendsto_integral_of_dominated_convergence (fun y => ‖(φ y * χ y) • d i y‖) hmeasB
      (h.integrableOn_smul_d i hb).norm (fun m => ?_) ?_
    · refine Eventually.of_forall fun y => ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (etaM_nonneg m y)]
      have h1 := etaM_le_one m y
      have h2 := mul_nonneg (abs_nonneg (φ y * χ y)) (norm_nonneg (d i y))
      rw [abs_mul] at h2 ⊢
      nlinarith
    · filter_upwards [hae] with y hy
      simpa using ((tendsto_etaM hy).const_mul (φ y * χ y)).smul_const (d i y)
  have hlimB' := hlimB.neg
  rw [← funext hA] at hlimB'
  exact tendsto_nhds_unique hlimA hlimB'


theorem master (h : ZeroExtData O χ v d) {φ : E n → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : Fin n) :
    ∫ y in tsupport χ ∩ hs n, (χ y * fderiv ℝ φ y (axis i) + φ y * fderiv ℝ χ y (axis i)) • v y =
      -∫ y in tsupport χ ∩ hs n, (φ y * χ y) • d i y := by
  by_cases hi : i = 0
  · subst hi; exact h.master_normal hφ
  · exact h.master_tangential hφ hi

omit [NeZero n] in
theorem continuous_fderiv_apply {g : E n → ℝ} (hg : ContDiff ℝ ∞ g) (w : E n) :
    Continuous fun y => fderiv ℝ g y w :=
  (hg.continuous_fderiv (by simp)).clm_apply continuous_const

end ZeroExtData

/-- The zero extension of `χ • v` across the face. -/
def zext (χ : E n → ℝ) (v : E n → ℂ) : E n → ℂ :=
  (tsupport χ ∩ hs n).indicator (fun y => χ y • v y)

/-- The corresponding candidate weak partial. -/
def zextD (χ : E n → ℝ) (v : E n → ℂ) (dv : E n → ℂ) (i : Fin n) : E n → ℂ :=
  (tsupport χ ∩ hs n).indicator (fun y => χ y • dv y + fderiv ℝ χ y (axis i) • v y)

namespace ZeroExtData

variable {O : Set (E n)} {χ : E n → ℝ} {v : E n → ℂ} {d : Fin n → E n → ℂ}

theorem integrable_zext (h : ZeroExtData O χ v d) : Integrable (zext χ v) volume := by
  unfold zext
  rw [integrable_indicator_iff h.measurableSet_K]
  exact h.integrableOn_smul_v h.contDiff.continuous

theorem integrable_zextD (h : ZeroExtData O χ v d) (i : Fin n) :
    Integrable (zextD χ v (d i) i) volume := by
  unfold zextD
  rw [integrable_indicator_iff h.measurableSet_K]
  exact (h.integrableOn_smul_d i h.contDiff.continuous).add
    (h.integrableOn_smul_v (continuous_fderiv_apply h.contDiff _))

theorem hasWeakLineDerivOn_zext (h : ZeroExtData O χ v d) (i : Fin n) :
    TauCeti.HasWeakLineDerivOn volume (⊤ : TopologicalSpace.Opens (E n)) (zext χ v)
      (zextD χ v (d i) i) (axis i) := by
  rw [TauCeti.hasWeakLineDerivOn_iff (h.integrable_zext.locallyIntegrable.locallyIntegrableOn _)
    ((h.integrable_zextD i).locallyIntegrable.locallyIntegrableOn _)]
  intro φ hφ _ _
  have hM := h.master hφ i
  have hc1 : Continuous fun y => fderiv ℝ φ y (axis i) := continuous_fderiv_apply hφ _
  have hc2 : Continuous fun y => fderiv ℝ χ y (axis i) := continuous_fderiv_apply h.contDiff _
  have hcφ := hφ.continuous
  have hcχ := h.contDiff.continuous
  have iA := h.integrableOn_smul_v (a := fun y => χ y * fderiv ℝ φ y (axis i)) (hcχ.mul hc1)
  have iB := h.integrableOn_smul_v (a := fun y => φ y * fderiv ℝ χ y (axis i)) (hcφ.mul hc2)
  have iC := h.integrableOn_smul_d i (a := fun y => φ y * χ y) (hcφ.mul hcχ)
  have hM' : (∫ y in tsupport χ ∩ hs n, (χ y * fderiv ℝ φ y (axis i)) • v y) +
      (∫ y in tsupport χ ∩ hs n, (φ y * fderiv ℝ χ y (axis i)) • v y) =
      -∫ y in tsupport χ ∩ hs n, (φ y * χ y) • d i y := by
    rw [← integral_add iA iB]
    simpa only [add_smul] using hM
  have e1 : ∫ y, lineDeriv ℝ φ y (axis i) • zext χ v y =
      ∫ y in tsupport χ ∩ hs n, (χ y * fderiv ℝ φ y (axis i)) • v y := by
    rw [← integral_indicator h.measurableSet_K]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ tsupport χ ∩ hs n
    · simp only [zext, indicator_of_mem hy, (hφ.differentiable (by simp) y).lineDeriv_eq_fderiv,
        smul_smul]
      rw [mul_comm]
    · simp [zext, indicator_of_notMem hy]
  have e2 : ∫ y, φ y • zextD χ v (d i) i y =
      (∫ y in tsupport χ ∩ hs n, (φ y * χ y) • d i y) +
        (∫ y in tsupport χ ∩ hs n, (φ y * fderiv ℝ χ y (axis i)) • v y) := by
    rw [← integral_add iC iB, ← integral_indicator h.measurableSet_K]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ tsupport χ ∩ hs n
    · simp only [zextD, indicator_of_mem hy, smul_add, smul_smul, add_smul]
    · simp [zextD, indicator_of_notMem hy]
  rw [e1, e2]
  linear_combination hM'

end ZeroExtData

end LocalCalderon
