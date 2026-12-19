module

public import Proof.LocalCalderon.GlobalG9Dilate
import Mathlib
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-! # G9, integration by parts up to the boundary of the half-space

Adapted from `TauCeti.HasWeakFDerivOn.add_comp_normalReflection` and its private helper
`integral_fderiv_mul_eq_neg_of_halfSpace` (Tau Ceti, `Analysis/Sobolev/Trace/Reflection/Basic.lean`),
reproved here on `E n` for vector-valued functions. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.G9
open Set MeasureTheory Filter TopologicalSpace TauCeti
open scoped ContDiff Topology

variable {n : ℕ} [NeZero n]

/-- The open upper half-space `{x | 0 < x 0}`. -/
def up : Set (E n) := {x | 0 < x 0}

theorem isOpen_up : IsOpen (up : Set (E n)) :=
  isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin n)).continuous

theorem mem_up {x : E n} : x ∈ (up : Set (E n)) ↔ 0 < x 0 := Iff.rfl

/-- The upper half-space as an open set. -/
def upO (n : ℕ) [NeZero n] : Opens (E n) := ⟨up, isOpen_up⟩

/-- The boundary cutoff of slope `k`. -/
def cut (k : ℝ) (x : E n) : ℝ := Real.smoothTransition (k * x 0 - 1)

theorem contDiff_coord0 : ContDiff ℝ ∞ (fun x : E n => x 0) :=
  (EuclideanSpace.proj (0 : Fin n) : E n →L[ℝ] ℝ).contDiff

theorem contDiff_cut (k : ℝ) : ContDiff ℝ ∞ (cut k : E n → ℝ) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_coord0).sub contDiff_const)

theorem cut_nonneg (k : ℝ) (x : E n) : 0 ≤ cut k x := Real.smoothTransition.nonneg _

theorem cut_le_one (k : ℝ) (x : E n) : cut k x ≤ 1 := Real.smoothTransition.le_one _

theorem cut_eq_zero {k : ℝ} {x : E n} (h : k * x 0 ≤ 1) : cut k x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem cut_eq_one {k : ℝ} {x : E n} (h : 2 ≤ k * x 0) : cut k x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem tsupport_cut_subset {k : ℝ} (hk : 0 < k) : tsupport (cut k : E n → ℝ) ⊆ up := by
  have hcl : IsClosed {x : E n | 1 / k ≤ x 0} :=
    isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin n)).continuous
  have hsub : Function.support (cut k : E n → ℝ) ⊆ {x : E n | 1 / k ≤ x 0} := by
    intro x hx
    by_contra hlt
    apply hx
    apply cut_eq_zero
    have : x 0 < 1 / k := not_le.1 hlt
    rw [lt_div_iff₀ hk] at this
    linarith
  refine (closure_minimal hsub hcl).trans fun x hx => ?_
  have : 1 / k ≤ x 0 := hx
  exact lt_of_lt_of_le (by positivity) this

theorem hasFDerivAt_cut (k : ℝ) (x : E n) :
    HasFDerivAt (cut k : E n → ℝ)
      ((deriv Real.smoothTransition (k * x 0 - 1) * k) •
        (EuclideanSpace.proj (0 : Fin n) : E n →L[ℝ] ℝ)) x := by
  have h1 : HasFDerivAt (fun y : E n => k * y 0 - 1)
      (k • (EuclideanSpace.proj (0 : Fin n) : E n →L[ℝ] ℝ)) x :=
    (((EuclideanSpace.proj (0 : Fin n) : E n →L[ℝ] ℝ).hasFDerivAt (x := x)).const_mul k).sub_const 1
  have h2 := (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) (k * x 0 - 1)
    |>.hasDerivAt.comp_hasFDerivAt x h1
  have hc : (cut k : E n → ℝ) = Real.smoothTransition ∘ fun y => k * y 0 - 1 := rfl
  rw [hc]
  convert h2 using 1
  ext y
  simp
  ring

theorem lineDeriv_cut (k : ℝ) (x v : E n) :
    lineDeriv ℝ (cut k : E n → ℝ) x v = deriv Real.smoothTransition (k * x 0 - 1) * (k * v 0) := by
  rw [(hasFDerivAt_cut k x).hasLineDerivAt v |>.lineDeriv]
  simp [mul_assoc]

theorem eventually_two_le_mul (x : E n) (hx : 0 < x 0) :
    ∀ᶠ k : ℕ in atTop, 2 ≤ ((k : ℝ) + 1) * x 0 := by
  obtain ⟨N, hN⟩ := exists_nat_ge (2 / x 0)
  filter_upwards [eventually_ge_atTop N] with k hk
  have : 2 / x 0 ≤ (k : ℝ) + 1 := by
    have : (N : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rwa [div_le_iff₀ hx] at this

/-- Cutting off near the boundary does not change the integral in the limit. -/
theorem tendsto_integral_cut {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : E n → F}
    (hH : Integrable H) (hH0 : ∀ x : E n, ¬ 0 < x 0 → H x = 0) :
    Tendsto (fun k : ℕ => ∫ x, cut ((k : ℝ) + 1) x • H x) atTop (𝓝 (∫ x, H x)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => ‖H x‖)
    (fun k => (contDiff_cut _).continuous.aestronglyMeasurable.smul hH.1) hH.norm
    (fun k => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
  · rw [norm_smul, Real.norm_of_nonneg (cut_nonneg _ x)]
    exact mul_le_of_le_one_left (norm_nonneg _) (cut_le_one _ x)
  · by_cases hx : 0 < x 0
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_two_le_mul x hx] with k hk
      rw [cut_eq_one hk, one_smul]
    · simp [hH0 x hx]

/-- A function vanishing on the boundary hyperplane is Lipschitz in the normal coordinate. -/
theorem abs_le_of_zero_boundary {χ : E n → ℝ} (hχ : ContDiff ℝ ∞ χ) {M : ℝ}
    (hM : ∀ y, ‖fderiv ℝ χ y‖ ≤ M) (hχ0 : ∀ x : E n, x 0 = 0 → χ x = 0) {x : E n}
    (hx : 0 ≤ x 0) : |χ x| ≤ M * x 0 := by
  set p : E n := x - (x 0) • axis (0 : Fin n) with hp
  have hp0 : p 0 = 0 := by simp [hp, axis]
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := χ) (s := Set.univ)
    (fun y _ => (hχ.differentiable (by simp)) y) (fun y _ => hM y) convex_univ (mem_univ p)
    (mem_univ x)
  rw [hχ0 p hp0, sub_zero, Real.norm_eq_abs] at h
  have hnorm : ‖x - p‖ = x 0 := by
    simp only [hp, sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_nonneg hx]
    simp [axis]
  rwa [hnorm] at h

theorem norm_cutDeriv_le {χ : E n → ℝ} (hχ : ContDiff ℝ ∞ χ) {M C : ℝ} (hM0 : 0 ≤ M) (hC0 : 0 ≤ C)
    (hM : ∀ y, ‖fderiv ℝ χ y‖ ≤ M) (hC : ∀ t ∈ Icc (-1 : ℝ) 1, ‖deriv Real.smoothTransition t‖ ≤ C)
    (hχ0 : ∀ x : E n, x 0 = 0 → χ x = 0) (c : ℝ) (k : ℕ) (x : E n) :
    |χ x * (deriv Real.smoothTransition (((k : ℝ) + 1) * x 0 - 1) * (((k : ℝ) + 1) * c))| ≤
      2 * (C * M * |c|) := by
  by_cases hxa : 0 < x 0
  swap
  · rw [Real.smoothTransition.deriv_of_nonpos (by nlinarith [(by positivity : (0:ℝ) < (k : ℝ) + 1)])]
    simp only [zero_mul, mul_zero, abs_zero]; positivity
  by_cases hs : 1 < ((k : ℝ) + 1) * x 0 - 1
  · rw [Real.smoothTransition.deriv_of_one_le hs.le]
    simp only [zero_mul, mul_zero, abs_zero]; positivity
  push Not at hs
  have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hs' : -1 ≤ ((k : ℝ) + 1) * x 0 - 1 := by nlinarith [mul_pos hpos hxa]
  have hCs := hC _ ⟨hs', hs⟩
  rw [Real.norm_eq_abs] at hCs
  have h2 : ((k : ℝ) + 1) * x 0 ≤ 2 := by linarith
  have hχx := abs_le_of_zero_boundary hχ hM hχ0 hxa.le
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos hpos]
  calc |χ x| * (|deriv Real.smoothTransition (((k : ℝ) + 1) * x 0 - 1)| * (((k : ℝ) + 1) * |c|))
      ≤ (M * x 0) * (C * (((k : ℝ) + 1) * |c|)) := by gcongr
    _ = C * M * |c| * (((k : ℝ) + 1) * x 0) := by ring
    _ ≤ C * M * |c| * 2 := by gcongr
    _ = 2 * (C * M * |c|) := by ring

theorem tendsto_integral_dcut {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : E n → F}
    (hH : LocallyIntegrable H volume) {χ : E n → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχ0 : ∀ x : E n, x 0 = 0 → χ x = 0) (c : ℝ) :
    Tendsto (fun k : ℕ => ∫ x, (χ x * (deriv Real.smoothTransition (((k : ℝ) + 1) * x 0 - 1) *
      (((k : ℝ) + 1) * c))) • H x) atTop (𝓝 0) := by
  have hdst : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hdst.continuousOn
    (s := Icc (-1 : ℝ) 1)
  obtain ⟨M, hM⟩ :=
    (hχ.continuous_fderiv (by simp)).bounded_above_of_compact_support (hχc.fderiv (𝕜 := ℝ))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨by norm_num, by norm_num⟩)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hK : MeasurableSet (tsupport χ) := hχc.isCompact.measurableSet
  have hbound : Integrable fun x => 2 * (C * M * |c|) * (tsupport χ).indicator
      (fun x => ‖H x‖) x :=
    (IntegrableOn.integrable_indicator (hH.integrableOn_isCompact hχc.isCompact).norm hK).const_mul _
  have hmeas (k : ℕ) : AEStronglyMeasurable (fun x => (χ x * (deriv Real.smoothTransition
      (((k : ℝ) + 1) * x 0 - 1) * (((k : ℝ) + 1) * c))) • H x) volume := by
    refine (hχ.continuous.mul ((hdst.comp ((continuous_const.mul
      (EuclideanSpace.proj (0 : Fin n)).continuous).sub continuous_const)).mul
      continuous_const)).aestronglyMeasurable.smul hH.aestronglyMeasurable
  have hlim := tendsto_integral_of_dominated_convergence (f := fun _ => (0 : F)) _
    hmeas hbound (fun k => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
  · simpa using hlim
  · rw [norm_smul, Real.norm_eq_abs]
    by_cases hxK : x ∈ tsupport χ
    · rw [indicator_of_mem hxK]
      calc _ ≤ (2 * (C * M * |c|)) * ‖H x‖ :=
            mul_le_mul_of_nonneg_right (norm_cutDeriv_le hχ hM0 hC0 hM hC hχ0 c k x)
              (norm_nonneg _)
        _ = _ := by ring
    · simp only [image_eq_zero_of_notMem_tsupport hxK, zero_mul, abs_zero, zero_mul]
      exact mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => norm_nonneg _) _)
  · by_cases hxa : 0 < x 0
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_two_le_mul x hxa] with k hk
      rw [Real.smoothTransition.deriv_of_one_le (by linarith)]
      simp
    · refine tendsto_const_nhds.congr fun k => ?_
      rw [Real.smoothTransition.deriv_of_nonpos
        (by nlinarith [(by positivity : (0:ℝ) < (k : ℝ) + 1)])]
      simp

theorem integrable_cut_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : E n → F}
    (hH : Integrable H) (k : ℝ) : Integrable fun x => cut k x • H x := by
  refine hH.norm.mono' ((contDiff_cut k).continuous.aestronglyMeasurable.smul hH.1) ?_
  refine Eventually.of_forall fun x => ?_
  rw [norm_smul, Real.norm_of_nonneg (cut_nonneg _ x)]
  exact mul_le_of_le_one_left (norm_nonneg _) (cut_le_one _ x)

/-- **Integration by parts up to the boundary.** `f` has weak derivative `g` in direction `v` on
the open upper half-space, and both are locally integrable up to the boundary. Then the
integration by parts identity holds against every smooth compactly supported `χ` (not only those
supported in the half-space) as soon as `v` is tangent to the boundary or `χ` vanishes there. -/
theorem ibp_up {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E n → F} {v : E n}
    (h : HasWeakLineDerivOn volume (upO n) f g v)
    (hf : LocallyIntegrable ((up : Set (E n)).indicator f) volume)
    (hg : LocallyIntegrable ((up : Set (E n)).indicator g) volume)
    {χ : E n → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hv : v 0 = 0 ∨ ∀ x : E n, x 0 = 0 → χ x = 0) :
    ∫ x, lineDeriv ℝ χ x v • (up : Set (E n)).indicator f x =
      -∫ x, χ x • (up : Set (E n)).indicator g x := by
  have := h.completeSpace
  set fI := (up : Set (E n)).indicator f with hfI
  set gI := (up : Set (E n)).indicator g with hgI
  have hχd : Differentiable ℝ χ := hχ.differentiable (by simp)
  have hder : ∀ x, lineDeriv ℝ χ x v = fderiv ℝ χ x v := fun x => (hχd x).lineDeriv_eq_fderiv
  have hdχ : Continuous fun x => lineDeriv ℝ χ x v := by
    simp only [hder]; exact (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdχc : HasCompactSupport fun x => lineDeriv ℝ χ x v := by
    simp only [hder]; exact hχc.fderiv_apply (𝕜 := ℝ) v
  have hint1 : Integrable fun x => lineDeriv ℝ χ x v • fI x :=
    hf.integrable_smul_left_of_hasCompactSupport hdχ hdχc
  have hint3 : Integrable fun x => χ x • gI x :=
    hg.integrable_smul_left_of_hasCompactSupport hχ.continuous hχc
  have hdst : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  -- the derivative of the `k`-th cutoff in direction `v`
  set D : ℕ → E n → ℝ := fun k x =>
    deriv Real.smoothTransition (((k : ℝ) + 1) * x 0 - 1) * (((k : ℝ) + 1) * v 0) with hD
  have hcutz : ∀ (k : ℕ) (x : E n), ¬ 0 < x 0 → cut ((k : ℝ) + 1) x = 0 ∧ D k x = 0 := by
    intro k x hx
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have : ((k : ℝ) + 1) * x 0 ≤ 0 := by nlinarith
    refine ⟨cut_eq_zero (by linarith), ?_⟩
    simp only [hD]
    rw [Real.smoothTransition.deriv_of_nonpos (by linarith)]
    simp
  have hint2 (k : ℕ) : Integrable fun x => (χ x * D k x) • fI x := by
    refine hf.integrable_smul_left_of_hasCompactSupport (g := fun x => χ x * D k x) ?_ hχc.mul_right
    exact hχ.continuous.mul ((hdst.comp ((continuous_const.mul
      (EuclideanSpace.proj (0 : Fin n)).continuous).sub continuous_const)).mul continuous_const)
  have key (k : ℕ) : (∫ x, cut ((k : ℝ) + 1) x • (lineDeriv ℝ χ x v • fI x)) +
      ∫ x, (χ x * D k x) • fI x = -∫ x, cut ((k : ℝ) + 1) x • (χ x • gI x) := by
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hφ := (hasWeakLineDerivOn_iff h.locallyIntegrableOn h.locallyIntegrableOn_deriv).1 h
      (fun x => cut ((k : ℝ) + 1) x * χ x) ((contDiff_cut _).mul hχ) hχc.mul_left
      (tsupport_mul_subset_left.trans (tsupport_cut_subset hk))
    have hpt1 : ∀ x, lineDeriv ℝ (fun y => cut ((k : ℝ) + 1) y * χ y) x v • f x =
        cut ((k : ℝ) + 1) x • (lineDeriv ℝ χ x v • fI x) + (χ x * D k x) • fI x := by
      intro x
      have hfd : HasFDerivAt (fun y => cut ((k : ℝ) + 1) y * χ y) _ x :=
        (hasFDerivAt_cut ((k : ℝ) + 1) x).mul (hχd x).hasFDerivAt
      rw [(hfd.hasLineDerivAt v).lineDeriv]
      have e1 : lineDeriv ℝ χ x v = fderiv ℝ χ x v := hder x
      have e2 : (cut ((k : ℝ) + 1) x • fderiv ℝ χ x + χ x •
          ((deriv Real.smoothTransition (((k : ℝ) + 1) * x 0 - 1) * ((k : ℝ) + 1)) •
            (EuclideanSpace.proj (0 : Fin n) : E n →L[ℝ] ℝ))) v =
          cut ((k : ℝ) + 1) x * fderiv ℝ χ x v + χ x * D k x := by
        simp only [hD]
        simp [mul_assoc, mul_left_comm, mul_comm]
      rw [e2]
      by_cases hx : 0 < x 0
      · have hxu : x ∈ (up : Set (E n)) := hx
        have hfx : fI x = f x := indicator_of_mem hxu f
        rw [hfx, e1, add_smul, mul_smul, mul_smul]
      · obtain ⟨hc0, hD0⟩ := hcutz k x hx
        have hfx : fI x = 0 := indicator_of_notMem (show x ∉ (up : Set (E n)) from hx) f
        rw [hfx, hc0, hD0]
        simp
    have hpt2 : ∀ x, (fun y => cut ((k : ℝ) + 1) y * χ y) x • g x =
        cut ((k : ℝ) + 1) x • (χ x • gI x) := by
      intro x
      by_cases hx : 0 < x 0
      · have hxu : x ∈ (up : Set (E n)) := hx
        simp [hgI, indicator_of_mem hxu g, mul_smul]
      · simp [(hcutz k x hx).1]
    simp only [hpt1, hpt2] at hφ
    rw [integral_add ((integrable_cut_smul hint1 _)) (hint2 k)] at hφ
    exact hφ
  have hA := tendsto_integral_cut (H := fun x => lineDeriv ℝ χ x v • fI x) hint1
    (fun x hx => by simp [hfI, indicator_of_notMem (show x ∉ (up : Set (E n)) from hx)])
  have hC := tendsto_integral_cut (H := fun x => χ x • gI x) hint3
    (fun x hx => by simp [hgI, indicator_of_notMem (show x ∉ (up : Set (E n)) from hx)])
  have hB : Tendsto (fun k : ℕ => ∫ x, (χ x * D k x) • fI x) atTop (𝓝 0) := by
    rcases hv with hv | hv
    · have : ∀ k : ℕ, (fun x => (χ x * D k x) • fI x) = fun _ => 0 := by
        intro k; funext x; simp [hD, hv]
      simp [this]
    · exact tendsto_integral_dcut hf hχ hχc hv (v 0)
  have hlim := hA.add hB
  rw [add_zero] at hlim
  exact tendsto_nhds_unique (hlim.congr key) hC.neg

end LocalCalderon.G9
