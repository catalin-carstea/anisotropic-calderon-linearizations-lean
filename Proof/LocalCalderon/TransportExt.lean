module

public import Proof.LocalCalderon.TransportGhost
public import Proof.LocalCalderon.TransportZT
import Mathlib

/-! Local smooth extension, across the face, of a face preserving change of variables between
relatively open subsets of the half space, with the sign of the normal coordinate preserved. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon
open Set MeasureTheory Filter TopologicalSpace _root_.Metric
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} [NeZero n]

/-- Seeley extension for the half space `range (𝓡∂ n)` in any dimension `n ≠ 0`. -/
theorem exists_contDiff_eqOn_range' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {Φ : E n → F} (h : ContDiffOn ℝ ∞ Φ (range (𝓡∂ n))) :
    ∃ g : E n → F, ContDiff ℝ ∞ g ∧ EqOn g Φ (range (𝓡∂ n)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact exists_contDiff_eqOn_range h

theorem inter_range_mem_nhdsWithin {O : Set (E n)} (hO : IsOpen O) {y : E n} (hy : y ∈ O) :
    O ∩ range (𝓡∂ n) ∈ 𝓝[range (𝓡∂ n)] y := by
  rw [inter_comm]; exact inter_mem_nhdsWithin _ (hO.mem_nhds hy)

theorem eq_sum_axis (v : E n) : v = ∑ j, v j • (axis j : E n) := by
  ext i
  simp [axis, Pi.single_apply]

theorem axis_apply_zero_self : (axis (0 : Fin n) : E n) 0 = 1 := by simp [axis]

theorem axis_apply_zero_of_ne {j : Fin n} (hj : j ≠ 0) : (axis j : E n) 0 = 0 := by
  simp [axis, Pi.single_apply, hj.symm]

/-- Fermat at a face point: the normal coordinate of a map into the half space which fixes the face
has nonnegative derivative along inward directions. -/
theorem normal_nonneg {τ : E n → E n} {D : E n →L[ℝ] E n} {y : E n} (hy0 : y 0 = 0)
    (hD : HasFDerivWithinAt τ D (range (𝓡∂ n)) y)
    (hmin : ∀ᶠ z in 𝓝[range (𝓡∂ n)] y, 0 ≤ τ z 0) (hτy : τ y 0 = 0) {v : E n} (hv : 0 ≤ v 0) :
    0 ≤ D v 0 := by
  let π : E n →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin n)
  have hf : HasFDerivWithinAt (fun z => π (τ z)) (π.comp D) (range (𝓡∂ n)) y :=
    π.hasFDerivAt.comp_hasFDerivWithinAt y hD
  have hmin' : IsLocalMinOn (fun z => π (τ z)) (range (𝓡∂ n)) y := by
    unfold IsLocalMinOn IsMinFilter
    filter_upwards [hmin] with z hz
    show τ y 0 ≤ τ z 0
    rw [hτy]; exact hz
  have hyH : y ∈ range (𝓡∂ n) := mem_range_iff.mpr (by rw [hy0])
  have hyvH : y + v ∈ range (𝓡∂ n) := mem_range_iff.mpr (by
    simp only [PiLp.add_apply, hy0, zero_add]; exact hv)
  have hcone : v ∈ posTangentConeAt (range (𝓡∂ n)) y := by
    have := mem_posTangentConeAt_of_segment_subset
      ((𝓡∂ n).convex_range.segment_subset hyH hyvH)
    simpa using this
  exact hmin'.hasFDerivWithinAt_nonneg hf hcone

/-- At a face point where the transition is invertible the normal derivative is positive. -/
theorem normal_pos {τ : E n → E n} {D : E n →L[ℝ] E n} {y : E n} (hy0 : y 0 = 0)
    (hD : HasFDerivWithinAt τ D (range (𝓡∂ n)) y)
    (hmin : ∀ᶠ z in 𝓝[range (𝓡∂ n)] y, 0 ≤ τ z 0) (hτy : τ y 0 = 0)
    (hsurj : Function.Surjective D) : 0 < D (axis 0) 0 := by
  have h0 : 0 ≤ D (axis 0) 0 :=
    normal_nonneg hy0 hD hmin hτy (by rw [axis_apply_zero_self]; exact zero_le_one)
  have hj : ∀ j : Fin n, j ≠ 0 → D (axis j) 0 = 0 := by
    intro j hj
    have h1 := normal_nonneg hy0 hD hmin hτy (v := axis j) (by rw [axis_apply_zero_of_ne hj])
    have h2 := normal_nonneg hy0 hD hmin hτy (v := -axis j)
      (by simp [axis_apply_zero_of_ne hj])
    simp only [map_neg, PiLp.neg_apply] at h2
    linarith
  obtain ⟨v, hv⟩ := hsurj (axis 0)
  have hv0 : D v 0 = 1 := by rw [hv]; exact axis_apply_zero_self
  have hsum : D v 0 = v 0 * D (axis 0) 0 := by
    have h1 : D v = ∑ j, v j • D (axis j) := by
      conv_lhs => rw [eq_sum_axis v]
      simp [map_sum, map_smul]
    have h2 : D v 0 = ∑ j, v j * D (axis j) 0 := by
      rw [h1]
      simp
    rw [h2, Finset.sum_eq_single (0 : Fin n)]
    · intro j _ hjne
      rw [hj j hjne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rcases h0.lt_or_eq with h | h
  · exact h
  · rw [← h, mul_zero] at hsum
    rw [hsum] at hv0
    exact absurd hv0 (by norm_num)

theorem norm_sub_coord_le (z : E n) : ‖z - (z 0) • (axis (0 : Fin n) : E n)‖ ≤ ‖z‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  by_cases hi : i = 0
  · subst hi
    simp [axis]
    positivity
  · simp [axis, Ne.symm hi]

/-- A map with positive normal derivative on a ball around a face point, fixing the face, sends the
open lower half space of the ball into the lower half space. -/
theorem sign_neg_of_deriv_pos {g : E n → E n} (hg : ContDiff ℝ ∞ g) {c : E n} {r : ℝ}
    (hc0 : c 0 = 0) (hpos : ∀ y ∈ closedBall c r, 0 < (fderiv ℝ g y (axis 0)) 0)
    (hface : ∀ y ∈ closedBall c r, y 0 = 0 → g y 0 = 0) {y : E n} (hy : y ∈ closedBall c r)
    (hy0 : y 0 < 0) : g y 0 < 0 := by
  set y₁ : E n := y - (y 0) • (axis (0 : Fin n) : E n) with hy₁
  have hy₁0 : y₁ 0 = 0 := by simp [hy₁, axis_apply_zero_self]
  have hy₁c : y₁ ∈ closedBall c r := by
    rw [mem_closedBall, dist_eq_norm] at hy ⊢
    have : y₁ - c = (y - c) - ((y - c) 0) • (axis (0 : Fin n) : E n) := by
      simp [hy₁, hc0]
      abel
    rw [this]
    exact (norm_sub_coord_le _).trans hy
  have hseg : ∀ t ∈ Icc (y 0) 0, y₁ + t • (axis (0 : Fin n) : E n) ∈ closedBall c r := by
    intro t ht
    have h1 : y₁ + t • (axis (0 : Fin n) : E n) = y₁ + (t / y 0) • (y - y₁) := by
      have : y - y₁ = (y 0) • (axis (0 : Fin n) : E n) := by simp [hy₁]
      rw [this, smul_smul, div_mul_cancel₀ _ hy0.ne]
    rw [h1]
    refine (convex_closedBall c r).add_smul_sub_mem hy₁c hy ⟨?_, ?_⟩
    · exact div_nonneg_of_nonpos ht.2 hy0.le
    · rw [div_le_one_of_neg hy0]; exact ht.1
  let φ : ℝ → ℝ := fun t => g (y₁ + t • (axis (0 : Fin n) : E n)) 0
  let π : E n →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin n)
  have hderiv : ∀ t, HasDerivAt φ (fderiv ℝ g (y₁ + t • (axis (0 : Fin n) : E n)) (axis 0) 0) t := by
    intro t
    have hc : HasDerivAt (fun t : ℝ => y₁ + t • (axis (0 : Fin n) : E n)) (axis 0) t := by
      simpa using ((hasDerivAt_id t).smul_const (axis (0 : Fin n) : E n)).const_add y₁
    have h2 := ((hg.differentiable (by simp)) (y₁ + t • (axis (0 : Fin n) : E n))).hasFDerivAt.comp_hasDerivAt
      t hc
    have h3 := π.hasFDerivAt.comp_hasDerivAt t h2
    exact h3
  have hmono : StrictMonoOn φ (Icc (y 0) 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
    · exact fun t _ => (hderiv t).continuousAt.continuousWithinAt
    · intro t ht
      rw [(hderiv t).deriv]
      exact hpos _ (hseg t (interior_subset ht))
  have hφ0 : φ 0 = 0 := by
    simp only [φ, zero_smul, add_zero]
    exact hface y₁ hy₁c hy₁0
  have hφy : φ (y 0) = g y 0 := by
    have : y₁ + (y 0) • (axis (0 : Fin n) : E n) = y := by simp [hy₁]
    simp only [φ, this]
  have := hmono ⟨le_rfl, hy0.le⟩ ⟨hy0.le, le_rfl⟩ hy0
  rw [hφ0, hφy] at this
  exact this

theorem exists_local_extension {S : Set (E n)} (hS : RelOpen S) {τ : E n → E n}
    (hτ : ContDiffOn ℝ ∞ τ S) (hmaps : ∀ y ∈ S, 0 ≤ τ y 0)
    (hface : ∀ y ∈ S, (τ y 0 = 0 ↔ y 0 = 0)) {y₀ : E n} (hy₀ : y₀ ∈ S)
    (hdet : (fderivWithin ℝ τ (range (𝓡∂ n)) y₀).det ≠ 0) :
    ∃ g : E n → E n, ContDiff ℝ ∞ g ∧ ∃ r : ℝ, 0 < r ∧
      closedBall y₀ r ∩ range (𝓡∂ n) ⊆ S ∧
      (∀ y ∈ closedBall y₀ r ∩ range (𝓡∂ n), g y = τ y) ∧
      (∀ y ∈ closedBall y₀ r, (fderiv ℝ g y).det ≠ 0) ∧
      (∀ y ∈ ball y₀ r ∩ range (𝓡∂ n), fderiv ℝ g y = fderivWithin ℝ τ (range (𝓡∂ n)) y) ∧
      (∀ y ∈ closedBall y₀ r, 0 < y 0 → 0 < g y 0) ∧
      (∀ y ∈ closedBall y₀ r, y 0 < 0 → g y 0 < 0) := by
  have hS' := hS
  obtain ⟨O, hO, rfl⟩ := hS
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO y₀ hy₀.1
  let ζ : ContDiffBump y₀ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hζtsupp : tsupport (ζ : E n → ℝ) = closedBall y₀ (ε / 2) := ζ.tsupport_eq
  have hζO : tsupport (ζ : E n → ℝ) ⊆ O := by
    rw [hζtsupp]
    exact (closedBall_subset_ball (by linarith)).trans hεO
  have hζ : ContDiff ℝ ∞ (ζ : E n → ℝ) := ζ.contDiff
  -- the cut off map is smooth on the whole half space
  have hF : ContDiffOn ℝ ∞ (fun y => (ζ : E n → ℝ) y • τ y) (range (𝓡∂ n)) := by
    intro y hy
    by_cases hyO : y ∈ O
    · have h1 : ContDiffWithinAt ℝ ∞ τ (O ∩ range (𝓡∂ n)) y := hτ y ⟨hyO, hy⟩
      have h2 : ContDiffWithinAt ℝ ∞ τ (range (𝓡∂ n)) y :=
        h1.mono_of_mem_nhdsWithin (inter_range_mem_nhdsWithin hO hyO)
      exact hζ.contDiffWithinAt.smul h2
    · have hyt : y ∉ tsupport (ζ : E n → ℝ) := fun h => hyO (hζO h)
      have hev : (ζ : E n → ℝ) =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.1 hyt
      have : (fun y => (ζ : E n → ℝ) y • τ y) =ᶠ[𝓝 y] fun _ => (0 : E n) := by
        filter_upwards [hev] with z hz
        simp [hz]
      exact (contDiffWithinAt_const).congr_of_eventuallyEq
        (this.filter_mono nhdsWithin_le_nhds) (by simp [hev.self_of_nhds])
  obtain ⟨g, hg, hgF⟩ := exists_contDiff_eqOn_range' hF
  have hgτ : ∀ y ∈ closedBall y₀ (ε / 4) ∩ range (𝓡∂ n), g y = τ y := by
    intro y hy
    rw [hgF hy.2]
    simp only [ζ.one_of_mem_closedBall hy.1, one_smul]
  have hballO : closedBall y₀ (ε / 4) ⊆ O :=
    (closedBall_subset_ball (by linarith)).trans hεO
  -- differentiability data at y₀
  have hy₀H : y₀ ∈ range (𝓡∂ n) := hy₀.2
  have hdiff : DifferentiableWithinAt ℝ τ (range (𝓡∂ n)) y₀ :=
    ((hτ.differentiableOn (by simp)) y₀ hy₀).mono_of_mem_nhdsWithin
      (inter_range_mem_nhdsWithin hO hy₀.1)
  have hfd : ∀ y ∈ ball y₀ (ε / 4) ∩ range (𝓡∂ n),
      fderiv ℝ g y = fderivWithin ℝ τ (range (𝓡∂ n)) y := by
    intro y hy
    have hev : g =ᶠ[𝓝[range (𝓡∂ n)] y] τ := by
      have : ball y₀ (ε / 4) ∈ 𝓝 y := isOpen_ball.mem_nhds hy.1
      filter_upwards [inter_mem_nhdsWithin (range (𝓡∂ n)) this] with z hz
      exact hgτ z ⟨ball_subset_closedBall hz.2, hz.1⟩
    rw [← (hg.differentiable (by simp) y).fderivWithin ((𝓡∂ n).uniqueDiffOn y hy.2)]
    exact hev.fderivWithin_eq (hgτ y ⟨ball_subset_closedBall hy.1, hy.2⟩)
  have hfd₀ : fderiv ℝ g y₀ = fderivWithin ℝ τ (range (𝓡∂ n)) y₀ :=
    hfd y₀ ⟨mem_ball_self (by positivity), hy₀H⟩
  -- the three open conditions
  have hdetc : ∀ᶠ y in 𝓝 y₀, (fderiv ℝ g y).det ≠ 0 := by
    have hc : ContinuousAt (fun y => (fderiv ℝ g y).det) y₀ :=
      ContinuousLinearMap.continuous_det.continuousAt.comp
        ((hg.continuous_fderiv (by simp)).continuousAt)
    refine hc.eventually_ne ?_
    rw [hfd₀]; exact hdet
  have hposc : ∀ᶠ y in 𝓝 y₀, y₀ 0 = 0 → 0 < (fderiv ℝ g y (axis 0)) 0 := by
    by_cases h0 : y₀ 0 = 0
    · have hsurj : Function.Surjective (fderivWithin ℝ τ (range (𝓡∂ n)) y₀) := by
        have hu : IsUnit (fderivWithin ℝ τ (range (𝓡∂ n)) y₀ : E n →ₗ[ℝ] E n) := by
          rw [LinearMap.isUnit_iff_isUnit_det]
          exact (isUnit_iff_ne_zero.mpr hdet)
        exact (Module.End.isUnit_iff _ |>.1 hu).2
      have hmin : ∀ᶠ z in 𝓝[range (𝓡∂ n)] y₀, 0 ≤ τ z 0 := by
        filter_upwards [inter_range_mem_nhdsWithin hO hy₀.1] with z hz
        exact hmaps z hz
      have hp := normal_pos h0 hdiff.hasFDerivWithinAt hmin ((hface y₀ hy₀).2 h0) hsurj
      have hc : ContinuousAt (fun y => (fderiv ℝ g y (axis 0)) 0) y₀ :=
        ((EuclideanSpace.proj (0 : Fin n) : E n →L[ℝ] ℝ).continuous.comp
          ((hg.continuous_fderiv (by simp)).clm_apply continuous_const)).continuousAt
      have hp' : 0 < (fderiv ℝ g y₀ (axis 0)) 0 := by rw [hfd₀]; exact hp
      filter_upwards [hc.eventually (lt_mem_nhds hp')] with y hy _ using hy
    · exact Eventually.of_forall fun y h => absurd h h0
  have hposy : ∀ᶠ y in 𝓝 y₀, 0 < y₀ 0 → 0 < y 0 := by
    by_cases h0 : 0 < y₀ 0
    · have hc : ContinuousAt (fun y : E n => y 0) y₀ :=
        ((EuclideanSpace.proj (0 : Fin n) : E n →L[ℝ] ℝ).continuous).continuousAt
      filter_upwards [hc.eventually (lt_mem_nhds h0)] with y hy _ using hy
    · exact Eventually.of_forall fun y h => absurd h h0
  obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff_ball.1
    (hdetc.and (hposc.and hposy))
  let r : ℝ := min (ε / 4) (δ / 2)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrε : r ≤ ε / 4 := min_le_left _ _
  have hrδ : r < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hcb : closedBall y₀ r ⊆ ball y₀ δ := closedBall_subset_ball hrδ
  have hcbS : closedBall y₀ r ∩ range (𝓡∂ n) ⊆ O ∩ range (𝓡∂ n) := fun y hy =>
    ⟨hballO (closedBall_subset_closedBall hrε hy.1), hy.2⟩
  have hgτr : ∀ y ∈ closedBall y₀ r ∩ range (𝓡∂ n), g y = τ y := fun y hy =>
    hgτ y ⟨closedBall_subset_closedBall hrε hy.1, hy.2⟩
  refine ⟨g, hg, r, hr, hcbS, hgτr, fun y hy => (hδP y (hcb hy)).1, ?_, ?_, ?_⟩
  · intro y hy
    exact hfd y ⟨ball_subset_ball hrε hy.1, hy.2⟩
  · intro y hy hy0
    have hyH : y ∈ range (𝓡∂ n) := mem_range_iff.mpr hy0.le
    have hyS := hcbS ⟨hy, hyH⟩
    rw [hgτr y ⟨hy, hyH⟩]
    refine lt_of_le_of_ne (hmaps y hyS) (fun h => hy0.ne' ((hface y hyS).1 h.symm))
  · intro y hy hy0
    by_cases h0 : y₀ 0 = 0
    · refine sign_neg_of_deriv_pos hg h0 (fun z hz => ((hδP z (hcb hz)).2.1 h0)) ?_ hy hy0
      intro z hz hz0
      have hzH : z ∈ range (𝓡∂ n) := mem_range_iff.mpr hz0.symm.le
      have hzS := hcbS ⟨hz, hzH⟩
      rw [hgτr z ⟨hz, hzH⟩]
      exact (hface z hzS).2 hz0
    · have h0' : 0 < y₀ 0 := lt_of_le_of_ne (mem_range_iff.mp hy₀H) (Ne.symm h0)
      have := (hδP y (hcb hy)).2.2 h0'
      linarith

end LocalCalderon
