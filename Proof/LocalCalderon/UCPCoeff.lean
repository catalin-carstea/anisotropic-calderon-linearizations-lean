module

public import Proof.LocalCalderon.Sobolev
public import Proof.LocalCalderon.CarlemanComplex
import Mathlib

/-! Global modification of the coefficients, the Carleman weight, and elementary bounds.

-- Adapted from Proof/CalderonN/Continuation.lean (calderon-theorem-1-1): `contDiff_of_tsupport_subset`,
-- `wt`, `contDiff_wt`, `fderiv_wt_ne`, `wt_ge`, `le_zero_of_decay`, and the global coefficient
-- construction `exists_global_coeff` (redone entrywise). -/

@[expose] public section

noncomputable section
open MeasureTheory Metric Filter Topology Set TopologicalSpace Finset
open scoped ContDiff ENNReal

namespace LocalCalderon.Carleman

variable {d : ℕ}

theorem contDiff_of_tsupport_subset' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (E d) → F} {O : Set (E d)} (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O)
    (hs : tsupport f ⊆ O) : ContDiff ℝ ∞ f := by
  refine contDiff_of_contDiffOn_union_of_isOpen hf (t := (tsupport f)ᶜ)
    ((contDiffOn_const (c := (0 : F))).congr fun x hx => image_eq_zero_of_notMem_tsupport hx)
    ?_ hO (isClosed_tsupport f).isOpen_compl
  ext x; by_cases hx : x ∈ tsupport f
  · simp [hs hx]
  · simp [hx]

/-- Global smooth positive definite modification of the coefficients, equal to the originals on
the inner ball of the bump. -/
theorem exists_global_coeff {Ω : Set (E d)} (hΩ : IsOpen Ω) {a : E d → Matrix (Fin d) (Fin d) ℝ}
    (ha : ∀ i k, ContDiffOn ℝ ∞ (fun x => a x i k) Ω) (hpos : ∀ x ∈ Ω, (a x).PosDef)
    {b : E d → Fin d → ℂ} (hb : ∀ k, ContDiffOn ℝ ∞ (fun x => b x k) Ω)
    {c : E d} (χ : ContDiffBump c) (hc : closedBall c χ.rOut ⊆ Ω) :
    ∃ (a' : Fin d → Fin d → E d → ℝ) (b' : Fin d → E d → ℂ),
      (∀ i k, ContDiff ℝ ∞ (a' i k)) ∧ (∀ i k, a' i k = a' k i) ∧
      (∀ x (ξ : Fin d → ℝ), ξ ≠ 0 → 0 < quad a' x ξ) ∧ (∀ k, ContDiff ℝ ∞ (b' k)) ∧
      (∀ x ∈ ball c χ.rIn, ∀ i k, a' i k =ᶠ[𝓝 x] fun y => a y i k) ∧
      (∀ x ∈ closedBall c χ.rIn, ∀ i k, a' i k x = a x i k) ∧
      (∀ x ∈ closedBall c χ.rIn, ∀ k, b' k x = b x k) := by
  have hsupp : ∀ x, χ x ≠ 0 → x ∈ Ω := by
    intro x hx
    refine hc (ball_subset_closedBall ?_)
    have : x ∈ Function.support χ := hx
    rwa [χ.support_eq] at this
  have htsupp : tsupport (χ : E d → ℝ) ⊆ Ω := by rw [χ.tsupport_eq]; exact hc
  refine ⟨fun i k x => χ x * a x i k + (1 - χ x) * (if i = k then 1 else 0),
    fun k x => χ x • b x k, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i k
    refine ContDiff.add ?_ ((contDiff_const.sub χ.contDiff).mul contDiff_const)
    refine contDiff_of_tsupport_subset' hΩ (χ.contDiff.contDiffOn.mul (ha i k)) ?_
    exact (tsupport_mul_subset_left (f := fun x => χ x)).trans htsupp
  · intro i k
    funext x
    by_cases h0 : χ x = 0
    · simp [h0, eq_comm]
    · have hx := hsupp x h0
      have := (hpos x hx).isHermitian.apply i k
      simp only [star_trivial] at this
      simp [this, eq_comm]
  · intro x ξ hξ
    have hq : quad (fun i k x => χ x * a x i k + (1 - χ x) * (if i = k then 1 else 0)) x ξ =
        χ x * (∑ i, ∑ k, a x i k * ξ i * ξ k) + (1 - χ x) * ∑ i, ξ i ^ 2 := by
      simp only [quad, add_mul, sum_add_distrib, mul_sum]
      congr 1
      · refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
      · refine sum_congr rfl fun i _ => ?_
        rw [sum_eq_single i]
        · simp; ring
        · intro k _ hk; simp [Ne.symm hk]
        · simp
    rw [hq]
    have hnz : 0 < ∑ i, ξ i ^ 2 := by
      obtain ⟨i, hi⟩ : ∃ i, ξ i ≠ 0 := by
        by_contra h; push_neg at h; exact hξ (funext h)
      exact lt_of_lt_of_le (by positivity) (single_le_sum (f := fun i => ξ i ^ 2)
        (fun j _ => sq_nonneg _) (mem_univ i))
    by_cases h0 : χ x = 0
    · simpa [h0] using hnz
    · have hx := hsupp x h0
      have hp : 0 < χ x := lt_of_le_of_ne χ.nonneg (Ne.symm h0)
      have h1 : 0 < ∑ i, ∑ k, a x i k * ξ i * ξ k := by
        have := (hpos x hx).dotProduct_mulVec_pos hξ
        simpa [dotProduct, Matrix.mulVec, mul_sum, mul_assoc, mul_comm, mul_left_comm] using this
      have h2 : 0 ≤ (1 - χ x) * ∑ i, ξ i ^ 2 :=
        mul_nonneg (sub_nonneg.2 χ.le_one) hnz.le
      nlinarith [mul_pos hp h1]
  · intro k
    refine contDiff_of_tsupport_subset' hΩ (χ.contDiff.contDiffOn.smul (hb k)) ?_
    exact (tsupport_smul_subset_left _ _).trans htsupp
  · intro x hx i k
    have hev : ∀ᶠ y in 𝓝 x, y ∈ ball c χ.rIn := isOpen_ball.mem_nhds hx
    filter_upwards [hev] with y hy
    have : χ y = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hy)
    simp [this]
  · intro x hx i k
    have : χ x = 1 := χ.one_of_mem_closedBall hx
    simp [this]
  · intro x hx k
    have : χ x = 1 := χ.one_of_mem_closedBall hx
    simp [this]

/-- The convexified weight `s² - |x - z|² - |x - x₁|²`. -/
def wt (s : ℝ) (z x₁ : E d) (x : E d) : ℝ := s ^ 2 - ‖x - z‖ ^ 2 - ‖x - x₁‖ ^ 2

theorem contDiff_wt (s : ℝ) (z x₁ : E d) : ContDiff ℝ ∞ (wt s z x₁) := by
  unfold wt
  exact (contDiff_const.sub ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))).sub
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))

theorem fderiv_wt_ne {s r₀ : ℝ} {z x₁ : E d} (hs : 0 < s) (hd : dist x₁ z = s)
    (hr₀ : r₀ ≤ s / 4) {x : E d} (hx : x ∈ closedBall x₁ r₀) :
    fderiv ℝ (wt s z x₁) x ≠ 0 := by
  have hd' : HasFDerivAt (wt s z x₁) _ x :=
    ((hasFDerivAt_const (s ^ 2) x).sub ((hasFDerivAt_id x).sub_const z).norm_sq).sub
      (((hasFDerivAt_id x).sub_const x₁).norm_sq)
  intro h
  set v : E d := (x - z) + (x - x₁) with hv
  have h0 : fderiv ℝ (wt s z x₁) x v = 0 := by rw [h]; rfl
  rw [hd'.fderiv] at h0
  simp only [sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, ContinuousLinearMap.id_apply] at h0
  have hvv : inner ℝ v v = 0 := by
    rw [hv, inner_add_left]; simp only [hv] at h0 ⊢; simp at h0; linarith
  have hv0 : v = 0 := inner_self_eq_zero.mp hvv
  have he : x₁ - z = v - (2 : ℝ) • (x - x₁) := by rw [hv, two_smul]; abel
  have h1 : ‖x₁ - z‖ = s := by rw [← dist_eq_norm]; exact hd
  have h2 : ‖x - x₁‖ ≤ r₀ := by rw [← dist_eq_norm]; exact hx
  have h3 : ‖x₁ - z‖ ≤ ‖v‖ + 2 * ‖x - x₁‖ := by
    rw [he]; refine (norm_sub_le _ _).trans (le_of_eq ?_); rw [norm_smul]; norm_num
  rw [hv0, norm_zero] at h3
  linarith

theorem wt_ge {s r₀ a b : ℝ} (hs : 0 < s) (hr₀ : 0 < r₀) (ha0 : 0 ≤ a)
    (ha : a < r₀ ^ 2 / (16 * (s + r₀))) (hb0 : 0 ≤ b) (hb : b ≤ a + s) :
    -(r₀ ^ 2 / 8) ≤ s ^ 2 - b ^ 2 - a ^ 2 := by
  have hpos : 0 < 16 * (s + r₀) := by positivity
  have h1 : a * (16 * (s + r₀)) < r₀ ^ 2 := by rwa [lt_div_iff₀ hpos] at ha
  have h2 : a ≤ r₀ := by nlinarith
  have h3 : b ^ 2 ≤ (a + s) ^ 2 := pow_le_pow_left₀ hb0 hb 2
  nlinarith [mul_le_mul_of_nonneg_left h2 ha0]

theorem le_zero_of_decay {I K a b T : ℝ} (hab : a < b)
    (h : ∀ τ ≥ T, Real.exp (2 * τ * b) * I ≤ K * Real.exp (2 * τ * a)) : I ≤ 0 := by
  have hc : 0 < 2 * (b - a) := by linarith
  have ht : Tendsto (fun τ : ℝ => K * Real.exp (-(2 * (b - a) * τ))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hc)).const_mul K
    simpa using this
  refine ge_of_tendsto ht ((eventually_ge_atTop T).mono fun τ hτ => ?_)
  have h1 := h τ hτ
  have he : Real.exp (2 * τ * a) = Real.exp (-(2 * (b - a) * τ)) * Real.exp (2 * τ * b) := by
    rw [← Real.exp_add]; ring_nf
  rw [he, ← mul_assoc] at h1
  exact le_of_mul_le_mul_right (by rw [mul_comm I]; exact h1) (Real.exp_pos (2 * τ * b))

/-- A function in `L^∞` of a measure is bounded almost everywhere. -/
theorem ae_bound_of_memLp_top {μ : Measure (E d)} {f : E d → ℂ} (h : MemLp f ⊤ μ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ x ∂μ, ‖f x‖ ≤ B := by
  have hlt : eLpNormEssSup f μ < ⊤ := by
    have := h.eLpNorm_lt_top
    rwa [eLpNorm_exponent_top h.aestronglyMeasurable] at this
  refine ⟨(eLpNormEssSup f μ).toReal, ENNReal.toReal_nonneg, ?_⟩
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  rw [← ofReal_norm] at hx
  exact (ENNReal.ofReal_le_iff_le_toReal hlt.ne).1 hx

/-- Bound for the lower-order part, with a dimension-dependent constant. -/
theorem lower_bound (B : ℝ) (hB : 0 ≤ B) (p : Fin d → ℂ) (q : ℂ) (H : Fin d → ℂ) (W : ℂ)
    (hp : ∀ k, ‖p k‖ ≤ B) (hq : ‖q‖ ≤ B) :
    ‖∑ k, p k * H k + q * W‖ ^ 2 ≤ 2 * (d + 1) * B ^ 2 * (‖W‖ ^ 2 + ∑ k, ‖H k‖ ^ 2) := by
  have h1 : ‖∑ k, p k * H k + q * W‖ ≤ B * (∑ k, ‖H k‖) + B * ‖W‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans ?_
      rw [mul_sum]
      refine sum_le_sum fun k _ => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hp k) (norm_nonneg _)
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_right hq (norm_nonneg _)
  have h2 : (∑ k, ‖H k‖) ^ 2 ≤ d * ∑ k, ‖H k‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin d))) (f := fun k => ‖H k‖)
    simpa using this
  have hn : 0 ≤ B * (∑ k, ‖H k‖) + B * ‖W‖ := by positivity
  calc ‖∑ k, p k * H k + q * W‖ ^ 2 ≤ (B * (∑ k, ‖H k‖) + B * ‖W‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = B ^ 2 * ((∑ k, ‖H k‖) + ‖W‖) ^ 2 := by ring
    _ ≤ B ^ 2 * (2 * (∑ k, ‖H k‖) ^ 2 + 2 * ‖W‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        nlinarith [sq_nonneg ((∑ k, ‖H k‖) - ‖W‖)]
    _ ≤ B ^ 2 * (2 * (d * ∑ k, ‖H k‖ ^ 2) + 2 * ‖W‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        linarith
    _ ≤ 2 * (d + 1) * B ^ 2 * (‖W‖ ^ 2 + ∑ k, ‖H k‖ ^ 2) := by
        have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        have hs0 : 0 ≤ ∑ k, ‖H k‖ ^ 2 := sum_nonneg fun k _ => sq_nonneg _
        nlinarith [sq_nonneg B, mul_nonneg (sq_nonneg B) (mul_nonneg hd0 (sq_nonneg ‖W‖)),
          mul_nonneg (sq_nonneg B) (sq_nonneg ‖W‖), mul_nonneg (sq_nonneg B) hs0]

end LocalCalderon.Carleman
