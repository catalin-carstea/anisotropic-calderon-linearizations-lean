module

public import Proof.LocalCalderon.Volume
public import Proof.LocalCalderon.Frames
import Mathlib

/-! Uniform coefficient bounds on compact pieces of a chart. -/

@[expose] public section
noncomputable section
namespace LocalCalderon
open Set MeasureTheory Filter Matrix Metric
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

local notation "J" => 𝓡∂ n

theorem coeff_inv_continuousOn (g : Metric n M) (p : M) (i j : Fin n) :
    ContinuousOn (fun y => (coeff g p y)⁻¹ i j) (extChartAt J p).target := by
  have hA : ContinuousOn (fun y => coeff g p y) (extChartAt J p).target :=
    continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => (coeff_contDiffOn g p i j).continuousOn
  have hinv : ContinuousOn (fun y => (coeff g p y)⁻¹) (extChartAt J p).target := by
    intro y hy
    have hdet : (coeff g p y).det ≠ 0 := (coeff_det_pos g p hy).ne'
    have h1 : ContinuousAt Inv.inv (coeff g p y) := by
      refine continuousAt_matrix_inv _ ?_
      simpa [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet
    exact h1.comp_continuousWithinAt (hA y hy)
  exact (continuous_apply j).comp_continuousOn
    ((continuous_apply i).comp_continuousOn hinv)


/-- The quadratic form of the inverse coefficient matrix, on real vectors. -/
def qform (G : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, G i j * (x i * x j)

omit [NeZero n] in
theorem qform_eq_dot (G : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    qform G x = star x ⬝ᵥ (G *ᵥ x) := by
  simp only [qform, dotProduct, mulVec, star_trivial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [NeZero n] in
theorem qform_smul (G : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (x : Fin n → ℝ) :
    qform G (t • x) = t ^ 2 * qform G x := by
  simp only [qform, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem exists_quadratic_lower_bound (g : Metric n M) (p : M) {K : Set (E n)}
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt J p).target) :
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ K, ∀ a : Fin n → ℂ,
      c * ∑ i, ‖a i‖ ^ 2 ≤
        ∑ i, ∑ j, (coeff g p y)⁻¹ i j * (a i * (starRingEnd ℂ) (a j)).re := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  let Q : E n × (Fin n → ℝ) → ℝ := fun z => qform (coeff g p z.1)⁻¹ z.2
  have hQc : ContinuousOn Q (K ×ˢ sphere (0 : Fin n → ℝ) 1) := by
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
    refine ContinuousOn.mul ?_ ?_
    · exact (coeff_inv_continuousOn g p i j).comp continuousOn_fst
        (fun z hz => hKT hz.1)
    · exact (((continuous_apply i).comp continuous_snd).mul
        ((continuous_apply j).comp continuous_snd)).continuousOn
  have hne' : (K ×ˢ sphere (0 : Fin n → ℝ) 1).Nonempty := by
    obtain ⟨y, hy⟩ := hne
    refine ⟨(y, fun _ => 1), hy, ?_⟩
    simp [mem_sphere_iff_norm, pi_norm_const]
  obtain ⟨z₀, hz₀, hmin⟩ := (hK.prod (isCompact_sphere (0 : Fin n → ℝ) 1)).exists_isMinOn hne' hQc
  have hx₀ : z₀.2 ≠ 0 := by
    intro h0
    have := hz₀.2
    simp [h0] at this
  have hc₀ : 0 < Q z₀ := by
    have := ((coeff_posDef g p (hKT hz₀.1)).inv).dotProduct_mulVec_pos hx₀
    rw [← qform_eq_dot] at this
    exact this
  have hhom : ∀ y ∈ K, ∀ x : Fin n → ℝ, Q z₀ * ‖x‖ ^ 2 ≤ qform (coeff g p y)⁻¹ x := by
    intro y hy x
    by_cases hx : x = 0
    · subst hx; simp [qform]
    have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hmem : (y, ‖x‖⁻¹ • x) ∈ K ×ˢ sphere (0 : Fin n → ℝ) 1 := by
      refine ⟨hy, ?_⟩
      simp [mem_sphere_iff_norm, norm_smul, hxn.ne']
    have h1 : Q z₀ ≤ Q (y, ‖x‖⁻¹ • x) := hmin hmem
    have h2 : Q (y, ‖x‖⁻¹ • x) = (‖x‖⁻¹) ^ 2 * qform (coeff g p y)⁻¹ x := qform_smul _ _ _
    rw [h2] at h1
    have h3 : Q z₀ * ‖x‖ ^ 2 ≤ (‖x‖⁻¹) ^ 2 * qform (coeff g p y)⁻¹ x * ‖x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    calc Q z₀ * ‖x‖ ^ 2 ≤ _ := h3
      _ = qform (coeff g p y)⁻¹ x := by field_simp
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  refine ⟨Q z₀ / n, div_pos hc₀ hn, fun y hy a => ?_⟩
  set G := (coeff g p y)⁻¹ with hG
  have hre : ∑ i, ∑ j, G i j * (a i * (starRingEnd ℂ) (a j)).re =
      qform G (fun i => (a i).re) + qform G (fun i => (a i).im) := by
    simp only [qform, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [hre]
  have hb : ∀ x : Fin n → ℝ, (∑ i, x i ^ 2) ≤ n * ‖x‖ ^ 2 := fun x => by
    calc ∑ i, x i ^ 2 ≤ ∑ _i : Fin n, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => by
          have := norm_le_pi_norm x i
          rw [Real.norm_eq_abs] at this
          nlinarith [abs_nonneg (x i), sq_abs (x i)]
      _ = n * ‖x‖ ^ 2 := by simp
  have e1 : ∑ i, ‖a i‖ ^ 2 = (∑ i, (a i).re ^ 2) + ∑ i, (a i).im ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [e1]
  have h1 := hhom y hy (fun i => (a i).re)
  have h2 := hhom y hy (fun i => (a i).im)
  have h3 := hb (fun i => (a i).re)
  have h4 := hb (fun i => (a i).im)
  have hc := hc₀.le
  calc Q z₀ / n * ((∑ i, (a i).re ^ 2) + ∑ i, (a i).im ^ 2)
      ≤ Q z₀ / n * (n * ‖fun i => (a i).re‖ ^ 2 + n * ‖fun i => (a i).im‖ ^ 2) := by
        gcongr
    _ = Q z₀ * ‖fun i => (a i).re‖ ^ 2 + Q z₀ * ‖fun i => (a i).im‖ ^ 2 := by
        field_simp
    _ ≤ _ := add_le_add h1 h2


theorem exists_rho_bounds (g : Metric n M) (p : M) {K : Set (E n)}
    (hK : IsCompact K) (hKT : K ⊆ (extChartAt J p).target) :
    ∃ ρ₀ ρ₁ : ℝ, 0 < ρ₀ ∧ ∀ y ∈ K,
      ρ₀ ≤ Real.sqrt (coeff g p y).det ∧ Real.sqrt (coeff g p y).det ≤ ρ₁ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, 1, one_pos, by simp⟩
  have hc : ContinuousOn (fun y => Real.sqrt (coeff g p y).det) K :=
    (coeff_det_continuousOn g p).mono hKT
  obtain ⟨a, ha, hmin⟩ := hK.exists_isMinOn hne hc
  obtain ⟨b, hb, hmax⟩ := hK.exists_isMaxOn hne hc
  exact ⟨Real.sqrt (coeff g p a).det, Real.sqrt (coeff g p b).det,
    Real.sqrt_pos.2 (coeff_det_pos g p (hKT ha)),
    fun y hy => ⟨hmin hy, hmax hy⟩⟩

theorem exists_fderiv_bound {χ : E n → ℝ} (hχ : ContDiff ℝ ∞ χ) {K : Set (E n)}
    (hK : IsCompact K) : ∃ L : ℝ, 0 ≤ L ∧ ∀ y ∈ K, ∀ i : Fin n, ‖fderiv ℝ χ y (axis i)‖ ≤ L := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (hχ.continuous_fderiv (by simp)).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun y hy i => ?_⟩
  calc ‖fderiv ℝ χ y (axis i)‖ ≤ ‖fderiv ℝ χ y‖ * ‖axis i‖ := (fderiv ℝ χ y).le_opNorm _
    _ ≤ max C 0 := by
      have : ‖axis i‖ = 1 := by simp [axis]
      rw [this, mul_one]
      exact (hC y hy).trans (le_max_left _ _)

end LocalCalderon
