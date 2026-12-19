module
public import Proof.LocalCalderon.ENodeDefs
import Mathlib

/-! # E5: measurable right inverses of jet matrices (pseudo-inverse route) -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.E5
open Set MeasureTheory Filter Matrix
open scoped ContDiff Topology ENNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ}

/-- The Moore-Penrose right inverse `Mᴴ (M Mᴴ)⁻¹`. -/
def pinvR (M : Matrix ι (Fin q) ℂ) : Matrix (Fin q) ι ℂ := Mᴴ * (M * Mᴴ)⁻¹

theorem star_dot_self_eq_zero (v : ι → ℂ) (h : star v ⬝ᵥ v = 0) : v = 0 := by
  funext i
  have h0 : ∑ j, ((‖v j‖ ^ 2 : ℝ) : ℂ) = 0 := by
    simpa [dotProduct, Complex.conj_mul'] using h
  have hr : ∑ j, ‖v j‖ ^ 2 = 0 := by exact_mod_cast h0
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖v j‖)).mp hr i (Finset.mem_univ _)
  simpa using this

theorem gram_isUnit (M : Matrix ι (Fin q) ℂ) (hs : ∀ d : ι → ℂ, ∃ c, M *ᵥ c = d) :
    IsUnit (M * Mᴴ).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  have key : ∀ x : ι → ℂ, (M * Mᴴ) *ᵥ x = 0 → x = 0 := by
    intro x hx
    have h1 : star x ⬝ᵥ ((M * Mᴴ) *ᵥ x) = 0 := by rw [hx]; simp
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec] at h1
    have h2 : (star x ᵥ* M) = star (Mᴴ *ᵥ x) := by
      rw [Matrix.star_mulVec]; simp
    rw [h2] at h1
    have h3 : Mᴴ *ᵥ x = 0 := star_dot_self_eq_zero _ h1
    obtain ⟨c, hc⟩ := hs x
    apply star_dot_self_eq_zero
    calc star x ⬝ᵥ x = star x ⬝ᵥ (M *ᵥ c) := by rw [hc]
      _ = (star x ᵥ* M) ⬝ᵥ c := Matrix.dotProduct_mulVec _ _ _
      _ = 0 := by rw [h2, h3]; simp
  have : (M * Mᴴ) *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  exact sub_eq_zero.mp (key _ this)

theorem pinvR_spec (M : Matrix ι (Fin q) ℂ) (hs : ∀ d : ι → ℂ, ∃ c, M *ᵥ c = d) (d : ι → ℂ) :
    M *ᵥ (pinvR M *ᵥ d) = d := by
  have hu := gram_isUnit M hs
  rw [pinvR, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hu]
  simp

/-- Minimal norm: any other solution has larger squared `ℓ²` norm. -/
theorem pinvR_minimal (M : Matrix ι (Fin q) ℂ) (hs : ∀ d : ι → ℂ, ∃ c, M *ᵥ c = d)
    (d : ι → ℂ) (c' : Fin q → ℂ) (hc' : M *ᵥ c' = d) :
    ∑ k, ‖(pinvR M *ᵥ d) k‖ ^ 2 ≤ ∑ k, ‖c' k‖ ^ 2 := by
  set c := pinvR M *ᵥ d with hcdef
  set v := c' - c with hv
  have hMc : M *ᵥ c = d := pinvR_spec M hs d
  have hMv : M *ᵥ v = 0 := by rw [hv, Matrix.mulVec_sub, hc', hMc, sub_self]
  have horth : star v ⬝ᵥ c = 0 := by
    have : c = Mᴴ *ᵥ ((M * Mᴴ)⁻¹ *ᵥ d) := by
      rw [hcdef, pinvR, Matrix.mulVec_mulVec]
    rw [this, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, hMv]; simp
  have hcomp : ∀ k, ‖c' k‖ ^ 2 = ‖c k‖ ^ 2 + ‖v k‖ ^ 2 + 2 * ((star (v k)) * c k).re := by
    intro k
    have : c' k = c k + v k := by simp [hv]
    rw [this, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add]
    simp [mul_comm]
  have hsum : ∑ k, ((star (v k)) * c k).re = 0 := by
    have := congrArg Complex.re horth
    simpa [dotProduct, Complex.re_sum] using this
  have : ∑ k, ‖c' k‖ ^ 2 = ∑ k, ‖c k‖ ^ 2 + ∑ k, ‖v k‖ ^ 2 := by
    simp_rw [hcomp, Finset.sum_add_distrib, ← Finset.mul_sum, hsum]; ring
  rw [this]
  have : 0 ≤ ∑ k, ‖v k‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

theorem pinvR_norm_le (M : Matrix ι (Fin q) ℂ) (hs : ∀ d : ι → ℂ, ∃ c, M *ᵥ c = d) (Cs : ℝ)
    (hC : ∀ d : ι → ℂ, ∃ c : Fin q → ℂ, M *ᵥ c = d ∧ ∑ k, ‖c k‖ ≤ Cs * ∑ i, ‖d i‖)
    (d : ι → ℂ) : ∑ k, ‖(pinvR M *ᵥ d) k‖ ≤ Real.sqrt q * Cs * ∑ i, ‖d i‖ := by
  obtain ⟨c', hc', hn'⟩ := hC d
  have h1 := pinvR_minimal M hs d c' hc'
  set c := pinvR M *ᵥ d
  set D := ∑ i, ‖d i‖
  have hX : 0 ≤ ∑ k, ‖c k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hX' : 0 ≤ ∑ k, ‖c' k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h2 : ∑ k, ‖c' k‖ ^ 2 ≤ (∑ k, ‖c' k‖) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)
  have h3 : (∑ k, ‖c k‖) ^ 2 ≤ (q : ℝ) * ∑ k, ‖c k‖ ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin q))) (f := fun k => ‖c k‖)
  have h4 : (∑ k, ‖c' k‖) ^ 2 ≤ (Cs * D) ^ 2 := pow_le_pow_left₀ hX' hn' 2
  have hCD : 0 ≤ Cs * D := hX'.trans hn'
  have hq : 0 ≤ Real.sqrt q := Real.sqrt_nonneg _
  have h5 : (∑ k, ‖c k‖) ^ 2 ≤ (Real.sqrt q * (Cs * D)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    nlinarith
  have := (pow_le_pow_iff_left₀ hX (mul_nonneg hq hCD) (by norm_num : (2:ℕ) ≠ 0)).mp h5
  linarith

instance instMSMat : MeasurableSpace (Matrix ι (Fin q) ℂ) :=
  inferInstanceAs (MeasurableSpace (ι → Fin q → ℂ))

instance instBorelMat : BorelSpace (Matrix ι (Fin q) ℂ) :=
  inferInstanceAs (BorelSpace (ι → Fin q → ℂ))

theorem measurable_pinvR {α : Type*} [MeasurableSpace α] (M : α → Matrix ι (Fin q) ℂ)
    (hM : ∀ i k, Measurable fun z => M z i k) (k : Fin q) (i : ι) :
    Measurable fun z => pinvR (M z) k i := by
  have hMm : Measurable M := measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun k => hM i k
  have hA : Continuous (fun m : Matrix ι (Fin q) ℂ => m * mᴴ) :=
    Continuous.matrix_mul continuous_id (continuous_id.matrix_conjTranspose)
  have hdet : Continuous (fun m : Matrix ι (Fin q) ℂ => (m * mᴴ).det) := hA.matrix_det
  have hadj : Continuous (fun m : Matrix ι (Fin q) ℂ => (m * mᴴ).adjugate) := hA.matrix_adjugate
  have hent : ∀ j i, Measurable fun z => ((M z * (M z)ᴴ).adjugate j i) := fun j i =>
    ((continuous_apply i).comp ((continuous_apply j).comp hadj)).measurable.comp hMm
  have hd : Measurable fun z => Ring.inverse ((M z * (M z)ᴴ).det) := by
    simp_rw [Ring.inverse_eq_inv']
    exact (hdet.measurable.comp hMm).inv
  simp only [pinvR, Matrix.mul_apply, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul]
  refine Finset.measurable_sum _ fun j _ => ?_
  refine Measurable.mul ?_ (hd.mul (hent j i))
  simp only [Matrix.conjTranspose_apply]
  exact (Complex.continuous_conj.measurable).comp (hM j k)

end LocalCalderon.Thm21.Geom.E5
