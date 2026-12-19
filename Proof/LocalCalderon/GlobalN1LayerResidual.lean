module

public import Mathlib
public import Proof.LocalCalderon.GlobalN1LayerProfiles
public import Proof.LocalCalderon.GlobalG9Ibp
public import Proof.LocalCalderon.Geometry

/-
The reusable scalar boundary layer construction below was adopted from
papers/calderon-theorem-1-1/work/Proof/CalderonPatch/BoundaryLayer*.lean.
That work records adaptation of the conformal Poisson Lean formalization
by Cătălin I. Cârstea, Tony Liimatainen, Yi-Hsuan Lin and William Trad
(arxiv-2610.13592-lean, 4cfcab036aedbb4f825a3aeb366da12fe5673ddd),
distributed under BSD 3-Clause.
-/

section

public section

noncomputable section

open Polynomial Set Finset
open scoped ContDiff
namespace CalderonPatch.BoundaryLayer.BoundaryLayerCoefficients
variable {n : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin n)

@[expose] def truncate {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U) (R : ℕ) :
    BoundaryLayerCoefficients ξ U where
  kappa := B.kappa
  inverse l i j y := if l ≤ R then B.inverse l i j y else 0
  normalDrift l y := if l ≤ R then B.normalDrift l y else 0
  tangentDrift l i y := if l ≤ R then B.tangentDrift l i y else 0
  kappa_smooth := B.kappa_smooth
  kappa_pos := B.kappa_pos
  inverse_smooth l i j := by
    by_cases hl : l ≤ R
    · simpa only [if_pos hl] using B.inverse_smooth l i j
    · simpa only [if_neg hl] using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Y => (0 : ℂ)) U)
  inverse_symm l i j y hy := by
    by_cases hl : l ≤ R
    · simpa only [if_pos hl] using B.inverse_symm l i j y hy
    · simp only [if_neg hl]
  normalDrift_smooth l := by
    by_cases hl : l ≤ R
    · simpa only [if_pos hl] using B.normalDrift_smooth l
    · simpa only [if_neg hl] using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Y => (0 : ℂ)) U)
  tangentDrift_smooth l i := by
    by_cases hl : l ≤ R
    · simpa only [if_pos hl] using B.tangentDrift_smooth l i
    · simpa only [if_neg hl] using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Y => (0 : ℂ)) U)
  principal_squared y hy := by
    simpa only [Nat.zero_le, if_true] using B.principal_squared y hy

@[simp] theorem truncate_kappa {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (R : ℕ) : (B.truncate R).kappa = B.kappa := rfl

theorem truncate_forcing_eq {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (R j k : ℕ) (hjk : j - k ≤ R) (P : Y → ℂ[X]) : (B.truncate R).forcing j k P = B.forcing j k P := by
  have h1 : j - k - 1 ≤ R := (Nat.sub_le _ _).trans hjk
  have h2 : j - k - 2 ≤ R := (Nat.sub_le _ _).trans hjk
  funext y
  simp only [forcing, principalTerm, normalTerm, crossTerm, phaseDriftTerm, tangentSecondTerm,
    tangentFirstTerm, truncate, if_pos hjk, if_pos h1, if_pos h2]

theorem truncate_forcing_zero {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (R j k : ℕ) (hjk : R + 2 < j - k) (P : Y → ℂ[X]) : (B.truncate R).forcing j k P = 0 := by
  have h0 : ¬ j - k ≤ R := by omega
  have h1 : ¬ j - k - 1 ≤ R := by omega
  have h2 : ¬ j - k - 2 ≤ R := by omega
  funext y
  simp [forcing, principalTerm, normalTerm, crossTerm, phaseDriftTerm, tangentSecondTerm,
    tangentFirstTerm, truncate, h0, h1, h2]

end CalderonPatch.BoundaryLayer.BoundaryLayerCoefficients

open Polynomial Finset
namespace CalderonPatch.BoundaryLayer
variable {Rng : Type*} [CommRing Rng]

@[expose] def triangularScalePolynomial (M T : ℕ) (base : ℕ → Rng) (term : ℕ → ℕ → Rng) : Rng[X] :=
  (∑ k ∈ range (M + 1), monomial k (base k)) +
    ∑ k ∈ range (M + 1), ∑ l ∈ range (T + 3),
      if 0 < l then monomial (k + l) (term (k + l) k) else 0

theorem coeff_triangularScalePolynomial (M T : ℕ) (base : ℕ → Rng) (term : ℕ → ℕ → Rng)
    (j : ℕ) (hj : j ≤ M) (hMT : M ≤ T) :
    (triangularScalePolynomial M T base term).coeff j = base j + ∑ k ∈ range j, term j k := by
  have hbase : (∑ k ∈ range (M + 1), monomial k (base k)).coeff j = base j := by
    rw [finsetSum_coeff, sum_eq_single j]
    · simp
    · intro k hk hkj
      simp only [coeff_monomial, Finsupp.single_apply, if_neg (Ne.symm hkj)]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (by omega))).elim
  have hinner (k : ℕ) : (∑ l ∈ range (T + 3),
      if 0 < l then monomial (k + l) (term (k + l) k) else 0).coeff j =
        if k < j then term j k else 0 := by
    rw [finsetSum_coeff]
    by_cases hkj : k < j
    · rw [if_pos hkj, sum_eq_single (j - k)]
      · have he : k + (j - k) = j := by omega
        simp only [if_pos (by omega : 0 < j - k), he, coeff_monomial, Finsupp.single_eq_same, if_true]
      · intro l hl hlne
        by_cases hpos : 0 < l
        · have hne : k + l ≠ j := by omega
          simp only [if_pos hpos, coeff_monomial, Finsupp.single_apply, if_neg (Ne.symm hne)]
        · simp only [if_neg hpos, coeff_zero]
      · intro hn
        exact (hn (Finset.mem_range.mpr (by omega))).elim
    · rw [if_neg hkj]
      apply sum_eq_zero
      intro l hl
      by_cases hpos : 0 < l
      · have hne : k + l ≠ j := by omega
        simp only [if_pos hpos, coeff_monomial, Finsupp.single_apply, if_neg (Ne.symm hne)]
      · simp only [if_neg hpos, coeff_zero]
  have hfilter : (range (M + 1)).filter (fun k => k < j) = range j := by
    ext k
    simp only [mem_filter, Finset.mem_range]
    omega
  unfold triangularScalePolynomial
  rw [coeff_add, hbase, finsetSum_coeff]
  simp_rw [hinner]
  rw [← sum_filter, hfilter]

theorem triangularScalePolynomial_natDegree_le (M T : ℕ) (base : ℕ → Rng) (term : ℕ → ℕ → Rng) :
    (triangularScalePolynomial M T base term).natDegree ≤ M + T + 2 := by
  apply natDegree_add_le_of_degree_le
  · apply natDegree_sum_le_of_forall_le
    intro k hk
    exact (natDegree_monomial_le (base k)).trans (by have hh := Finset.mem_range.mp hk; omega)
  · apply natDegree_sum_le_of_forall_le
    intro k hk
    apply natDegree_sum_le_of_forall_le
    intro l hl
    split_ifs
    · exact (natDegree_monomial_le (term (k + l) k)).trans (by have hh := Finset.mem_range.mp hk; have hh' := Finset.mem_range.mp hl; omega)
    · simp

end CalderonPatch.BoundaryLayer

open Polynomial Set Finset
open scoped ContDiff
namespace CalderonPatch.BoundaryLayer.BoundaryLayerCoefficients
variable {n : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin n)

@[expose] def finiteResidualPolynomial {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (a : Y → ℂ) (M : ℕ) (y : Y) : Polynomial (Polynomial ℂ) :=
  triangularScalePolynomial M M
    (fun j => C (2 * (B.kappa y : ℂ)) * derivative (B.layerPolynomial a j y) -
      derivative (derivative (B.layerPolynomial a j y)))
    (fun j k => (B.truncate M).forcing j k (B.layerPolynomial a k) y)

theorem layerForcing_eq_range {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (a : Y → ℂ) (j : ℕ) (y : Y) :
    B.layerForcing a j y = -∑ k ∈ range j, B.forcing j k (B.layerPolynomial a k) y := by
  change -(∑ k : Fin j, (fun k : ℕ => B.forcing j k (B.layerPolynomial a k) y) k.val) = _
  exact congrArg Neg.neg (Fin.sum_univ_eq_sum_range (fun k : ℕ => B.forcing j k (B.layerPolynomial a k) y) j)

theorem finiteResidualPolynomial_coeff_zero {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) {K : Set Y} (hK : IsClosed K) (a : Y → ℂ)
    (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0)
    (M j : ℕ) (hj : j ≤ M) {y : Y} (hy : y ∈ U) :
    (B.finiteResidualPolynomial a M y).coeff j = 0 := by
  unfold finiteResidualPolynomial
  rw [coeff_triangularScalePolynomial M M _ _ j hj (le_refl M)]
  have ht (k : ℕ) : (B.truncate M).forcing j k (B.layerPolynomial a k) y =
      B.forcing j k (B.layerPolynomial a k) y :=
    congrFun (B.truncate_forcing_eq M j k ((Nat.sub_le j k).trans hj) (B.layerPolynomial a k)) y
  simp_rw [ht]
  by_cases hj0 : j = 0
  · subst j
    simp [B.layerPolynomial_zero]
  · rw [B.layerPolynomial_transport hU hK a ha ha0 j (Nat.pos_of_ne_zero hj0) hy,
      B.layerForcing_eq_range a j y, neg_add_cancel]

theorem X_pow_dvd_finiteResidualPolynomial {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) {K : Set Y} (hK : IsClosed K) (a : Y → ℂ)
    (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0)
    (M : ℕ) {y : Y} (hy : y ∈ U) : X ^ (M + 1) ∣ B.finiteResidualPolynomial a M y :=
  X_pow_dvd_iff.mpr (fun j hj => B.finiteResidualPolynomial_coeff_zero hU hK a ha ha0 M j (by omega) hy)

end CalderonPatch.BoundaryLayer.BoundaryLayerCoefficients

open Polynomial Set Finset
open scoped ContDiff
namespace CalderonPatch.BoundaryLayer.BoundaryLayerCoefficients
variable {n : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin n)

theorem finiteResidualPolynomial_coeff_regular {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) {K : Set Y} (hK : IsClosed K) (a : Y → ℂ)
    (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0) (M j : ℕ) :
    CoeffContDiffOn (fun y => (B.finiteResidualPolynomial a M y).coeff j) U := by
  have hp (k : ℕ) := (B.layerPolynomial_properties hU hK a ha ha0 k).1
  have hb (k : ℕ) : CoeffContDiffOn (fun y => C (2 * (B.kappa y : ℂ)) *
      derivative (B.layerPolynomial a k y) - derivative (derivative (B.layerPolynomial a k y))) U :=
    ((hp k).derivative.C_mul B.transportScale_smooth).sub (hp k).derivative.derivative
  unfold finiteResidualPolynomial triangularScalePolynomial
  simp only [coeff_add, finsetSum_coeff]
  apply CoeffContDiffOn.add
  · apply CoeffContDiffOn.sum
    intro k hk
    simp only [coeff_monomial, Finsupp.single_apply]
    by_cases h : k = j
    · simpa only [if_pos h.symm] using hb k
    · simpa only [if_neg (Ne.symm h)] using CoeffContDiffOn.const 0 U
  · apply CoeffContDiffOn.sum
    intro k hk
    apply CoeffContDiffOn.sum
    intro l hl
    by_cases hpos : 0 < l
    · simp only [if_pos hpos, coeff_monomial, Finsupp.single_apply]
      by_cases h : k + l = j
      · simpa only [if_pos h.symm] using (B.truncate M).forcing_regular hU (k + l) k (hp k)
      · simpa only [if_neg (Ne.symm h)] using CoeffContDiffOn.const 0 U
    · simpa only [if_neg hpos, coeff_zero] using CoeffContDiffOn.const 0 U

theorem finiteResidualPolynomial_hDegree {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (a : Y → ℂ) (M : ℕ) (y : Y) : (B.finiteResidualPolynomial a M y).natDegree ≤ 2 * M + 2 := by
  exact (triangularScalePolynomial_natDegree_le M M _ _).trans (by omega)

theorem finiteResidualPolynomial_coeff_degree {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) {K : Set Y} (hK : IsClosed K) (a : Y → ℂ)
    (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0) (M j : ℕ) {y : Y} (hy : y ∈ U) :
    ((B.finiteResidualPolynomial a M y).coeff j).natDegree ≤ 4 * M + 3 := by
  have hp (k : ℕ) := (B.layerPolynomial_properties hU hK a ha ha0 k).2.1 y hy
  have hd (k : ℕ) : (derivative (B.layerPolynomial a k y)).natDegree ≤ 2 * k :=
    (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (hp k))
  have hdd (k : ℕ) : (derivative (derivative (B.layerPolynomial a k y))).natDegree ≤ 2 * k :=
    (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (hd k))
  unfold finiteResidualPolynomial triangularScalePolynomial
  simp only [coeff_add, finsetSum_coeff]
  apply natDegree_add_le_of_degree_le
  · apply natDegree_sum_le_of_forall_le
    intro k hk
    simp only [coeff_monomial, Finsupp.single_apply]
    split_ifs
    · exact (natDegree_sub_le _ _).trans (max_le
        ((natDegree_C_mul_le _ _).trans (hd k)) (hdd k)) |>.trans (by have hh := Finset.mem_range.mp hk; omega)
    · simp
  · apply natDegree_sum_le_of_forall_le
    intro k hk
    apply natDegree_sum_le_of_forall_le
    intro l hl
    by_cases hpos : 0 < l
    · simp only [if_pos hpos, coeff_monomial, Finsupp.single_apply]
      split_ifs
      · exact ((B.truncate M).forcing_degree (k + l) k (by omega) _ (hp k)).trans
          (by have hh := Finset.mem_range.mp hk; have hh' := Finset.mem_range.mp hl; omega)
      · simp
    · simp only [if_neg hpos, coeff_zero, natDegree_zero]
      omega

end CalderonPatch.BoundaryLayer.BoundaryLayerCoefficients

open Polynomial Set Finset
open scoped ContDiff
namespace CalderonPatch.BoundaryLayer
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_uniform_finite_power_profile_bound
    {U K : Set E} (hK : IsCompact K) (hKU : K ⊆ U)
    {κ : E → ℝ} (hκ : ContDiffOn ℝ ∞ κ U) (hpos : ∀ y ∈ U, 0 < κ y)
    (H M : ℕ) (P : Fin H → E → ℂ[X]) (D : Fin H → ℕ)
    (hP : ∀ j, CoeffContDiffOn (P j) U) (hD : ∀ j y, y ∈ K → (P j y).natDegree < D j)
    (hzero : ∀ j : Fin H, j.val ≤ M → ∀ y ∈ K, P j y = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ s : ℝ, 0 ≤ s →
      ‖∑ j : Fin H, (h ^ j.val : ℂ) * polynomialProfile (κ y) (P j y) s‖ ≤ C * h ^ (M + 1) := by
  obtain ⟨c, B, hc, hB, hb⟩ := exists_uniform_finite_profile_exp_bound hK hKU hκ hpos P hP D hD
  refine ⟨(H : ℝ) * B, mul_nonneg (Nat.cast_nonneg _) hB, ?_⟩
  intro y hy h hh hh1 s hs
  have hterm (j : Fin H) : ‖(h ^ j.val : ℂ) * polynomialProfile (κ y) (P j y) s‖ ≤ B * h ^ (M + 1) := by
    by_cases hj : j.val ≤ M
    · simp only [hzero j hj y hy, polynomialProfile, eval_zero, smul_zero, mul_zero, norm_zero]
      exact mul_nonneg hB (pow_nonneg hh.le _)
    · have hpw : h ^ j.val ≤ h ^ (M + 1) := pow_le_pow_of_le_one hh.le hh1 (by omega)
      have hv : ‖polynomialProfile (κ y) (P j y) s‖ ≤ B :=
        (hb j y hy s hs).trans (by
          have he : Real.exp (-c * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
          simpa only [mul_one] using mul_le_mul_of_nonneg_left he hB)
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
      calc
        _ ≤ h ^ (M + 1) * ‖polynomialProfile (κ y) (P j y) s‖ :=
          mul_le_mul_of_nonneg_right hpw (norm_nonneg _)
        _ ≤ h ^ (M + 1) * B := mul_le_mul_of_nonneg_left hv (pow_nonneg hh.le _)
        _ = _ := by ring
  calc
    _ ≤ ∑ j : Fin H, ‖(h ^ j.val : ℂ) * polynomialProfile (κ y) (P j y) s‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin H, B * h ^ (M + 1) := sum_le_sum (fun j _ => hterm j)
    _ = _ := by simp [mul_assoc]

namespace BoundaryLayerCoefficients
variable {n : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin n)

@[expose] def finiteResidualProfile {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (a : Y → ℂ) (M : ℕ) (h : ℝ) (x : Y × ℝ) : ℂ :=
  ∑ j : Fin (2 * M + 3), (h ^ j.val : ℂ) *
    polynomialProfile (B.kappa x.1) ((B.finiteResidualPolynomial a M x.1).coeff j.val) x.2

theorem finiteResidualProfile_bound {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) {K : Set Y} (hK : IsCompact K) (hKU : K ⊆ U) (a : Y → ℂ)
    (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ s : ℝ, 0 ≤ s →
      ‖B.finiteResidualProfile a M h (y, s)‖ ≤ C * h ^ (M + 1) :=
  exists_uniform_finite_power_profile_bound hK hKU B.kappa_smooth B.kappa_pos (2 * M + 3) M
    (fun j y => (B.finiteResidualPolynomial a M y).coeff j.val) (fun _ => 4 * M + 4)
    (fun j => B.finiteResidualPolynomial_coeff_regular hU hK.isClosed a ha ha0 M j.val)
    (fun j y hy => (B.finiteResidualPolynomial_coeff_degree hU hK.isClosed a ha ha0 M j.val (hKU hy)).trans_lt (by omega))
    (fun j hj y hy => B.finiteResidualPolynomial_coeff_zero hU hK.isClosed a ha ha0 M j.val hj (hKU hy))

end BoundaryLayerCoefficients
end CalderonPatch.BoundaryLayer

open Polynomial Finset Set
open scoped ContDiff
namespace CalderonPatch.BoundaryLayer

@[expose] def profileScaleEval (κ : ℝ) (p : Polynomial (Polynomial ℂ)) (h s : ℝ) : ℂ :=
  polynomialProfile κ (p.eval (C (h : ℂ))) s

theorem profileScaleEval_add (κ : ℝ) (p q : Polynomial (Polynomial ℂ)) (h s : ℝ) :
    profileScaleEval κ (p + q) h s = profileScaleEval κ p h s + profileScaleEval κ q h s := by
  unfold profileScaleEval
  rw [eval_add, polynomialProfile_add]

theorem profileScaleEval_sum {ι : Type*} (κ : ℝ) (A : Finset ι)
    (p : ι → Polynomial (Polynomial ℂ)) (h s : ℝ) :
    profileScaleEval κ (∑ i ∈ A, p i) h s = ∑ i ∈ A, profileScaleEval κ (p i) h s := by
  unfold profileScaleEval
  rw [eval_finsetSum, polynomialProfile_sum]

theorem profileScaleEval_zero (κ h s : ℝ) : profileScaleEval κ 0 h s = 0 := by
  simp [profileScaleEval, polynomialProfile]

theorem profileScaleEval_monomial (κ : ℝ) (k : ℕ) (p : ℂ[X]) (h s : ℝ) :
    profileScaleEval κ (monomial k p) h s = (h ^ k : ℂ) * polynomialProfile κ p s := by
  unfold profileScaleEval
  rw [eval_monomial]
  have he : p * (C (h : ℂ)) ^ k = C ((h : ℂ) ^ k) * p := by
    rw [map_pow]
    ring
  rw [he, polynomialProfile_C_mul]

theorem profileScaleEval_eq_coeff_sum (κ : ℝ) (p : Polynomial (Polynomial ℂ))
    (H : ℕ) (hp : p.natDegree < H) (h s : ℝ) :
    profileScaleEval κ p h s = ∑ j : Fin H, (h ^ j.val : ℂ) * polynomialProfile κ (p.coeff j.val) s := by
  have he := Fin.sum_univ_eq_sum_range
    (fun j : ℕ => (h ^ j : ℂ) * polynomialProfile κ (p.coeff j) s) H
  rw [he]
  unfold profileScaleEval
  rw [eval_eq_sum_range' hp, polynomialProfile_sum]
  apply sum_congr rfl
  intro j hj
  have hjp : p.coeff j * (C (h : ℂ)) ^ j = C ((h : ℂ) ^ j) * p.coeff j := by
    rw [map_pow]
    ring
  rw [hjp, polynomialProfile_C_mul]

namespace BoundaryLayerCoefficients
variable {n : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin n)

theorem finiteResidualProfile_eq_eval {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (a : Y → ℂ) (M : ℕ) (h : ℝ) (y : Y) (s : ℝ) :
    B.finiteResidualProfile a M h (y, s) = profileScaleEval (B.kappa y) (B.finiteResidualPolynomial a M y) h s :=
  (profileScaleEval_eq_coeff_sum (B.kappa y) _ (2 * M + 3)
    ((B.finiteResidualPolynomial_hDegree a M y).trans_lt (by omega)) h s).symm

theorem finiteResidualProfile_eq_double_sum {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (a : Y → ℂ) (M : ℕ) (h : ℝ) (y : Y) (s : ℝ) :
    B.finiteResidualProfile a M h (y, s) =
      (∑ k ∈ range (M + 1), (h ^ k : ℂ) * polynomialProfile (B.kappa y)
        (C (2 * (B.kappa y : ℂ)) * derivative (B.layerPolynomial a k y) -
          derivative (derivative (B.layerPolynomial a k y))) s) +
      ∑ k ∈ range (M + 1), ∑ l ∈ range (M + 3),
        if 0 < l then (h ^ (k + l) : ℂ) * polynomialProfile (B.kappa y)
          ((B.truncate M).forcing (k + l) k (B.layerPolynomial a k) y) s else 0 := by
  rw [B.finiteResidualProfile_eq_eval]
  unfold finiteResidualPolynomial triangularScalePolynomial
  rw [profileScaleEval_add, profileScaleEval_sum, profileScaleEval_sum]
  congr 1
  · apply sum_congr rfl
    intro k hk
    exact profileScaleEval_monomial _ _ _ _ _
  · apply sum_congr rfl
    intro k hk
    rw [profileScaleEval_sum]
    apply sum_congr rfl
    intro l hl
    by_cases hpos : 0 < l
    · simp only [if_pos hpos, profileScaleEval_monomial]
    · simp only [if_neg hpos, profileScaleEval_zero]

end BoundaryLayerCoefficients
end CalderonPatch.BoundaryLayer

open Finset
namespace CalderonPatch.BoundaryLayer
variable {K : Type*} [CommRing K]

theorem finite_shifted_power_sum (M d : ℕ) (hd : d ≤ 2) (h : K) (f : ℕ → K) :
    (∑ l ∈ range (M + 3), if d ≤ l then h ^ l * (if l - d ≤ M then f (l - d) else 0) else 0) =
      h ^ d * ∑ m ∈ range (M + 1), h ^ m * f m := by
  let g : ℕ → K := fun l => if d ≤ l then h ^ l * (if l - d ≤ M then f (l - d) else 0) else 0
  have hn : M + 3 = d + (M + 3 - d) := by omega
  have hhead : (∑ l ∈ range d, g l) = 0 := by
    apply sum_eq_zero
    intro l hl
    exact if_neg (by have hh := Finset.mem_range.mp hl; omega)
  have hsub : range (M + 1) ⊆ range (M + 3 - d) := range_mono (by omega)
  have htrim : (∑ m ∈ range (M + 3 - d), h ^ (d + m) * (if m ≤ M then f m else 0)) =
      ∑ m ∈ range (M + 1), h ^ (d + m) * f m := by
    calc
      _ = ∑ m ∈ range (M + 1), h ^ (d + m) * (if m ≤ M then f m else 0) := by
        symm
        apply sum_subset hsub
        intro m hm hnmem
        have he : ¬m ≤ M := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hnmem
        simp only [if_neg he, mul_zero]
      _ = _ := by
        apply sum_congr rfl
        intro m hm
        rw [if_pos (by have hh := Finset.mem_range.mp hm; omega)]
  change (∑ l ∈ range (M + 3), g l) = _
  calc
    _ = (∑ l ∈ range d, g l) + ∑ m ∈ range (M + 3 - d), g (d + m) := by
      simpa only [← hn] using (sum_range_add g d (M + 3 - d))
    _ = ∑ m ∈ range (M + 3 - d), h ^ (d + m) * (if m ≤ M then f m else 0) := by
      rw [hhead, zero_add]
      apply sum_congr rfl
      intro m hm
      simp only [g, Nat.le_add_right, if_true, Nat.add_sub_cancel_left]
    _ = ∑ m ∈ range (M + 1), h ^ (d + m) * f m := htrim
    _ = _ := by
      simp only [pow_add, mul_sum, mul_assoc]

theorem positive_finite_sum (N : ℕ) (f : ℕ → K) :
    (∑ l ∈ range (N + 1), if 0 < l then f l else 0) = (∑ l ∈ range (N + 1), f l) - f 0 := by
  rw [sum_range_succ', sum_range_succ']
  simp only [lt_self_iff_false, if_false, Nat.zero_lt_succ, if_true, zero_add]
  ring

theorem positive_truncated_power_sum (M : ℕ) (h : K) (f : ℕ → K) :
    (∑ l ∈ range (M + 3), if 0 < l then h ^ l * (if l ≤ M then f l else 0) else 0) =
      (∑ l ∈ range (M + 1), h ^ l * f l) - f 0 := by
  rw [show M + 3 = (M + 2) + 1 by omega, positive_finite_sum]
  have he := finite_shifted_power_sum M 0 (by omega) h f
  simp only [Nat.zero_le, if_true, Nat.sub_zero, pow_zero, one_mul] at he
  rw [show (M + 2) + 1 = M + 3 by omega, he]
  simp only [pow_zero, Nat.zero_le, if_true, one_mul]

end CalderonPatch.BoundaryLayer

open Polynomial Set
namespace CalderonPatch.BoundaryLayer.BoundaryLayerCoefficients
variable {n : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin n)

theorem truncate_principalTerm {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (M l : ℕ) (P : Y → ℂ[X]) (y : Y) :
    (B.truncate M).principalTerm l P y = if l ≤ M then B.principalTerm l P y else 0 := by
  by_cases hl : l ≤ M <;> simp [principalTerm, truncate, hl]

theorem truncate_normalTerm {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (M l : ℕ) (P : Y → ℂ[X]) (y : Y) :
    (B.truncate M).normalTerm l P y = if l - 1 ≤ M then B.normalTerm l P y else 0 := by
  by_cases hl : l - 1 ≤ M <;> simp [normalTerm, truncate, hl]

theorem truncate_crossTerm {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (M l d : ℕ) (P : Y → ℂ[X]) (y : Y) :
    (B.truncate M).crossTerm l d P y = if l - 1 ≤ M then B.crossTerm l d P y else 0 := by
  by_cases hl : l - 1 ≤ M <;> simp [crossTerm, truncate, hl]

theorem truncate_phaseDriftTerm {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (M l : ℕ) (P : Y → ℂ[X]) (y : Y) :
    (B.truncate M).phaseDriftTerm l P y = if l - 1 ≤ M then B.phaseDriftTerm l P y else 0 := by
  by_cases hl : l - 1 ≤ M <;> simp [phaseDriftTerm, truncate, hl]

theorem truncate_tangentSecondTerm {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (M l d : ℕ) (P : Y → ℂ[X]) (y : Y) :
    (B.truncate M).tangentSecondTerm l d P y = if l - 2 ≤ M then B.tangentSecondTerm l d P y else 0 := by
  by_cases hl : l - 2 ≤ M <;> simp [tangentSecondTerm, truncate, hl]

theorem truncate_tangentFirstTerm {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (M l d : ℕ) (P : Y → ℂ[X]) (y : Y) :
    (B.truncate M).tangentFirstTerm l d P y = if l - 2 ≤ M then B.tangentFirstTerm l d P y else 0 := by
  by_cases hl : l - 2 ≤ M <;> simp [tangentFirstTerm, truncate, hl]

theorem forcing_gap_decomposition {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (M k l : ℕ) (P : Y → ℂ[X]) (y : Y) :
    (B.truncate M).forcing (k + l) k P y =
      (if l ≤ M then B.principalTerm l P y else 0) +
      (if l - 1 ≤ M then B.normalTerm l P y else 0) +
      (if l - 1 ≤ M then B.crossTerm l (2 * k) P y else 0) +
      (if l - 1 ≤ M then B.phaseDriftTerm l P y else 0) +
      (if 2 ≤ l then (if l - 2 ≤ M then B.tangentSecondTerm l (2 * k) P y else 0) +
        (if l - 2 ≤ M then B.tangentFirstTerm l (2 * k) P y else 0) else 0) := by
  simp only [forcing, Nat.add_sub_cancel_left, truncate_principalTerm, truncate_normalTerm,
    truncate_crossTerm, truncate_phaseDriftTerm, truncate_tangentSecondTerm, truncate_tangentFirstTerm]

end CalderonPatch.BoundaryLayer.BoundaryLayerCoefficients

open Polynomial Finset Set
namespace CalderonPatch.BoundaryLayer

theorem shifted_truncated_action_sum {K : Type*} [CommRing K]
    (M d : ℕ) (hd : d ≤ 2) (h : K) (F : ℕ → K) :
    (∑ l ∈ range (M + 3), if d ≤ l then h ^ l * (if l - d ≤ M then F l else 0) else 0) =
      h ^ d * ∑ m ∈ range (M + 1), h ^ m * F (m + d) := by
  have he := finite_shifted_power_sum M d hd h (fun m => F (m + d))
  calc
    _ = ∑ l ∈ range (M + 3), if d ≤ l then h ^ l *
        (if l - d ≤ M then F ((l - d) + d) else 0) else 0 := by
      apply sum_congr rfl
      intro l hl
      by_cases hdl : d ≤ l
      · simp only [if_pos hdl, Nat.sub_add_cancel hdl]
      · simp only [if_neg hdl]
    _ = _ := he

namespace BoundaryLayerCoefficients
variable {n : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin n)

theorem forcing_gap_power_sum {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (M k : ℕ) (P : Y → ℂ[X]) (y : Y) (H : ℂ[X]) :
    (∑ l ∈ range (M + 3), if 0 < l then H ^ l * (B.truncate M).forcing (k + l) k P y else 0) =
      ((∑ m ∈ range (M + 1), H ^ m * B.principalTerm m P y) - B.principalTerm 0 P y) +
      H * (∑ m ∈ range (M + 1), H ^ m * B.normalTerm (m + 1) P y) +
      H * (∑ m ∈ range (M + 1), H ^ m * B.crossTerm (m + 1) (2 * k) P y) +
      H * (∑ m ∈ range (M + 1), H ^ m * B.phaseDriftTerm (m + 1) P y) +
      H ^ 2 * (∑ m ∈ range (M + 1), H ^ m * B.tangentSecondTerm (m + 2) (2 * k) P y) +
      H ^ 2 * (∑ m ∈ range (M + 1), H ^ m * B.tangentFirstTerm (m + 2) (2 * k) P y) := by
  have hd (l : ℕ) : (if 0 < l then H ^ l * (B.truncate M).forcing (k + l) k P y else 0) =
      (if 0 < l then H ^ l * (if l ≤ M then B.principalTerm l P y else 0) else 0) +
      (if 1 ≤ l then H ^ l * (if l - 1 ≤ M then B.normalTerm l P y else 0) else 0) +
      (if 1 ≤ l then H ^ l * (if l - 1 ≤ M then B.crossTerm l (2 * k) P y else 0) else 0) +
      (if 1 ≤ l then H ^ l * (if l - 1 ≤ M then B.phaseDriftTerm l P y else 0) else 0) +
      (if 2 ≤ l then H ^ l * (if l - 2 ≤ M then B.tangentSecondTerm l (2 * k) P y else 0) else 0) +
      (if 2 ≤ l then H ^ l * (if l - 2 ≤ M then B.tangentFirstTerm l (2 * k) P y else 0) else 0) := by
    rw [B.forcing_gap_decomposition]
    by_cases hp : 0 < l
    · have h1 : 1 ≤ l := by omega
      by_cases h2 : 2 ≤ l
      · simp only [if_pos hp, if_pos h1, if_pos h2]
        ring
      · simp only [if_pos hp, if_pos h1, if_neg h2]
        ring
    · have h1 : ¬1 ≤ l := by omega
      have h2 : ¬2 ≤ l := by omega
      simp only [if_neg hp, if_neg h1, if_neg h2, add_zero]
  simp_rw [hd]
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    positive_truncated_power_sum,
    shifted_truncated_action_sum M 1 (by omega),
    shifted_truncated_action_sum M 1 (by omega),
    shifted_truncated_action_sum M 1 (by omega),
    shifted_truncated_action_sum M 2 (by omega),
    shifted_truncated_action_sum M 2 (by omega)]
  simp only [pow_one]

end BoundaryLayerCoefficients
end CalderonPatch.BoundaryLayer

end

section

public section

noncomputable section

open Polynomial Set Finset
open scoped ContDiff
namespace CalderonPatch.BoundaryLayer.BoundaryLayerCoefficients
variable {n : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin n)

theorem profile_contDiff {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) {K : Set Y} (hK : IsClosed K) (hKU : K ⊆ U) (a : Y → ℂ)
    (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0) (j : ℕ) :
    ContDiff ℝ ∞ (B.profile a j) := by
  have he := B.cutoffProfile_contDiff hU hK hKU a ha ha0 j (fun _ => 1) contDiff_const 1
  unfold cutoffProfileFamily polynomialProfileFamily at he
  unfold profile polynomialProfile
  simpa only [div_one, one_smul] using he

@[expose] def rawFiniteProfiles {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (a : Y → ℂ) (M : ℕ) (h : ℝ) (x : Y × ℝ) : ℂ :=
  ∑ j ∈ range (M + 1), (h ^ j : ℂ) * B.profile a j x

theorem rawFiniteProfiles_contDiff {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) {K : Set Y} (hK : IsClosed K) (hKU : K ⊆ U) (a : Y → ℂ)
    (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0) (M : ℕ) (h : ℝ) :
    ContDiff ℝ ∞ (B.rawFiniteProfiles a M h) := by
  apply ContDiff.sum
  intro j hj
  exact contDiff_const.mul (B.profile_contDiff hU hK hKU a ha ha0 j)

theorem hasDerivAt_rawFiniteProfiles {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (a : Y → ℂ) (M : ℕ) (h : ℝ) (y : Y) (s : ℝ) :
    HasDerivAt (fun t : ℝ => B.rawFiniteProfiles a M h (y, t))
      (∑ j ∈ range (M + 1), (h ^ j : ℂ) *
        polynomialProfile (B.kappa y) (profileDerivative (B.kappa y) (B.layerPolynomial a j y)) s) s := by
  apply HasDerivAt.fun_sum
  intro j hj
  exact (hasDerivAt_polynomialProfile (B.kappa y) (B.layerPolynomial a j y) s).const_mul _

theorem deriv_rawFiniteProfiles {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (a : Y → ℂ) (M : ℕ) (h : ℝ) (y : Y) :
    deriv (fun t : ℝ => B.rawFiniteProfiles a M h (y, t)) = fun s =>
      ∑ j ∈ range (M + 1), (h ^ j : ℂ) *
        polynomialProfile (B.kappa y) (profileDerivative (B.kappa y) (B.layerPolynomial a j y)) s :=
  funext (fun s => (B.hasDerivAt_rawFiniteProfiles a M h y s).deriv)

theorem rawFiniteProfiles_normal_operator {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (a : Y → ℂ) (M : ℕ) (h : ℝ) (y : Y) (s : ℝ) :
    -deriv (deriv (fun t : ℝ => B.rawFiniteProfiles a M h (y, t))) s +
      B.kappa y ^ 2 • B.rawFiniteProfiles a M h (y, s) =
      ∑ j ∈ range (M + 1), (h ^ j : ℂ) * polynomialProfile (B.kappa y)
        (C (2 * (B.kappa y : ℂ)) * derivative (B.layerPolynomial a j y) -
          derivative (derivative (B.layerPolynomial a j y))) s := by
  have hd : HasDerivAt
      (fun t : ℝ => ∑ j ∈ range (M + 1), (h ^ j : ℂ) *
        polynomialProfile (B.kappa y) (profileDerivative (B.kappa y) (B.layerPolynomial a j y)) t)
      (∑ j ∈ range (M + 1), (h ^ j : ℂ) * polynomialProfile (B.kappa y)
        (profileDerivative (B.kappa y) (profileDerivative (B.kappa y) (B.layerPolynomial a j y))) s) s := by
    apply HasDerivAt.fun_sum
    intro j hj
    exact (hasDerivAt_polynomialProfile _ _ s).const_mul _
  rw [B.deriv_rawFiniteProfiles, hd.deriv]
  unfold rawFiniteProfiles profile
  rw [smul_sum, ← sum_neg_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have he := secondOrder_polynomialProfile (B.kappa y) (B.layerPolynomial a j y) s
  rw [deriv_polynomialProfile, deriv_polynomialProfile] at he
  rw [← he]
  simp only [Complex.real_smul, mul_add, mul_neg]
  ring

end CalderonPatch.BoundaryLayer.BoundaryLayerCoefficients

open Polynomial Finset Set
open scoped ContDiff
namespace CalderonPatch.BoundaryLayer

abbrev LayerJetIndex (n : ℕ) := Unit ⊕ (Unit ⊕ (Fin n ⊕ (Fin n × Fin n)))

theorem polynomialProfile_X_mul (κ : ℝ) (m : ℕ) (p : ℂ[X]) (s : ℝ) :
    polynomialProfile κ (X ^ m * p) s = (s : ℂ) ^ m * polynomialProfile κ p s := by
  simp only [polynomialProfile, eval_mul, eval_pow, eval_X, Complex.real_smul]
  ring

namespace BoundaryLayerCoefficients
variable {n : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin n)
local notation "e" => EuclideanSpace.basisFun (Fin n) ℝ

@[expose] def layerJetPolynomial {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (a : Y → ℂ) (j : ℕ) : LayerJetIndex n → Y → ℂ[X]
  | .inl _ => B.layerPolynomial a j
  | .inr (.inl _) => fun y => profileDerivative (B.kappa y) (B.layerPolynomial a j y)
  | .inr (.inr (.inl i)) => profileSpatialDeriv (2 * j) (e i) B.kappa (B.layerPolynomial a j)
  | .inr (.inr (.inr ij)) => profileSpatialDeriv (2 * j + 1) (e ij.1) B.kappa
      (profileSpatialDeriv (2 * j) (e ij.2) B.kappa (B.layerPolynomial a j))

theorem layerJetPolynomial_regular {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) {K : Set Y} (hK : IsClosed K) (a : Y → ℂ)
    (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0) (j : ℕ) (q : LayerJetIndex n) :
    CoeffContDiffOn (B.layerJetPolynomial a j q) U := by
  have hp := (B.layerPolynomial_properties hU hK a ha ha0 j).1
  rcases q with u | q
  · exact hp
  rcases q with u | q
  · exact hp.normalProfileDerivative B.kappa_smooth
  rcases q with i | ij
  · exact hp.profileSpatialDeriv hU B.kappa_smooth (2 * j) (e i)
  · exact (hp.profileSpatialDeriv hU B.kappa_smooth (2 * j) (e ij.2)).profileSpatialDeriv
      hU B.kappa_smooth (2 * j + 1) (e ij.1)

theorem layerJetPolynomial_degree {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) {K : Set Y} (hK : IsClosed K) (a : Y → ℂ)
    (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0) (j : ℕ) (q : LayerJetIndex n)
    {y : Y} (hy : y ∈ U) : (B.layerJetPolynomial a j q y).natDegree ≤ 2 * j + 2 := by
  have hp := (B.layerPolynomial_properties hU hK a ha ha0 j).2.1 y hy
  rcases q with u | q
  · exact hp.trans (by omega)
  rcases q with u | q
  · exact (profileDerivative_natDegree_le _ _).trans (hp.trans (by omega))
  rcases q with i | ij
  · exact (profileSpatialDeriv_natDegree_le (2 * j) (e i) B.kappa _ hp).trans (by omega)
  · have hd := profileSpatialDeriv_natDegree_le (2 * j) (e ij.2) B.kappa _ hp
    exact (profileSpatialDeriv_natDegree_le (2 * j + 1) (e ij.1) B.kappa _ hd).trans (by omega)

theorem exists_uniform_layerJet_moment_exp_bound {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) {K : Set Y} (hK : IsCompact K) (hKU : K ⊆ U) (a : Y → ℂ)
    (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0) (M m : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ j : Fin (M + 1), ∀ q : LayerJetIndex n, ∀ y ∈ K, ∀ s : ℝ, 0 ≤ s →
      s ^ m * ‖polynomialProfile (B.kappa y) (B.layerJetPolynomial a j.val q y) s‖ ≤ C * Real.exp (-c * s) := by
  let Q : (Fin (M + 1) × LayerJetIndex n) → Y → ℂ[X] :=
    fun i y => X ^ m * B.layerJetPolynomial a i.1.val i.2 y
  have hQ (i : Fin (M + 1) × LayerJetIndex n) : CoeffContDiffOn (Q i) U :=
    (CoeffContDiffOn.const (X ^ m) U).mul (B.layerJetPolynomial_regular hU hK.isClosed a ha ha0 i.1.val i.2)
  have hD (i : Fin (M + 1) × LayerJetIndex n) (y : Y) (hy : y ∈ K) :
      (Q i y).natDegree < m + 2 * M + 3 := by
    have hd := B.layerJetPolynomial_degree hU hK.isClosed a ha ha0 i.1.val i.2 (hKU hy)
    have he : (Q i y).natDegree ≤ m + (2 * i.1.val + 2) :=
      natDegree_mul_le.trans (add_le_add (natDegree_X_pow_le m) hd)
    exact he.trans_lt (by have hi := i.1.isLt; omega)
  obtain ⟨c, C, hc, hC, hb⟩ := exists_uniform_finite_profile_exp_bound hK hKU B.kappa_smooth B.kappa_pos
    Q hQ (fun _ => m + 2 * M + 3) hD
  refine ⟨c, C, hc, hC, ?_⟩
  intro j q y hy s hs
  have he : ‖polynomialProfile (B.kappa y) (Q (j, q) y) s‖ =
      s ^ m * ‖polynomialProfile (B.kappa y) (B.layerJetPolynomial a j.val q y) s‖ := by
    change ‖polynomialProfile (B.kappa y) (X ^ m * B.layerJetPolynomial a j.val q y) s‖ = _
    rw [polynomialProfile_X_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs]
  rw [← he]
  exact hb (j, q) y hy s hs

end BoundaryLayerCoefficients
end CalderonPatch.BoundaryLayer

open Set
open scoped ContDiff
namespace CalderonPatch.BoundaryLayer

theorem hasDerivAt_normal_scale {f : ℝ → ℂ} {f' : ℂ} (h t : ℝ)
    (hf : HasDerivAt f f' (t / h)) :
    HasDerivAt (fun r : ℝ => f (r / h)) (f' / (h : ℂ)) t := by
  have hs : HasDerivAt (fun r : ℝ => r / h) (1 / h) t := by
    simpa only [id_eq] using (hasDerivAt_id t).div_const h
  have hd := hf.scomp t hs
  have he : (1 / h) • f' = f' / (h : ℂ) := by
    simp [Complex.real_smul, div_eq_mul_inv, mul_comm]
  rw [he] at hd
  exact hd

theorem deriv_const_mul_normal_scale (c : ℂ) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (h t : ℝ) :
    deriv (fun r : ℝ => c * f (r / h)) t = (c / (h : ℂ)) * deriv f (t / h) := by
  have hd := (hasDerivAt_normal_scale h t ((hf.differentiable (by decide) (t / h)).hasDerivAt)).const_mul c
  rw [hd.deriv]
  ring

theorem deriv_twice_const_mul_normal_scale (c : ℂ) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (h t : ℝ) :
    deriv (deriv (fun r : ℝ => c * f (r / h))) t =
      (c / (h : ℂ) ^ 2) * deriv (deriv f) (t / h) := by
  have he : deriv (fun r : ℝ => c * f (r / h)) = fun r => (c / (h : ℂ)) * deriv f (r / h) :=
    funext (fun r => deriv_const_mul_normal_scale c hf h r)
  have hdf : ContDiff ℝ ∞ (deriv f) := hf.deriv'
  rw [he, deriv_const_mul_normal_scale (c / (h : ℂ)) hdf h t]
  simp only [div_eq_mul_inv, pow_two, mul_inv_rev]
  ring

theorem normal_scale_times_sq {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (c : ℂ) {h : ℝ} (hh : h ≠ 0) (t : ℝ) :
    (h : ℂ) ^ 2 * deriv (deriv (fun r : ℝ => c * f (r / h))) t = c * deriv (deriv f) (t / h) := by
  rw [deriv_twice_const_mul_normal_scale c hf]
  have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  field_simp

end CalderonPatch.BoundaryLayer

open Set
open scoped ContDiff
namespace CalderonPatch.BoundaryLayer
variable {n : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin n)
local notation "e" => EuclideanSpace.basisFun (Fin n) ℝ

@[expose] def splitFirst (V : Y × ℝ → ℂ) (y : Y) (t : ℝ) (i : Fin n) : ℂ :=
  fderiv ℝ (fun z => V (z, t)) y (e i)

@[expose] def splitSecond (V : Y × ℝ → ℂ) (y : Y) (t : ℝ) (i j : Fin n) : ℂ :=
  fderiv ℝ (fun z => fderiv ℝ (fun w => V (w, t)) z (e j)) y (e i)

@[expose] def splitNormal (V : Y × ℝ → ℂ) (y : Y) (t : ℝ) : ℂ :=
  deriv (fun r : ℝ => V (y, r)) t

@[expose] def splitNormalSecond (V : Y × ℝ → ℂ) (y : Y) (t : ℝ) : ℂ :=
  deriv (deriv (fun r : ℝ => V (y, r))) t

@[expose] def scaledPlaneWave (ξ : Fin n → ℝ) (h : ℝ) (V : Y × ℝ → ℂ) (x : Y × ℝ) : ℂ :=
  tangentialWave ξ h x.1 * V (x.1, x.2 / h)

theorem splitNormal_scaledPlaneWave (ξ : Fin n → ℝ) (h : ℝ)
    {V : Y × ℝ → ℂ} (hV : ContDiff ℝ ∞ V) (y : Y) (t : ℝ) :
    splitNormal (scaledPlaneWave ξ h V) y t =
      (tangentialWave ξ h y / (h : ℂ)) * splitNormal V y (t / h) :=
by
  have hmap : ContDiff ℝ ∞ (fun r : ℝ => ((y, r) : Y × ℝ)) := contDiff_const.prodMk contDiff_id
  have hs : ContDiff ℝ ∞ (fun r : ℝ => V (y, r)) := hV.comp hmap
  unfold splitNormal scaledPlaneWave
  exact deriv_const_mul_normal_scale (f := fun r : ℝ => V (y, r)) (tangentialWave ξ h y) hs h t

theorem splitNormalSecond_scaledPlaneWave (ξ : Fin n → ℝ) (h : ℝ)
    {V : Y × ℝ → ℂ} (hV : ContDiff ℝ ∞ V) (y : Y) (t : ℝ) :
    splitNormalSecond (scaledPlaneWave ξ h V) y t =
      (tangentialWave ξ h y / (h : ℂ) ^ 2) * splitNormalSecond V y (t / h) :=
by
  have hmap : ContDiff ℝ ∞ (fun r : ℝ => ((y, r) : Y × ℝ)) := contDiff_const.prodMk contDiff_id
  have hs : ContDiff ℝ ∞ (fun r : ℝ => V (y, r)) := hV.comp hmap
  unfold splitNormalSecond scaledPlaneWave
  exact deriv_twice_const_mul_normal_scale (f := fun r : ℝ => V (y, r)) (tangentialWave ξ h y) hs h t

theorem splitFirst_scaledPlaneWave (ξ : Fin n → ℝ) (h : ℝ)
    {V : Y × ℝ → ℂ} (hV : ContDiff ℝ ∞ V) (y : Y) (t : ℝ) (i : Fin n) :
    splitFirst (scaledPlaneWave ξ h V) y t i = tangentialWave ξ h y *
      (phaseRate ξ h (e i) * V (y, t / h) + splitFirst V y (t / h) i) :=
by
  have hs : ContDiff ℝ ∞ (fun z : Y => V (z, t / h)) := hV.comp (contDiff_id.prodMk contDiff_const)
  exact fderiv_tangentialWave_mul_direction ξ h (hs.differentiable (by decide) y) (e i)

theorem splitSecond_scaledPlaneWave (ξ : Fin n → ℝ) (h : ℝ)
    {V : Y × ℝ → ℂ} (hV : ContDiff ℝ ∞ V) (y : Y) (t : ℝ) (i j : Fin n) :
    splitSecond (scaledPlaneWave ξ h V) y t i j = tangentialWave ξ h y *
      (phaseRate ξ h (e i) * phaseRate ξ h (e j) * V (y, t / h) +
        phaseRate ξ h (e j) * splitFirst V y (t / h) i +
        phaseRate ξ h (e i) * splitFirst V y (t / h) j + splitSecond V y (t / h) i j) :=
by
  have hs : ContDiff ℝ ∞ (fun z : Y => V (z, t / h)) := hV.comp (contDiff_id.prodMk contDiff_const)
  exact fderiv_twice_tangentialWave_mul_direction ξ h isOpen_univ hs.contDiffOn (mem_univ y) (e i) (e j)

end CalderonPatch.BoundaryLayer

open Polynomial Set
open scoped ContDiff
namespace CalderonPatch.BoundaryLayer.BoundaryLayerCoefficients
variable {n : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin n)
local notation "e" => EuclideanSpace.basisFun (Fin n) ℝ

theorem layerJet_normal_read {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (a : Y → ℂ) (j : ℕ) (y : Y) (s : ℝ) :
    polynomialProfile (B.kappa y) (B.layerJetPolynomial a j (.inr (.inl ())) y) s =
      splitNormal (B.profile a j) y s := by
  change polynomialProfile (B.kappa y) (profileDerivative (B.kappa y) (B.layerPolynomial a j y)) s =
    deriv (polynomialProfile (B.kappa y) (B.layerPolynomial a j y)) s
  rw [deriv_polynomialProfile]

theorem layerJet_tangent_read {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) {K : Set Y} (hK : IsClosed K) (a : Y → ℂ)
    (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0) (j : ℕ) {y : Y} (hy : y ∈ U) (s : ℝ) (i : Fin n) :
    polynomialProfile (B.kappa y) (B.layerJetPolynomial a j (.inr (.inr (.inl i))) y) s =
      splitFirst (B.profile a j) y s i :=
  (fderiv_polynomialProfile_direction hU (B.layerPolynomial_properties hU hK a ha ha0 j).1
    B.kappa_smooth (2 * j) (B.layerPolynomial_properties hU hK a ha ha0 j).2.1 hy s (e i)).symm

theorem layerJet_second_read {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) {K : Set Y} (hK : IsClosed K) (a : Y → ℂ)
    (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0) (j : ℕ) {y : Y} (hy : y ∈ U) (s : ℝ) (i l : Fin n) :
    polynomialProfile (B.kappa y) (B.layerJetPolynomial a j (.inr (.inr (.inr (i, l)))) y) s =
      splitSecond (B.profile a j) y s i l :=
  (fderiv_twice_polynomialProfile_direction hU (B.layerPolynomial_properties hU hK a ha ha0 j).1
    B.kappa_smooth (2 * j) (B.layerPolynomial_properties hU hK a ha ha0 j).2.1 hy s (e i) (e l)).symm

theorem exists_uniform_actual_layerJet_moment_exp_bound {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) {K : Set Y} (hK : IsCompact K) (hKU : K ⊆ U) (a : Y → ℂ)
    (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0) (M m : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ j : ℕ, j ≤ M → ∀ y ∈ K, ∀ s : ℝ, 0 ≤ s →
      s ^ m * ‖B.profile a j (y, s)‖ ≤ C * Real.exp (-c * s) ∧
      s ^ m * ‖splitNormal (B.profile a j) y s‖ ≤ C * Real.exp (-c * s) ∧
      (∀ i, s ^ m * ‖splitFirst (B.profile a j) y s i‖ ≤ C * Real.exp (-c * s)) ∧
      (∀ i l, s ^ m * ‖splitSecond (B.profile a j) y s i l‖ ≤ C * Real.exp (-c * s)) := by
  obtain ⟨c, C, hc, hC, hb⟩ := B.exists_uniform_layerJet_moment_exp_bound hU hK hKU a ha ha0 M m
  refine ⟨c, C, hc, hC, ?_⟩
  intro j hj y hy s hs
  let J : Fin (M + 1) := ⟨j, by omega⟩
  refine ⟨hb J (.inl ()) y hy s hs, ?_, ?_, ?_⟩
  · have he := hb J (.inr (.inl ())) y hy s hs
    rw [B.layerJet_normal_read] at he
    exact he
  · intro i
    have he := hb J (.inr (.inr (.inl i))) y hy s hs
    rw [B.layerJet_tangent_read hU hK.isClosed a ha ha0 j (hKU hy) s i] at he
    exact he
  · intro i l
    have he := hb J (.inr (.inr (.inr (i, l)))) y hy s hs
    rw [B.layerJet_second_read hU hK.isClosed a ha ha0 j (hKU hy) s i l] at he
    exact he

end CalderonPatch.BoundaryLayer.BoundaryLayerCoefficients

open Set Finset
open scoped ContDiff
namespace CalderonPatch.BoundaryLayer
variable {n : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin n)
local notation "e" => EuclideanSpace.basisFun (Fin n) ℝ

theorem phaseRate_basis (ξ : Fin n → ℝ) (h : ℝ) (i : Fin n) :
    phaseRate ξ h (e i) = Complex.I * (ξ i : ℂ) / (h : ℂ) := by
  rw [phaseRate, tangentialPhaseRead_basis]
  simp only [Complex.ofReal_div, mul_div_assoc]

theorem symmetric_cross_sum (A : Matrix (Fin n) (Fin n) ℂ) (hA : ∀ i j, A i j = A j i)
    (ξ : Fin n → ℝ) (g : Fin n → ℂ) :
    (∑ i, ∑ j, A i j * (ξ j : ℂ) * g i) = ∑ i, ∑ j, A i j * (ξ i : ℂ) * g j := by
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  exact congrArg (fun z : ℂ => z * (ξ i : ℂ) * g j) (hA j i)

@[expose] def complexSplitOperator (A : Matrix (Fin n) (Fin n) ℂ) (τ : ℂ) (c : Fin n → ℂ)
    (V : Y × ℝ → ℂ) (y : Y) (t : ℝ) : ℂ :=
  -splitNormalSecond V y t - (∑ i, ∑ j, A i j * splitSecond V y t i j) +
    τ / 2 * splitNormal V y t - ∑ i, c i * splitFirst V y t i

@[expose] def conjugatedSplitOperator (A : Matrix (Fin n) (Fin n) ℂ) (τ : ℂ) (c : Fin n → ℂ)
    (ξ : Fin n → ℝ) (h : ℝ) (V : Y × ℝ → ℂ) (y : Y) (s : ℝ) : ℂ :=
  -splitNormalSecond V y s + (∑ i, ∑ j, A i j * (ξ i : ℂ) * (ξ j : ℂ)) * V (y, s) +
    (h : ℂ) * τ / 2 * splitNormal V y s -
    (2 * Complex.I * (h : ℂ)) * (∑ i, ∑ j, A i j * (ξ i : ℂ) * splitFirst V y s j) -
    (Complex.I * (h : ℂ)) * (∑ i, c i * (ξ i : ℂ) * V (y, s)) -
    (h : ℂ) ^ 2 * (∑ i, ∑ j, A i j * splitSecond V y s i j) -
    (h : ℂ) ^ 2 * (∑ i, c i * splitFirst V y s i)

theorem scaled_second_sum (A : Matrix (Fin n) (Fin n) ℂ) (ξ : Fin n → ℝ) {h : ℝ} (hh : h ≠ 0)
    {V : Y × ℝ → ℂ} (hV : ContDiff ℝ ∞ V) (y : Y) (t : ℝ) :
    (h : ℂ) ^ 2 * (∑ i, ∑ j, A i j * splitSecond (scaledPlaneWave ξ h V) y t i j) =
    tangentialWave ξ h y *
      (-(∑ i, ∑ j, A i j * (ξ i : ℂ) * (ξ j : ℂ)) * V (y, t / h) +
        (Complex.I * (h : ℂ)) * (∑ i, ∑ j, A i j * (ξ j : ℂ) * splitFirst V y (t / h) i) +
        (Complex.I * (h : ℂ)) * (∑ i, ∑ j, A i j * (ξ i : ℂ) * splitFirst V y (t / h) j) +
        (h : ℂ) ^ 2 * (∑ i, ∑ j, A i j * splitSecond V y (t / h) i j)) := by
  have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have hl (i j : Fin n) : (h : ℂ) ^ 2 * (A i j * splitSecond (scaledPlaneWave ξ h V) y t i j) =
      tangentialWave ξ h y * (-(A i j * (ξ i : ℂ) * (ξ j : ℂ)) * V (y, t / h) +
        (Complex.I * (h : ℂ)) * (A i j * (ξ j : ℂ) * splitFirst V y (t / h) i) +
        (Complex.I * (h : ℂ)) * (A i j * (ξ i : ℂ) * splitFirst V y (t / h) j) +
        (h : ℂ) ^ 2 * (A i j * splitSecond V y (t / h) i j)) := by
    rw [splitSecond_scaledPlaneWave ξ h hV, phaseRate_basis, phaseRate_basis]
    field_simp [hh']
    ring_nf
    simp only [Complex.I_sq]
    all_goals ring
  calc
    _ = ∑ i, ∑ j, (h : ℂ) ^ 2 * (A i j * splitSecond (scaledPlaneWave ξ h V) y t i j) := by simp only [mul_sum]
    _ = ∑ i, ∑ j, tangentialWave ξ h y * (-(A i j * (ξ i : ℂ) * (ξ j : ℂ)) * V (y, t / h) +
        (Complex.I * (h : ℂ)) * (A i j * (ξ j : ℂ) * splitFirst V y (t / h) i) +
        (Complex.I * (h : ℂ)) * (A i j * (ξ i : ℂ) * splitFirst V y (t / h) j) +
        (h : ℂ) ^ 2 * (A i j * splitSecond V y (t / h) i j)) := by
      apply sum_congr rfl
      intro i hi
      exact sum_congr rfl (fun j _ => hl i j)
    _ = _ := by
      simp only [sum_add_distrib, sum_neg_distrib, mul_add, mul_neg, neg_mul, mul_sum, sum_mul, mul_assoc]

theorem scaled_first_sum (c : Fin n → ℂ) (ξ : Fin n → ℝ) {h : ℝ} (hh : h ≠ 0)
    {V : Y × ℝ → ℂ} (hV : ContDiff ℝ ∞ V) (y : Y) (t : ℝ) :
    (h : ℂ) ^ 2 * (∑ i, c i * splitFirst (scaledPlaneWave ξ h V) y t i) =
      tangentialWave ξ h y * ((Complex.I * (h : ℂ)) * (∑ i, c i * (ξ i : ℂ) * V (y, t / h)) +
        (h : ℂ) ^ 2 * (∑ i, c i * splitFirst V y (t / h) i)) := by
  have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have hl (i : Fin n) : (h : ℂ) ^ 2 * (c i * splitFirst (scaledPlaneWave ξ h V) y t i) =
      tangentialWave ξ h y * ((Complex.I * (h : ℂ)) * (c i * (ξ i : ℂ) * V (y, t / h)) +
        (h : ℂ) ^ 2 * (c i * splitFirst V y (t / h) i)) := by
    rw [splitFirst_scaledPlaneWave ξ h hV, phaseRate_basis]
    field_simp [hh']
    all_goals ring
  calc
    _ = ∑ i, (h : ℂ) ^ 2 * (c i * splitFirst (scaledPlaneWave ξ h V) y t i) := by rw [mul_sum]
    _ = ∑ i, tangentialWave ξ h y * ((Complex.I * (h : ℂ)) * (c i * (ξ i : ℂ) * V (y, t / h)) +
        (h : ℂ) ^ 2 * (c i * splitFirst V y (t / h) i)) := sum_congr rfl (fun i _ => hl i)
    _ = _ := by simp only [sum_add_distrib, mul_add, mul_sum, mul_assoc]

theorem complexSplitOperator_scaledPlaneWave (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ i j, A i j = A j i) (τ : ℂ) (c : Fin n → ℂ) (ξ : Fin n → ℝ)
    {h : ℝ} (hh : h ≠ 0) {V : Y × ℝ → ℂ} (hV : ContDiff ℝ ∞ V) (y : Y) (t : ℝ) :
    (h : ℂ) ^ 2 * complexSplitOperator A τ c (scaledPlaneWave ξ h V) y t =
      tangentialWave ξ h y * conjugatedSplitOperator A τ c ξ h V y (t / h) := by
  have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have hN : (h : ℂ) ^ 2 * splitNormalSecond (scaledPlaneWave ξ h V) y t =
      tangentialWave ξ h y * splitNormalSecond V y (t / h) := by
    rw [splitNormalSecond_scaledPlaneWave ξ h hV]
    field_simp [hh']
  have hD : (h : ℂ) ^ 2 * (τ / 2 * splitNormal (scaledPlaneWave ξ h V) y t) =
      tangentialWave ξ h y * ((h : ℂ) * τ / 2 * splitNormal V y (t / h)) := by
    rw [splitNormal_scaledPlaneWave ξ h hV]
    field_simp [hh']
    all_goals ring
  unfold complexSplitOperator
  simp only [mul_sub, mul_add, mul_neg]
  rw [hN, scaled_second_sum A ξ hh hV, hD, scaled_first_sum c ξ hh hV,
    symmetric_cross_sum A hA ξ (splitFirst V y (t / h))]
  unfold conjugatedSplitOperator
  ring

end CalderonPatch.BoundaryLayer

open Finset
open scoped ContDiff
namespace CalderonPatch.BoundaryLayer
variable {n : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin n)

@[expose] def scalarCoefficientDifference (A : Matrix (Fin n) (Fin n) ℂ) (τ : ℂ) (c : Fin n → ℂ)
    (ξ : Fin n → ℝ) (h : ℝ) (V : Y × ℝ → ℂ) (y : Y) (s : ℝ) : ℂ :=
  (∑ i, ∑ j, A i j * (ξ i : ℂ) * (ξ j : ℂ)) * V (y, s) +
    (h : ℂ) * τ / 2 * splitNormal V y s -
    (2 * Complex.I * (h : ℂ)) * (∑ i, ∑ j, A i j * (ξ i : ℂ) * splitFirst V y s j) -
    (Complex.I * (h : ℂ)) * (∑ i, c i * (ξ i : ℂ) * V (y, s)) -
    (h : ℂ) ^ 2 * (∑ i, ∑ j, A i j * splitSecond V y s i j) -
    (h : ℂ) ^ 2 * (∑ i, c i * splitFirst V y s i)

theorem conjugatedSplitOperator_sub (A B : Matrix (Fin n) (Fin n) ℂ) (τ σ : ℂ)
    (c d : Fin n → ℂ) (ξ : Fin n → ℝ) (h : ℝ) (V : Y × ℝ → ℂ) (y : Y) (s : ℝ) :
    conjugatedSplitOperator A τ c ξ h V y s - conjugatedSplitOperator B σ d ξ h V y s =
      scalarCoefficientDifference (A - B) (τ - σ) (c - d) ξ h V y s := by
  unfold conjugatedSplitOperator scalarCoefficientDifference
  simp only [Matrix.sub_apply, Pi.sub_apply, sub_mul, sum_sub_distrib]
  ring

@[expose] def scalarFrequencyWeight (ξ : Fin n → ℝ) : ℝ :=
  (∑ i, ∑ j, |ξ i| * |ξ j|) + 1 + 2 * (∑ i, ∑ _j : Fin n, |ξ i|) +
    (∑ i, |ξ i|) + (∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ)) + (∑ _i : Fin n, (1 : ℝ))

theorem scalarFrequencyWeight_nonneg (ξ : Fin n → ℝ) : 0 ≤ scalarFrequencyWeight ξ := by
  unfold scalarFrequencyWeight
  positivity

theorem scalarCoefficientDifference_product_bound
    (A : Matrix (Fin n) (Fin n) ℂ) (τ : ℂ) (c : Fin n → ℂ) (ξ : Fin n → ℝ)
    {h R : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1) (hR : 0 ≤ R)
    (V : Y × ℝ → ℂ) (y : Y) (s : ℝ)
    (hv : ∀ i j, ‖A i j‖ * ‖V (y, s)‖ ≤ R)
    (hn : ‖τ‖ * ‖splitNormal V y s‖ ≤ R)
    (ht : ∀ i j, ‖A i j‖ * ‖splitFirst V y s j‖ ≤ R)
    (hc : ∀ i, ‖c i‖ * ‖V (y, s)‖ ≤ R)
    (htt : ∀ i j, ‖A i j‖ * ‖splitSecond V y s i j‖ ≤ R)
    (hf : ∀ i, ‖c i‖ * ‖splitFirst V y s i‖ ≤ R) :
    ‖scalarCoefficientDifference A τ c ξ h V y s‖ ≤ R * scalarFrequencyWeight ξ := by
  have hnorm : ‖(h : ℂ)‖ ≤ 1 := by simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hh] using hh1
  have hnorm0 : 0 ≤ ‖(h : ℂ)‖ := norm_nonneg _
  have hp : ‖(∑ i, ∑ j, A i j * (ξ i : ℂ) * (ξ j : ℂ)) * V (y, s)‖ ≤
      R * (∑ i, ∑ j, |ξ i| * |ξ j|) := by
    rw [sum_mul]
    apply (norm_sum_le _ _).trans
    rw [mul_sum]
    apply sum_le_sum; intro i hi
    rw [sum_mul, mul_sum]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum; intro j hj
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ = (‖A i j‖ * ‖V (y, s)‖) * (|ξ i| * |ξ j|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hv i j) (by positivity)
  have hn' : ‖(h : ℂ) * τ / 2 * splitNormal V y s‖ ≤ R := by
    simp only [norm_mul, norm_div, Complex.norm_ofNat]
    calc
      _ = ‖(h : ℂ)‖ / 2 * (‖τ‖ * ‖splitNormal V y s‖) := by ring
      _ ≤ (1 : ℝ) / 2 * R := mul_le_mul (by gcongr) hn (by positivity) (by positivity)
      _ ≤ R := by linarith
  have hx : ‖(2 * Complex.I * (h : ℂ)) * (∑ i, ∑ j, A i j * (ξ i : ℂ) * splitFirst V y s j)‖ ≤
      2 * (R * (∑ i, ∑ _j : Fin n, |ξ i|)) := by
    rw [norm_mul]
    have hb : ‖∑ i, ∑ j, A i j * (ξ i : ℂ) * splitFirst V y s j‖ ≤ R * ∑ i, ∑ _j : Fin n, |ξ i| := by
      apply (norm_sum_le _ _).trans
      rw [mul_sum]
      apply sum_le_sum; intro i hi
      apply (norm_sum_le _ _).trans
      rw [mul_sum]
      apply sum_le_sum; intro j hj
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc
        _ = (‖A i j‖ * ‖splitFirst V y s j‖) * |ξ i| := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (ht i j) (abs_nonneg _)
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
    exact mul_le_mul (by nlinarith) hb (norm_nonneg _) (by positivity)
  have hc' : ‖(Complex.I * (h : ℂ)) * (∑ i, c i * (ξ i : ℂ) * V (y, s))‖ ≤
      R * (∑ i, |ξ i|) := by
    rw [norm_mul]
    have hb : ‖∑ i, c i * (ξ i : ℂ) * V (y, s)‖ ≤ R * ∑ i, |ξ i| := by
      apply (norm_sum_le _ _).trans
      rw [mul_sum]
      apply sum_le_sum; intro i hi
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc
        _ = (‖c i‖ * ‖V (y, s)‖) * |ξ i| := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hc i) (abs_nonneg _)
    simp only [norm_mul, Complex.norm_I, one_mul]
    exact (mul_le_mul hnorm hb (norm_nonneg _) (by positivity)).trans_eq (one_mul _)
  have h2 : ‖(h : ℂ) ^ 2‖ ≤ 1 := by simpa only [norm_pow, one_pow] using pow_le_pow_left₀ hnorm0 hnorm 2
  have hs : ‖(h : ℂ) ^ 2 * (∑ i, ∑ j, A i j * splitSecond V y s i j)‖ ≤
      R * (∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ)) := by
    rw [norm_mul]
    calc
      _ ≤ 1 * (∑ _i : Fin n, ∑ _j : Fin n, R) := by
        apply mul_le_mul h2 _ (norm_nonneg _) (by positivity)
        apply (norm_sum_le _ _).trans
        apply sum_le_sum; intro i hi
        apply (norm_sum_le _ _).trans
        apply sum_le_sum; intro j hj
        rw [norm_mul]
        exact htt i j
      _ = _ := by simp only [mul_sum, mul_one, one_mul]
  have hf' : ‖(h : ℂ) ^ 2 * (∑ i, c i * splitFirst V y s i)‖ ≤
      R * (∑ _i : Fin n, (1 : ℝ)) := by
    rw [norm_mul]
    calc
      _ ≤ 1 * (∑ _i : Fin n, R) := by
        apply mul_le_mul h2 _ (norm_nonneg _) (by positivity)
        apply (norm_sum_le _ _).trans
        apply sum_le_sum; intro i hi
        rw [norm_mul]
        exact hf i
      _ = _ := by simp only [mul_sum, mul_one, one_mul]
  unfold scalarCoefficientDifference
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ _ := add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
    _ ≤ _ := add_le_add (add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl) le_rfl
    _ ≤ _ := add_le_add (add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl) le_rfl
    _ ≤ _ := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hp hn') hx) hc') hs) hf'
    _ = _ := by unfold scalarFrequencyWeight; ring

theorem scalarCoefficientDifference_bound
    (A : Matrix (Fin n) (Fin n) ℂ) (τ : ℂ) (c : Fin n → ℂ) (ξ : Fin n → ℝ)
    {h E J : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1) (hE : 0 ≤ E) (hJ : 0 ≤ J)
    (hA : ∀ i j, ‖A i j‖ ≤ E) (hτ : ‖τ‖ ≤ E) (hc : ∀ i, ‖c i‖ ≤ E)
    (V : Y × ℝ → ℂ) (y : Y) (s : ℝ)
    (hv : ‖V (y, s)‖ ≤ J) (hn : ‖splitNormal V y s‖ ≤ J)
    (ht : ∀ i, ‖splitFirst V y s i‖ ≤ J)
    (htt : ∀ i j, ‖splitSecond V y s i j‖ ≤ J) :
    ‖scalarCoefficientDifference A τ c ξ h V y s‖ ≤ E * J * scalarFrequencyWeight ξ := by
  apply scalarCoefficientDifference_product_bound A τ c ξ hh hh1 (mul_nonneg hE hJ) V y s
  · exact fun i j => mul_le_mul (hA i j) hv (norm_nonneg _) hE
  · exact mul_le_mul hτ hn (norm_nonneg _) hE
  · exact fun i j => mul_le_mul (hA i j) (ht j) (norm_nonneg _) hE
  · exact fun i => mul_le_mul (hc i) hv (norm_nonneg _) hE
  · exact fun i j => mul_le_mul (hA i j) (htt i j) (norm_nonneg _) hE
  · exact fun i => mul_le_mul (hc i) (ht i) (norm_nonneg _) hE

end CalderonPatch.BoundaryLayer

end

section

public section

noncomputable section

open Polynomial Finset Set
namespace CalderonPatch.BoundaryLayer

theorem polynomialProfile_C_pow_mul (κ : ℝ) (c : ℂ) (m : ℕ) (p : ℂ[X]) (s : ℝ) :
    polynomialProfile κ ((C c) ^ m * p) s = c ^ m * polynomialProfile κ p s := by
  rw [← map_pow, polynomialProfile_C_mul]

namespace BoundaryLayerCoefficients
variable {n : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin n)

@[expose] def matrixTaylor {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (M : ℕ) (y : Y) (t : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => ∑ m ∈ range (M + 1), (t : ℂ) ^ m * B.inverse m i j y

@[expose] def normalTaylor {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (M : ℕ) (y : Y) (t : ℝ) : ℂ :=
  ∑ m ∈ range (M + 1), (t : ℂ) ^ m * B.normalDrift m y

@[expose] def tangentTaylor {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (M : ℕ) (y : Y) (t : ℝ) (i : Fin n) : ℂ :=
  ∑ m ∈ range (M + 1), (t : ℂ) ^ m * B.tangentDrift m i y

theorem matrixTaylor_read {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (M : ℕ) (y : Y) (t : ℝ) (W : Fin n → Fin n → ℂ) :
    (∑ i, ∑ j, B.matrixTaylor M y t i j * W i j) =
      ∑ m ∈ range (M + 1), (t : ℂ) ^ m * ∑ i, ∑ j, B.inverse m i j y * W i j := by
  unfold matrixTaylor
  simp only [sum_mul]
  calc
    _ = ∑ i, ∑ m ∈ range (M + 1), ∑ j, ((t : ℂ) ^ m * B.inverse m i j y) * W i j := by
      apply sum_congr rfl
      intro i hi
      exact sum_comm
    _ = ∑ m ∈ range (M + 1), ∑ i, ∑ j, ((t : ℂ) ^ m * B.inverse m i j y) * W i j := sum_comm
    _ = _ := by simp only [mul_sum, mul_assoc]

theorem tangentTaylor_read {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (M : ℕ) (y : Y) (t : ℝ) (W : Fin n → ℂ) :
    (∑ i, B.tangentTaylor M y t i * W i) =
      ∑ m ∈ range (M + 1), (t : ℂ) ^ m * ∑ i, B.tangentDrift m i y * W i := by
  unfold tangentTaylor
  simp only [sum_mul]
  rw [sum_comm]
  simp only [mul_sum, mul_assoc]

theorem matrixTaylor_symmetric {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (M : ℕ) {y : Y} (hy : y ∈ U) (t : ℝ) (i j : Fin n) :
    B.matrixTaylor M y t i j = B.matrixTaylor M y t j i := by
  apply sum_congr rfl
  intro m hm
  rw [B.inverse_symm m i j y hy]

end BoundaryLayerCoefficients
end CalderonPatch.BoundaryLayer

open Polynomial Finset Set
open scoped ContDiff
namespace CalderonPatch.BoundaryLayer.BoundaryLayerCoefficients
variable {n : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin n)
local notation "e" => EuclideanSpace.basisFun (Fin n) ℝ

theorem principalTaylor_profile {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (M : ℕ) (P : Y → ℂ[X]) (y : Y) (h s : ℝ) :
    polynomialProfile (B.kappa y) (∑ m ∈ range (M + 1), (C (h : ℂ)) ^ m * B.principalTerm m P y) s =
      (∑ i, ∑ j, B.matrixTaylor M y (h * s) i j * (ξ i : ℂ) * (ξ j : ℂ)) *
        polynomialProfile (B.kappa y) (P y) s := by
  have he := B.matrixTaylor_read M y (h * s) (fun i j => (ξ i : ℂ) * (ξ j : ℂ))
  simp only [← mul_assoc] at he
  rw [he, sum_mul, polynomialProfile_sum]
  apply sum_congr rfl
  intro m hm
  rw [polynomialProfile_C_pow_mul, B.principalTerm_read]
  simp only [Complex.ofReal_mul, mul_pow]
  ring

theorem normalTaylor_profile {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (M : ℕ) (P : Y → ℂ[X]) (y : Y) (h s : ℝ) :
    polynomialProfile (B.kappa y) (∑ m ∈ range (M + 1), (C (h : ℂ)) ^ m * B.normalTerm (m + 1) P y) s =
      B.normalTaylor M y (h * s) / 2 * deriv (polynomialProfile (B.kappa y) (P y)) s := by
  unfold normalTaylor
  rw [sum_div, sum_mul, polynomialProfile_sum]
  apply sum_congr rfl
  intro m hm
  rw [polynomialProfile_C_pow_mul, B.normalTerm_read]
  simp only [Nat.add_sub_cancel, Complex.ofReal_mul, mul_pow]
  ring

theorem crossTaylor_profile {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) (M d : ℕ) {P : Y → ℂ[X]} (hP : CoeffContDiffOn P U)
    (hD : ∀ y ∈ U, (P y).natDegree ≤ d) {y : Y} (hy : y ∈ U) (h s : ℝ) :
    polynomialProfile (B.kappa y) (∑ m ∈ range (M + 1), (C (h : ℂ)) ^ m * B.crossTerm (m + 1) d P y) s =
      (-2 * Complex.I) * ∑ i, ∑ j, B.matrixTaylor M y (h * s) i j * (ξ i : ℂ) *
        fderiv ℝ (fun x => polynomialProfile (B.kappa x) (P x) s) y (e j) := by
  have he := B.matrixTaylor_read M y (h * s)
    (fun i j => (ξ i : ℂ) * fderiv ℝ (fun x => polynomialProfile (B.kappa x) (P x) s) y (e j))
  simp only [← mul_assoc] at he
  rw [he, polynomialProfile_sum]
  simp_rw [polynomialProfile_C_pow_mul, B.crossTerm_read hU _ d hP hD hy s]
  simp only [Nat.add_sub_cancel, Complex.ofReal_mul, mul_pow, mul_sum]
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  ring

theorem phaseTaylor_profile {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (M : ℕ) (P : Y → ℂ[X]) (y : Y) (h s : ℝ) :
    polynomialProfile (B.kappa y) (∑ m ∈ range (M + 1), (C (h : ℂ)) ^ m * B.phaseDriftTerm (m + 1) P y) s =
      (-Complex.I) * ∑ i, B.tangentTaylor M y (h * s) i * (ξ i : ℂ) * polynomialProfile (B.kappa y) (P y) s := by
  have he := B.tangentTaylor_read M y (h * s)
    (fun i => (ξ i : ℂ) * polynomialProfile (B.kappa y) (P y) s)
  simp only [← mul_assoc] at he
  rw [he, polynomialProfile_sum]
  simp_rw [polynomialProfile_C_pow_mul, B.phaseDriftTerm_read]
  simp only [Nat.add_sub_cancel, Complex.ofReal_mul, mul_pow, mul_sum]
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro i hi
  ring

theorem tangentSecondTaylor_profile {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) (M d : ℕ) {P : Y → ℂ[X]} (hP : CoeffContDiffOn P U)
    (hD : ∀ y ∈ U, (P y).natDegree ≤ d) {y : Y} (hy : y ∈ U) (h s : ℝ) :
    polynomialProfile (B.kappa y) (∑ m ∈ range (M + 1), (C (h : ℂ)) ^ m * B.tangentSecondTerm (m + 2) d P y) s =
      -(∑ i, ∑ j, B.matrixTaylor M y (h * s) i j *
        fderiv ℝ (fun x => fderiv ℝ (fun z => polynomialProfile (B.kappa z) (P z) s) x (e j)) y (e i)) := by
  have he := B.matrixTaylor_read M y (h * s)
    (fun i j => fderiv ℝ (fun x => fderiv ℝ (fun z => polynomialProfile (B.kappa z) (P z) s) x (e j)) y (e i))
  rw [he, polynomialProfile_sum]
  simp_rw [polynomialProfile_C_pow_mul, B.tangentSecondTerm_read hU _ d hP hD hy s]
  simp only [Nat.add_sub_cancel, Complex.ofReal_mul, mul_pow, mul_sum, mul_neg, ← sum_neg_distrib]
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  ring

theorem tangentFirstTaylor_profile {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) (M d : ℕ) {P : Y → ℂ[X]} (hP : CoeffContDiffOn P U)
    (hD : ∀ y ∈ U, (P y).natDegree ≤ d) {y : Y} (hy : y ∈ U) (h s : ℝ) :
    polynomialProfile (B.kappa y) (∑ m ∈ range (M + 1), (C (h : ℂ)) ^ m * B.tangentFirstTerm (m + 2) d P y) s =
      -(∑ i, B.tangentTaylor M y (h * s) i *
        fderiv ℝ (fun x => polynomialProfile (B.kappa x) (P x) s) y (e i)) := by
  have he := B.tangentTaylor_read M y (h * s)
    (fun i => fderiv ℝ (fun x => polynomialProfile (B.kappa x) (P x) s) y (e i))
  rw [he, polynomialProfile_sum]
  simp_rw [polynomialProfile_C_pow_mul, B.tangentFirstTerm_read hU _ d hP hD hy s]
  simp only [Nat.add_sub_cancel, Complex.ofReal_mul, mul_pow, mul_sum, mul_neg, ← sum_neg_distrib]
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro i hi
  ring

end CalderonPatch.BoundaryLayer.BoundaryLayerCoefficients

open Polynomial Finset Set
open scoped ContDiff
namespace CalderonPatch.BoundaryLayer

theorem polynomialProfile_sub (κ : ℝ) (p q : ℂ[X]) (s : ℝ) :
    polynomialProfile κ (p - q) s = polynomialProfile κ p s - polynomialProfile κ q s := by
  simp [polynomialProfile, smul_sub]

theorem polynomialProfile_zero (κ s : ℝ) : polynomialProfile κ 0 s = 0 := by
  simp [polynomialProfile]

namespace BoundaryLayerCoefficients
variable {n : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin n)

theorem principalTerm_zero_profile {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (P : Y → ℂ[X]) {y : Y} (hy : y ∈ U) (s : ℝ) :
    polynomialProfile (B.kappa y) (B.principalTerm 0 P y) s =
      B.kappa y ^ 2 • polynomialProfile (B.kappa y) (P y) s := by
  rw [B.principalTerm_read, pow_zero, mul_one, ← B.principal_squared y hy]
  simp only [Complex.real_smul, Complex.ofReal_pow]

theorem conjugatedTaylor_profile {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) (M k : ℕ) {P : Y → ℂ[X]} (hP : CoeffContDiffOn P U)
    (hD : ∀ y ∈ U, (P y).natDegree ≤ 2 * k) {y : Y} (hy : y ∈ U) (h s : ℝ) :
    conjugatedSplitOperator (B.matrixTaylor M y (h * s)) (B.normalTaylor M y (h * s))
      (B.tangentTaylor M y (h * s)) ξ h
      (fun x : Y × ℝ => polynomialProfile (B.kappa x.1) (P x.1) x.2) y s =
    polynomialProfile (B.kappa y)
      (C (2 * (B.kappa y : ℂ)) * derivative (P y) - derivative (derivative (P y))) s +
      ∑ l ∈ range (M + 3), if 0 < l then (h ^ l : ℂ) *
        polynomialProfile (B.kappa y) ((B.truncate M).forcing (k + l) k P y) s else 0 := by
  have hgap : (∑ l ∈ range (M + 3), if 0 < l then (h ^ l : ℂ) *
      polynomialProfile (B.kappa y) ((B.truncate M).forcing (k + l) k P y) s else 0) =
      polynomialProfile (B.kappa y) (∑ l ∈ range (M + 3), if 0 < l then
        (C (h : ℂ)) ^ l * (B.truncate M).forcing (k + l) k P y else 0) s := by
    rw [polynomialProfile_sum]
    apply sum_congr rfl
    intro l hl
    by_cases hpos : 0 < l
    · simp only [if_pos hpos, polynomialProfile_C_pow_mul, Complex.ofReal_pow]
    · simp only [if_neg hpos, polynomialProfile_zero]
  rw [hgap, B.forcing_gap_power_sum, ← secondOrder_polynomialProfile (B.kappa y) (P y) s]
  simp only [polynomialProfile_add, polynomialProfile_sub, polynomialProfile_C_mul,
    polynomialProfile_C_pow_mul]
  rw [B.principalTaylor_profile, B.normalTaylor_profile,
    B.crossTaylor_profile hU M (2 * k) hP hD hy,
    B.phaseTaylor_profile, B.tangentSecondTaylor_profile hU M (2 * k) hP hD hy,
    B.tangentFirstTaylor_profile hU M (2 * k) hP hD hy,
    B.principalTerm_zero_profile P hy]
  unfold conjugatedSplitOperator splitNormalSecond splitNormal splitFirst splitSecond
  simp only [Complex.real_smul]
  ring

end BoundaryLayerCoefficients
end CalderonPatch.BoundaryLayer

open Polynomial Finset Set
open scoped ContDiff
namespace CalderonPatch.BoundaryLayer.BoundaryLayerCoefficients
variable {n : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin n)

theorem finiteResidualProfile_eq_TaylorOperator_sum {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) {K : Set Y} (hK : IsClosed K) (a : Y → ℂ)
    (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0)
    (M : ℕ) {y : Y} (hy : y ∈ U) (h s : ℝ) :
    B.finiteResidualProfile a M h (y, s) = ∑ k ∈ range (M + 1), (h ^ k : ℂ) *
      conjugatedSplitOperator (B.matrixTaylor M y (h * s)) (B.normalTaylor M y (h * s))
        (B.tangentTaylor M y (h * s)) ξ h (B.profile a k) y s := by
  have hk (k : ℕ) :
      conjugatedSplitOperator (B.matrixTaylor M y (h * s)) (B.normalTaylor M y (h * s))
        (B.tangentTaylor M y (h * s)) ξ h (B.profile a k) y s =
      polynomialProfile (B.kappa y)
        (C (2 * (B.kappa y : ℂ)) * derivative (B.layerPolynomial a k y) -
          derivative (derivative (B.layerPolynomial a k y))) s +
        ∑ l ∈ range (M + 3), if 0 < l then (h ^ l : ℂ) * polynomialProfile (B.kappa y)
          ((B.truncate M).forcing (k + l) k (B.layerPolynomial a k) y) s else 0 :=
    B.conjugatedTaylor_profile hU M k
      (B.layerPolynomial_properties hU hK a ha ha0 k).1
      (B.layerPolynomial_properties hU hK a ha ha0 k).2.1 hy h s
  rw [B.finiteResidualProfile_eq_double_sum]
  simp_rw [hk]
  simp only [mul_add, mul_sum, sum_add_distrib, Complex.ofReal_pow, pow_add, mul_ite, mul_zero, mul_assoc]

end CalderonPatch.BoundaryLayer.BoundaryLayerCoefficients

open Set Metric Filter Topology
open scoped ContDiff
namespace CalderonPatch.BoundaryLayer

theorem cutoff_deriv_zero_inner (η : ContDiffBump (0 : ℝ)) {t : ℝ} (ht : t ∈ ball 0 η.rIn) :
    deriv η t = 0 := by
  exact (η.eventuallyEq_one_of_mem_ball ht).deriv_eq.trans ((hasDerivAt_const t (1 : ℝ)).deriv)

theorem cutoff_second_deriv_zero_inner (η : ContDiffBump (0 : ℝ)) {t : ℝ} (ht : t ∈ ball 0 η.rIn) :
    deriv (deriv η) t = 0 := by
  have he : deriv η =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [isOpen_ball.mem_nhds ht] with r hr
    exact cutoff_deriv_zero_inner η hr
  simpa only [deriv_const] using he.deriv_eq

theorem cutoff_derivative_physical_distance (η : ContDiffBump (0 : ℝ)) {t : ℝ} (ht : 0 ≤ t)
    (hD : deriv η t ≠ 0 ∨ deriv (deriv η) t ≠ 0) : η.rIn ≤ t := by
  by_contra hn
  have hi : t ∈ ball (0 : ℝ) η.rIn := by
    simpa only [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht] using lt_of_not_ge hn
  rcases hD with hD | hD
  · exact hD (cutoff_deriv_zero_inner η hi)
  · exact hD (cutoff_second_deriv_zero_inner η hi)

theorem exists_cutoff_two_jet_bound (η : ContDiffBump (0 : ℝ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, |η t| ≤ B ∧ |deriv η t| ≤ B ∧ |deriv (deriv η) t| ≤ B := by
  have hη : ContDiff ℝ ∞ η := η.contDiff
  have hd : ContDiff ℝ ∞ (deriv η) := hη.deriv'
  have hdd : ContDiff ℝ ∞ (deriv (deriv η)) := hd.deriv'
  obtain ⟨C₁, hC₁⟩ := η.hasCompactSupport.deriv.exists_bound_of_continuous hd.continuous
  obtain ⟨C₂, hC₂⟩ := η.hasCompactSupport.deriv.deriv.exists_bound_of_continuous hdd.continuous
  let B : ℝ := 1 + max 0 C₁ + max 0 C₂
  have h0₁ : 0 ≤ max 0 C₁ := le_max_left _ _
  have h0₂ : 0 ≤ max 0 C₂ := le_max_left _ _
  refine ⟨B, by dsimp [B]; linarith, ?_⟩
  intro t
  have hv : |η t| ≤ 1 := by rw [abs_of_nonneg η.nonneg]; exact η.le_one
  have hdv : |deriv η t| ≤ C₁ := by simpa only [Real.norm_eq_abs] using hC₁ t
  have hddv : |deriv (deriv η) t| ≤ C₂ := by simpa only [Real.norm_eq_abs] using hC₂ t
  dsimp [B]
  exact ⟨hv.trans (by linarith), hdv.trans (by have hh := le_max_right 0 C₁; linarith),
    hddv.trans (by have hh := le_max_right 0 C₂; linarith)⟩

end CalderonPatch.BoundaryLayer

open Set Finset
open scoped ContDiff
namespace CalderonPatch.BoundaryLayer
variable {n : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin n)
local notation "e" => EuclideanSpace.basisFun (Fin n) ℝ

@[expose] def normalCutoffWave (η : ℝ → ℝ) (W : Y × ℝ → ℂ) (x : Y × ℝ) : ℂ :=
  (η x.2 : ℂ) * W x

theorem contDiff_normalCutoffWave {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    {W : Y × ℝ → ℂ} (hW : ContDiff ℝ ∞ W) : ContDiff ℝ ∞ (normalCutoffWave η W) :=
  (Complex.ofRealCLM.contDiff.comp (hη.comp contDiff_snd)).mul hW

theorem deriv_realCutoff_mul {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    deriv (fun r => (η r : ℂ) * f r) t = ((deriv η t : ℝ) : ℂ) * f t + (η t : ℂ) * deriv f t := by
  exact (((hη.differentiable (by decide) t).hasDerivAt.ofReal_comp).mul
    (hf.differentiable (by decide) t).hasDerivAt).deriv

theorem deriv_twice_realCutoff_mul {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    deriv (deriv (fun r => (η r : ℂ) * f r)) t =
      ((deriv (deriv η) t : ℝ) : ℂ) * f t + 2 * ((deriv η t : ℝ) : ℂ) * deriv f t +
        (η t : ℂ) * deriv (deriv f) t := by
  have he : deriv (fun r => (η r : ℂ) * f r) =
      fun r => ((deriv η r : ℝ) : ℂ) * f r + (η r : ℂ) * deriv f r :=
    funext (fun r => deriv_realCutoff_mul hη hf r)
  have hdη : ContDiff ℝ ∞ (deriv η) := hη.deriv'
  have hdf : ContDiff ℝ ∞ (deriv f) := hf.deriv'
  have h₁ := (((hdη.differentiable (by decide) t).hasDerivAt.ofReal_comp).mul
    (hf.differentiable (by decide) t).hasDerivAt)
  have h₂ := (((hη.differentiable (by decide) t).hasDerivAt.ofReal_comp).mul
    (hdf.differentiable (by decide) t).hasDerivAt)
  rw [he]
  calc
    _ = _ := (h₁.add h₂).deriv
    _ = _ := by ring

theorem splitNormal_normalCutoffWave {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    {W : Y × ℝ → ℂ} (hW : ContDiff ℝ ∞ W) (y : Y) (t : ℝ) :
    splitNormal (normalCutoffWave η W) y t =
      ((deriv η t : ℝ) : ℂ) * W (y, t) + (η t : ℂ) * splitNormal W y t :=
  deriv_realCutoff_mul hη (hW.comp (contDiff_const.prodMk contDiff_id)) t

theorem splitNormalSecond_normalCutoffWave {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    {W : Y × ℝ → ℂ} (hW : ContDiff ℝ ∞ W) (y : Y) (t : ℝ) :
    splitNormalSecond (normalCutoffWave η W) y t =
      ((deriv (deriv η) t : ℝ) : ℂ) * W (y, t) + 2 * ((deriv η t : ℝ) : ℂ) * splitNormal W y t +
        (η t : ℂ) * splitNormalSecond W y t :=
  deriv_twice_realCutoff_mul hη (hW.comp (contDiff_const.prodMk contDiff_id)) t

theorem splitFirst_normalCutoffWave (η : ℝ → ℝ)
    {W : Y × ℝ → ℂ} (hW : ContDiff ℝ ∞ W) (y : Y) (t : ℝ) (i : Fin n) :
    splitFirst (normalCutoffWave η W) y t i = (η t : ℂ) * splitFirst W y t i := by
  have hs : ContDiff ℝ ∞ (fun z : Y => W (z, t)) := hW.comp (contDiff_id.prodMk contDiff_const)
  unfold splitFirst normalCutoffWave
  dsimp only [Prod.snd]
  rw [fderiv_const_mul (hs.differentiable (by decide) y)]
  rfl

private theorem directional_fderiv_contDiff {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ ∞ f) (v : E) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ f x v) :=
  (hf.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiff_const

theorem splitSecond_normalCutoffWave (η : ℝ → ℝ)
    {W : Y × ℝ → ℂ} (hW : ContDiff ℝ ∞ W) (y : Y) (t : ℝ) (i j : Fin n) :
    splitSecond (normalCutoffWave η W) y t i j = (η t : ℂ) * splitSecond W y t i j := by
  have hs : ContDiff ℝ ∞ (fun z : Y => W (z, t)) := hW.comp (contDiff_id.prodMk contDiff_const)
  have he : (fun z : Y => splitFirst (normalCutoffWave η W) z t j) =
      fun z => (η t : ℂ) * splitFirst W z t j :=
    funext (fun z => splitFirst_normalCutoffWave η hW z t j)
  change fderiv ℝ (fun z => splitFirst (normalCutoffWave η W) z t j) y (e i) = _
  rw [he]
  have hd : ContDiff ℝ ∞ (fun z => splitFirst W z t j) := directional_fderiv_contDiff hs (e j)
  rw [fderiv_const_mul (hd.differentiable (by decide) y)]
  rfl

theorem complexSplitOperator_normalCutoffWave (A : Matrix (Fin n) (Fin n) ℂ) (τ : ℂ) (c : Fin n → ℂ)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    {W : Y × ℝ → ℂ} (hW : ContDiff ℝ ∞ W) (y : Y) (t : ℝ) :
    complexSplitOperator A τ c (normalCutoffWave η W) y t =
      (η t : ℂ) * complexSplitOperator A τ c W y t +
        (-((deriv (deriv η) t : ℝ) : ℂ) + τ / 2 * ((deriv η t : ℝ) : ℂ)) * W (y, t) -
        2 * ((deriv η t : ℝ) : ℂ) * splitNormal W y t := by
  have h₂ : (∑ i, ∑ j, A i j * splitSecond (normalCutoffWave η W) y t i j) =
      (η t : ℂ) * ∑ i, ∑ j, A i j * splitSecond W y t i j := by
    simp only [mul_sum]
    apply sum_congr rfl; intro i hi
    apply sum_congr rfl; intro j hj
    rw [splitSecond_normalCutoffWave η hW]
    ring
  have h₁ : (∑ i, c i * splitFirst (normalCutoffWave η W) y t i) =
      (η t : ℂ) * ∑ i, c i * splitFirst W y t i := by
    rw [mul_sum]
    apply sum_congr rfl; intro i hi
    rw [splitFirst_normalCutoffWave η hW]
    ring
  unfold complexSplitOperator
  rw [splitNormalSecond_normalCutoffWave hη hW, splitNormal_normalCutoffWave hη hW, h₂, h₁]
  ring

end CalderonPatch.BoundaryLayer

open Set Finset
open scoped ContDiff
namespace CalderonPatch.BoundaryLayer
variable {n : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin n)

theorem contDiff_scaledPlaneWave (ξ : Fin n → ℝ) (h : ℝ)
    {V : Y × ℝ → ℂ} (hV : ContDiff ℝ ∞ V) : ContDiff ℝ ∞ (scaledPlaneWave ξ h V) := by
  have hm : ContDiff ℝ ∞ (fun x : Y × ℝ => (x.1, x.2 / h)) :=
    contDiff_fst.prodMk (contDiff_snd.div_const h)
  exact ((tangentialWave_contDiff ξ h).comp contDiff_fst).mul (hV.comp hm)

def scaledCutoffDefect (τ : ℂ) (η : ℝ → ℝ) (h : ℝ)
    (V : Y × ℝ → ℂ) (y : Y) (t : ℝ) : ℂ :=
  (h : ℂ) ^ 2 * (-((deriv (deriv η) t : ℝ) : ℂ) + τ / 2 * ((deriv η t : ℝ) : ℂ)) * V (y, t / h) -
    2 * (h : ℂ) * ((deriv η t : ℝ) : ℂ) * splitNormal V y (t / h)

theorem complexSplitOperator_scaledCutoff (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ i j, A i j = A j i) (τ : ℂ) (c : Fin n → ℂ) (ξ : Fin n → ℝ)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) {h : ℝ} (hh : h ≠ 0)
    {V : Y × ℝ → ℂ} (hV : ContDiff ℝ ∞ V) (y : Y) (t : ℝ) :
    (h : ℂ) ^ 2 * complexSplitOperator A τ c (normalCutoffWave η (scaledPlaneWave ξ h V)) y t =
      tangentialWave ξ h y * ((η t : ℂ) * conjugatedSplitOperator A τ c ξ h V y (t / h) +
        scaledCutoffDefect τ η h V y t) := by
  rw [complexSplitOperator_normalCutoffWave A τ c hη (contDiff_scaledPlaneWave ξ h hV)]
  have hL := complexSplitOperator_scaledPlaneWave A hA τ c ξ hh hV y t
  have hN := splitNormal_scaledPlaneWave ξ h hV y t
  rw [mul_sub, mul_add]
  have hmain : (h : ℂ) ^ 2 * ((η t : ℂ) * complexSplitOperator A τ c (scaledPlaneWave ξ h V) y t) =
      tangentialWave ξ h y * ((η t : ℂ) * conjugatedSplitOperator A τ c ξ h V y (t / h)) := by
    calc
      _ = (η t : ℂ) * ((h : ℂ) ^ 2 * complexSplitOperator A τ c (scaledPlaneWave ξ h V) y t) := by ring
      _ = _ := by rw [hL]; ring
  rw [hmain, hN]
  unfold scaledCutoffDefect scaledPlaneWave
  have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  field_simp
  all_goals ring

end CalderonPatch.BoundaryLayer

open Set Finset
open scoped ContDiff
namespace CalderonPatch.BoundaryLayer
variable {n : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin n)

theorem norm_exp_tail_bound {C c δ t h : ℝ} {v : ℂ}
    (hC : 0 ≤ C) (hc : 0 < c) (hδ : 0 < δ) (hh : 0 < h) (ht : δ ≤ t)
    (hv : ‖v‖ ≤ C * Real.exp (-c * (t / h))) (N : ℕ) :
    ‖v‖ ≤ (C * (N.factorial : ℝ) / (c * δ) ^ N) * h ^ N := by
  have he : Real.exp (-c * (t / h)) ≤ Real.exp (-(c * δ) / h) := by
    apply Real.exp_le_exp.mpr
    have hd := div_le_div_of_nonneg_right ht hh.le
    calc
      -c * (t / h) ≤ -c * (δ / h) := mul_le_mul_of_nonpos_left hd (by linarith)
      _ = _ := by ring
  calc
    _ ≤ C * Real.exp (-(c * δ) / h) := hv.trans (mul_le_mul_of_nonneg_left he hC)
    _ ≤ C * ((N.factorial : ℝ) / (c * δ) ^ N * h ^ N) :=
      mul_le_mul_of_nonneg_left (exp_neg_div_le_mul_pow (mul_pos hc hδ) hh N) hC
    _ = _ := by ring

theorem scaledCutoffDefect_bound {τ : ℂ} {η : ℝ → ℝ} {h B T J : ℝ}
    (hh : 0 ≤ h) (hh1 : h ≤ 1) (hB : 0 ≤ B) (hT : 0 ≤ T) (hJ : 0 ≤ J)
    (hτ : ‖τ‖ ≤ T) (V : Y × ℝ → ℂ) (y : Y) (t : ℝ)
    (hd : |deriv η t| ≤ B) (hdd : |deriv (deriv η) t| ≤ B)
    (hv : ‖V (y, t / h)‖ ≤ J) (hn : ‖splitNormal V y (t / h)‖ ≤ J) :
    ‖scaledCutoffDefect τ η h V y t‖ ≤ (B + T / 2 * B + 2 * B) * J := by
  have hhC : ‖(h : ℂ)‖ ≤ 1 := by simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hh] using hh1
  have hh2 : ‖(h : ℂ) ^ 2‖ ≤ 1 := by simpa only [norm_pow, one_pow] using pow_le_one₀ (n := 2) (norm_nonneg (h : ℂ)) hhC
  have hηd : ‖((deriv η t : ℝ) : ℂ)‖ ≤ B := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hd
  have hηdd : ‖((deriv (deriv η) t : ℝ) : ℂ)‖ ≤ B := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hdd
  have ha : ‖-((deriv (deriv η) t : ℝ) : ℂ) + τ / 2 * ((deriv η t : ℝ) : ℂ)‖ ≤ B + T / 2 * B := by
    apply (norm_add_le _ _).trans
    rw [norm_neg, norm_mul, norm_div, Complex.norm_ofNat]
    gcongr
  unfold scaledCutoffDefect
  calc
    _ ≤ ‖(h : ℂ) ^ 2 * (-((deriv (deriv η) t : ℝ) : ℂ) + τ / 2 * ((deriv η t : ℝ) : ℂ)) * V (y, t / h)‖ +
      ‖2 * (h : ℂ) * ((deriv η t : ℝ) : ℂ) * splitNormal V y (t / h)‖ := norm_sub_le _ _
    _ ≤ 1 * (B + T / 2 * B) * J + (2 * 1 * B) * J := by
      simp only [norm_mul, Complex.norm_ofNat]
      apply add_le_add
      · exact mul_le_mul (mul_le_mul hh2 ha (norm_nonneg _) (by positivity)) hv (norm_nonneg _) (by positivity)
      · gcongr
    _ = _ := by ring

namespace BoundaryLayerCoefficients

theorem exists_cutoff_defect_bound {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) {K : Set Y} (hK : IsCompact K) (hKU : K ⊆ U)
    (a : Y → ℂ) (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0)
    (η : ContDiffBump (0 : ℝ)) {T : ℝ} (hT : 0 ≤ T) (M N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, j ≤ M → ∀ y ∈ K, ∀ t : ℝ, 0 ≤ t →
      ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ τ : ℂ, ‖τ‖ ≤ T →
      ‖scaledCutoffDefect τ η h (B.profile a j) y t‖ ≤ C * h ^ N := by
  obtain ⟨c, J, hc, hJ, hb⟩ := B.exists_uniform_actual_layerJet_moment_exp_bound hU hK hKU a ha ha0 M 0
  obtain ⟨D, hD, hDb⟩ := exists_cutoff_two_jet_bound η
  let Q : ℝ := J * (N.factorial : ℝ) / (c * η.rIn) ^ N
  have hQ : 0 ≤ Q := div_nonneg (mul_nonneg hJ (Nat.cast_nonneg _)) (pow_nonneg (mul_pos hc η.rIn_pos).le N)
  let W : ℝ := D + T / 2 * D + 2 * D
  have hW : 0 ≤ W := by dsimp [W]; positivity
  refine ⟨W * Q, mul_nonneg hW hQ, ?_⟩
  intro j hj y hy t ht h hh hh1 τ hτ
  by_cases hzero : deriv η t = 0 ∧ deriv (deriv η) t = 0
  · simp only [scaledCutoffDefect, hzero.1, hzero.2, Complex.ofReal_zero, neg_zero, mul_zero, zero_add, add_zero,
      zero_mul, sub_zero, norm_zero]
    positivity
  · have haway : η.rIn ≤ t := cutoff_derivative_physical_distance η ht (by tauto)
    obtain ⟨hv, hn, hd, hdd⟩ := hb j hj y hy (t / h) (div_nonneg ht hh.le)
    simp only [pow_zero, one_mul] at hv hn
    have hv' := norm_exp_tail_bound hJ hc η.rIn_pos hh haway hv N
    have hn' := norm_exp_tail_bound hJ hc η.rIn_pos hh haway hn N
    have he := scaledCutoffDefect_bound hh.le hh1 hD hT (mul_nonneg hQ (pow_nonneg hh.le N))
      hτ (B.profile a j) y t (hDb t).2.1 (hDb t).2.2 hv' hn'
    exact he.trans_eq (by dsimp [W]; ring)

end BoundaryLayerCoefficients
end CalderonPatch.BoundaryLayer

end

section

public section

noncomputable section

open Set
namespace CalderonPatch.BoundaryLayer

/-- The three uniform Taylor remainder estimates of a signed scalar operator. -/
@[expose] def LayerCoefficientTaylorError {n : ℕ}
    {ξ : Fin n → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (A : EuclideanSpace ℝ (Fin n) × ℝ → Matrix (Fin n) (Fin n) ℝ)
    (τ : EuclideanSpace ℝ (Fin n) × ℝ → ℂ)
    (c : EuclideanSpace ℝ (Fin n) × ℝ → Fin n → ℂ)
    (B : BoundaryLayerCoefficients ξ U) (K : Set (EuclideanSpace ℝ (Fin n)))
    (r : ℝ) (N : ℕ) (C : ℝ) : Prop :=
  ∀ z, z.1 ∈ K → z.2 ∈ Icc 0 r →
    (∀ i j, ‖(A z i j : ℂ) - B.matrixTaylor N z.1 z.2 i j‖ ≤ C * z.2 ^ (N + 1)) ∧
    ‖τ z - B.normalTaylor N z.1 z.2‖ ≤ C * z.2 ^ (N + 1) ∧
    (∀ i, ‖c z i - B.tangentTaylor N z.1 z.2 i‖ ≤ C * z.2 ^ (N + 1))

end CalderonPatch.BoundaryLayer

open Set
open scoped ContDiff
namespace CalderonPatch.BoundaryLayer
variable {n : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin n)
local notation "H" => Y × ℝ

theorem coefficient_jet_product_bound {C J t h s : ℝ} {a v : ℂ} (p : ℕ)
    (hC : 0 ≤ C) (hh : 0 ≤ h) (ht : t = h * s)
    (ha : ‖a‖ ≤ C * t ^ p) (hv : s ^ p * ‖v‖ ≤ J) :
    ‖a‖ * ‖v‖ ≤ C * J * h ^ p := by
  calc
    _ ≤ (C * t ^ p) * ‖v‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg _)
    _ = C * h ^ p * (s ^ p * ‖v‖) := by rw [ht, mul_pow]; ring
    _ ≤ C * h ^ p * J := mul_le_mul_of_nonneg_left hv (mul_nonneg hC (pow_nonneg hh _))
    _ = _ := by ring

namespace BoundaryLayerCoefficients

theorem exists_taylor_operator_error_bound 
    (A₀ : H → Matrix (Fin n) (Fin n) ℝ) (τ₀ : H → ℂ)
    (c₀ : H → Fin n → ℂ) {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) {K : Set Y} (hK : IsCompact K) (hKU : K ⊆ U)
    (a : Y → ℂ) (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0)
    (M : ℕ) {r CT : ℝ} (hCT : 0 ≤ CT) (he : LayerCoefficientTaylorError A₀ τ₀ c₀ B K r M CT) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, j ≤ M → ∀ z : H,
      z.1 ∈ K → z.2 ∈ Icc (0 : ℝ) r →
      ∀ h : ℝ, 0 < h → h ≤ 1 →
      ‖conjugatedSplitOperator (Matrix.of (fun i l => (A₀ z i l : ℂ))) (τ₀ z)
          (fun i => c₀ z i) ξ h (B.profile a j)
          z.1 (z.2 / h) -
        conjugatedSplitOperator (B.matrixTaylor M z.1 z.2)
          (B.normalTaylor M z.1 z.2)
          (B.tangentTaylor M z.1 z.2) ξ h (B.profile a j)
          z.1 (z.2 / h)‖ ≤ C * h ^ (M + 1) := by
  obtain ⟨c, J, hc, hJ, hb⟩ := B.exists_uniform_actual_layerJet_moment_exp_bound hU hK hKU a ha ha0 M (M + 1)
  refine ⟨CT * J * scalarFrequencyWeight ξ, mul_nonneg (mul_nonneg hCT hJ) (scalarFrequencyWeight_nonneg ξ), ?_⟩
  intro j hj z hz ht h hh hh1
  let y := z.1
  let t := z.2
  let s := t / h
  have hs : 0 ≤ s := div_nonneg ht.1 hh.le
  have hts : t = h * s := by dsimp [s]; field_simp
  obtain ⟨hv, hn, hd, hdd⟩ := hb j hj y hz s hs
  have hexp : J * Real.exp (-c * s) ≤ J := by
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith)) hJ).trans_eq (mul_one _)
  have hv' := hv.trans hexp
  have hn' := hn.trans hexp
  have hd' := fun i => (hd i).trans hexp
  have hdd' := fun i l => (hdd i l).trans hexp
  obtain ⟨hA, hτ, hc'⟩ := he z hz ht
  rw [conjugatedSplitOperator_sub]
  have hp {u v : ℂ} (hu : ‖u‖ ≤ CT * t ^ (M + 1)) (hv : s ^ (M + 1) * ‖v‖ ≤ J) :
      ‖u‖ * ‖v‖ ≤ CT * J * h ^ (M + 1) :=
    coefficient_jet_product_bound (M + 1) hCT hh.le hts hu hv
  let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of (fun i l => (A₀ z i l : ℂ))
  have hbound := scalarCoefficientDifference_product_bound
    (A - B.matrixTaylor M y t)
    (τ₀ z - B.normalTaylor M y t)
    ((fun i => c₀ z i) - B.tangentTaylor M y t)
    ξ hh.le hh1 (by positivity : 0 ≤ CT * J * h ^ (M + 1)) (B.profile a j) y s
    (fun i l => hp (hA i l) hv') (hp hτ hn')
    (fun i l => hp (hA i l) (hd' l)) (fun i => hp (hc' i) hv')
    (fun i l => hp (hA i l) (hdd' i l)) (fun i => hp (hc' i) (hd' i))
  exact hbound.trans_eq (by ring)

end BoundaryLayerCoefficients
end CalderonPatch.BoundaryLayer

open Set Finset
open scoped ContDiff
namespace CalderonPatch.BoundaryLayer.BoundaryLayerCoefficients
variable {n : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin n)
local notation "H" => Y × ℝ

theorem exists_uncut_scalar_residual_bound 
    (A₀ : H → Matrix (Fin n) (Fin n) ℝ) (τ₀ : H → ℂ)
    (c₀ : H → Fin n → ℂ) {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) {K : Set Y} (hK : IsCompact K) (hKU : K ⊆ U)
    (a : Y → ℂ) (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0)
    (M : ℕ) {r CT : ℝ} (hCT : 0 ≤ CT) (he : LayerCoefficientTaylorError A₀ τ₀ c₀ B K r M CT) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : H,
      z.1 ∈ K → z.2 ∈ Icc (0 : ℝ) r →
      ∀ h : ℝ, 0 < h → h ≤ 1 →
      ‖∑ j ∈ Finset.range (M + 1), (h ^ j : ℂ) *
        conjugatedSplitOperator (Matrix.of (fun i l => (A₀ z i l : ℂ))) (τ₀ z)
          (fun i => c₀ z i) ξ h (B.profile a j)
          z.1 (z.2 / h)‖ ≤ C * h ^ (M + 1) := by
  obtain ⟨C₀, hC₀, hb₀⟩ := B.finiteResidualProfile_bound hU hK hKU a ha ha0 M
  obtain ⟨C₁, hC₁, hb₁⟩ := B.exists_taylor_operator_error_bound A₀ τ₀ c₀ hU hK hKU a ha ha0 M hCT he
  refine ⟨C₀ + (M + 1 : ℕ) * C₁, by positivity, ?_⟩
  intro z hz ht h hh hh1
  let y := z.1
  let t := z.2
  let s := t / h
  let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of (fun i l => (A₀ z i l : ℂ))
  let T (j : ℕ) := conjugatedSplitOperator (B.matrixTaylor M y t) (B.normalTaylor M y t)
    (B.tangentTaylor M y t) ξ h (B.profile a j) y s
  let V (j : ℕ) := conjugatedSplitOperator A (τ₀ z)
    (fun i => c₀ z i) ξ h (B.profile a j) y s
  have hts : h * s = t := by dsimp [s]; field_simp
  have heq : (∑ j ∈ Finset.range (M + 1), (h ^ j : ℂ) * V j) =
      B.finiteResidualProfile a M h (y, s) + ∑ j ∈ Finset.range (M + 1), (h ^ j : ℂ) * (V j - T j) := by
    rw [B.finiteResidualProfile_eq_TaylorOperator_sum hU hK.isClosed a ha ha0 M (hKU hz) h s, hts, ← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    change (h ^ j : ℂ) * V j = (h ^ j : ℂ) * T j + (h ^ j : ℂ) * (V j - T j)
    ring
  have heach (j : ℕ) (hj : j ∈ Finset.range (M + 1)) :
      ‖(h ^ j : ℂ) * (V j - T j)‖ ≤ C₁ * h ^ (M + 1) := by
    have hp : ‖(h ^ j : ℂ)‖ ≤ 1 := by
      simpa only [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh] using
        pow_le_one₀ (n := j) hh.le hh1
    have hjM : j ≤ M := by have hj' := Finset.mem_range.mp hj; omega
    calc
      _ ≤ 1 * (C₁ * h ^ (M + 1)) := by
        rw [norm_mul]
        exact mul_le_mul hp (hb₁ j hjM z hz ht h hh hh1) (norm_nonneg _) (by positivity)
      _ = _ := one_mul _
  change ‖∑ j ∈ Finset.range (M + 1), (h ^ j : ℂ) * V j‖ ≤ _
  rw [heq]
  calc
    _ ≤ ‖B.finiteResidualProfile a M h (y, s)‖ + ‖∑ j ∈ Finset.range (M + 1), (h ^ j : ℂ) * (V j - T j)‖ := norm_add_le _ _
    _ ≤ C₀ * h ^ (M + 1) + ∑ j ∈ Finset.range (M + 1), C₁ * h ^ (M + 1) := by
      apply add_le_add (hb₀ y hz h hh hh1 s (div_nonneg ht.1 hh.le))
      exact (norm_sum_le _ _).trans (sum_le_sum heach)
    _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]; ring

end CalderonPatch.BoundaryLayer.BoundaryLayerCoefficients

open Set Finset
open scoped ContDiff
namespace CalderonPatch.BoundaryLayer.BoundaryLayerCoefficients
variable {n : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin n)
local notation "H" => Y × ℝ

theorem exists_cutoff_scalar_residual_bound 
    (A₀ : H → Matrix (Fin n) (Fin n) ℝ) (τ₀ : H → ℂ)
    (c₀ : H → Fin n → ℂ) {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) {K : Set Y} (hK : IsCompact K) (hKU : K ⊆ U)
    (a : Y → ℂ) (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0)
    (η : ContDiffBump (0 : ℝ)) (M : ℕ) {CT T : ℝ} (hCT : 0 ≤ CT) (hT : 0 ≤ T)
    (he : LayerCoefficientTaylorError A₀ τ₀ c₀ B K η.rOut M CT)
    (hS : ∀ z : H, z.1 ∈ K →
      z.2 ∈ Icc (0 : ℝ) η.rOut → ∀ i l, A₀ z i l = A₀ z l i)
    (hτ : ∀ z : H, z.1 ∈ K →
      z.2 ∈ Icc (0 : ℝ) η.rOut → ‖τ₀ z‖ ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : H,
      z.1 ∈ K → z.2 ∈ Icc (0 : ℝ) η.rOut →
      ∀ h : ℝ, 0 < h → h ≤ 1 →
      ‖∑ j ∈ Finset.range (M + 1), (h ^ j : ℂ) * ((h : ℂ) ^ 2 *
        complexSplitOperator (Matrix.of (fun i l => (A₀ z i l : ℂ))) (τ₀ z)
          (fun i => c₀ z i)
          (normalCutoffWave η (scaledPlaneWave ξ h (B.profile a j)))
          z.1 z.2)‖ ≤ C * h ^ (M + 1) := by
  obtain ⟨C₀, hC₀, hb₀⟩ := B.exists_uncut_scalar_residual_bound A₀ τ₀ c₀ hU hK hKU a ha ha0 M hCT he
  obtain ⟨C₁, hC₁, hb₁⟩ := B.exists_cutoff_defect_bound hU hK hKU a ha ha0 η hT M (M + 1)
  refine ⟨C₀ + (M + 1 : ℕ) * C₁, by positivity, ?_⟩
  intro z hz ht h hh hh1
  let y := z.1
  let t := z.2
  let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of (fun i l => (A₀ z i l : ℂ))
  let c : Fin n → ℂ := fun i => c₀ z i
  let V (j : ℕ) := conjugatedSplitOperator A (τ₀ z) c ξ h (B.profile a j) y (t / h)
  let E (j : ℕ) := scaledCutoffDefect (τ₀ z) η h (B.profile a j) y t
  have hsymm : ∀ i l, A i l = A l i := by
    intro i l
    exact congrArg Complex.ofReal (hS z hz ht i l)
  have heq : (∑ j ∈ Finset.range (M + 1), (h ^ j : ℂ) * ((h : ℂ) ^ 2 *
      complexSplitOperator A (τ₀ z) c (normalCutoffWave η (scaledPlaneWave ξ h (B.profile a j))) y t)) =
      tangentialWave ξ h y * ((η t : ℂ) * (∑ j ∈ Finset.range (M + 1), (h ^ j : ℂ) * V j) +
        ∑ j ∈ Finset.range (M + 1), (h ^ j : ℂ) * E j) := by
    simp only [mul_add, mul_sum, sum_add_distrib]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [complexSplitOperator_scaledCutoff A hsymm (τ₀ z) c ξ η.contDiff hh.ne'
      (B.profile_contDiff hU hK.isClosed hKU a ha ha0 j)]
    change _ = tangentialWave ξ h y * ((η t : ℂ) * ((h ^ j : ℂ) * V j)) +
      tangentialWave ξ h y * ((h ^ j : ℂ) * E j)
    ring
  have heach (j : ℕ) (hj : j ∈ Finset.range (M + 1)) : ‖(h ^ j : ℂ) * E j‖ ≤ C₁ * h ^ (M + 1) := by
    have hjM : j ≤ M := by have hhj := Finset.mem_range.mp hj; omega
    have hp : ‖(h ^ j : ℂ)‖ ≤ 1 := by
      simpa only [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh] using pow_le_one₀ (n := j) hh.le hh1
    have hτ' : ‖τ₀ z‖ ≤ T := hτ z hz ht
    rw [norm_mul]
    exact (mul_le_mul hp (hb₁ j hjM y hz t ht.1 h hh hh1 (τ₀ z) hτ')
      (norm_nonneg _) (by positivity)).trans_eq (one_mul _)
  change ‖∑ j ∈ Finset.range (M + 1), (h ^ j : ℂ) * ((h : ℂ) ^ 2 *
    complexSplitOperator A (τ₀ z) c (normalCutoffWave η (scaledPlaneWave ξ h (B.profile a j))) y t)‖ ≤ _
  rw [heq, norm_mul, norm_tangentialWave, one_mul]
  calc
    _ ≤ ‖(η t : ℂ) * (∑ j ∈ Finset.range (M + 1), (h ^ j : ℂ) * V j)‖ +
      ‖∑ j ∈ Finset.range (M + 1), (h ^ j : ℂ) * E j‖ := norm_add_le _ _
    _ ≤ C₀ * h ^ (M + 1) + ∑ j ∈ Finset.range (M + 1), C₁ * h ^ (M + 1) := by
      apply add_le_add
      · rw [norm_mul]
        have hη : ‖(η t : ℂ)‖ ≤ 1 := by simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg η.nonneg] using η.le_one
        exact (mul_le_mul hη (hb₀ z hz ht h hh hh1) (norm_nonneg _) (by positivity)).trans_eq (one_mul _)
      · exact (norm_sum_le _ _).trans (sum_le_sum heach)
    _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]; ring

end CalderonPatch.BoundaryLayer.BoundaryLayerCoefficients

end

section

public section

noncomputable section

open Set Finset
open scoped ContDiff

namespace CalderonPatch.BoundaryLayer

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The normal derivatives of a smooth function on an open signed collar
are the ambient iterated derivatives on the repeated vertical vector. -/
theorem iteratedDeriv_slice_eq_iteratedFDeriv {O : Set (E × ℝ)} (hO : IsOpen O)
    {G : E × ℝ → F} (hG : ContDiffOn ℝ ∞ G O)
    {y : E} {t : ℝ} (hx : (y,t) ∈ O) (j : ℕ) :
    iteratedDeriv j (fun s : ℝ => G (y,s)) t =
      iteratedFDeriv ℝ j G (y,t) (fun _ => ((0 : E), (1 : ℝ))) := by
  let L := ContinuousLinearMap.inr ℝ E ℝ
  let a : E × ℝ := (y,0)
  let U := (fun z : E × ℝ => a + z) ⁻¹' O
  let g := fun z : E × ℝ => G (a + z)
  have ha (s : ℝ) : a + L s = (y,s) := by simp [a,L]
  have hU : IsOpen U := hO.preimage (continuous_const.add continuous_id)
  have hUL : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
  have hg : ContDiffOn ℝ ∞ g U :=
    hG.comp (contDiff_const.add contDiff_id).contDiffOn (mapsTo_preimage _ _)
  have hLt : L t ∈ U := by simpa only [U, Set.mem_preimage, ha] using hx
  have hh := L.iteratedFDerivWithin_comp_right hg hU.uniqueDiffOn hUL.uniqueDiffOn hLt
    (by simp : (j : ℕ∞ω) ≤ ∞)
  have hcomp : g ∘ L = fun s : ℝ => G (y,s) := by
    funext s
    exact congrArg G (ha s)
  have hgAt : ContDiffAt ℝ j g (L t) :=
    (hg.of_le (by simp)).contDiffAt (hU.mem_nhds hLt)
  have hcompAt : ContDiffAt ℝ j (g ∘ L) t := hgAt.comp t L.contDiff.contDiffAt
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hUL.uniqueDiffOn hcompAt hLt,
    iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn hgAt hLt, hcomp] at hh
  rw [iteratedDeriv_eq_iteratedFDeriv, hh]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change iteratedFDeriv ℝ j (fun z => G (a + z)) (L t) (fun _ => L 1) = _
  rw [iteratedFDeriv_comp_add_left, ha]
  rfl

/-- Evaluation of each repeated ambient directional derivative is
smooth wherever the coefficients are smooth. -/
theorem contDiffOn_iteratedFDeriv_repeat {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {O : Set A} (hO : IsOpen O) {G : A → F} (hG : ContDiffOn ℝ ∞ G O) (v : A) (j : ℕ) :
    ContDiffOn ℝ ∞ (fun x => iteratedFDeriv ℝ j G x (fun _ => v)) O := by
  induction j with
  | zero => simpa only [iteratedFDeriv_zero_apply] using hG
  | succ j ih =>
    have hd := (ih.fderiv_of_isOpen hO (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))).clm_apply
      (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : A => v) O)
    apply hd.congr
    intro x hx
    have hj : DifferentiableAt ℝ (iteratedFDeriv ℝ j G) x :=
      (hG.contDiffAt (hO.mem_nhds hx)).differentiableAt_iteratedFDeriv (by exact_mod_cast (show (j : ℕ∞) < ⊤ by simp))
    exact hj.iteratedFDeriv_succ_apply_left'

/-- The normal Taylor coefficients are smooth functions of the face
coordinates. -/
theorem contDiffOn_normalTaylorCoeff {O : Set (E × ℝ)} (hO : IsOpen O)
    {G : E × ℝ → F} (hG : ContDiffOn ℝ ∞ G O) {U : Set E}
    (hU : MapsTo (fun y : E => (y, (0 : ℝ))) U O) (j : ℕ) :
    ContDiffOn ℝ ∞ (fun y => iteratedDeriv j (fun t : ℝ => G (y,t)) 0) U := by
  have H := contDiffOn_iteratedFDeriv_repeat hO hG ((0 : E), (1 : ℝ)) j
  refine (H.comp (contDiff_id.prodMk contDiff_const).contDiffOn hU).congr ?_
  exact fun y hy => iteratedDeriv_slice_eq_iteratedFDeriv hO hG (hU hy) j

/-- Taylor expansion in the normal coordinate, with a uniform
power remainder on a compact finite collar. -/
theorem exists_uniform_normal_taylor_bound
    {O : Set (E × ℝ)} (hO : IsOpen O) {G : E × ℝ → F} (hG : ContDiffOn ℝ ∞ G O)
    {K : Set E} (hK : IsCompact K) {r : ℝ} (hr : 0 < r)
    (hrect : K ×ˢ Icc (0 : ℝ) r ⊆ O) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ∀ t ∈ Icc (0 : ℝ) r,
      ‖G (y,t) - ∑ j ∈ range (N + 1),
        (t ^ j / (j.factorial : ℝ)) • iteratedDeriv j (fun s : ℝ => G (y,s)) 0‖ ≤
        C * t ^ (N + 1) := by
  let J (x : E × ℝ) := iteratedFDeriv ℝ (N + 1) G x (fun _ => ((0 : E), (1 : ℝ)))
  have hEq : EqOn (iteratedFDerivWithin ℝ (N + 1) G O) (iteratedFDeriv ℝ (N + 1) G) O :=
    fun x hx => iteratedFDerivWithin_eq_iteratedFDeriv hO.uniqueDiffOn
      ((hG.of_le (by simp)).contDiffAt (hO.mem_nhds hx)) hx
  have hDerivative : ContinuousOn (iteratedFDeriv ℝ (N + 1) G) O :=
    (hG.continuousOn_iteratedFDerivWithin (by simp) hO.uniqueDiffOn).congr
      (fun x hx => (hEq hx).symm)
  have heval : Continuous (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin (N + 1) => E × ℝ) F =>
      L (fun _ => ((0 : E), (1 : ℝ)))) := by fun_prop
  have hjet : ContinuousOn J O := heval.comp_continuousOn hDerivative
  obtain ⟨M,hM⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn (hjet.mono hrect)
  let B : ℝ := max 0 M
  have hB : 0 ≤ B := le_max_left _ _
  have hfac : 0 < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  refine ⟨B / (N.factorial : ℝ), div_nonneg hB hfac.le, ?_⟩
  intro y hy t ht
  have hsmooth : ∀ s ∈ Icc (0 : ℝ) r, ContDiffAt ℝ ∞ (fun a : ℝ => G (y,a)) s := by
    intro s hs
    exact (hG.contDiffAt (hO.mem_nhds (hrect ⟨hy, hs⟩))).comp s
      (contDiffAt_const.prodMk contDiffAt_id)
  have h0 : (0 : ℝ) ∈ Icc 0 r := ⟨le_rfl,hr.le⟩
  have huni : UniqueDiffOn ℝ (Icc (0 : ℝ) r) := uniqueDiffOn_Icc hr
  have hbound : ∀ s ∈ Icc (0 : ℝ) r,
      ‖iteratedDerivWithin (N + 1) (fun a : ℝ => G (y,a)) (Icc (0 : ℝ) r) s‖ ≤ B := by
    intro s hs
    rw [iteratedDerivWithin_eq_iteratedDeriv huni ((hsmooth s hs).of_le (by simp)) hs,
      iteratedDeriv_slice_eq_iteratedFDeriv hO hG (hrect ⟨hy,hs⟩)]
    exact (hM (y,s) ⟨hy,hs⟩).trans (le_max_right _ _)
  have hp : taylorWithinEval (fun a : ℝ => G (y,a)) N (Icc (0 : ℝ) r) 0 t =
      ∑ j ∈ range (N + 1), (t ^ j / (j.factorial : ℝ)) • iteratedDeriv j (fun s : ℝ => G (y,s)) 0 := by
    rw [taylor_within_apply]
    apply sum_congr rfl
    intro j hj
    rw [iteratedDerivWithin_eq_iteratedDeriv huni ((hsmooth 0 h0).of_le (by simp)) h0]
    simp only [sub_zero, div_eq_mul_inv, mul_comm]
  have hb := taylor_mean_remainder_bound (fun s hs => ((hsmooth s hs).of_le (by simp)).contDiffWithinAt) ht hbound
  rw [hp] at hb
  simpa only [sub_zero, div_mul_eq_mul_div] using hb

end CalderonPatch.BoundaryLayer

end

public section
noncomputable section
open Set Finset
open scoped ContDiff
namespace CalderonPatch.BoundaryLayer.BoundaryLayerCoefficients

variable {n : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin n)

/-- The unexpanded zeroth-order term in a finite layer decays in the
stretched normal coordinate. This suffices for the principal measurement. -/
theorem exists_cutoff_zeroth_order_bound
    {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) {K : Set Y} (hK : IsCompact K) (hKU : K ⊆ U)
    (a : Y → ℂ) (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0)
    (η : ContDiffBump (0 : ℝ)) (M : ℕ) (q : Y × ℝ → ℂ) {Q : ℝ} (hQ : 0 ≤ Q)
    (hq : ∀ y ∈ K, ∀ t ∈ Icc (0 : ℝ) η.rOut, ‖q (y, t)‖ ≤ Q) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ y ∈ K, ∀ t ∈ Icc (0 : ℝ) η.rOut, ∀ h : ℝ, 0 < h → h ≤ 1 →
        ‖q (y, t) * ∑ j ∈ range (M + 1), (h ^ j : ℂ) *
          normalCutoffWave η (scaledPlaneWave ξ h (B.profile a j)) (y, t)‖ ≤
          C * Real.exp (-c * (t / h)) := by
  obtain ⟨c, C, hc, hC, hb⟩ :=
    B.exists_uniform_actual_layerJet_moment_exp_bound hU hK hKU a ha ha0 M 0
  refine ⟨c, Q * ((M + 1 : ℕ) * C), hc, by positivity, ?_⟩
  intro y hy t ht h hh hh₁
  have hη : ‖(η t : ℂ)‖ ≤ 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg η.nonneg] using η.le_one
  have hw (j : ℕ) (hj : j ∈ range (M + 1)) :
      ‖(h ^ j : ℂ) * normalCutoffWave η (scaledPlaneWave ξ h (B.profile a j)) (y, t)‖ ≤
        C * Real.exp (-c * (t / h)) := by
    rw [norm_mul, normalCutoffWave, scaledPlaneWave, norm_mul, norm_mul,
      norm_tangentialWave, one_mul]
    have hhj : ‖(h ^ j : ℂ)‖ ≤ 1 := by
      simpa only [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hh.le] using
        pow_le_one₀ (n := j) hh.le hh₁
    have hp := (hb j (by simpa [Finset.mem_range] using hj) y hy (t / h)
      (div_nonneg ht.1 hh.le)).1
    apply mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hhj |>.trans
    apply (mul_le_of_le_one_left (norm_nonneg _) hη).trans
    simpa only [pow_zero, one_mul] using hp
  rw [norm_mul]
  calc
    _ ≤ Q * ∑ j ∈ range (M + 1), (C * Real.exp (-c * (t / h))) :=
      mul_le_mul (hq y hy t ht) ((norm_sum_le _ _).trans (sum_le_sum hw))
        (norm_nonneg _) hQ
    _ = _ := by simp [mul_assoc]

end CalderonPatch.BoundaryLayer.BoundaryLayerCoefficients

public section
noncomputable section
open scoped ContDiff
namespace CalderonPatch.BoundaryLayer

variable {n : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin n)

@[expose] def stretchedProfileNormal (η : ℝ → ℝ) (V : Y × ℝ → ℂ) (y : Y) (s h : ℝ) : ℂ :=
  (h : ℂ) * ((deriv η (h * s) : ℝ) : ℂ) * V (y, s) + (η (h * s) : ℂ) * splitNormal V y s

@[expose] def stretchedProfileTangent (η : ℝ → ℝ) (ξ : Fin n → ℝ) (V : Y × ℝ → ℂ)
    (y : Y) (s : ℝ) (i : Fin n) (h : ℝ) : ℂ :=
  (η (h * s) : ℂ) * (Complex.I * (ξ i : ℂ) * V (y, s) + (h : ℂ) * splitFirst V y s i)

/-- The semiclassically scaled normal derivative admits a continuous
expression even at zero reciprocal frequency after removing the phase. -/
theorem continuous_stretchedProfileNormal {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    (V : Y × ℝ → ℂ) (y : Y) (s : ℝ) :
    Continuous (stretchedProfileNormal η V y s) := by
  unfold stretchedProfileNormal
  have h1 := hη.continuous
  have h2 : Continuous (deriv η) := (show ContDiff ℝ ∞ (deriv η) from hη.deriv').continuous
  fun_prop

theorem continuous_stretchedProfileTangent {η : ℝ → ℝ} (hη : Continuous η)
    (ξ : Fin n → ℝ) (V : Y × ℝ → ℂ) (y : Y) (s : ℝ) (i : Fin n) :
    Continuous (stretchedProfileTangent η ξ V y s i) := by
  unfold stretchedProfileTangent
  fun_prop

theorem stretchedProfileNormal_read {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    (ξ : Fin n → ℝ) {V : Y × ℝ → ℂ} (hV : ContDiff ℝ ∞ V)
    (y : Y) (s : ℝ) {h : ℝ} (hh : h ≠ 0) :
    (h : ℂ) * splitNormal (normalCutoffWave η (scaledPlaneWave ξ h V)) y (h * s) =
      tangentialWave ξ h y * stretchedProfileNormal η V y s h := by
  rw [splitNormal_normalCutoffWave hη (contDiff_scaledPlaneWave ξ h hV),
    splitNormal_scaledPlaneWave ξ h hV]
  simp only [scaledPlaneWave, mul_div_cancel_left₀ _ hh, stretchedProfileNormal]
  field_simp [Complex.ofReal_ne_zero.mpr hh] <;> ring

theorem stretchedProfileTangent_read (η : ℝ → ℝ)
    (ξ : Fin n → ℝ) {V : Y × ℝ → ℂ} (hV : ContDiff ℝ ∞ V)
    (y : Y) (s : ℝ) (i : Fin n) {h : ℝ} (hh : h ≠ 0) :
    (h : ℂ) * splitFirst (normalCutoffWave η (scaledPlaneWave ξ h V)) y (h * s) i =
      tangentialWave ξ h y * stretchedProfileTangent η ξ V y s i h := by
  rw [splitFirst_normalCutoffWave η (contDiff_scaledPlaneWave ξ h hV),
    splitFirst_scaledPlaneWave ξ h hV, phaseRate, tangentialPhaseRead_basis]
  simp only [mul_div_cancel_left₀ _ hh, Complex.ofReal_div, stretchedProfileTangent]
  field_simp [Complex.ofReal_ne_zero.mpr hh] <;> ring

end CalderonPatch.BoundaryLayer

public section
noncomputable section
open Set MeasureTheory Filter TauCeti
open scoped ContDiff
namespace LocalCalderon.GlobalN1

/-- The integral of a directional derivative on the half-space vanishes for a
smooth compactly supported product with zero boundary value. -/
theorem integral_fderiv_halfSpace_eq_zero {n : ℕ} [NeZero n] {f : E n → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (w : E n) (hface : w 0 = 0 ∨ ∀ y : E n, y 0 = 0 → f y = 0) :
    (∫ y in G9.up, fderiv ℝ f y w) = 0 := by
  have hconst : ContDiffOn ℝ 1 (1 : E n → ℝ) (G9.upO n : Set (E n)) := contDiffOn_const
  have hw := (hconst.hasWeakFDerivOn_fderiv (μ := volume)).hasWeakLineDerivOn w
  have he : (fun x : E n => fderiv ℝ (1 : E n → ℝ) x w) = 0 := by
    funext x
    simp [Pi.one_def]
  rw [he] at hw
  have hreal {χ : E n → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
      (hz : w 0 = 0 ∨ ∀ y : E n, y 0 = 0 → χ y = 0) :
      (∫ y in G9.up, fderiv ℝ χ y w) = 0 := by
    have hi := G9.ibp_up hw ((locallyIntegrable_const (1 : ℝ)).indicator G9.isOpen_up.measurableSet)
      ((locallyIntegrable_const (0 : ℝ)).indicator G9.isOpen_up.measurableSet) hχ hχc hz
    have hi' : (fun y : E n => lineDeriv ℝ χ y w • G9.up.indicator (1 : E n → ℝ) y) =
        G9.up.indicator (fun y => fderiv ℝ χ y w) := by
      funext y
      rw [((hχ.differentiable (by simp)) y).lineDeriv_eq_fderiv]
      by_cases hy : y ∈ G9.up
      · simp [hy, smul_eq_mul]
      · simp [hy]
    rw [hi', integral_indicator G9.isOpen_up.measurableSet] at hi
    simpa using hi
  have hi : Integrable (fun y : E n => fderiv ℝ f y w) (volume.restrict G9.up) :=
    ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ w)
  have hproj (L : ℂ →L[ℝ] ℝ) :
      L (∫ y in G9.up, fderiv ℝ f y w) = 0 := by
    rw [← L.integral_comp_comm hi]
    have hLc : HasCompactSupport (L ∘ f) := hc.mono'
      (fun y hy => subset_tsupport f (fun h => hy (by simp [Function.comp_apply, h])))
    have hh := hreal (L.contDiff.comp hf) hLc (hface.imp_right fun h y hy => by simp [h y hy])
    refine Eq.trans ?_ hh
    apply setIntegral_congr_fun G9.isOpen_up.measurableSet
    intro y _
    exact (congrArg (fun D => D w)
      ((L.hasFDerivAt.comp y ((hf.differentiable (by simp)) y).hasFDerivAt).fderiv)).symm
  exact Complex.ext (hproj Complex.reCLM) (hproj Complex.imCLM)

/-- Complex unconjugated integration by parts for a compactly supported
coefficient and a smooth test function with zero boundary trace. -/
theorem integral_halfSpace_mul_partialD {n : ℕ} [NeZero n]
    {f v : E n → ℂ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hv : ContDiff ℝ ∞ v) (hface : ∀ y : E n, y 0 = 0 → v y = 0) (i : Fin n) :
    (∫ y in G9.up, f y * partialD i v y) = -(∫ y in G9.up, partialD i f y * v y) := by
  have h := integral_fderiv_halfSpace_eq_zero (hf.mul hv) hfc.mul_right (axis i)
    (Or.inr fun y hy => by change f y * v y = 0; rw [hface y hy, mul_zero])
  have hder (y : E n) :
      fderiv ℝ (f * v) y (axis i) = partialD i f y * v y + f y * partialD i v y := by
    rw [fderiv_mul (hf.differentiable (by simp) y) (hv.differentiable (by simp) y)]
    simp [partialD, mul_comm, add_comm]
  have hI₁ : Integrable (fun y => partialD i f y * v y) (volume.restrict G9.up) :=
    (((hf.continuous_fderiv (by simp)).clm_apply continuous_const).mul hv.continuous).integrable_of_hasCompactSupport (hfc.fderiv_apply ℝ (axis i)).mul_right
  have hI₂ : Integrable (fun y => f y * partialD i v y) (volume.restrict G9.up) :=
    (hf.continuous.mul ((hv.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport hfc.mul_right
  change (∫ y in G9.up, fderiv ℝ (f * v) y (axis i)) = 0 at h
  simp only [hder, integral_add hI₁ hI₂] at h
  exact eq_neg_of_add_eq_zero_right h

/-- The zero-trace Green identity in a signed half-space with compactly
supported fluxes. The electric part may be any integrable source term. -/
theorem integral_halfSpace_magneticFlux {n : ℕ} [NeZero n]
    (flux : Fin n → E n → ℂ) (A : E n → Fin n → ℂ) (W v : E n → ℂ)
    (hflux : ∀ i, ContDiff ℝ ∞ (flux i)) (hfc : ∀ i, HasCompactSupport (flux i))
    (hA : ∀ i, Continuous (fun y => A y i))
    (hW : Integrable (fun y => W y * v y) (volume.restrict G9.up))
    (hv : ContDiff ℝ ∞ v) (hface : ∀ y : E n, y 0 = 0 → v y = 0) :
    (∫ y in G9.up, (∑ i, flux i y * (partialD i v y - Complex.I * A y i * v y)) + W y * v y) =
      ∫ y in G9.up, (W y - ∑ i, (partialD i (flux i) y + Complex.I * flux i y * A y i)) * v y := by
  classical
  let μ := (volume : Measure (E n)).restrict G9.up
  have hI (i : Fin n) : Integrable (fun y => flux i y * partialD i v y) μ :=
    ((hflux i).continuous.mul ((hv.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport (hfc i).mul_right
  have hJ (i : Fin n) : Integrable (fun y => partialD i (flux i) y * v y) μ :=
    ((((hflux i).continuous_fderiv (by simp)).clm_apply continuous_const).mul hv.continuous).integrable_of_hasCompactSupport ((hfc i).fderiv_apply ℝ (axis i)).mul_right
  have hK (i : Fin n) : Integrable (fun y => (Complex.I * flux i y * A y i) * v y) μ :=
    (((continuous_const.mul (hflux i).continuous).mul (hA i)).mul hv.continuous).integrable_of_hasCompactSupport (hfc i).mul_left.mul_right.mul_right
  have hpt (y : E n) (i : Fin n) :
      flux i y * (partialD i v y - Complex.I * A y i * v y) =
        flux i y * partialD i v y - (Complex.I * flux i y * A y i) * v y := by ring
  simp only [hpt, sub_mul, Finset.sum_mul, add_mul]
  have hsumI : Integrable (fun y => ∑ i, (flux i y * partialD i v y -
      Complex.I * flux i y * A y i * v y)) μ :=
    integrable_finsetSum _ (fun i _ => (hI i).sub (hK i))
  have hsumJ : Integrable (fun y => ∑ i, (partialD i (flux i) y * v y +
      Complex.I * flux i y * A y i * v y)) μ :=
    integrable_finsetSum _ (fun i _ => (hJ i).add (hK i))
  rw [integral_add hsumI hW, integral_sub hW hsumJ]
  have hi : (∫ y in G9.up, ∑ i, (flux i y * partialD i v y - Complex.I * flux i y * A y i * v y)) =
      ∑ i, ∫ y in G9.up, (flux i y * partialD i v y - Complex.I * flux i y * A y i * v y) :=
    integral_finsetSum _ (fun i _ => (hI i).sub (hK i))
  have hj : (∫ y in G9.up, ∑ i, (partialD i (flux i) y * v y + Complex.I * flux i y * A y i * v y)) =
      ∑ i, ∫ y in G9.up, (partialD i (flux i) y * v y + Complex.I * flux i y * A y i * v y) :=
    integral_finsetSum _ (fun i _ => (hJ i).add (hK i))
  rw [hi, hj]
  have hIS (i : Fin n) : (∫ y in G9.up, flux i y * partialD i v y - Complex.I * flux i y * A y i * v y) =
      (∫ y in G9.up, flux i y * partialD i v y) -
        ∫ y in G9.up, Complex.I * flux i y * A y i * v y := integral_sub (hI i) (hK i)
  have hJS (i : Fin n) : (∫ y in G9.up, partialD i (flux i) y * v y + Complex.I * flux i y * A y i * v y) =
      (∫ y in G9.up, partialD i (flux i) y * v y) +
        ∫ y in G9.up, Complex.I * flux i y * A y i * v y := integral_add (hJ i) (hK i)
  simp_rw [hIS, hJS, integral_halfSpace_mul_partialD (hflux _) (hfc _) hv hface]
  have he : (∑ i, (-(∫ y in G9.up, partialD i (flux i) y * v y) -
      ∫ y in G9.up, Complex.I * flux i y * A y i * v y)) =
      -(∑ i, ((∫ y in G9.up, partialD i (flux i) y * v y) +
        ∫ y in G9.up, Complex.I * flux i y * A y i * v y)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he]
  ring

section MagneticDensityOperator

open Matrix Finset

variable {n : ℕ} [NeZero n]

theorem partialD_mul_complex {f g : E n → ℂ}
    {y : E n} (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) (i : Fin n) :
    partialD i (f * g) y = partialD i f y * g y + f y * partialD i g y := by
  unfold partialD
  rw [fderiv_mul hf hg]
  simp [mul_comm, add_comm]

private theorem partialD_sum_complex {ι : Type*} (s : Finset ι) {f : ι → E n → ℂ}
    {y : E n} (hf : ∀ j ∈ s, DifferentiableAt ℝ (f j) y) (i : Fin n) :
    partialD i (fun x => ∑ j ∈ s, f j x) y = ∑ j ∈ s, partialD i (f j) y := by
  have h := HasFDerivAt.fun_sum (fun j hj => (hf j hj).hasFDerivAt)
  unfold partialD
  rw [h.fderiv]
  simp

/-- Covariant first derivatives contracted against the metric density. -/
@[expose] def magneticDensityFlux (D : E n → Matrix (Fin n) (Fin n) ℂ)
    (A : E n → Fin n → ℂ) (u : E n → ℂ) (j : Fin n) (y : E n) : ℂ :=
  ∑ i, D y i j * (partialD i u y + Complex.I * A y i * u y)

/-- The strong magnetic operator multiplied by the volume density. -/
@[expose] def magneticDensityResidual (D : E n → Matrix (Fin n) (Fin n) ℂ) (ρ : E n → ℂ)
    (A : E n → Fin n → ℂ) (q u : E n → ℂ) (y : E n) : ℂ :=
  ρ y * q y * u y - ∑ j, (partialD j (magneticDensityFlux D A u j) y +
    Complex.I * magneticDensityFlux D A u j y * A y j)

@[expose] def magneticDensityDrift (D : E n → Matrix (Fin n) (Fin n) ℂ)
    (A : E n → Fin n → ℂ) (y : E n) (i : Fin n) : ℂ :=
  ∑ j, (partialD j (fun z => D z i j) y + 2 * Complex.I * D y i j * A y j)

@[expose] def magneticDensityPotential (D : E n → Matrix (Fin n) (Fin n) ℂ) (ρ : E n → ℂ)
    (A : E n → Fin n → ℂ) (q : E n → ℂ) (y : E n) : ℂ :=
  ρ y * q y + ∑ i, ∑ j, (D y i j * A y i * A y j -
    Complex.I * partialD j (fun z => D z i j * A z i) y)

/-- Expand the strong magnetic flux read into its second-order, drift, and
zeroth-order coefficients in the same normalization as the Green form. -/
theorem magneticDensityResidual_expansion (D : E n → Matrix (Fin n) (Fin n) ℂ)
    (ρ : E n → ℂ) (A : E n → Fin n → ℂ) (q u : E n → ℂ) (y : E n)
    (hD : ∀ i j, DifferentiableAt ℝ (fun z => D z i j) y)
    (hA : ∀ i, DifferentiableAt ℝ (fun z => A z i) y)
    (hu : ContDiff ℝ ∞ u) (hSym : ∀ i j, D y i j = D y j i) :
    magneticDensityResidual D ρ A q u y =
      -(∑ i, ∑ j, D y i j * partialD j (partialD i u) y) -
        (∑ i, magneticDensityDrift D A y i * partialD i u y) +
        magneticDensityPotential D ρ A q y * u y := by
  have hu' := hu.differentiable (by simp) y
  have hdu (i : Fin n) : DifferentiableAt ℝ (partialD i u) y :=
    ((hu.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiff_const).differentiable (by simp) y
  have hflux j : magneticDensityFlux D A u j = fun z =>
      ∑ i, (((fun w => D w i j) * partialD i u) z +
        (Complex.I * ((fun w => D w i j * A w i) * u) z)) := by
    funext z
    unfold magneticDensityFlux
    apply sum_congr rfl
    intro i _
    change D z i j * (partialD i u z + Complex.I * A z i * u z) =
      D z i j * partialD i u z + Complex.I * ((D z i j * A z i) * u z)
    ring
  have hfluxD (j : Fin n) : partialD j (magneticDensityFlux D A u j) y =
      ∑ i, (partialD j (fun z => D z i j) y * partialD i u y +
        D y i j * partialD j (partialD i u) y +
        Complex.I * (partialD j (fun z => D z i j * A z i) y * u y +
          (D y i j * A y i) * partialD j u y)) := by
    rw [hflux, partialD_sum_complex]
    · apply sum_congr rfl
      intro i _
      let f (z : E n) := D z i j
      let a (z : E n) := A z i
      let v := partialD i u
      have hf : DifferentiableAt ℝ f y := hD i j
      have ha : DifferentiableAt ℝ a y := hA i
      have hv : DifferentiableAt ℝ v y := hdu i
      have h₁ := hf.mul hv
      have h₂ := (hf.mul ha).mul hu'
      have htotal := (h₁.hasFDerivAt.add (h₂.hasFDerivAt.const_mul Complex.I)).fderiv
      have ht := congrArg (fun L => L (axis j)) htotal
      change partialD j (f * v + fun z => Complex.I * ((f * a) * u) z) y =
        partialD j (f * v) y + Complex.I * partialD j ((f * a) * u) y at ht
      change partialD j (f * v + fun z => Complex.I * ((f * a) * u) z) y = _
      rw [ht, partialD_mul_complex hf hv, partialD_mul_complex (hf.mul ha) hu']
      rfl
    · intro i _
      exact ((hD i j).mul (hdu i)).add
        ((differentiableAt_const _).mul (((hD i j).mul (hA i)).mul hu'))
  have hcross :
      (∑ i, ∑ j, Complex.I * (D y i j * A y i * partialD j u y)) =
        ∑ i, ∑ j, Complex.I * (D y i j * A y j * partialD i u y) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [hSym j i]
  have hterm (i j : Fin n) :
      (partialD j (fun z => D z i j) y * partialD i u y +
        D y i j * partialD j (partialD i u) y +
        Complex.I * (partialD j (fun z => D z i j * A z i) y * u y +
          (D y i j * A y i) * partialD j u y)) +
        Complex.I * (D y i j * (partialD i u y + Complex.I * A y i * u y)) * A y j =
      D y i j * partialD j (partialD i u) y +
        (partialD j (fun z => D z i j) y + 2 * Complex.I * D y i j * A y j) * partialD i u y -
        (D y i j * A y i * A y j - Complex.I * partialD j (fun z => D z i j * A z i) y) * u y +
        Complex.I * (D y i j * A y i * partialD j u y) -
        Complex.I * (D y i j * A y j * partialD i u y) := by
    ring_nf
    simp only [Complex.I_sq]
    ring
  unfold magneticDensityResidual
  simp only [hfluxD, magneticDensityFlux, mul_sum, sum_mul, ← sum_add_distrib]
  rw [sum_comm]
  simp only [hterm, sum_add_distrib, sum_sub_distrib]
  rw [hcross]
  unfold magneticDensityDrift magneticDensityPotential
  simp only [add_mul, sum_mul]
  ring

end MagneticDensityOperator

section SignedSplitCoefficients

open Matrix Finset CalderonPatch.BoundaryLayer

variable {d : ℕ}
local notation "Y" => E d
local notation "H" => Y × ℝ

def normalTaylorCoeff (F : H → ℂ) (j : ℕ) (y : Y) : ℂ :=
  ((j.factorial : ℂ)⁻¹) * iteratedDeriv j (fun t => F (y, t)) 0

theorem normalTaylorCoeff_smooth {O : Set H} (hO : IsOpen O)
    {F : H → ℂ} (hF : ContDiffOn ℝ ∞ F O) {U : Set Y}
    (hU : MapsTo (fun y : Y => (y, (0 : ℝ))) U O) (j : ℕ) :
    ContDiffOn ℝ ∞ (normalTaylorCoeff F j) U :=
  contDiffOn_const.mul (contDiffOn_normalTaylorCoeff hO hF hU j)

@[expose] def boundaryDecayRate (T : H → Matrix (Fin d) (Fin d) ℝ) (ξ : Fin d → ℝ) (y : Y) : ℝ :=
  Real.sqrt (ξ ⬝ᵥ (T (y, 0) *ᵥ ξ))

theorem boundaryDecayRate_pos {T : H → Matrix (Fin d) (Fin d) ℝ}
    {ξ : Fin d → ℝ} (hξ : ξ ≠ 0) {y : Y} (hT : (T (y, 0)).PosDef) :
    0 < boundaryDecayRate T ξ y :=
  Real.sqrt_pos.2 (by simpa only [star_trivial] using hT.dotProduct_mulVec_pos hξ)

theorem boundaryDecayRate_smooth {T : H → Matrix (Fin d) (Fin d) ℝ}
    {ξ : Fin d → ℝ} (hξ : ξ ≠ 0) {O : Set H} {U : Set Y}
    (hT : ∀ i j, ContDiffOn ℝ ∞ (fun z => T z i j) O)
    (hU : MapsTo (fun y : Y => (y, (0 : ℝ))) U O)
    (hp : ∀ y ∈ U, (T (y, 0)).PosDef) :
    ContDiffOn ℝ ∞ (boundaryDecayRate T ξ) U := by
  have hQ : ContDiffOn ℝ ∞ (fun y => ξ ⬝ᵥ (T (y, 0) *ᵥ ξ)) U := by
    simp only [dotProduct, mulVec, mul_sum]
    exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      contDiffOn_const.mul (((hT i j).comp (contDiff_id.prodMk contDiff_const).contDiffOn hU).mul contDiffOn_const)
  exact hQ.sqrt (fun y hy => (show 0 < ξ ⬝ᵥ (T (y, 0) *ᵥ ξ) by
    simpa only [star_trivial] using (hp y hy).dotProduct_mulVec_pos hξ).ne')

/-- Generate the layer recurrence from the actual smooth coefficients of a
normal-coordinate split operator. -/
@[expose] def boundaryLayerCoeffsOfSplit (T : H → Matrix (Fin d) (Fin d) ℝ)
    (τ : H → ℂ) (c : H → Fin d → ℂ) {ξ : Fin d → ℝ} (hξ : ξ ≠ 0)
    {O : Set H} (hO : IsOpen O) {U : Set Y}
    (hU : MapsTo (fun y : Y => (y, (0 : ℝ))) U O)
    (hT : ∀ i j, ContDiffOn ℝ ∞ (fun z => T z i j) O)
    (hτ : ContDiffOn ℝ ∞ τ O) (hc : ∀ i, ContDiffOn ℝ ∞ (fun z => c z i) O)
    (hSym : ∀ z ∈ O, ∀ i j, T z i j = T z j i) (hp : ∀ y ∈ U, (T (y, 0)).PosDef) :
    BoundaryLayerCoefficients ξ U where
  kappa := boundaryDecayRate T ξ
  inverse k i j := normalTaylorCoeff (fun z => (T z i j : ℂ)) k
  normalDrift := normalTaylorCoeff τ
  tangentDrift k i := normalTaylorCoeff (fun z => c z i) k
  kappa_smooth := boundaryDecayRate_smooth hξ hT hU hp
  kappa_pos := fun y hy => boundaryDecayRate_pos hξ (hp y hy)
  inverse_smooth := fun k i j => normalTaylorCoeff_smooth hO
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (hT i j)) hU k
  inverse_symm := by
    intro k i j y hy
    unfold normalTaylorCoeff
    congr 1
    apply Filter.EventuallyEq.iteratedDeriv_eq
    have hmap : Continuous (fun t : ℝ => ((y, t) : H)) := continuous_const.prodMk continuous_id'
    have hh := (hO.preimage hmap).mem_nhds (show (y, (0 : ℝ)) ∈ O from hU hy)
    filter_upwards [hh] with t ht
    exact congrArg Complex.ofReal (hSym (y, t) ht i j)
  normalDrift_smooth := fun k => normalTaylorCoeff_smooth hO hτ hU k
  tangentDrift_smooth := fun k i => normalTaylorCoeff_smooth hO (hc i) hU k
  principal_squared := by
    intro y hy
    have hpos : 0 < ξ ⬝ᵥ (T (y, 0) *ᵥ ξ) := by
      simpa only [star_trivial] using (hp y hy).dotProduct_mulVec_pos hξ
    simp only [boundaryDecayRate, normalTaylorCoeff, Nat.factorial_zero, Nat.cast_one, inv_one,
      one_mul, iteratedDeriv_zero, ← Complex.ofReal_pow, Real.sq_sqrt hpos.le]
    push_cast [dotProduct, Matrix.mulVec, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem normalTaylorCoeff_eval (F : H → ℂ) (N : ℕ) (y : Y) (t : ℝ) :
    (∑ j ∈ range (N + 1), (t : ℂ) ^ j * normalTaylorCoeff F j y) =
      ∑ j ∈ range (N + 1), (t ^ j / (j.factorial : ℝ)) •
        iteratedDeriv j (fun a : ℝ => F (y, a)) 0 := by
  apply sum_congr rfl
  intro j _
  simp only [normalTaylorCoeff, Complex.real_smul, div_eq_mul_inv, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast, mul_assoc]

/-- The Taylor coefficients entering the scalar layer residual give uniform
remainders on every compact subrectangle of the signed collar. -/
theorem splitCoefficientTaylorError (T : H → Matrix (Fin d) (Fin d) ℝ)
    (τ : H → ℂ) (c : H → Fin d → ℂ) {ξ : Fin d → ℝ} (hξ : ξ ≠ 0)
    {O : Set H} (hO : IsOpen O) {U : Set Y}
    (hU : MapsTo (fun y : Y => (y, (0 : ℝ))) U O)
    (hT : ∀ i j, ContDiffOn ℝ ∞ (fun z => T z i j) O)
    (hτ : ContDiffOn ℝ ∞ τ O) (hc : ∀ i, ContDiffOn ℝ ∞ (fun z => c z i) O)
    (hSym : ∀ z ∈ O, ∀ i j, T z i j = T z j i) (hp : ∀ y ∈ U, (T (y, 0)).PosDef)
    {K : Set Y} (hK : IsCompact K) {r : ℝ} (hr : 0 < r)
    (hrect : K ×ˢ Icc (0 : ℝ) r ⊆ O) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ LayerCoefficientTaylorError T τ c
      (boundaryLayerCoeffsOfSplit T τ c hξ hO hU hT hτ hc hSym hp) K r N C := by
  obtain ⟨Cτ, hCτ, hτb⟩ := exists_uniform_normal_taylor_bound hO hτ hK hr hrect N
  choose Cc hCc hcb using fun i => exists_uniform_normal_taylor_bound hO (hc i) hK hr hrect N
  choose CT hCT hTb using fun i j => exists_uniform_normal_taylor_bound hO
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (hT i j)) hK hr hrect N
  let tC : ℝ := ∑ i, ∑ j, CT i j
  let cC : ℝ := ∑ i, Cc i
  have htC : 0 ≤ tC := sum_nonneg fun i _ => sum_nonneg fun j _ => hCT i j
  have hcC : 0 ≤ cC := sum_nonneg fun i _ => hCc i
  refine ⟨tC + Cτ + cC, by positivity, fun z hz ht => ⟨?_, ?_, ?_⟩⟩
  · intro i j
    have hle : CT i j ≤ tC :=
      (single_le_sum (fun k _ => hCT i k) (mem_univ j)).trans
        (single_le_sum (fun k _ => sum_nonneg fun l _ => hCT k l) (mem_univ i))
    have hh := hTb i j z.1 hz z.2 ht
    rw [← normalTaylorCoeff_eval] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg ht.1 _))
  · have hh := hτb z.1 hz z.2 ht
    rw [← normalTaylorCoeff_eval] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg ht.1 _))
  · intro i
    have hle : Cc i ≤ cC := single_le_sum (fun j _ => hCc j) (mem_univ i)
    have hh := hcb i z.1 hz z.2 ht
    rw [← normalTaylorCoeff_eval (fun p => c p i) N z.1 z.2] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg ht.1 _))

end SignedSplitCoefficients

end LocalCalderon.GlobalN1

public section
noncomputable section
open Finset Set
open scoped ContDiff
namespace CalderonPatch.BoundaryLayer

variable {d : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin d)

private theorem splitNormal_sum {ι : Type*} (I : Finset ι) {V : ι → Y × ℝ → ℂ}
    (hV : ∀ j ∈ I, ContDiff ℝ ∞ (V j)) (y : Y) (t : ℝ) :
    splitNormal (fun x => ∑ j ∈ I, V j x) y t = ∑ j ∈ I, splitNormal (V j) y t := by
  unfold splitNormal
  apply HasDerivAt.deriv
  apply HasDerivAt.fun_sum
  intro j hj
  exact (((hV j hj).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) t).hasDerivAt

private theorem splitNormalSecond_sum {ι : Type*} (I : Finset ι) {V : ι → Y × ℝ → ℂ}
    (hV : ∀ j ∈ I, ContDiff ℝ ∞ (V j)) (y : Y) (t : ℝ) :
    splitNormalSecond (fun x => ∑ j ∈ I, V j x) y t = ∑ j ∈ I, splitNormalSecond (V j) y t := by
  unfold splitNormalSecond
  have he : deriv (fun r => ∑ j ∈ I, V j (y, r)) = fun r => ∑ j ∈ I, splitNormal (V j) y r :=
    funext fun r => splitNormal_sum I hV y r
  rw [he]
  apply HasDerivAt.deriv
  apply HasDerivAt.fun_sum
  intro j hj
  have h : ContDiff ℝ ∞ (deriv (fun r => V j (y, r))) :=
    ((hV j hj).comp (contDiff_const.prodMk contDiff_id)).deriv'
  exact (h.differentiable (by simp) t).hasDerivAt

private theorem splitFirst_sum {ι : Type*} (I : Finset ι) {V : ι → Y × ℝ → ℂ}
    (hV : ∀ j ∈ I, ContDiff ℝ ∞ (V j)) (y : Y) (t : ℝ) (i : Fin d) :
    splitFirst (fun x => ∑ j ∈ I, V j x) y t i = ∑ j ∈ I, splitFirst (V j) y t i := by
  unfold splitFirst
  have hd (j : ι) (hj : j ∈ I) :
      HasFDerivAt (fun z => V j (z, t)) (fderiv ℝ (fun z => V j (z, t)) y) y :=
    (((hV j hj).comp (contDiff_id.prodMk (contDiff_const (c := t)))).differentiable
      (by simp) y).hasFDerivAt
  have he := congrArg (fun L => L (EuclideanSpace.basisFun (Fin d) ℝ i))
    (HasFDerivAt.fun_sum hd).fderiv
  simpa only [_root_.sum_apply] using he

private theorem splitSecond_sum {ι : Type*} (I : Finset ι) {V : ι → Y × ℝ → ℂ}
    (hV : ∀ j ∈ I, ContDiff ℝ ∞ (V j)) (y : Y) (t : ℝ) (i k : Fin d) :
    splitSecond (fun x => ∑ j ∈ I, V j x) y t i k = ∑ j ∈ I, splitSecond (V j) y t i k := by
  unfold splitSecond
  have he : (fun z => fderiv ℝ (fun w => ∑ j ∈ I, V j (w, t)) z
      (EuclideanSpace.basisFun (Fin d) ℝ k)) = fun z => ∑ j ∈ I, splitFirst (V j) z t k :=
    funext fun z => splitFirst_sum I hV z t k
  rw [he]
  have hd (j : ι) (hj : j ∈ I) :
      HasFDerivAt (fun z => splitFirst (V j) z t k)
        (fderiv ℝ (fun z => splitFirst (V j) z t k) y) y := by
    apply DifferentiableAt.hasFDerivAt
    have hh := (hV j hj).comp (contDiff_id.prodMk (contDiff_const (c := t)))
    exact (((hh.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply
      (contDiff_const (c := EuclideanSpace.basisFun (Fin d) ℝ k))).differentiable (by simp) y)
  rw [(HasFDerivAt.fun_sum hd).fderiv]
  simp [splitFirst]

theorem complexSplitOperator_sum {ι : Type*} (I : Finset ι) {V : ι → Y × ℝ → ℂ}
    (hV : ∀ j ∈ I, ContDiff ℝ ∞ (V j)) (A : Matrix (Fin d) (Fin d) ℂ)
    (τ : ℂ) (c : Fin d → ℂ) (y : Y) (t : ℝ) :
    complexSplitOperator A τ c (fun x => ∑ j ∈ I, V j x) y t =
      ∑ j ∈ I, complexSplitOperator A τ c (V j) y t := by
  simp only [complexSplitOperator, splitNormal_sum I hV, splitNormalSecond_sum I hV,
    splitFirst_sum I hV, splitSecond_sum I hV, sum_sub_distrib, sum_add_distrib,
    sum_neg_distrib, mul_sum]
  have hm : (∑ i : Fin d, ∑ k : Fin d, ∑ j ∈ I, A i k * splitSecond (V j) y t i k) =
      ∑ j ∈ I, ∑ i : Fin d, ∑ k : Fin d, A i k * splitSecond (V j) y t i k := by
    calc
      _ = ∑ i : Fin d, ∑ j ∈ I, ∑ k : Fin d, A i k * splitSecond (V j) y t i k :=
        sum_congr rfl fun i _ => sum_comm
      _ = _ := sum_comm
  rw [hm, sum_comm (f := fun i j => c i * splitFirst (V j) y t i)]

theorem complexSplitOperator_const_mul (k : ℂ) {V : Y × ℝ → ℂ}
    (hV : ContDiff ℝ ∞ V) (A : Matrix (Fin d) (Fin d) ℂ)
    (τ : ℂ) (c : Fin d → ℂ) (y : Y) (t : ℝ) :
    complexSplitOperator A τ c (fun p => k * V p) y t =
      k * complexSplitOperator A τ c V y t := by
  have hn (s : ℝ) : splitNormal (fun p => k * V p) y s = k * splitNormal V y s := by
    unfold splitNormal
    have hd : DifferentiableAt ℝ (fun r => V (y, r)) s :=
      (hV.comp ((contDiff_const (c := y)).prodMk contDiff_id)).differentiable (by simp) s
    exact (hd.hasDerivAt.const_mul k).deriv
  have hnn : splitNormalSecond (fun p => k * V p) y t = k * splitNormalSecond V y t := by
    unfold splitNormalSecond
    have he : deriv (fun s => k * V (y, s)) = fun s => k * deriv (fun r => V (y, r)) s :=
      funext hn
    rw [he]
    have hc : ContDiff ℝ ∞ (fun r => V (y, r)) :=
      hV.comp ((contDiff_const (c := y)).prodMk contDiff_id)
    have hd := (show ContDiff ℝ ∞ (deriv (fun r => V (y, r))) from hc.deriv').differentiable (by simp) t
    exact (hd.hasDerivAt.const_mul k).deriv
  have ht (z : Y) (i : Fin d) : splitFirst (fun p => k * V p) z t i = k * splitFirst V z t i := by
    unfold splitFirst
    have hd : DifferentiableAt ℝ (fun w => V (w, t)) z :=
      (hV.comp (contDiff_id.prodMk (contDiff_const (c := t)))).differentiable (by simp) z
    rw [fderiv_const_mul hd]
    rfl
  have htt (i j : Fin d) : splitSecond (fun p => k * V p) y t i j = k * splitSecond V y t i j := by
    unfold splitSecond
    have he : (fun z => fderiv ℝ (fun w => k * V (w, t)) z
      (EuclideanSpace.basisFun (Fin d) ℝ j)) = fun z => k * splitFirst V z t j := funext fun z => ht z j
    rw [he]
    have hs := (hV.comp (contDiff_id.prodMk (contDiff_const (c := t)))).fderiv_right (by simp :
      (∞ : ℕ∞ω) + 1 ≤ ∞)
    have hd : DifferentiableAt ℝ (fun z => splitFirst V z t j) y :=
      (hs.clm_apply (contDiff_const (c := EuclideanSpace.basisFun (Fin d) ℝ j))).differentiable (by simp) y
    rw [fderiv_const_mul hd]
    rfl
  have hM : (∑ i : Fin d, ∑ j : Fin d, A i j * (k * splitSecond V y t i j)) =
      ∑ i : Fin d, ∑ j : Fin d, k * (A i j * splitSecond V y t i j) :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hC : (∑ i : Fin d, c i * (k * splitFirst V y t i)) =
      ∑ i : Fin d, k * (c i * splitFirst V y t i) :=
    sum_congr rfl fun i _ => by ring
  simp only [complexSplitOperator, hn, hnn, ht, htt, mul_sub, mul_add, mul_neg, mul_sum, hM, hC]
  ring

namespace BoundaryLayerCoefficients

theorem finiteWave_eq_sum_scaledCutoff {ξ : Fin d → ℝ} {U : Set Y}
    (B : BoundaryLayerCoefficients ξ U) (a : Y → ℂ) (η : ContDiffBump (0 : ℝ))
    (M : ℕ) (h : ℝ) :
    B.finiteWave a η M h = fun p =>
      ∑ j ∈ range (M + 1), (h ^ j : ℂ) * normalCutoffWave η (scaledPlaneWave ξ h (B.profile a j)) p := by
  funext p
  unfold finiteWave
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  change tangentialWave ξ h p.1 * ((h ^ j : ℂ) * ((η p.2 : ℝ) • B.profile a j (p.1, p.2 / h))) =
    (h ^ j : ℂ) * ((η p.2 : ℂ) * (tangentialWave ξ h p.1 * B.profile a j (p.1, p.2 / h)))
  rw [Complex.real_smul]
  ring

theorem complexSplitOperator_finiteWave {ξ : Fin d → ℝ} {U : Set Y}
    (B : BoundaryLayerCoefficients ξ U) (hU : IsOpen U)
    {K : Set Y} (hK : IsCompact K) (hKU : K ⊆ U)
    (a : Y → ℂ) (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0)
    (η : ContDiffBump (0 : ℝ)) (M : ℕ) (h : ℝ) (A : Matrix (Fin d) (Fin d) ℂ)
    (τ : ℂ) (c : Fin d → ℂ) (y : Y) (t : ℝ) :
    complexSplitOperator A τ c (B.finiteWave a η M h) y t =
      ∑ j ∈ range (M + 1), (h ^ j : ℂ) *
        complexSplitOperator A τ c (normalCutoffWave η (scaledPlaneWave ξ h (B.profile a j))) y t := by
  rw [B.finiteWave_eq_sum_scaledCutoff]
  have hP (j : ℕ) : ContDiff ℝ ∞ (normalCutoffWave η (scaledPlaneWave ξ h (B.profile a j))) :=
    contDiff_normalCutoffWave η.contDiff
      (contDiff_scaledPlaneWave ξ h (B.profile_contDiff hU hK.isClosed hKU a ha ha0 j))
  have hd (j : ℕ) (_ : j ∈ range (M + 1)) :
      ContDiff ℝ ∞ (fun p => (h ^ j : ℂ) * normalCutoffWave η (scaledPlaneWave ξ h (B.profile a j)) p) :=
    contDiff_const.mul (hP j)
  rw [complexSplitOperator_sum _ hd]
  exact sum_congr rfl fun j _ => complexSplitOperator_const_mul _ (hP j) A τ c y t

end BoundaryLayerCoefficients
end CalderonPatch.BoundaryLayer

public section
noncomputable section
open Set Finset CalderonPatch.BoundaryLayer
open scoped ContDiff
namespace LocalCalderon.GlobalN1

variable {d : ℕ}
local notation "Y" => E d
local notation "H" => Y × ℝ

/-- Two transport corrections suffice for the principal boundary
measurement. The zeroth-order term has a separate exponential estimate. -/
theorem exists_principal_finiteWave_residual_bound
    (T : H → Matrix (Fin d) (Fin d) ℝ)
    (τ : H → ℂ) (c : H → Fin d → ℂ) (Q : H → ℂ)
    {ξ : Fin d → ℝ} (hξ : ξ ≠ 0)
    {O : Set H} (hO : IsOpen O) {U : Set Y} (hUo : IsOpen U)
    (hU : MapsTo (fun y : Y => (y, (0 : ℝ))) U O)
    (hT : ∀ i j, ContDiffOn ℝ ∞ (fun z => T z i j) O)
    (hτ : ContDiffOn ℝ ∞ τ O) (hc : ∀ i, ContDiffOn ℝ ∞ (fun z => c z i) O)
    (hQ : ContinuousOn Q O)
    (hSym : ∀ z ∈ O, ∀ i j, T z i j = T z j i) (hp : ∀ y ∈ U, (T (y, 0)).PosDef)
    {K : Set Y} (hK : IsCompact K) (hKU : K ⊆ U)
    (a : Y → ℂ) (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0)
    (η : ContDiffBump (0 : ℝ))
    (hrect : K ×ˢ Icc (0 : ℝ) η.rOut ⊆ O) :
    let B := boundaryLayerCoeffsOfSplit T τ c hξ hO hU hT hτ hc hSym hp
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ p : H, p.1 ∈ K → p.2 ∈ Icc (0 : ℝ) η.rOut →
      ∀ h : ℝ, 0 < h → h ≤ 1 →
        ‖complexSplitOperator ((T p).map (Complex.ofReal : ℝ → ℂ)) (τ p) (c p)
          (B.finiteWave a η 2 h) p.1 p.2 + Q p * B.finiteWave a η 2 h p‖ ≤
          C * h + C * Real.exp (-δ * (p.2 / h)) := by
  dsimp only
  let B := boundaryLayerCoeffsOfSplit T τ c hξ hO hU hT hτ hc hSym hp
  obtain ⟨CT, hCT, hTaylor⟩ :=
    splitCoefficientTaylorError T τ c hξ hO hU hT hτ hc hSym hp hK η.rOut_pos hrect 2
  have hcompact : IsCompact (K ×ˢ Icc (0 : ℝ) η.rOut) := hK.prod isCompact_Icc
  obtain ⟨Cτ, hτb⟩ := hcompact.exists_bound_of_continuousOn (hτ.continuousOn.mono hrect)
  obtain ⟨CQ, hQb⟩ := hcompact.exists_bound_of_continuousOn (hQ.mono hrect)
  have hτb' (p : H) (hy : p.1 ∈ K) (ht : p.2 ∈ Icc (0 : ℝ) η.rOut) :
      ‖τ p‖ ≤ max Cτ 0 := (hτb p ⟨hy, ht⟩).trans (le_max_left ..)
  have hQb' (y : Y) (hy : y ∈ K) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) η.rOut) :
      ‖Q (y, t)‖ ≤ max CQ 0 := (hQb (y, t) ⟨hy, ht⟩).trans (le_max_left ..)
  obtain ⟨C₁, hC₁, h₁⟩ := B.exists_cutoff_scalar_residual_bound T τ c hUo hK hKU
    a ha ha0 η 2 hCT (le_max_right ..) hTaylor (fun p hy ht => hSym p (hrect ⟨hy, ht⟩)) hτb'
  obtain ⟨δ, C₂, hδ, hC₂, h₂⟩ := B.exists_cutoff_zeroth_order_bound hUo hK hKU a ha ha0 η 2
    Q (le_max_right ..) hQb'
  refine ⟨C₁ + C₂, δ, by positivity, hδ, ?_⟩
  intro p hy ht h hh hh₁
  let R := complexSplitOperator ((T p).map (Complex.ofReal : ℝ → ℂ)) (τ p) (c p)
    (B.finiteWave a η 2 h) p.1 p.2
  have hres := h₁ p hy ht h hh hh₁
  have he : (∑ j ∈ range (2 + 1), (h ^ j : ℂ) * ((h : ℂ) ^ 2 *
      complexSplitOperator ((T p).map (Complex.ofReal : ℝ → ℂ)) (τ p) (c p)
        (normalCutoffWave η (scaledPlaneWave ξ h (B.profile a j))) p.1 p.2)) =
        (h : ℂ) ^ 2 * R := by
    unfold R
    rw [B.complexSplitOperator_finiteWave hUo hK hKU a ha ha0]
    simp only [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  change ‖∑ j ∈ range (2 + 1), (h ^ j : ℂ) * ((h : ℂ) ^ 2 *
    complexSplitOperator ((T p).map (Complex.ofReal : ℝ → ℂ)) (τ p) (c p)
      (normalCutoffWave η (scaledPlaneWave ξ h (B.profile a j))) p.1 p.2)‖ ≤ C₁ * h ^ 3 at hres
  rw [he, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh] at hres
  have hb₁ : ‖R‖ ≤ C₁ * h := by
    apply le_of_mul_le_mul_left _ (pow_pos hh 2)
    exact hres.trans_eq (by ring)
  have hb₂ := h₂ p.1 hy p.2 ht h hh hh₁
  change ‖Q p * (∑ j ∈ range (2 + 1), (h ^ j : ℂ) *
    normalCutoffWave η (scaledPlaneWave ξ h (B.profile a j)) p)‖ ≤
      C₂ * Real.exp (-δ * (p.2 / h)) at hb₂
  rw [← congrFun (B.finiteWave_eq_sum_scaledCutoff a η 2 h) p] at hb₂
  change ‖R + Q p * B.finiteWave a η 2 h p‖ ≤ _
  calc
    _ ≤ C₁ * h + C₂ * Real.exp (-δ * (p.2 / h)) :=
      (norm_add_le _ _).trans (add_le_add hb₁ hb₂)
    _ ≤ _ := by
      gcongr <;> linarith

end LocalCalderon.GlobalN1
