module

public import Proof.LocalCalderon.GlobalN1LayerProfiles
public import Proof.LocalCalderon.GlobalN1LayerResidual

public section
noncomputable section

open Polynomial Set Finset
open scoped ContDiff

namespace CalderonPatch.BoundaryLayer.BoundaryLayerCoefficients

variable {n : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin n)
local notation "H" => Y × ℝ

@[expose] def fullLayerPolynomial {ξ : Fin n → ℝ} {U K : Set Y}
    (B : BoundaryLayerCoefficients ξ U) (hU : IsOpen U) (hK : IsClosed K)
    (q : ℕ → Y → ℂ) (hq : ∀ j, ContDiffOn ℝ ∞ (q j) U) (a : Y → ℂ)
    (j : ℕ) : Y → ℂ[X] :=
  triangularLayerPolynomial B.transportScale a (B.transportSystemWithPotential hU hK q hq).forcing j

theorem fullLayerPolynomial_properties {ξ : Fin n → ℝ} {U K : Set Y}
    (B : BoundaryLayerCoefficients ξ U) (hU : IsOpen U) (hK : IsClosed K)
    (q : ℕ → Y → ℂ) (hq : ∀ j, ContDiffOn ℝ ∞ (q j) U) (a : Y → ℂ)
    (ha : ContDiffOn ℝ ∞ a U)
    (ha0 : ∀ y ∉ K, a y = 0) (j : ℕ) :
    CoeffContDiffOn (B.fullLayerPolynomial hU hK q hq a j) U ∧
      (∀ y ∈ U, (B.fullLayerPolynomial hU hK q hq a j y).natDegree ≤ 2 * j) ∧
      (∀ y ∉ K, B.fullLayerPolynomial hU hK q hq a j y = 0) :=
  triangularLayerPolynomial_properties (B.transportSystemWithPotential hU hK q hq)
    B.transportScale a B.transportScale_smooth (fun _ hy => B.transportScale_ne_zero hy) ha ha0 j

@[expose] def fullProfile {ξ : Fin n → ℝ} {U K : Set Y}
    (B : BoundaryLayerCoefficients ξ U) (hU : IsOpen U) (hK : IsClosed K)
    (q : ℕ → Y → ℂ) (hq : ∀ j, ContDiffOn ℝ ∞ (q j) U) (a : Y → ℂ)
    (j : ℕ) (p : H) : ℂ :=
  polynomialProfile (B.kappa p.1) (B.fullLayerPolynomial hU hK q hq a j p.1) p.2

theorem fullProfile_contDiff {ξ : Fin n → ℝ} {U K : Set Y}
    (B : BoundaryLayerCoefficients ξ U) (hU : IsOpen U) (hK : IsClosed K)
    (q : ℕ → Y → ℂ) (hq : ∀ j, ContDiffOn ℝ ∞ (q j) U) (a : Y → ℂ)
    (hKU : K ⊆ U) (ha : ContDiffOn ℝ ∞ a U)
    (ha0 : ∀ y ∉ K, a y = 0) (j : ℕ) :
    ContDiff ℝ ∞ (B.fullProfile hU hK q hq a j) := by
  obtain ⟨hr, hd, hz⟩ := B.fullLayerPolynomial_properties hU hK q hq a ha ha0 j
  have h := cutoffProfileFamily_contDiff hU (contDiff_const (c := (1 : ℝ))) B.kappa_smooth hr
    (2 * j + 1) (fun y hy => (hd y hy).trans_lt (Nat.lt_succ_self _)) hK hKU hz 1
  convert h using 1
  funext p
  change _ = (1 : ℝ) • polynomialProfile (B.kappa p.1)
    (B.fullLayerPolynomial hU hK q hq a j p.1) (p.2 / 1)
  simp only [div_one, one_smul, fullProfile]

@[expose] def truncatedPotential (q : ℕ → Y → ℂ) (M : ℕ) (j : ℕ) (y : Y) : ℂ := if j ≤ M then q j y else 0

theorem truncatedPotential_smooth {U : Set Y} (q : ℕ → Y → ℂ) (hq : ∀ j, ContDiffOn ℝ ∞ (q j) U) (M j : ℕ) : ContDiffOn ℝ ∞ (truncatedPotential q M j) U := by
  by_cases hj : j ≤ M
  · convert hq j using 1
    funext y
    simp [truncatedPotential, hj]
  · convert (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Y => (0 : ℂ)) U) using 1
    funext y
    simp [truncatedPotential, hj]

@[expose] def fullResidualPolynomial {ξ : Fin n → ℝ} {U K : Set Y}
    (B : BoundaryLayerCoefficients ξ U) (hU : IsOpen U) (hK : IsClosed K)
    (q : ℕ → Y → ℂ) (hq : ∀ j, ContDiffOn ℝ ∞ (q j) U) (a : Y → ℂ)
    (M : ℕ) (y : Y) : Polynomial (Polynomial ℂ) :=
  triangularScalePolynomial M M
    (fun j => C (2 * (B.kappa y : ℂ)) * derivative (B.fullLayerPolynomial hU hK q hq a j y) -
      derivative (derivative (B.fullLayerPolynomial hU hK q hq a j y)))
    (fun j k => ((B.truncate M).transportSystemWithPotential hU hK (truncatedPotential q M)
      (truncatedPotential_smooth q hq M)).forcing j k (B.fullLayerPolynomial hU hK q hq a k) y)

theorem fullResidualPolynomial_coeff_zero {ξ : Fin n → ℝ} {U K : Set Y}
    (B : BoundaryLayerCoefficients ξ U) (hU : IsOpen U) (hK : IsClosed K)
    (q : ℕ → Y → ℂ) (hq : ∀ j, ContDiffOn ℝ ∞ (q j) U) (a : Y → ℂ)
    (ha : ContDiffOn ℝ ∞ a U)
    (ha0 : ∀ y ∉ K, a y = 0) (M j : ℕ) (hj : j ≤ M) {y : Y} (hy : y ∈ U) :
    (B.fullResidualPolynomial hU hK q hq a M y).coeff j = 0 := by
  unfold fullResidualPolynomial
  rw [coeff_triangularScalePolynomial M M _ _ j hj (le_refl M)]
  have ht (k : ℕ) :
      ((B.truncate M).transportSystemWithPotential hU hK (truncatedPotential q M)
        (truncatedPotential_smooth q hq M)).forcing j k (B.fullLayerPolynomial hU hK q hq a k) y =
      (B.transportSystemWithPotential hU hK q hq).forcing j k (B.fullLayerPolynomial hU hK q hq a k) y := by
    change _ + potentialForcing (truncatedPotential q M) j k _ y = _ + potentialForcing q j k _ y
    rw [B.truncate_forcing_eq M j k ((Nat.sub_le j k).trans hj)]
    by_cases h : 2 ≤ j - k <;>
      simp [potentialForcing, h, truncatedPotential, show j - k - 2 ≤ M by omega]
  simp_rw [ht]
  by_cases hj0 : j = 0
  · subst j
    simp [fullLayerPolynomial, triangularLayerPolynomial_zero]
  · have ht' := triangularLayerPolynomial_transport (B.transportSystemWithPotential hU hK q hq)
      B.transportScale a B.transportScale_smooth (fun _ hy => B.transportScale_ne_zero hy)
      ha ha0 j (Nat.pos_of_ne_zero hj0) hy
    change C (2 * (B.kappa y : ℂ)) * derivative (B.fullLayerPolynomial hU hK q hq a j y) -
      derivative (derivative (B.fullLayerPolynomial hU hK q hq a j y)) = _ at ht'
    rw [ht']
    unfold totalLayerForcing
    let F (k : ℕ) := (B.transportSystemWithPotential hU hK q hq).forcing
      j k (B.fullLayerPolynomial hU hK q hq a k) y
    change -(∑ k : Fin j, F k.val) + ∑ k ∈ range j, F k = 0
    rw [Fin.sum_univ_eq_sum_range F, neg_add_cancel]

theorem fullResidualPolynomial_coeff_regular {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) {K : Set Y} (hK : IsClosed K) (q : ℕ → Y → ℂ)
    (hq : ∀ j, ContDiffOn ℝ ∞ (q j) U) (a : Y → ℂ)
    (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0) (M j : ℕ) :
    CoeffContDiffOn (fun y => (B.fullResidualPolynomial hU hK q hq a M y).coeff j) U := by
  have hp (k : ℕ) := (B.fullLayerPolynomial_properties hU hK q hq a ha ha0 k).1
  have hb (k : ℕ) : CoeffContDiffOn (fun y => C (2 * (B.kappa y : ℂ)) *
      derivative (B.fullLayerPolynomial hU hK q hq a k y) - derivative (derivative (B.fullLayerPolynomial hU hK q hq a k y))) U :=
    ((hp k).derivative.C_mul B.transportScale_smooth).sub (hp k).derivative.derivative
  unfold fullResidualPolynomial triangularScalePolynomial
  simp only [coeff_add, finsetSum_coeff]
  apply CoeffContDiffOn.add
  · apply CoeffContDiffOn.sum
    intro k hk
    simp only [coeff_monomial, Finsupp.single_apply]
    by_cases h : k = j
    · simpa only [ite_eq_left h.symm] using hb k
    · simpa only [ite_eq_right (Ne.symm h)] using CoeffContDiffOn.const 0 U
  · apply CoeffContDiffOn.sum
    intro k hk
    apply CoeffContDiffOn.sum
    intro l hl
    by_cases hpos : 0 < l
    · simp only [ite_eq_left hpos, coeff_monomial, Finsupp.single_apply]
      by_cases h : k + l = j
      · simpa only [ite_eq_left h.symm] using ((B.truncate M).transportSystemWithPotential hU hK (truncatedPotential q M) (truncatedPotential_smooth q hq M)).regular (k + l) k (by omega) _ (hp k)
      · simpa only [ite_eq_right (Ne.symm h)] using CoeffContDiffOn.const 0 U
    · simpa only [ite_eq_right hpos, coeff_zero] using CoeffContDiffOn.const 0 U

theorem fullResidualPolynomial_hDegree {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) {K : Set Y} (hK : IsClosed K) (q : ℕ → Y → ℂ)
    (hq : ∀ j, ContDiffOn ℝ ∞ (q j) U) (a : Y → ℂ) (M : ℕ) (y : Y) : (B.fullResidualPolynomial hU hK q hq a M y).natDegree ≤ 2 * M + 2 := by
  exact (triangularScalePolynomial_natDegree_le M M _ _).trans (by omega)

theorem fullResidualPolynomial_coeff_degree {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) {K : Set Y} (hK : IsClosed K) (q : ℕ → Y → ℂ)
    (hq : ∀ j, ContDiffOn ℝ ∞ (q j) U) (a : Y → ℂ)
    (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0) (M j : ℕ) {y : Y} (hy : y ∈ U) :
    ((B.fullResidualPolynomial hU hK q hq a M y).coeff j).natDegree ≤ 4 * M + 3 := by
  have hp (k : ℕ) := (B.fullLayerPolynomial_properties hU hK q hq a ha ha0 k).2.1 y hy
  have hd (k : ℕ) : (derivative (B.fullLayerPolynomial hU hK q hq a k y)).natDegree ≤ 2 * k :=
    (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (hp k))
  have hdd (k : ℕ) : (derivative (derivative (B.fullLayerPolynomial hU hK q hq a k y))).natDegree ≤ 2 * k :=
    (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (hd k))
  unfold fullResidualPolynomial triangularScalePolynomial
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
    · simp only [ite_eq_left hpos, coeff_monomial, Finsupp.single_apply]
      split_ifs
      · exact (((B.truncate M).transportSystemWithPotential hU hK (truncatedPotential q M) (truncatedPotential_smooth q hq M)).degree (k + l) k (by omega) _ (B.fullLayerPolynomial_properties hU hK q hq a ha ha0 k).2.1 y hy).trans
          (by have hh := Finset.mem_range.mp hk; have hh' := Finset.mem_range.mp hl; omega)
      · simp
    · simp only [ite_eq_right hpos, coeff_zero, natDegree_zero]
      omega

@[expose] def fullResidualProfile {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) {K : Set Y} (hK : IsClosed K) (q : ℕ → Y → ℂ)
    (hq : ∀ j, ContDiffOn ℝ ∞ (q j) U) (a : Y → ℂ) (M : ℕ) (h : ℝ) (x : Y × ℝ) : ℂ :=
  ∑ j : Fin (2 * M + 3), (h ^ j.val : ℂ) *
    polynomialProfile (B.kappa x.1) ((B.fullResidualPolynomial hU hK q hq a M x.1).coeff j.val) x.2

theorem fullResidualProfile_bound {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) {K : Set Y} (hK : IsCompact K) (hKU : K ⊆ U) (q : ℕ → Y → ℂ)
    (hq : ∀ j, ContDiffOn ℝ ∞ (q j) U) (a : Y → ℂ)
    (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ s : ℝ, 0 ≤ s →
      ‖B.fullResidualProfile hU hK.isClosed q hq a M h (y, s)‖ ≤ C * h ^ (M + 1) :=
  exists_uniform_finite_power_profile_bound hK hKU B.kappa_smooth B.kappa_pos (2 * M + 3) M
    (fun j y => (B.fullResidualPolynomial hU hK.isClosed q hq a M y).coeff j.val) (fun _ => 4 * M + 4)
    (fun j => B.fullResidualPolynomial_coeff_regular hU hK.isClosed q hq a ha ha0 M j.val)
    (fun j y hy => (B.fullResidualPolynomial_coeff_degree hU hK.isClosed q hq a ha ha0 M j.val (hKU hy)).trans_lt (by omega))
    (fun j hj y hy => B.fullResidualPolynomial_coeff_zero hU hK.isClosed q hq a ha ha0 M j.val hj (hKU hy))

theorem fullResidualProfile_eq_eval {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) {K : Set Y} (hK : IsClosed K) (q : ℕ → Y → ℂ)
    (hq : ∀ j, ContDiffOn ℝ ∞ (q j) U) (a : Y → ℂ) (M : ℕ) (h : ℝ) (y : Y) (s : ℝ) :
    B.fullResidualProfile hU hK q hq a M h (y, s) = profileScaleEval (B.kappa y) (B.fullResidualPolynomial hU hK q hq a M y) h s :=
  (profileScaleEval_eq_coeff_sum (B.kappa y) _ (2 * M + 3)
    ((B.fullResidualPolynomial_hDegree hU hK q hq a M y).trans_lt (by omega)) h s).symm

theorem fullResidualProfile_eq_double_sum {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) {K : Set Y} (hK : IsClosed K) (q : ℕ → Y → ℂ)
    (hq : ∀ j, ContDiffOn ℝ ∞ (q j) U) (a : Y → ℂ) (M : ℕ) (h : ℝ) (y : Y) (s : ℝ) :
    B.fullResidualProfile hU hK q hq a M h (y, s) =
      (∑ k ∈ range (M + 1), (h ^ k : ℂ) * polynomialProfile (B.kappa y)
        (C (2 * (B.kappa y : ℂ)) * derivative (B.fullLayerPolynomial hU hK q hq a k y) -
          derivative (derivative (B.fullLayerPolynomial hU hK q hq a k y))) s) +
      ∑ k ∈ range (M + 1), ∑ l ∈ range (M + 3),
        if 0 < l then (h ^ (k + l) : ℂ) * polynomialProfile (B.kappa y)
          (((B.truncate M).transportSystemWithPotential hU hK (truncatedPotential q M) (truncatedPotential_smooth q hq M)).forcing (k + l) k (B.fullLayerPolynomial hU hK q hq a k) y) s else 0 := by
  rw [B.fullResidualProfile_eq_eval]
  unfold fullResidualPolynomial triangularScalePolynomial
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
    · simp only [ite_eq_left hpos, profileScaleEval_monomial]
    · simp only [ite_eq_right hpos, profileScaleEval_zero]

local notation "e" => EuclideanSpace.basisFun (Fin n) ℝ

@[expose] def fullLayerJetPolynomial {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) {K : Set Y} (hK : IsClosed K)
    (q : ℕ → Y → ℂ) (hq : ∀ j, ContDiffOn ℝ ∞ (q j) U)
    (a : Y → ℂ) (j : ℕ) : LayerJetIndex n → Y → ℂ[X]
  | .inl _ => B.fullLayerPolynomial hU hK q hq a j
  | .inr (.inl _) => fun y => profileDerivative (B.kappa y) (B.fullLayerPolynomial hU hK q hq a j y)
  | .inr (.inr (.inl i)) => profileSpatialDeriv (2 * j) (e i) B.kappa (B.fullLayerPolynomial hU hK q hq a j)
  | .inr (.inr (.inr ij)) => profileSpatialDeriv (2 * j + 1) (e ij.1) B.kappa
      (profileSpatialDeriv (2 * j) (e ij.2) B.kappa (B.fullLayerPolynomial hU hK q hq a j))

theorem fullLayerJetPolynomial_regular {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) {K : Set Y} (hK : IsClosed K) (q : ℕ → Y → ℂ)
    (hq : ∀ j, ContDiffOn ℝ ∞ (q j) U) (a : Y → ℂ)
    (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0) (j : ℕ) (jet : LayerJetIndex n) :
    CoeffContDiffOn (B.fullLayerJetPolynomial hU hK q hq a j jet) U := by
  have hp := (B.fullLayerPolynomial_properties hU hK q hq a ha ha0 j).1
  rcases jet with u | jet
  · exact hp
  rcases jet with u | jet
  · exact hp.normalProfileDerivative B.kappa_smooth
  rcases jet with i | ij
  · exact hp.profileSpatialDeriv hU B.kappa_smooth (2 * j) (e i)
  · exact (hp.profileSpatialDeriv hU B.kappa_smooth (2 * j) (e ij.2)).profileSpatialDeriv
      hU B.kappa_smooth (2 * j + 1) (e ij.1)

theorem fullLayerJetPolynomial_degree {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) {K : Set Y} (hK : IsClosed K) (q : ℕ → Y → ℂ)
    (hq : ∀ j, ContDiffOn ℝ ∞ (q j) U) (a : Y → ℂ)
    (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0) (j : ℕ) (jet : LayerJetIndex n)
    {y : Y} (hy : y ∈ U) : (B.fullLayerJetPolynomial hU hK q hq a j jet y).natDegree ≤ 2 * j + 2 := by
  have hp := (B.fullLayerPolynomial_properties hU hK q hq a ha ha0 j).2.1 y hy
  rcases jet with u | jet
  · exact hp.trans (by omega)
  rcases jet with u | jet
  · exact (profileDerivative_natDegree_le _ _).trans (hp.trans (by omega))
  rcases jet with i | ij
  · exact (profileSpatialDeriv_natDegree_le (2 * j) (e i) B.kappa _ hp).trans (by omega)
  · have hd := profileSpatialDeriv_natDegree_le (2 * j) (e ij.2) B.kappa _ hp
    exact (profileSpatialDeriv_natDegree_le (2 * j + 1) (e ij.1) B.kappa _ hd).trans (by omega)

theorem exists_uniform_fullLayerJet_moment_exp_bound {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) {K : Set Y} (hK : IsCompact K) (hKU : K ⊆ U) (q : ℕ → Y → ℂ)
    (hq : ∀ j, ContDiffOn ℝ ∞ (q j) U) (a : Y → ℂ)
    (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0) (M m : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ j : Fin (M + 1), ∀ jet : LayerJetIndex n, ∀ y ∈ K, ∀ s : ℝ, 0 ≤ s →
      s ^ m * ‖polynomialProfile (B.kappa y) (B.fullLayerJetPolynomial hU hK.isClosed q hq a j.val jet y) s‖ ≤ C * Real.exp (-c * s) := by
  let Q : (Fin (M + 1) × LayerJetIndex n) → Y → ℂ[X] :=
    fun i y => X ^ m * B.fullLayerJetPolynomial hU hK.isClosed q hq a i.1.val i.2 y
  have hQ (i : Fin (M + 1) × LayerJetIndex n) : CoeffContDiffOn (Q i) U :=
    (CoeffContDiffOn.const (X ^ m) U).mul (B.fullLayerJetPolynomial_regular hU hK.isClosed q hq a ha ha0 i.1.val i.2)
  have hD (i : Fin (M + 1) × LayerJetIndex n) (y : Y) (hy : y ∈ K) :
      (Q i y).natDegree < m + 2 * M + 3 := by
    have hd := B.fullLayerJetPolynomial_degree hU hK.isClosed q hq a ha ha0 i.1.val i.2 (hKU hy)
    have he : (Q i y).natDegree ≤ m + (2 * i.1.val + 2) :=
      natDegree_mul_le.trans (add_le_add (natDegree_X_pow_le m) hd)
    exact he.trans_lt (by have hi := i.1.isLt; omega)
  obtain ⟨c, C, hc, hC, hb⟩ := exists_uniform_finite_profile_exp_bound hK hKU B.kappa_smooth B.kappa_pos
    Q hQ (fun _ => m + 2 * M + 3) hD
  refine ⟨c, C, hc, hC, ?_⟩
  intro j jet y hy s hs
  have he : ‖polynomialProfile (B.kappa y) (Q (j, jet) y) s‖ =
      s ^ m * ‖polynomialProfile (B.kappa y) (B.fullLayerJetPolynomial hU hK.isClosed q hq a j.val jet y) s‖ := by
    change ‖polynomialProfile (B.kappa y) (X ^ m * B.fullLayerJetPolynomial hU hK.isClosed q hq a j.val jet y) s‖ = _
    rw [polynomialProfile_X_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs]
  rw [← he]
  exact hb (j, jet) y hy s hs

theorem fullLayerJet_normal_read {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) {K : Set Y} (hK : IsClosed K)
    (q : ℕ → Y → ℂ) (hq : ∀ j, ContDiffOn ℝ ∞ (q j) U)
    (a : Y → ℂ) (j : ℕ) (y : Y) (s : ℝ) :
    polynomialProfile (B.kappa y) (B.fullLayerJetPolynomial hU hK q hq a j (.inr (.inl ())) y) s =
      splitNormal (B.fullProfile hU hK q hq a j) y s := by
  change polynomialProfile (B.kappa y) (profileDerivative (B.kappa y) (B.fullLayerPolynomial hU hK q hq a j y)) s =
    deriv (polynomialProfile (B.kappa y) (B.fullLayerPolynomial hU hK q hq a j y)) s
  rw [deriv_polynomialProfile]

theorem fullLayerJet_tangent_read {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) {K : Set Y} (hK : IsClosed K) (q : ℕ → Y → ℂ)
    (hq : ∀ j, ContDiffOn ℝ ∞ (q j) U) (a : Y → ℂ)
    (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0) (j : ℕ) {y : Y} (hy : y ∈ U) (s : ℝ) (i : Fin n) :
    polynomialProfile (B.kappa y) (B.fullLayerJetPolynomial hU hK q hq a j (.inr (.inr (.inl i))) y) s =
      splitFirst (B.fullProfile hU hK q hq a j) y s i :=
  (fderiv_polynomialProfile_direction hU (B.fullLayerPolynomial_properties hU hK q hq a ha ha0 j).1
    B.kappa_smooth (2 * j) (B.fullLayerPolynomial_properties hU hK q hq a ha ha0 j).2.1 hy s (e i)).symm

theorem fullLayerJet_second_read {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) {K : Set Y} (hK : IsClosed K) (q : ℕ → Y → ℂ)
    (hq : ∀ j, ContDiffOn ℝ ∞ (q j) U) (a : Y → ℂ)
    (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0) (j : ℕ) {y : Y} (hy : y ∈ U) (s : ℝ) (i l : Fin n) :
    polynomialProfile (B.kappa y) (B.fullLayerJetPolynomial hU hK q hq a j (.inr (.inr (.inr (i, l)))) y) s =
      splitSecond (B.fullProfile hU hK q hq a j) y s i l :=
  (fderiv_twice_polynomialProfile_direction hU (B.fullLayerPolynomial_properties hU hK q hq a ha ha0 j).1
    B.kappa_smooth (2 * j) (B.fullLayerPolynomial_properties hU hK q hq a ha ha0 j).2.1 hy s (e i) (e l)).symm

theorem exists_uniform_actual_fullLayerJet_moment_exp_bound {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) {K : Set Y} (hK : IsCompact K) (hKU : K ⊆ U) (q : ℕ → Y → ℂ)
    (hq : ∀ j, ContDiffOn ℝ ∞ (q j) U) (a : Y → ℂ)
    (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0) (M m : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ j : ℕ, j ≤ M → ∀ y ∈ K, ∀ s : ℝ, 0 ≤ s →
      s ^ m * ‖B.fullProfile hU hK.isClosed q hq a j (y, s)‖ ≤ C * Real.exp (-c * s) ∧
      s ^ m * ‖splitNormal (B.fullProfile hU hK.isClosed q hq a j) y s‖ ≤ C * Real.exp (-c * s) ∧
      (∀ i, s ^ m * ‖splitFirst (B.fullProfile hU hK.isClosed q hq a j) y s i‖ ≤ C * Real.exp (-c * s)) ∧
      (∀ i l, s ^ m * ‖splitSecond (B.fullProfile hU hK.isClosed q hq a j) y s i l‖ ≤ C * Real.exp (-c * s)) := by
  obtain ⟨c, C, hc, hC, hb⟩ := B.exists_uniform_fullLayerJet_moment_exp_bound hU hK hKU q hq a ha ha0 M m
  refine ⟨c, C, hc, hC, ?_⟩
  intro j hj y hy s hs
  let J : Fin (M + 1) := ⟨j, by omega⟩
  refine ⟨hb J (.inl ()) y hy s hs, ?_, ?_, ?_⟩
  · have he := hb J (.inr (.inl ())) y hy s hs
    rw [B.fullLayerJet_normal_read] at he
    exact he
  · intro i
    have he := hb J (.inr (.inr (.inl i))) y hy s hs
    rw [B.fullLayerJet_tangent_read hU hK.isClosed q hq a ha ha0 j (hKU hy) s i] at he
    exact he
  · intro i l
    have he := hb J (.inr (.inr (.inr (i, l)))) y hy s hs
    rw [B.fullLayerJet_second_read hU hK.isClosed q hq a ha ha0 j (hKU hy) s i l] at he
    exact he
theorem exists_full_cutoff_defect_bound {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) {K : Set Y} (hK : IsCompact K) (hKU : K ⊆ U)
    (q : ℕ → Y → ℂ) (hq : ∀ j, ContDiffOn ℝ ∞ (q j) U)
    (a : Y → ℂ) (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0)
    (η : ContDiffBump (0 : ℝ)) {T : ℝ} (hT : 0 ≤ T) (M N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, j ≤ M → ∀ y ∈ K, ∀ t : ℝ, 0 ≤ t →
      ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ τ : ℂ, ‖τ‖ ≤ T →
      ‖scaledCutoffDefect τ η h (B.fullProfile hU hK.isClosed q hq a j) y t‖ ≤ C * h ^ N := by
  obtain ⟨c, J, hc, hJ, hb⟩ := B.exists_uniform_actual_fullLayerJet_moment_exp_bound hU hK hKU q hq a ha ha0 M 0
  obtain ⟨D, hD, hDb⟩ := exists_cutoff_two_jet_bound η
  let Q : ℝ := J * (N.factorial : ℝ) / (c * η.rIn) ^ N
  have hQ : 0 ≤ Q := div_nonneg (mul_nonneg hJ (Nat.cast_nonneg _)) (pow_nonneg (mul_pos hc η.rIn_pos).le N)
  let W : ℝ := D + T / 2 * D + 2 * D
  have hW : 0 ≤ W := by dsimp [W]; positivity
  refine ⟨W * Q, mul_nonneg hW hQ, ?_⟩
  intro j hj y hy t ht h hh hh1 τ hτ
  by_cases hzero : deriv η t = 0 ∧ deriv (deriv η) t = 0
  · let V := B.fullProfile hU hK.isClosed q hq a j
    let J₀ := max ‖V (y, t / h)‖ ‖splitNormal V y (t / h)‖
    have hJ₀ : 0 ≤ J₀ := (norm_nonneg _).trans (le_max_left ..)
    have hz := scaledCutoffDefect_bound hh.le hh1 (η := η) (B := 0) le_rfl hT hJ₀ hτ V y t
      (by simp [hzero.1]) (by simp [hzero.2]) (le_max_left ..) (le_max_right ..)
    simp only [mul_zero, add_zero, zero_mul] at hz
    exact hz.trans (by positivity)
  · have haway : η.rIn ≤ t := cutoff_derivative_physical_distance η ht (by tauto)
    obtain ⟨hv, hn, hd, hdd⟩ := hb j hj y hy (t / h) (div_nonneg ht hh.le)
    simp only [pow_zero, one_mul] at hv hn
    have hv' := norm_exp_tail_bound hJ hc η.rIn_pos hh haway hv N
    have hn' := norm_exp_tail_bound hJ hc η.rIn_pos hh haway hn N
    have he := scaledCutoffDefect_bound hh.le hh1 hD hT (mul_nonneg hQ (pow_nonneg hh.le N))
      hτ (B.fullProfile hU hK.isClosed q hq a j) y t (hDb t).2.1 (hDb t).2.2 hv' hn'
    exact he.trans_eq (by dsimp [W]; ring)

theorem exists_full_taylor_operator_error_bound
    (A₀ : H → Matrix (Fin n) (Fin n) ℝ) (τ₀ : H → ℂ)
    (c₀ : H → Fin n → ℂ) {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) {K : Set Y} (hK : IsCompact K) (hKU : K ⊆ U)
    (q : ℕ → Y → ℂ) (hq : ∀ j, ContDiffOn ℝ ∞ (q j) U)
    (a : Y → ℂ) (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0)
    (M : ℕ) {r CT : ℝ} (hCT : 0 ≤ CT) (he : LayerCoefficientTaylorError A₀ τ₀ c₀ B K r M CT) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, j ≤ M → ∀ z : H,
      z.1 ∈ K → z.2 ∈ Icc (0 : ℝ) r →
      ∀ h : ℝ, 0 < h → h ≤ 1 →
      ‖conjugatedSplitOperator (Matrix.of (fun i l => (A₀ z i l : ℂ))) (τ₀ z)
          (fun i => c₀ z i) ξ h (B.fullProfile hU hK.isClosed q hq a j)
          z.1 (z.2 / h) -
        conjugatedSplitOperator (B.matrixTaylor M z.1 z.2)
          (B.normalTaylor M z.1 z.2)
          (B.tangentTaylor M z.1 z.2) ξ h (B.fullProfile hU hK.isClosed q hq a j)
          z.1 (z.2 / h)‖ ≤ C * h ^ (M + 1) := by
  obtain ⟨c, J, hc, hJ, hb⟩ := B.exists_uniform_actual_fullLayerJet_moment_exp_bound hU hK hKU q hq a ha ha0 M (M + 1)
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
    ξ hh.le hh1 (by positivity : 0 ≤ CT * J * h ^ (M + 1)) (B.fullProfile hU hK.isClosed q hq a j) y s
    (fun i l => hp (hA i l) hv') (hp hτ hn')
    (fun i l => hp (hA i l) (hd' l)) (fun i => hp (hc' i) hv')
    (fun i l => hp (hA i l) (hdd' i l)) (fun i => hp (hc' i) (hd' i))
  exact hbound.trans_eq (by ring)


@[expose] def potentialTaylor (q : ℕ → Y → ℂ) (M : ℕ) (y : Y) (t : ℝ) : ℂ :=
  ∑ j ∈ range (M + 1), (t : ℂ) ^ j * q j y

theorem potential_gap_profile
    (q : ℕ → Y → ℂ) (M k : ℕ) (P : Y → ℂ[X]) (y : Y) (κ h s : ℝ) :
    (∑ l ∈ range (M + 3), if 0 < l then (h ^ l : ℂ) *
      polynomialProfile κ (potentialForcing (truncatedPotential q M) (k + l) k P y) s else 0) =
      (h : ℂ) ^ 2 * potentialTaylor q M y (h * s) * polynomialProfile κ (P y) s := by
  let F (l : ℕ) := polynomialProfile κ (monomial (l - 2) (q (l - 2) y) * P y) s
  have he (l : ℕ) : (if 0 < l then (h ^ l : ℂ) *
      polynomialProfile κ (potentialForcing (truncatedPotential q M) (k + l) k P y) s else 0) =
      if 2 ≤ l then (h : ℂ) ^ l * (if l - 2 ≤ M then F l else 0) else 0 := by
    unfold potentialForcing
    rw [show k + l - k = l by omega]
    by_cases h2 : 2 ≤ l
    · have h0 : 0 < l := by omega
      by_cases hM : l - 2 ≤ M
      · simp [h2, h0, hM, truncatedPotential, F]
      · simp [h2, h0, hM, truncatedPotential, polynomialProfile_zero]
    · by_cases h0 : 0 < l <;> simp [h2, h0, polynomialProfile_zero]
  simp_rw [he]
  rw [shifted_truncated_action_sum M 2 (by omega)]
  unfold potentialTaylor
  rw [mul_assoc, sum_mul]
  congr 1
  apply sum_congr rfl
  intro j hj
  simp only [F, Nat.add_sub_cancel, ← C_mul_X_pow_eq_monomial, mul_assoc,
    polynomialProfile_C_mul, polynomialProfile_X_mul, Complex.ofReal_mul, mul_pow]
  ring

theorem fullResidualProfile_eq_TaylorOperator_sum {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) {K : Set Y} (hK : IsClosed K) (q : ℕ → Y → ℂ)
    (hq : ∀ j, ContDiffOn ℝ ∞ (q j) U) (a : Y → ℂ)
    (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0)
    (M : ℕ) {y : Y} (hy : y ∈ U) (h s : ℝ) :
    B.fullResidualProfile hU hK q hq a M h (y, s) = ∑ k ∈ range (M + 1), (h ^ k : ℂ) *
      (conjugatedSplitOperator (B.matrixTaylor M y (h * s)) (B.normalTaylor M y (h * s))
        (B.tangentTaylor M y (h * s)) ξ h (B.fullProfile hU hK q hq a k) y s +
       (h : ℂ) ^ 2 * potentialTaylor q M y (h * s) * B.fullProfile hU hK q hq a k (y, s)) := by
  rw [B.fullResidualProfile_eq_double_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  let P := B.fullLayerPolynomial hU hK q hq a k
  have hp := B.fullLayerPolynomial_properties hU hK q hq a ha ha0 k
  unfold fullProfile
  rw [B.conjugatedTaylor_profile hU M k hp.1 hp.2.1 hy h s,
    ← potential_gap_profile q M k P y (B.kappa y) h s]
  rw [mul_add, mul_add, add_assoc, mul_sum, mul_sum, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro l hl
  by_cases hp : 0 < l
  · simp only [ite_eq_left hp, pow_add]
    change _ * polynomialProfile _ (_ + _) _ = _
    rw [polynomialProfile_add]
    ring
  · simp [hp]

theorem exists_full_uncut_scalar_residual_bound
    (A₀ : H → Matrix (Fin n) (Fin n) ℝ) (τ₀ : H → ℂ)
    (c₀ : H → Fin n → ℂ) {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) {K : Set Y} (hK : IsCompact K) (hKU : K ⊆ U)
    (Q : H → ℂ) (q : ℕ → Y → ℂ) (hq : ∀ j, ContDiffOn ℝ ∞ (q j) U)
    (a : Y → ℂ) (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0)
    (M : ℕ) {r CT : ℝ} (hCT : 0 ≤ CT) (he : LayerCoefficientTaylorError A₀ τ₀ c₀ B K r M CT)
    {CQ : ℝ} (hCQ : 0 ≤ CQ)
    (hQ : ∀ z : H, z.1 ∈ K → z.2 ∈ Icc (0 : ℝ) r →
      ‖Q z - potentialTaylor q M z.1 z.2‖ ≤ CQ * z.2 ^ (M + 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : H,
      z.1 ∈ K → z.2 ∈ Icc (0 : ℝ) r →
      ∀ h : ℝ, 0 < h → h ≤ 1 →
      ‖∑ j ∈ Finset.range (M + 1), (h ^ j : ℂ) *
        (conjugatedSplitOperator (Matrix.of (fun i l => (A₀ z i l : ℂ))) (τ₀ z)
          (fun i => c₀ z i) ξ h (B.fullProfile hU hK.isClosed q hq a j)
          z.1 (z.2 / h) + (h : ℂ) ^ 2 * Q z * (B.fullProfile hU hK.isClosed q hq a j) (z.1, z.2 / h))‖ ≤ C * h ^ (M + 1) := by
  obtain ⟨C₀, hC₀, hb₀⟩ := B.fullResidualProfile_bound hU hK hKU q hq a ha ha0 M
  obtain ⟨C₁, hC₁, hb₁⟩ := B.exists_full_taylor_operator_error_bound A₀ τ₀ c₀ hU hK hKU q hq a ha ha0 M hCT he
  obtain ⟨δ, J, hδ, hJ, hjet⟩ := B.exists_uniform_actual_fullLayerJet_moment_exp_bound
    hU hK hKU q hq a ha ha0 M (M + 1)
  refine ⟨C₀ + (M + 1 : ℕ) * (C₁ + CQ * J), by positivity, ?_⟩
  intro z hz ht h hh hh1
  let y := z.1
  let t := z.2
  let s := t / h
  let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of (fun i l => (A₀ z i l : ℂ))
  let T (j : ℕ) := conjugatedSplitOperator (B.matrixTaylor M y t) (B.normalTaylor M y t)
    (B.tangentTaylor M y t) ξ h (B.fullProfile hU hK.isClosed q hq a j) y s +
    (h : ℂ) ^ 2 * potentialTaylor q M y t * B.fullProfile hU hK.isClosed q hq a j (y, s)
  let V (j : ℕ) := conjugatedSplitOperator A (τ₀ z)
    (fun i => c₀ z i) ξ h (B.fullProfile hU hK.isClosed q hq a j) y s +
    (h : ℂ) ^ 2 * Q z * B.fullProfile hU hK.isClosed q hq a j (y, s)
  have hts : h * s = t := by dsimp [s]; field_simp
  have heq : (∑ j ∈ Finset.range (M + 1), (h ^ j : ℂ) * V j) =
      B.fullResidualProfile hU hK.isClosed q hq a M h (y, s) + ∑ j ∈ Finset.range (M + 1), (h ^ j : ℂ) * (V j - T j) := by
    rw [B.fullResidualProfile_eq_TaylorOperator_sum hU hK.isClosed q hq a ha ha0 M (hKU hz) h s, hts, ← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    change (h ^ j : ℂ) * V j = (h ^ j : ℂ) * T j + (h ^ j : ℂ) * (V j - T j)
    ring
  have heach (j : ℕ) (hj : j ∈ Finset.range (M + 1)) :
      ‖(h ^ j : ℂ) * (V j - T j)‖ ≤ (C₁ + CQ * J) * h ^ (M + 1) := by
    have hp : ‖(h ^ j : ℂ)‖ ≤ 1 := by
      simpa only [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh] using
        pow_le_one₀ (n := j) hh.le hh1
    have hjM : j ≤ M := by have hj' := Finset.mem_range.mp hj; omega
    have hs : 0 ≤ s := div_nonneg ht.1 hh.le
    have hv := (hjet j hjM y hz s hs).1
    have hmoment : s ^ (M + 1) * ‖B.fullProfile hU hK.isClosed q hq a j (y, s)‖ ≤ J :=
      hv.trans (by
        have he := Real.exp_le_one_iff.mpr (show -δ * s ≤ 0 by nlinarith)
        simpa only [mul_one] using mul_le_mul_of_nonneg_left he hJ)
    have hproduct := coefficient_jet_product_bound (M + 1) hCQ hh.le hts.symm
      (hQ z hz ht) hmoment
    have hpot : ‖(h : ℂ) ^ 2 * (Q z - potentialTaylor q M y t) *
        B.fullProfile hU hK.isClosed q hq a j (y, s)‖ ≤ CQ * J * h ^ (M + 1) := by
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
      rw [mul_assoc]
      exact (mul_le_mul (pow_le_one₀ hh.le hh1) hproduct (by positivity)
        (by positivity)).trans_eq (one_mul _)
    have hVT : ‖V j - T j‖ ≤ (C₁ + CQ * J) * h ^ (M + 1) := by
      have hjt := hb₁ j hjM z hz ht h hh hh1
      let J₀ := conjugatedSplitOperator A (τ₀ z) (fun i => c₀ z i) ξ h
        (B.fullProfile hU hK.isClosed q hq a j) y s
      let J₁ := conjugatedSplitOperator (B.matrixTaylor M y t) (B.normalTaylor M y t)
        (B.tangentTaylor M y t) ξ h (B.fullProfile hU hK.isClosed q hq a j) y s
      change ‖J₀ - J₁‖ ≤ _ at hjt
      have hv : V j - T j = (J₀ - J₁) + (h : ℂ) ^ 2 * (Q z - potentialTaylor q M y t) *
          B.fullProfile hU hK.isClosed q hq a j (y, s) := by
        change (J₀ + _) - (J₁ + _) = _
        ring
      rw [hv]
      exact ((norm_add_le _ _).trans (add_le_add hjt hpot)).trans_eq (by ring)
    calc
      _ ≤ 1 * ((C₁ + CQ * J) * h ^ (M + 1)) := by
        rw [norm_mul]
        exact mul_le_mul hp hVT (norm_nonneg _) (by positivity)
      _ = _ := one_mul _
  change ‖∑ j ∈ Finset.range (M + 1), (h ^ j : ℂ) * V j‖ ≤ _
  rw [heq]
  calc
    _ ≤ ‖B.fullResidualProfile hU hK.isClosed q hq a M h (y, s)‖ + ‖∑ j ∈ Finset.range (M + 1), (h ^ j : ℂ) * (V j - T j)‖ := norm_add_le _ _
    _ ≤ C₀ * h ^ (M + 1) + ∑ j ∈ Finset.range (M + 1), (C₁ + CQ * J) * h ^ (M + 1) := by
      apply add_le_add (hb₀ y hz h hh hh1 s (div_nonneg ht.1 hh.le))
      exact (norm_sum_le _ _).trans (sum_le_sum heach)
    _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]; ring


theorem exists_full_cutoff_scalar_residual_bound
    (A₀ : H → Matrix (Fin n) (Fin n) ℝ) (τ₀ : H → ℂ)
    (c₀ : H → Fin n → ℂ) {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) {K : Set Y} (hK : IsCompact K) (hKU : K ⊆ U)
    (Q : H → ℂ) (q : ℕ → Y → ℂ) (hq : ∀ j, ContDiffOn ℝ ∞ (q j) U)
    (a : Y → ℂ) (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0)
    (η : ContDiffBump (0 : ℝ)) (M : ℕ) {CT T : ℝ} (hCT : 0 ≤ CT) (hT : 0 ≤ T)
    (he : LayerCoefficientTaylorError A₀ τ₀ c₀ B K η.rOut M CT)
    {CQ : ℝ} (hCQ : 0 ≤ CQ)
    (hQ : ∀ z : H, z.1 ∈ K → z.2 ∈ Icc (0 : ℝ) η.rOut →
      ‖Q z - potentialTaylor q M z.1 z.2‖ ≤ CQ * z.2 ^ (M + 1))
    (hS : ∀ z : H, z.1 ∈ K →
      z.2 ∈ Icc (0 : ℝ) η.rOut → ∀ i l, A₀ z i l = A₀ z l i)
    (hτ : ∀ z : H, z.1 ∈ K →
      z.2 ∈ Icc (0 : ℝ) η.rOut → ‖τ₀ z‖ ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : H,
      z.1 ∈ K → z.2 ∈ Icc (0 : ℝ) η.rOut →
      ∀ h : ℝ, 0 < h → h ≤ 1 →
      ‖∑ j ∈ Finset.range (M + 1), (h ^ j : ℂ) * ((h : ℂ) ^ 2 *
        (complexSplitOperator (Matrix.of (fun i l => (A₀ z i l : ℂ))) (τ₀ z)
          (fun i => c₀ z i)
          (normalCutoffWave η (scaledPlaneWave ξ h (B.fullProfile hU hK.isClosed q hq a j)))
          z.1 z.2 + Q z * normalCutoffWave η (scaledPlaneWave ξ h (B.fullProfile hU hK.isClosed q hq a j)) z))‖ ≤ C * h ^ (M + 1) := by
  obtain ⟨C₀, hC₀, hb₀⟩ := B.exists_full_uncut_scalar_residual_bound A₀ τ₀ c₀ hU hK hKU Q q hq a ha ha0 M hCT he hCQ hQ
  obtain ⟨C₁, hC₁, hb₁⟩ := B.exists_full_cutoff_defect_bound hU hK hKU q hq a ha ha0 η hT M (M + 1)
  refine ⟨C₀ + (M + 1 : ℕ) * C₁, by positivity, ?_⟩
  intro z hz ht h hh hh1
  let y := z.1
  let t := z.2
  let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of (fun i l => (A₀ z i l : ℂ))
  let c : Fin n → ℂ := fun i => c₀ z i
  let V (j : ℕ) := conjugatedSplitOperator A (τ₀ z) c ξ h (B.fullProfile hU hK.isClosed q hq a j) y (t / h) +
    (h : ℂ) ^ 2 * Q z * B.fullProfile hU hK.isClosed q hq a j (y, t / h)
  let E (j : ℕ) := scaledCutoffDefect (τ₀ z) η h (B.fullProfile hU hK.isClosed q hq a j) y t
  have hsymm : ∀ i l, A i l = A l i := by
    intro i l
    exact congrArg Complex.ofReal (hS z hz ht i l)
  have heq : (∑ j ∈ Finset.range (M + 1), (h ^ j : ℂ) * ((h : ℂ) ^ 2 *
      (complexSplitOperator A (τ₀ z) c (normalCutoffWave η (scaledPlaneWave ξ h (B.fullProfile hU hK.isClosed q hq a j))) y t +
      Q z * normalCutoffWave η (scaledPlaneWave ξ h (B.fullProfile hU hK.isClosed q hq a j)) z))) =
      tangentialWave ξ h y * ((η t : ℂ) * (∑ j ∈ Finset.range (M + 1), (h ^ j : ℂ) * V j) +
        ∑ j ∈ Finset.range (M + 1), (h ^ j : ℂ) * E j) := by
    rw [mul_add, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [mul_add, complexSplitOperator_scaledCutoff A hsymm (τ₀ z) c ξ η.contDiff hh.ne'
      (B.fullProfile_contDiff hU hK.isClosed q hq a hKU ha ha0 j)]
    change _ = tangentialWave ξ h y * ((η t : ℂ) * ((h ^ j : ℂ) * V j)) +
      tangentialWave ξ h y * ((h ^ j : ℂ) * E j)
    simp only [V, E, normalCutoffWave, scaledPlaneWave, y, t]
    ring
  have heach (j : ℕ) (hj : j ∈ Finset.range (M + 1)) : ‖(h ^ j : ℂ) * E j‖ ≤ C₁ * h ^ (M + 1) := by
    have hjM : j ≤ M := by have hhj := Finset.mem_range.mp hj; omega
    have hp : ‖(h ^ j : ℂ)‖ ≤ 1 := by
      simpa only [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh] using pow_le_one₀ (n := j) hh.le hh1
    have hτ' : ‖τ₀ z‖ ≤ T := hτ z hz ht
    rw [norm_mul]
    exact (mul_le_mul hp (hb₁ j hjM y hz t ht.1 h hh hh1 (τ₀ z) hτ')
      (norm_nonneg _) (by positivity)).trans_eq (one_mul _)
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


namespace CalderonPatch.BoundaryLayer.BoundaryLayerCoefficients

variable {n : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin n)
local notation "H" => Y × ℝ

@[expose] def fullWave {ξ : Fin n → ℝ} {U K : Set Y}
    (B : BoundaryLayerCoefficients ξ U) (hU : IsOpen U) (hK : IsClosed K)
    (q : ℕ → Y → ℂ) (hq : ∀ j, ContDiffOn ℝ ∞ (q j) U) (a : Y → ℂ)
    (η : ContDiffBump (0 : ℝ)) (M : ℕ) (h : ℝ) (p : H) : ℂ :=
  ∑ j ∈ range (M + 1), (h ^ j : ℂ) *
    normalCutoffWave η (scaledPlaneWave ξ h (B.fullProfile hU hK q hq a j)) p

theorem complexSplitOperator_fullWave {ξ : Fin n → ℝ} {U K : Set Y}
    (B : BoundaryLayerCoefficients ξ U) (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (q : ℕ → Y → ℂ) (hq : ∀ j, ContDiffOn ℝ ∞ (q j) U) (a : Y → ℂ)
    (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0)
    (η : ContDiffBump (0 : ℝ)) (M : ℕ) (h : ℝ) (A : Matrix (Fin n) (Fin n) ℂ)
    (τ : ℂ) (c : Fin n → ℂ) (y : Y) (t : ℝ) :
    complexSplitOperator A τ c (B.fullWave hU hK q hq a η M h) y t =
      ∑ j ∈ range (M + 1), (h ^ j : ℂ) *
        complexSplitOperator A τ c
          (normalCutoffWave η (scaledPlaneWave ξ h (B.fullProfile hU hK q hq a j))) y t := by
  unfold fullWave
  have hP (j : ℕ) :
      ContDiff ℝ ∞ (normalCutoffWave η (scaledPlaneWave ξ h (B.fullProfile hU hK q hq a j))) :=
    contDiff_normalCutoffWave η.contDiff
      (contDiff_scaledPlaneWave ξ h (B.fullProfile_contDiff hU hK q hq a hKU ha ha0 j))
  rw [complexSplitOperator_sum _ (fun j _ => contDiff_const.mul (hP j))]
  exact sum_congr rfl fun j _ => complexSplitOperator_const_mul _ (hP j) A τ c y t

end CalderonPatch.BoundaryLayer.BoundaryLayerCoefficients

open CalderonPatch.BoundaryLayer

namespace LocalCalderon.GlobalN1

variable {d : ℕ}
local notation "Y" => E d
local notation "H" => Y × ℝ

/-- The full transport system cancels the signed physical residual to arbitrary finite order. -/
theorem exists_cutoff_scalar_residual_with_potential
    (T : H → Matrix (Fin d) (Fin d) ℝ)
    (τ : H → ℂ) (c : H → Fin d → ℂ) (Q : H → ℂ)
    {ξ : Fin d → ℝ} (hξ : ξ ≠ 0)
    {O : Set H} (hO : IsOpen O) {U : Set Y} (hUo : IsOpen U)
    (hU : MapsTo (fun y : Y => (y, (0 : ℝ))) U O)
    (hT : ∀ i j, ContDiffOn ℝ ∞ (fun z => T z i j) O)
    (hτ : ContDiffOn ℝ ∞ τ O) (hc : ∀ i, ContDiffOn ℝ ∞ (fun z => c z i) O)
    (hQ : ContDiffOn ℝ ∞ Q O)
    (hSym : ∀ z ∈ O, ∀ i j, T z i j = T z j i) (hp : ∀ y ∈ U, (T (y, 0)).PosDef)
    {K : Set Y} (hK : IsCompact K) (hKU : K ⊆ U)
    (a : Y → ℂ) (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0)
    (η : ContDiffBump (0 : ℝ)) (hrect : K ×ˢ Icc (0 : ℝ) η.rOut ⊆ O) (M : ℕ) :
    let B := boundaryLayerCoeffsOfSplit T τ c hξ hO hU hT hτ hc hSym hp
    let W := fun h => B.fullWave hUo hK.isClosed (normalTaylorCoeff Q)
      (normalTaylorCoeff_smooth hO hQ hU) a η M h
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : H, p.1 ∈ K → p.2 ∈ Icc (0 : ℝ) η.rOut →
      ∀ h : ℝ, 0 < h → h ≤ 1 →
        ‖(h : ℂ) ^ 2 * (complexSplitOperator ((T p).map (Complex.ofReal : ℝ → ℂ)) (τ p) (c p)
          (W h) p.1 p.2 + Q p * W h p)‖ ≤ C * h ^ (M + 1) := by
  dsimp only
  let B := boundaryLayerCoeffsOfSplit T τ c hξ hO hU hT hτ hc hSym hp
  let q := normalTaylorCoeff Q
  have hq := normalTaylorCoeff_smooth hO hQ hU
  obtain ⟨CT, hCT, hTaylor⟩ :=
    splitCoefficientTaylorError T τ c hξ hO hU hT hτ hc hSym hp hK η.rOut_pos hrect M
  obtain ⟨CQ, hCQ, hQTaylor⟩ := exists_uniform_normal_taylor_bound hO hQ hK η.rOut_pos hrect M
  have hQTaylor' (p : H) (hy : p.1 ∈ K) (ht : p.2 ∈ Icc (0 : ℝ) η.rOut) :
      ‖Q p - BoundaryLayerCoefficients.potentialTaylor q M p.1 p.2‖ ≤ CQ * p.2 ^ (M + 1) := by
    rw [BoundaryLayerCoefficients.potentialTaylor, show q = normalTaylorCoeff Q from rfl,
      normalTaylorCoeff_eval]
    exact hQTaylor p.1 hy p.2 ht
  have hcompact : IsCompact (K ×ˢ Icc (0 : ℝ) η.rOut) := hK.prod isCompact_Icc
  obtain ⟨Cτ, hτb⟩ := hcompact.exists_bound_of_continuousOn (hτ.continuousOn.mono hrect)
  have hτb' (p : H) (hy : p.1 ∈ K) (ht : p.2 ∈ Icc (0 : ℝ) η.rOut) :
      ‖τ p‖ ≤ max Cτ 0 := (hτb p ⟨hy, ht⟩).trans (le_max_left ..)
  obtain ⟨C, hC, hb⟩ := B.exists_full_cutoff_scalar_residual_bound T τ c hUo hK hKU
    Q q hq a ha ha0 η M hCT (le_max_right ..) hTaylor hCQ hQTaylor'
    (fun p hy ht => hSym p (hrect ⟨hy, ht⟩)) hτb'
  refine ⟨C, hC, ?_⟩
  intro p hy ht h hh hh₁
  change ‖(h : ℂ) ^ 2 * (complexSplitOperator ((T p).map (Complex.ofReal : ℝ → ℂ)) (τ p) (c p)
    (B.fullWave hUo hK.isClosed q hq a η M h) p.1 p.2 +
      Q p * B.fullWave hUo hK.isClosed q hq a η M h p)‖ ≤ _
  rw [B.complexSplitOperator_fullWave hUo hK.isClosed hKU q hq a ha ha0]
  unfold BoundaryLayerCoefficients.fullWave
  simp only [mul_add, mul_sum, ← sum_add_distrib]
  refine (le_of_eq ?_).trans (hb p hy ht h hh hh₁)
  rw [show (T p).map (Complex.ofReal : ℝ → ℂ) = Matrix.of (fun i l => (T p i l : ℂ)) from rfl]
  congr 1
  apply sum_congr rfl
  intro j hj
  ring

end LocalCalderon.GlobalN1
