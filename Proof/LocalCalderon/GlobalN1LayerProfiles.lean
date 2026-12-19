module

public import Mathlib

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

open Set Filter Topology
namespace CalderonPatch.BoundaryLayer

def finitePolynomial (N : ℕ) (c : ℕ → ℂ) (s : ℝ) : ℂ :=
  ∑ j ∈ Finset.range N, s ^ j • c j

def finitePrimitive (N : ℕ) (c : ℕ → ℂ) (s : ℝ) : ℂ :=
  ∑ j ∈ Finset.range N, (s ^ (j + 1) / (j + 1 : ℝ)) • c j

theorem finitePrimitive_zero (N : ℕ) (c : ℕ → ℂ) : finitePrimitive N c 0 = 0 := by
  simp [finitePrimitive]

theorem hasDerivAt_finitePrimitive (N : ℕ) (c : ℕ → ℂ) (s : ℝ) :
    HasDerivAt (finitePrimitive N c) (finitePolynomial N c s) s := by
  unfold finitePrimitive finitePolynomial
  apply HasDerivAt.fun_sum
  intro j hj
  have hn : (j + 1 : ℝ) ≠ 0 := by positivity
  have hd := ((hasDerivAt_pow (j + 1) s).div_const (j + 1 : ℝ)).smul_const (c j)
  convert hd using 1
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  rw [mul_div_cancel_left₀ _ hn]

def integratedProfile (κ : ℝ) (c0 : ℂ) (N : ℕ) (c : ℕ → ℂ) (s : ℝ) : ℂ :=
  Real.exp (-κ * s) • (c0 + finitePrimitive N c s)

theorem integratedProfile_zero (κ : ℝ) (c0 : ℂ) (N : ℕ) (c : ℕ → ℂ) :
    integratedProfile κ c0 N c 0 = c0 := by
  simp [integratedProfile, finitePrimitive_zero]

theorem hasDerivAt_integratedProfile (κ : ℝ) (c0 : ℂ) (N : ℕ) (c : ℕ → ℂ) (s : ℝ) :
    HasDerivAt (integratedProfile κ c0 N c)
      (Real.exp (-κ * s) • finitePolynomial N c s - κ • integratedProfile κ c0 N c s) s := by
  have he : HasDerivAt (fun t : ℝ => Real.exp (-κ * t))
      ((-κ * Real.exp (-κ * s)) : ℝ) s := by
    convert ((hasDerivAt_id s).const_mul (-κ)).exp using 1 <;> simp [mul_comm]
  have hp := (hasDerivAt_finitePrimitive N c s).const_add c0
  convert he.smul hp using 1
  · funext t
    simp only [integratedProfile, Pi.smul_apply', neg_mul]
  · simp only [integratedProfile, sub_eq_add_neg, smul_smul, ← neg_smul, neg_mul]

theorem deriv_integratedProfile_zero (κ : ℝ) (c0 : ℂ) (N : ℕ) (c : ℕ → ℂ) :
    deriv (integratedProfile κ c0 N c) 0 = finitePolynomial N c 0 - κ • c0 := by
  simpa only [mul_zero, Real.exp_zero, one_smul, integratedProfile_zero] using
    (hasDerivAt_integratedProfile κ c0 N c 0).deriv

theorem pow_mul_exp_neg_mul_le {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (m : ℕ) :
    s ^ m * Real.exp (-a * s) ≤ (m.factorial : ℝ) / a ^ m := by
  have hfac : 0 < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have h0 := Real.pow_div_factorial_le_exp (a * s) (mul_nonneg ha.le hs) m
  have h1 := (div_le_iff₀ hfac).mp h0
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-a * s))
  have hcancel : Real.exp (a * s) * (m.factorial : ℝ) * Real.exp (-a * s) = m.factorial := by
    rw [mul_right_comm, ← Real.exp_add]
    simp
  rw [hcancel, mul_pow] at h2
  apply (le_div_iff₀ (pow_pos ha m)).mpr
  nlinarith [h2]

theorem exp_neg_div_le_mul_pow {a h : ℝ} (ha : 0 < a) (hh : 0 < h) (m : ℕ) :
    Real.exp (-a / h) ≤ (m.factorial : ℝ) / a ^ m * h ^ m := by
  have h0 := pow_mul_exp_neg_mul_le ha (inv_nonneg.mpr hh.le) m
  have h1 : (h ^ m)⁻¹ * Real.exp (-a / h) ≤ (m.factorial : ℝ) / a ^ m := by
    simpa only [inv_pow, div_eq_mul_inv] using h0
  have hp : 0 < h ^ m := pow_pos hh m
  have h2 := mul_le_mul_of_nonneg_left h1 hp.le
  rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul] at h2
  simpa only [mul_comm] using h2

theorem exp_neg_div_div_pow_le {a h : ℝ} (ha : 0 < a) (hh : 0 < h) (K d : ℕ) :
    Real.exp (-a / h) / h ^ d ≤ ((K + d).factorial : ℝ) / a ^ (K + d) * h ^ K := by
  apply (div_le_iff₀ (pow_pos hh d)).mpr
  simpa only [pow_add, mul_assoc] using exp_neg_div_le_mul_pow ha hh (K + d)

end CalderonPatch.BoundaryLayer

open Polynomial Finset
namespace CalderonPatch.BoundaryLayer

def polynomialResolvent (μ : ℂ) (N : ℕ) (p : ℂ[X]) : ℂ[X] :=
  ∑ k ∈ range N, C (μ⁻¹ ^ (k + 1)) * derivative^[k] p

theorem polynomialResolvent_equation (μ : ℂ) (hμ : μ ≠ 0) (N : ℕ) (p : ℂ[X]) :
    C μ * polynomialResolvent μ N p - derivative (polynomialResolvent μ N p) =
      p - C (μ⁻¹ ^ N) * derivative^[N] p := by
  induction N with
  | zero => simp [polynomialResolvent]
  | succ N ih =>
    have hmul : C μ * C (μ⁻¹ ^ (N + 1)) = (C (μ⁻¹ ^ N) : ℂ[X]) := by
      rw [← C_mul, pow_succ]
      congr 1
      calc
        μ * (μ⁻¹ ^ N * μ⁻¹) = μ⁻¹ ^ N * (μ * μ⁻¹) := by ring
        _ = μ⁻¹ ^ N := by rw [mul_inv_cancel₀ hμ, mul_one]
    have hs : polynomialResolvent μ (N + 1) p = polynomialResolvent μ N p +
        C (μ⁻¹ ^ (N + 1)) * derivative^[N] p := by
      simp only [polynomialResolvent, sum_range_succ]
    rw [hs, derivative_add, derivative_C_mul,
      ← Function.iterate_succ_apply' derivative N p]
    calc
      _ = (C μ * polynomialResolvent μ N p - derivative (polynomialResolvent μ N p)) +
          C μ * C (μ⁻¹ ^ (N + 1)) * derivative^[N] p -
          C (μ⁻¹ ^ (N + 1)) * derivative^[N + 1] p := by ring
      _ = p - C (μ⁻¹ ^ (N + 1)) * derivative^[N + 1] p := by rw [ih, hmul]; ring

theorem polynomialResolvent_solves (μ : ℂ) (hμ : μ ≠ 0) (p : ℂ[X]) :
    C μ * polynomialResolvent μ (p.natDegree + 1) p -
      derivative (polynomialResolvent μ (p.natDegree + 1) p) = p := by
  rw [polynomialResolvent_equation μ hμ,
    iterate_derivative_eq_zero (Nat.lt_succ_self _), mul_zero, sub_zero]

theorem polynomialResolvent_unique (μ : ℂ) (hμ : μ ≠ 0) (p q₁ q₂ : ℂ[X])
    (h₁ : C μ * q₁ - derivative q₁ = p)
    (h₂ : C μ * q₂ - derivative q₂ = p) : q₁ = q₂ := by
  have he : derivative (q₁ - q₂) = C μ * (q₁ - q₂) := by
    rw [derivative_sub]
    linear_combination -h₁ + h₂
  by_contra hne
  have hz : q₁ - q₂ ≠ 0 := sub_ne_zero.mpr hne
  have hlt := degree_derivative_lt hz
  rw [he, degree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr hμ)] at hlt
  exact lt_irrefl _ hlt

def polynomialPrimitive (p : ℂ[X]) : ℂ[X] :=
  p.sum fun j a => monomial (j + 1) (a / (j + 1 : ℂ))

theorem polynomialPrimitive_derivative (p : ℂ[X]) :
    derivative (polynomialPrimitive p) = p := by
  classical
  unfold polynomialPrimitive
  rw [Polynomial.sum, derivative_sum]
  simp_rw [derivative_monomial, Nat.add_sub_cancel_right]
  have h (j : ℕ) : (j + 1 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero j)
  simp_rw [Nat.cast_add, Nat.cast_one, div_mul_cancel₀ _ (h _)]
  exact p.sum_monomial_eq

theorem polynomialPrimitive_zero (p : ℂ[X]) : (polynomialPrimitive p).eval 0 = 0 := by
  classical
  simp [polynomialPrimitive, Polynomial.sum, eval_finsetSum]

def polynomialTransport (κ : ℝ) (p : ℂ[X]) : ℂ[X] :=
  polynomialPrimitive (polynomialResolvent (2 * (κ : ℂ)) (p.natDegree + 1) p)

theorem polynomialTransport_equation (κ : ℝ) (hκ : κ ≠ 0) (p : ℂ[X]) :
    C (2 * (κ : ℂ)) * derivative (polynomialTransport κ p) -
      derivative (derivative (polynomialTransport κ p)) = p := by
  rw [polynomialTransport, polynomialPrimitive_derivative]
  exact polynomialResolvent_solves _ (mul_ne_zero (by norm_num) (by exact_mod_cast hκ)) p

theorem polynomialTransport_zero (κ : ℝ) (p : ℂ[X]) :
    (polynomialTransport κ p).eval 0 = 0 := polynomialPrimitive_zero _

end CalderonPatch.BoundaryLayer

open Polynomial Finset
namespace CalderonPatch.BoundaryLayer

theorem polynomialResolvent_solves_of_degree_lt (μ : ℂ) (hμ : μ ≠ 0)
    (p : ℂ[X]) (D : ℕ) (hD : p.natDegree < D) :
    C μ * polynomialResolvent μ D p - derivative (polynomialResolvent μ D p) = p := by
  rw [polynomialResolvent_equation μ hμ, iterate_derivative_eq_zero hD, mul_zero, sub_zero]

def polynomialTrace (μ : ℂ) (p : ℂ[X]) : ℂ :=
  (polynomialResolvent μ (p.natDegree + 1) p).eval 0

theorem polynomialTrace_eq_of_degree_lt (μ : ℂ) (hμ : μ ≠ 0)
    (p : ℂ[X]) (D : ℕ) (hD : p.natDegree < D) :
    polynomialTrace μ p = (polynomialResolvent μ D p).eval 0 := by
  apply congrArg (Polynomial.eval 0)
  exact polynomialResolvent_unique μ hμ p _ _ (polynomialResolvent_solves μ hμ p)
    (polynomialResolvent_solves_of_degree_lt μ hμ p D hD)

theorem iterate_derivative_monomial_eval_zero (m k : ℕ) (a : ℂ) :
    (derivative^[k] (monomial m a)).eval 0 =
      if m = k then (m.factorial : ℂ) * a else 0 := by
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative]
  simp only [Nat.zero_add, coeff_monomial]
  split_ifs with h
  · subst k
    simp [Nat.descFactorial_self, nsmul_eq_mul]
  · simp [Finsupp.single_apply, h]

theorem polynomialTrace_monomial (μ : ℂ) (hμ : μ ≠ 0) (m : ℕ) (a : ℂ) :
    polynomialTrace μ (monomial m a) = μ⁻¹ ^ (m + 1) * (m.factorial : ℂ) * a := by
  classical
  rw [polynomialTrace_eq_of_degree_lt μ hμ _ (m + 1)
    (lt_of_le_of_lt (natDegree_monomial_le _) (Nat.lt_succ_self m))]
  simp only [polynomialResolvent, eval_finsetSum, eval_mul, eval_C,
    iterate_derivative_monomial_eval_zero]
  rw [sum_eq_single m]
  · simp [mul_assoc]
  · intro b hb hbm
    simp only [if_neg (Ne.symm hbm), mul_zero]
  · simp

theorem polynomialTrace_dividedMonomial (μ : ℂ) (hμ : μ ≠ 0) (m : ℕ) (a : ℂ) :
    polynomialTrace μ (monomial m (a / (m.factorial : ℂ))) = μ⁻¹ ^ (m + 1) * a := by
  rw [polynomialTrace_monomial μ hμ]
  have hm : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  field_simp

theorem polynomialTrace_sub (μ : ℂ) (hμ : μ ≠ 0) (p q : ℂ[X]) :
    polynomialTrace μ (p - q) = polynomialTrace μ p - polynomialTrace μ q := by
  have he : polynomialResolvent μ ((p - q).natDegree + 1) (p - q) =
      polynomialResolvent μ (p.natDegree + 1) p - polynomialResolvent μ (q.natDegree + 1) q := by
    apply polynomialResolvent_unique μ hμ (p - q) _ _
      (polynomialResolvent_solves μ hμ _)
    rw [derivative_sub]
    linear_combination polynomialResolvent_solves μ hμ p - polynomialResolvent_solves μ hμ q
  unfold polynomialTrace
  rw [he, eval_sub]

end CalderonPatch.BoundaryLayer

open Polynomial Finset
namespace CalderonPatch.BoundaryLayer

theorem polynomialPrimitive_eq_sum_of_degree_lt (p : ℂ[X]) (D : ℕ) (hD : p.natDegree < D) :
    polynomialPrimitive p = ∑ j ∈ range D, monomial (j + 1) (p.coeff j / (j + 1 : ℂ)) := by
  exact p.sum_over_range' (fun _ => by simp) D hD

theorem polynomialPrimitive_natDegree_le (p : ℂ[X]) (D : ℕ) (hD : p.natDegree < D) :
    (polynomialPrimitive p).natDegree ≤ D := by
  classical
  rw [polynomialPrimitive_eq_sum_of_degree_lt p D hD]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_monomial_le _).trans (by have := mem_range.mp hi; omega)

theorem polynomialResolvent_natDegree_le (μ : ℂ) (D : ℕ) (p : ℂ[X]) :
    (polynomialResolvent μ D p).natDegree ≤ p.natDegree := by
  classical
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_le _ _).trans ((natDegree_iterate_derivative p i).trans (Nat.sub_le _ _))

@[expose] def fixedDegreeTransport (μ : ℂ) (D : ℕ) (p : ℂ[X]) : ℂ[X] :=
  polynomialPrimitive (polynomialResolvent μ D p)

theorem fixedDegreeTransport_equation (μ : ℂ) (hμ : μ ≠ 0) (D : ℕ) (p : ℂ[X])
    (hD : p.natDegree < D) :
    C μ * derivative (fixedDegreeTransport μ D p) -
      derivative (derivative (fixedDegreeTransport μ D p)) = p := by
  rw [fixedDegreeTransport, polynomialPrimitive_derivative]
  exact polynomialResolvent_solves_of_degree_lt μ hμ p D hD

theorem fixedDegreeTransport_natDegree_le (μ : ℂ) (D : ℕ) (p : ℂ[X])
    (hD : p.natDegree < D) : (fixedDegreeTransport μ D p).natDegree ≤ D :=
  polynomialPrimitive_natDegree_le _ D ((polynomialResolvent_natDegree_le μ D p).trans_lt hD)

theorem fixedDegreeTransport_independent (μ : ℂ) (hμ : μ ≠ 0) (D₁ D₂ : ℕ) (p : ℂ[X])
    (h₁ : p.natDegree < D₁) (h₂ : p.natDegree < D₂) :
    fixedDegreeTransport μ D₁ p = fixedDegreeTransport μ D₂ p := by
  apply congrArg polynomialPrimitive
  exact polynomialResolvent_unique μ hμ p _ _
    (polynomialResolvent_solves_of_degree_lt μ hμ p D₁ h₁)
    (polynomialResolvent_solves_of_degree_lt μ hμ p D₂ h₂)

theorem fixedDegreeTransport_zero (μ : ℂ) (D : ℕ) : fixedDegreeTransport μ D 0 = 0 := by
  simp [fixedDegreeTransport, polynomialResolvent, polynomialPrimitive]

end CalderonPatch.BoundaryLayer

open Polynomial Finset Set
open scoped ContDiff
namespace CalderonPatch.BoundaryLayer
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[expose] def CoeffContDiffOn (P : E → ℂ[X]) (U : Set E) : Prop :=
  ∀ j : ℕ, ContDiffOn ℝ ∞ (fun y => (P y).coeff j) U

theorem polynomialPrimitive_coeff_zero (p : ℂ[X]) : (polynomialPrimitive p).coeff 0 = 0 := by
  rw [coeff_zero_eq_eval_zero, polynomialPrimitive_zero]

theorem polynomialPrimitive_coeff_succ (p : ℂ[X]) (j : ℕ) :
    (polynomialPrimitive p).coeff (j + 1) = p.coeff j / (j + 1 : ℂ) := by
  have he := congrArg (fun q : ℂ[X] => q.coeff j) (polynomialPrimitive_derivative p)
  rw [coeff_derivative] at he
  exact (eq_div_iff (by exact_mod_cast Nat.succ_ne_zero j : (j + 1 : ℂ) ≠ 0)).mpr (by
    simpa only [Nat.cast_add, Nat.cast_one] using he)

theorem CoeffContDiffOn.monomial {U : Set E} {f : E → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (j : ℕ) : CoeffContDiffOn (fun y => monomial j (f y)) U := by
  intro k
  by_cases h : j = k
  · subst k
    simpa only [coeff_monomial, Finsupp.single_eq_same, if_true] using hf
  · simpa only [coeff_monomial, Finsupp.single_apply, ite_eq_right (Ne.symm h)] using
      (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : E => (0 : ℂ)) U)

theorem CoeffContDiffOn.sum {U : Set E} {ι : Type*} (s : Finset ι) {P : ι → E → ℂ[X]}
    (hP : ∀ i ∈ s, CoeffContDiffOn (P i) U) : CoeffContDiffOn (fun y => ∑ i ∈ s, P i y) U := by
  intro j
  simp only [finsetSum_coeff]
  exact ContDiffOn.sum (fun i hi => hP i hi j)

theorem CoeffContDiffOn.add {U : Set E} {P Q : E → ℂ[X]}
    (hP : CoeffContDiffOn P U) (hQ : CoeffContDiffOn Q U) : CoeffContDiffOn (fun y => P y + Q y) U := by
  intro j
  simpa only [coeff_add] using (hP j).add (hQ j)

theorem CoeffContDiffOn.sub {U : Set E} {P Q : E → ℂ[X]}
    (hP : CoeffContDiffOn P U) (hQ : CoeffContDiffOn Q U) : CoeffContDiffOn (fun y => P y - Q y) U := by
  intro j
  simpa only [coeff_sub] using (hP j).sub (hQ j)

theorem CoeffContDiffOn.C_mul {U : Set E} {P : E → ℂ[X]} {f : E → ℂ}
    (hP : CoeffContDiffOn P U) (hf : ContDiffOn ℝ ∞ f U) :
    CoeffContDiffOn (fun y => C (f y) * P y) U := by
  intro j
  simpa only [coeff_C_mul] using hf.mul (hP j)

theorem CoeffContDiffOn.derivative {U : Set E} {P : E → ℂ[X]}
    (hP : CoeffContDiffOn P U) : CoeffContDiffOn (fun y => Polynomial.derivative (P y)) U := by
  intro j
  simpa only [coeff_derivative] using (hP (j + 1)).mul contDiffOn_const

theorem CoeffContDiffOn.iterate_derivative {U : Set E} {P : E → ℂ[X]}
    (hP : CoeffContDiffOn P U) (k : ℕ) : CoeffContDiffOn (fun y => Polynomial.derivative^[k] (P y)) U := by
  induction k with
  | zero => exact hP
  | succ k ih => simpa only [Function.iterate_succ_apply'] using ih.derivative

theorem CoeffContDiffOn.primitive {U : Set E} {P : E → ℂ[X]}
    (hP : CoeffContDiffOn P U) : CoeffContDiffOn (fun y => polynomialPrimitive (P y)) U := by
  intro j
  cases j with
  | zero => simpa only [polynomialPrimitive_coeff_zero] using
      (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : E => (0 : ℂ)) U)
  | succ j => simpa only [polynomialPrimitive_coeff_succ] using (hP j).div_const (j + 1 : ℂ)

theorem CoeffContDiffOn.resolvent {U : Set E} {P : E → ℂ[X]} {μ : E → ℂ}
    (hP : CoeffContDiffOn P U) (hμ : ContDiffOn ℝ ∞ μ U) (hμ0 : ∀ y ∈ U, μ y ≠ 0) (D : ℕ) :
    CoeffContDiffOn (fun y => polynomialResolvent (μ y) D (P y)) U := by
  apply CoeffContDiffOn.sum
  intro k hk
  exact (hP.iterate_derivative k).C_mul ((hμ.inv hμ0).pow (k + 1))

theorem CoeffContDiffOn.fixedDegreeTransport {U : Set E} {P : E → ℂ[X]} {μ : E → ℂ}
    (hP : CoeffContDiffOn P U) (hμ : ContDiffOn ℝ ∞ μ U) (hμ0 : ∀ y ∈ U, μ y ≠ 0) (D : ℕ) :
    CoeffContDiffOn (fun y => fixedDegreeTransport (μ y) D (P y)) U :=
  (hP.resolvent hμ hμ0 D).primitive

end CalderonPatch.BoundaryLayer

open Polynomial Finset Set
open scoped ContDiff
namespace CalderonPatch.BoundaryLayer
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem CoeffContDiffOn.eval {U : Set E} {P : E → ℂ[X]}
    (hP : CoeffContDiffOn P U) (D : ℕ) (hD : ∀ y ∈ U, (P y).natDegree < D) :
    ContDiffOn ℝ ∞ (fun x : E × ℝ => (P x.1).eval (x.2 : ℂ)) (U ×ˢ univ) := by
  have hs : ContDiffOn ℝ ∞
      (fun x : E × ℝ => ∑ j ∈ range D, (P x.1).coeff j * (x.2 : ℂ) ^ j) (U ×ˢ univ) := by
    apply ContDiffOn.sum
    intro j hj
    exact ((hP j).comp contDiffOn_fst (fun x (hx : x ∈ U ×ˢ (univ : Set ℝ)) => hx.1)).mul
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn contDiffOn_snd).pow j)
  apply hs.congr
  intro x hx
  exact (P x.1).eval_eq_sum_range' (hD x.1 hx.1) (x.2 : ℂ)

@[expose] def polynomialProfileFamily (κ : E → ℝ) (P : E → ℂ[X]) (x : E × ℝ) : ℂ :=
  Real.exp (-κ x.1 * x.2) • (P x.1).eval (x.2 : ℂ)

theorem CoeffContDiffOn.profile {U : Set E} {P : E → ℂ[X]} {κ : E → ℝ}
    (hP : CoeffContDiffOn P U) (hκ : ContDiffOn ℝ ∞ κ U)
    (D : ℕ) (hD : ∀ y ∈ U, (P y).natDegree < D) :
    ContDiffOn ℝ ∞ (polynomialProfileFamily κ P) (U ×ˢ univ) := by
  exact (Real.contDiff_exp.comp_contDiffOn
    (((hκ.comp contDiffOn_fst (fun x (hx : x ∈ U ×ˢ (univ : Set ℝ)) => hx.1)).neg).mul
      contDiffOn_snd)).smul (hP.eval D hD)

theorem polynomialProfileFamily_eq_zero_of_polynomial_zero (κ : E → ℝ) (P : E → ℂ[X])
    {y : E} (hy : P y = 0) (s : ℝ) : polynomialProfileFamily κ P (y, s) = 0 := by
  simp [polynomialProfileFamily, hy]

end CalderonPatch.BoundaryLayer

open Polynomial Finset Set Filter Topology
open scoped ContDiff
namespace CalderonPatch.BoundaryLayer
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[expose] def polynomialSpatialDeriv (D : ℕ) (v : E) (P : E → ℂ[X]) (y : E) : ℂ[X] :=
  ∑ j ∈ range (D + 1), monomial j (fderiv ℝ (fun x => (P x).coeff j) y v)

theorem polynomialSpatialDeriv_natDegree_le (D : ℕ) (v : E) (P : E → ℂ[X]) (y : E) :
    (polynomialSpatialDeriv D v P y).natDegree ≤ D := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_monomial_le _).trans (by have := mem_range.mp hj; omega)

theorem CoeffContDiffOn.spatialDeriv {U : Set E} {P : E → ℂ[X]}
    (hP : CoeffContDiffOn P U) (hU : IsOpen U) (D : ℕ) (v : E) :
    CoeffContDiffOn (polynomialSpatialDeriv D v P) U := by
  apply CoeffContDiffOn.sum
  intro j hj
  apply CoeffContDiffOn.monomial
  exact ((hP j).fderiv_of_isOpen hU (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiffOn_const

theorem polynomialSpatialDeriv_zero_outside (D : ℕ) (v : E) (P : E → ℂ[X])
    {K : Set E} (hK : IsClosed K) (hP0 : ∀ y ∉ K, P y = 0) {y : E} (hy : y ∉ K) :
    polynomialSpatialDeriv D v P y = 0 := by
  have he (j : ℕ) : (fun x => (P x).coeff j) =ᶠ[𝓝 y] (fun _ => (0 : ℂ)) := by
    filter_upwards [hK.isOpen_compl.mem_nhds hy] with x hx
    simp [hP0 x hx]
  have hd (j : ℕ) : fderiv ℝ (fun x => (P x).coeff j) y v = 0 := by
    rw [(he j).fderiv_eq]
    simp
  simp [polynomialSpatialDeriv, hd]

theorem fderiv_polynomial_eval_direction {U : Set E} (hU : IsOpen U)
    {P : E → ℂ[X]} (hP : CoeffContDiffOn P U) (D : ℕ)
    (hD : ∀ x ∈ U, (P x).natDegree ≤ D) {y : E} (hy : y ∈ U) (s : ℂ) (v : E) :
    fderiv ℝ (fun x => (P x).eval s) y v = (polynomialSpatialDeriv D v P y).eval s := by
  have he : (fun x => (P x).eval s) =ᶠ[𝓝 y]
      (fun x => ∑ j ∈ range (D + 1), s ^ j • (P x).coeff j) := by
    filter_upwards [hU.mem_nhds hy] with x hx
    simpa only [smul_eq_mul, mul_comm] using
      (P x).eval_eq_sum_range' (Nat.lt_succ_of_le (hD x hx)) s
  have hd : HasFDerivAt (fun x => ∑ j ∈ range (D + 1), s ^ j • (P x).coeff j)
      (∑ j ∈ range (D + 1), s ^ j • fderiv ℝ (fun x => (P x).coeff j) y) y := by
    apply HasFDerivAt.fun_sum
    intro j hj
    exact (((hP j y hy).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt.const_smul (s ^ j)
  rw [he.fderiv_eq, hd.fderiv]
  simp [polynomialSpatialDeriv, eval_finsetSum, mul_comm]

end CalderonPatch.BoundaryLayer

open Polynomial
namespace CalderonPatch.BoundaryLayer

@[expose] def polynomialProfile (κ : ℝ) (p : ℂ[X]) (s : ℝ) : ℂ :=
  Real.exp (-κ * s) • p.eval (s : ℂ)

@[expose] def profileDerivative (κ : ℝ) (p : ℂ[X]) : ℂ[X] := derivative p - C (κ : ℂ) * p

theorem hasDerivAt_polynomialProfile (κ : ℝ) (p : ℂ[X]) (s : ℝ) :
    HasDerivAt (polynomialProfile κ p) (polynomialProfile κ (profileDerivative κ p) s) s := by
  have he : HasDerivAt (fun t : ℝ => Real.exp (-κ * t))
      ((-κ * Real.exp (-κ * s)) : ℝ) s := by
    convert ((hasDerivAt_id s).const_mul (-κ)).exp using 1 <;> simp [mul_comm]
  have hp := (p.hasDerivAt (s : ℂ)).comp_ofReal
  convert he.smul hp using 1
  · funext t
    simp only [polynomialProfile, Pi.smul_apply', neg_mul]
  · simp [polynomialProfile, profileDerivative, Complex.real_smul, mul_add, mul_sub]
    ring

theorem deriv_polynomialProfile (κ : ℝ) (p : ℂ[X]) :
    deriv (polynomialProfile κ p) = polynomialProfile κ (profileDerivative κ p) := by
  funext s
  exact (hasDerivAt_polynomialProfile κ p s).deriv

theorem secondOrder_polynomialProfile (κ : ℝ) (p : ℂ[X]) (s : ℝ) :
    -deriv (deriv (polynomialProfile κ p)) s + κ ^ 2 • polynomialProfile κ p s =
      polynomialProfile κ (C (2 * (κ : ℂ)) * derivative p - derivative (derivative p)) s := by
  rw [deriv_polynomialProfile, deriv_polynomialProfile]
  simp [polynomialProfile, profileDerivative, derivative_sub, derivative_C_mul,
    Complex.real_smul, Complex.ofReal_pow]
  ring

theorem zeroBoundaryProfile_equation (κ : ℝ) (hκ : κ ≠ 0) (p : ℂ[X]) (s : ℝ) :
    -deriv (deriv (polynomialProfile κ (polynomialTransport κ p))) s +
      κ ^ 2 • polynomialProfile κ (polynomialTransport κ p) s = polynomialProfile κ p s := by
  rw [secondOrder_polynomialProfile, polynomialTransport_equation κ hκ]

theorem zeroBoundaryProfile_zero (κ : ℝ) (p : ℂ[X]) :
    polynomialProfile κ (polynomialTransport κ p) 0 = 0 := by
  simp [polynomialProfile, polynomialTransport_zero]

theorem zeroBoundaryProfile_deriv_zero (κ : ℝ) (p : ℂ[X]) :
    deriv (polynomialProfile κ (polynomialTransport κ p)) 0 =
      (polynomialResolvent (2 * (κ : ℂ)) (p.natDegree + 1) p).eval 0 := by
  rw [deriv_polynomialProfile]
  simp [polynomialProfile, profileDerivative, polynomialTransport,
    polynomialPrimitive_derivative, polynomialPrimitive_zero]

end CalderonPatch.BoundaryLayer

open Polynomial Set Finset
open scoped ContDiff
namespace CalderonPatch.BoundaryLayer
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem CoeffContDiffOn.const (p : ℂ[X]) (U : Set E) : CoeffContDiffOn (fun _ => p) U :=
  fun _ => contDiffOn_const

theorem CoeffContDiffOn.mul {U : Set E} {P Q : E → ℂ[X]}
    (hP : CoeffContDiffOn P U) (hQ : CoeffContDiffOn Q U) :
    CoeffContDiffOn (fun x => P x * Q x) U := by
  intro j
  simp only [coeff_mul]
  exact ContDiffOn.sum (fun i _ => (hP i.1).mul (hQ i.2))

theorem CoeffContDiffOn.eval_const {U : Set E} {P : E → ℂ[X]}
    (hP : CoeffContDiffOn P U) (D : ℕ) (hD : ∀ x ∈ U, (P x).natDegree ≤ D) (s : ℝ) :
    ContDiffOn ℝ ∞ (fun x => (P x).eval (s : ℂ)) U := by
  have hs : ContDiffOn ℝ ∞
      (fun x : E => ∑ j ∈ range (D + 1), (P x).coeff j * (s : ℂ) ^ j) U := by
    apply ContDiffOn.sum
    intro j hj
    exact (hP j).mul contDiffOn_const
  apply hs.congr
  intro x hx
  exact (P x).eval_eq_sum_range' (Nat.lt_succ_of_le (hD x hx)) (s : ℂ)

@[expose] def profileSpatialDeriv (D : ℕ) (v : E) (κ : E → ℝ) (P : E → ℂ[X]) (y : E) : ℂ[X] :=
  polynomialSpatialDeriv D v P y - C (fderiv ℝ κ y v : ℂ) * X * P y

theorem profileSpatialDeriv_natDegree_le (D : ℕ) (v : E) (κ : E → ℝ) (P : E → ℂ[X])
    {y : E} (hD : (P y).natDegree ≤ D) : (profileSpatialDeriv D v κ P y).natDegree ≤ D + 1 := by
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · exact (polynomialSpatialDeriv_natDegree_le D v P y).trans (Nat.le_succ D)
  · have hc : (C (fderiv ℝ κ y v : ℂ) * X).natDegree ≤ 1 :=
      (natDegree_C_mul_le _ _).trans natDegree_X_le
    have hm : (C (fderiv ℝ κ y v : ℂ) * X * P y).natDegree ≤
        (C (fderiv ℝ κ y v : ℂ) * X).natDegree + (P y).natDegree := natDegree_mul_le
    exact hm.trans (by omega)

theorem CoeffContDiffOn.profileSpatialDeriv {U : Set E} (hU : IsOpen U)
    {P : E → ℂ[X]} {κ : E → ℝ} (hP : CoeffContDiffOn P U) (hκ : ContDiffOn ℝ ∞ κ U)
    (D : ℕ) (v : E) : CoeffContDiffOn (profileSpatialDeriv D v κ P) U := by
  have hd := (hκ.fderiv_of_isOpen hU (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply
    (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : E => v) U)
  exact (hP.spatialDeriv hU D v).sub
    (((CoeffContDiffOn.const X U).C_mul (Complex.ofRealCLM.contDiff.comp_contDiffOn hd)).mul hP)

theorem profileSpatialDeriv_zero_outside (D : ℕ) (v : E) (κ : E → ℝ) (P : E → ℂ[X])
    {K : Set E} (hK : IsClosed K) (hP0 : ∀ x ∉ K, P x = 0) {y : E} (hy : y ∉ K) :
    profileSpatialDeriv D v κ P y = 0 := by
  simp [profileSpatialDeriv, polynomialSpatialDeriv_zero_outside D v P hK hP0 hy, hP0 y hy]

theorem fderiv_polynomialProfile_direction {U : Set E} (hU : IsOpen U)
    {P : E → ℂ[X]} {κ : E → ℝ} (hP : CoeffContDiffOn P U) (hκ : ContDiffOn ℝ ∞ κ U)
    (D : ℕ) (hD : ∀ x ∈ U, (P x).natDegree ≤ D) {y : E} (hy : y ∈ U) (s : ℝ) (v : E) :
    fderiv ℝ (fun x => polynomialProfile (κ x) (P x) s) y v =
      polynomialProfile (κ y) (profileSpatialDeriv D v κ P y) s := by
  have hk := ((hκ y hy).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  have hp := ((hP.eval_const D hD s y hy).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  have he : HasFDerivAt (fun x : E => Real.exp (-κ x * s))
      (Real.exp (-κ y * s) • s • -fderiv ℝ κ y) y := (hk.hasFDerivAt.neg.mul_const s).exp
  have heval : fderiv ℝ (fun x => Real.exp (-κ x * s)) y v =
      (-s * fderiv ℝ κ y v) * Real.exp (-κ y * s) := by
    rw [he.fderiv]
    simp
    ring
  unfold polynomialProfile
  rw [fderiv_fun_smul he.differentiableAt hp]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply]
  rw [fderiv_polynomial_eval_direction hU hP D hD hy (s : ℂ) v, heval]
  simp [profileSpatialDeriv, Complex.real_smul]
  ring

end CalderonPatch.BoundaryLayer

end

section

public section

noncomputable section

open Set
open scoped ContDiff
namespace CalderonPatch.BoundaryLayer
variable {n : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin n)

structure BoundaryLayerCoefficients (ξ : Fin n → ℝ) (U : Set Y) where
  kappa : Y → ℝ
  inverse : ℕ → Fin n → Fin n → Y → ℂ
  normalDrift : ℕ → Y → ℂ
  tangentDrift : ℕ → Fin n → Y → ℂ
  kappa_smooth : ContDiffOn ℝ ∞ kappa U
  kappa_pos : ∀ y ∈ U, 0 < kappa y
  inverse_smooth : ∀ l i j, ContDiffOn ℝ ∞ (inverse l i j) U
  inverse_symm : ∀ l i j y, y ∈ U → inverse l i j y = inverse l j i y
  normalDrift_smooth : ∀ l, ContDiffOn ℝ ∞ (normalDrift l) U
  tangentDrift_smooth : ∀ l i, ContDiffOn ℝ ∞ (tangentDrift l i) U
  principal_squared : ∀ y ∈ U, (kappa y : ℂ) ^ 2 =
    ∑ i, ∑ j, inverse 0 i j y * (ξ i : ℂ) * (ξ j : ℂ)


end CalderonPatch.BoundaryLayer

open Polynomial Set Finset
open scoped ContDiff
namespace CalderonPatch.BoundaryLayer
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure TriangularLayerSystem (U K : Set E) where
  forcing : ℕ → ℕ → (E → ℂ[X]) → E → ℂ[X]
  regular : ∀ j k, k < j → ∀ P : E → ℂ[X], CoeffContDiffOn P U →
    CoeffContDiffOn (forcing j k P) U
  degree : ∀ j k, k < j → ∀ P : E → ℂ[X],
    (∀ y ∈ U, (P y).natDegree ≤ 2 * k) →
    ∀ y ∈ U, (forcing j k P y).natDegree ≤ 2 * j - 1
  zero_outside : ∀ j k, k < j → ∀ P : E → ℂ[X],
    (∀ y ∉ K, P y = 0) → ∀ y ∉ K, forcing j k P y = 0

@[expose] def triangularLayerPolynomial (μ a : E → ℂ)
    (F : ℕ → ℕ → (E → ℂ[X]) → E → ℂ[X]) (j : ℕ) : E → ℂ[X] :=
  if j = 0 then fun y => C (a y)
  else fun y => fixedDegreeTransport (μ y) (2 * j)
    (-∑ k : Fin j, F j k.val (triangularLayerPolynomial μ a F k.val) y)
termination_by j

theorem triangularLayerPolynomial_zero (μ a : E → ℂ)
    (F : ℕ → ℕ → (E → ℂ[X]) → E → ℂ[X]) :
    triangularLayerPolynomial μ a F 0 = fun y => C (a y) := by
  rw [triangularLayerPolynomial]
  simp

theorem triangularLayerPolynomial_succ (μ a : E → ℂ)
    (F : ℕ → ℕ → (E → ℂ[X]) → E → ℂ[X]) (j : ℕ) :
    triangularLayerPolynomial μ a F (j + 1) = fun y =>
      fixedDegreeTransport (μ y) (2 * (j + 1))
        (-∑ k : Fin (j + 1), F (j + 1) k.val (triangularLayerPolynomial μ a F k.val) y) := by
  rw [triangularLayerPolynomial]
  simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false]

theorem triangularLayerPolynomial_properties
    {U K : Set E} (T : TriangularLayerSystem U K) (μ a : E → ℂ)
    (hμ : ContDiffOn ℝ ∞ μ U) (hμ0 : ∀ y ∈ U, μ y ≠ 0)
    (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0) :
    ∀ j : ℕ,
      CoeffContDiffOn (triangularLayerPolynomial μ a T.forcing j) U ∧
      (∀ y ∈ U, (triangularLayerPolynomial μ a T.forcing j y).natDegree ≤ 2 * j) ∧
      (∀ y ∉ K, triangularLayerPolynomial μ a T.forcing j y = 0) := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero =>
      rw [triangularLayerPolynomial_zero]
      refine ⟨?_, ?_, ?_⟩
      · simpa only [monomial_zero_left] using CoeffContDiffOn.monomial ha 0
      · intro y hy
        simp
      · intro y hy
        simp [ha0 y hy]
    | succ j =>
      let R : E → ℂ[X] := fun y => -∑ k : Fin (j + 1),
        T.forcing (j + 1) k.val (triangularLayerPolynomial μ a T.forcing k.val) y
      have hR : CoeffContDiffOn R U := by
        have hs := CoeffContDiffOn.sum (univ : Finset (Fin (j + 1)))
          (fun k _ => T.regular (j + 1) k.val k.isLt _ (ih k.val k.isLt).1)
        simpa only [zero_sub] using (CoeffContDiffOn.const 0 U).sub hs
      have hRD (y : E) (hy : y ∈ U) : (R y).natDegree < 2 * (j + 1) := by
        have hs : (∑ k : Fin (j + 1),
            T.forcing (j + 1) k.val (triangularLayerPolynomial μ a T.forcing k.val) y).natDegree ≤
            2 * (j + 1) - 1 := by
          apply natDegree_sum_le_of_forall_le
          intro k hk
          exact T.degree (j + 1) k.val k.isLt _ (ih k.val k.isLt).2.1 y hy
        simpa only [R, natDegree_neg] using hs.trans_lt (by omega : 2 * (j + 1) - 1 < 2 * (j + 1))
      have hR0 (y : E) (hy : y ∉ K) : R y = 0 := by
        simp only [R, neg_eq_zero]
        apply Finset.sum_eq_zero
        intro k hk
        exact T.zero_outside (j + 1) k.val k.isLt _ (ih k.val k.isLt).2.2 y hy
      rw [triangularLayerPolynomial_succ]
      refine ⟨hR.fixedDegreeTransport hμ hμ0 (2 * (j + 1)), ?_, ?_⟩
      · intro y hy
        exact fixedDegreeTransport_natDegree_le _ _ _ (hRD y hy)
      · intro y hy
        change fixedDegreeTransport (μ y) (2 * (j + 1)) (R y) = 0
        rw [hR0 y hy, fixedDegreeTransport_zero]

end CalderonPatch.BoundaryLayer

open Polynomial Set Finset
open scoped ContDiff
namespace CalderonPatch.BoundaryLayer
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[expose] def totalLayerForcing (μ a : E → ℂ)
    (F : ℕ → ℕ → (E → ℂ[X]) → E → ℂ[X]) (j : ℕ) (y : E) : ℂ[X] :=
  -∑ k : Fin j, F j k.val (triangularLayerPolynomial μ a F k.val) y

theorem totalLayerForcing_degree
    {U K : Set E} (T : TriangularLayerSystem U K) (μ a : E → ℂ)
    (hμ : ContDiffOn ℝ ∞ μ U) (hμ0 : ∀ y ∈ U, μ y ≠ 0)
    (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0)
    (j : ℕ) (hj : 0 < j) {y : E} (hy : y ∈ U) :
    (totalLayerForcing μ a T.forcing j y).natDegree < 2 * j := by
  have hs : (∑ k : Fin j, T.forcing j k.val
      (triangularLayerPolynomial μ a T.forcing k.val) y).natDegree ≤ 2 * j - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro k hk
    exact T.degree j k.val k.isLt _
      (triangularLayerPolynomial_properties T μ a hμ hμ0 ha ha0 k.val).2.1 y hy
  simpa only [totalLayerForcing, natDegree_neg] using hs.trans_lt (by omega : 2 * j - 1 < 2 * j)

theorem triangularLayerPolynomial_transport
    {U K : Set E} (T : TriangularLayerSystem U K) (μ a : E → ℂ)
    (hμ : ContDiffOn ℝ ∞ μ U) (hμ0 : ∀ y ∈ U, μ y ≠ 0)
    (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0)
    (j : ℕ) (hj : 0 < j) {y : E} (hy : y ∈ U) :
    C (μ y) * derivative (triangularLayerPolynomial μ a T.forcing j y) -
      derivative (derivative (triangularLayerPolynomial μ a T.forcing j y)) =
        totalLayerForcing μ a T.forcing j y := by
  rw [triangularLayerPolynomial, if_neg (Nat.ne_of_gt hj)]
  exact fixedDegreeTransport_equation (μ y) (hμ0 y hy) (2 * j) _
    (totalLayerForcing_degree T μ a hμ hμ0 ha ha0 j hj hy)

theorem triangularLayerPolynomial_face_zero
    (μ a : E → ℂ) (F : ℕ → ℕ → (E → ℂ[X]) → E → ℂ[X])
    (j : ℕ) (hj : 0 < j) (y : E) : (triangularLayerPolynomial μ a F j y).eval 0 = 0 := by
  rw [triangularLayerPolynomial, if_neg (Nat.ne_of_gt hj)]
  exact polynomialPrimitive_zero _

theorem triangularLayerPolynomial_trace
    {U K : Set E} (T : TriangularLayerSystem U K) (μ a : E → ℂ)
    (hμ : ContDiffOn ℝ ∞ μ U) (hμ0 : ∀ y ∈ U, μ y ≠ 0)
    (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0)
    (j : ℕ) (hj : 0 < j) {y : E} (hy : y ∈ U) :
    (derivative (triangularLayerPolynomial μ a T.forcing j y)).eval 0 =
      polynomialTrace (μ y) (totalLayerForcing μ a T.forcing j y) := by
  have hD := totalLayerForcing_degree T μ a hμ hμ0 ha ha0 j hj hy
  rw [polynomialTrace_eq_of_degree_lt (μ y) (hμ0 y hy) _ (2 * j) hD]
  rw [triangularLayerPolynomial, if_neg (Nat.ne_of_gt hj)]
  exact congrArg (Polynomial.eval 0) (polynomialPrimitive_derivative _)

end CalderonPatch.BoundaryLayer

open Polynomial Set Finset
open scoped ContDiff
namespace CalderonPatch.BoundaryLayer
variable {n : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin n)
local notation "e" => EuclideanSpace.basisFun (Fin n) ℝ

theorem profileDerivative_natDegree_le (κ : ℝ) (p : ℂ[X]) :
    (profileDerivative κ p).natDegree ≤ p.natDegree := by
  apply (natDegree_sub_le _ _).trans
  exact max_le ((natDegree_derivative_le p).trans (Nat.sub_le _ _)) (natDegree_C_mul_le _ _)

theorem CoeffContDiffOn.normalProfileDerivative
    {U : Set Y} {P : Y → ℂ[X]} {κ : Y → ℝ}
    (hP : CoeffContDiffOn P U) (hκ : ContDiffOn ℝ ∞ κ U) :
    CoeffContDiffOn (fun y => profileDerivative (κ y) (P y)) U :=
  hP.derivative.sub (hP.C_mul (Complex.ofRealCLM.contDiff.comp_contDiffOn hκ))

namespace BoundaryLayerCoefficients

@[expose] def principalTerm {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U) (l : ℕ) (P : Y → ℂ[X]) (y : Y) : ℂ[X] :=
  C (∑ i, ∑ j, B.inverse l i j y * (ξ i : ℂ) * (ξ j : ℂ)) * X ^ l * P y

@[expose] def normalTerm {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U) (l : ℕ) (P : Y → ℂ[X]) (y : Y) : ℂ[X] :=
  C (B.normalDrift (l - 1) y / 2) * X ^ (l - 1) * profileDerivative (B.kappa y) (P y)

@[expose] def crossTerm {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U) (l d : ℕ) (P : Y → ℂ[X]) (y : Y) : ℂ[X] :=
  C (-2 * Complex.I) * ∑ i, ∑ j,
    C (B.inverse (l - 1) i j y * (ξ i : ℂ)) * X ^ (l - 1) *
      profileSpatialDeriv d (e j) B.kappa P y

@[expose] def phaseDriftTerm {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U) (l : ℕ) (P : Y → ℂ[X]) (y : Y) : ℂ[X] :=
  C (-Complex.I) * ∑ i,
    C (B.tangentDrift (l - 1) i y * (ξ i : ℂ)) * X ^ (l - 1) * P y

@[expose] def tangentSecondTerm {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U) (l d : ℕ) (P : Y → ℂ[X]) (y : Y) : ℂ[X] :=
  -(∑ i, ∑ j, C (B.inverse (l - 2) i j y) * X ^ (l - 2) *
    profileSpatialDeriv (d + 1) (e i) B.kappa (profileSpatialDeriv d (e j) B.kappa P) y)

@[expose] def tangentFirstTerm {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U) (l d : ℕ) (P : Y → ℂ[X]) (y : Y) : ℂ[X] :=
  -(∑ i, C (B.tangentDrift (l - 2) i y) * X ^ (l - 2) *
    profileSpatialDeriv d (e i) B.kappa P y)

@[expose] def forcing {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U) (j k : ℕ) (P : Y → ℂ[X]) (y : Y) : ℂ[X] :=
  let l := j - k
  B.principalTerm l P y + B.normalTerm l P y + B.crossTerm l (2 * k) P y +
    B.phaseDriftTerm l P y +
    (if 2 ≤ l then B.tangentSecondTerm l (2 * k) P y + B.tangentFirstTerm l (2 * k) P y else 0)

end BoundaryLayerCoefficients
end CalderonPatch.BoundaryLayer

open Polynomial Set Finset
open scoped ContDiff
namespace CalderonPatch.BoundaryLayer.BoundaryLayerCoefficients
variable {n : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin n)
local notation "e" => EuclideanSpace.basisFun (Fin n) ℝ

theorem principalTerm_regular {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U) (l : ℕ) {P : Y → ℂ[X]} (hP : CoeffContDiffOn P U) :
    CoeffContDiffOn (B.principalTerm l P) U := by
  have hc : ContDiffOn ℝ ∞
      (fun y => ∑ i, ∑ j, B.inverse l i j y * (ξ i : ℂ) * (ξ j : ℂ)) U :=
    ContDiffOn.sum (fun i _ => ContDiffOn.sum
      (fun j _ => ((B.inverse_smooth l i j).mul contDiffOn_const).mul contDiffOn_const))
  exact ((CoeffContDiffOn.const (X ^ l) U).C_mul hc).mul hP

theorem normalTerm_regular {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U) (l : ℕ) {P : Y → ℂ[X]} (hP : CoeffContDiffOn P U) :
    CoeffContDiffOn (B.normalTerm l P) U :=
  ((CoeffContDiffOn.const (X ^ (l - 1)) U).C_mul ((B.normalDrift_smooth (l - 1)).div_const (2 : ℂ))).mul
    (hP.normalProfileDerivative B.kappa_smooth)

theorem crossTerm_regular {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U) (hU : IsOpen U) (l d : ℕ) {P : Y → ℂ[X]} (hP : CoeffContDiffOn P U) :
    CoeffContDiffOn (B.crossTerm l d P) U := by
  apply CoeffContDiffOn.C_mul
  · apply CoeffContDiffOn.sum
    intro i hi
    apply CoeffContDiffOn.sum
    intro j hj
    exact ((CoeffContDiffOn.const (X ^ (l - 1)) U).C_mul
      ((B.inverse_smooth (l - 1) i j).mul contDiffOn_const)).mul
        (hP.profileSpatialDeriv hU B.kappa_smooth d (e j))
  · exact contDiffOn_const

theorem phaseDriftTerm_regular {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U) (l : ℕ) {P : Y → ℂ[X]} (hP : CoeffContDiffOn P U) :
    CoeffContDiffOn (B.phaseDriftTerm l P) U := by
  apply CoeffContDiffOn.C_mul
  · apply CoeffContDiffOn.sum
    intro i hi
    exact ((CoeffContDiffOn.const (X ^ (l - 1)) U).C_mul
      ((B.tangentDrift_smooth (l - 1) i).mul contDiffOn_const)).mul hP
  · exact contDiffOn_const

theorem tangentSecondTerm_regular {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U) (hU : IsOpen U) (l d : ℕ) {P : Y → ℂ[X]} (hP : CoeffContDiffOn P U) :
    CoeffContDiffOn (B.tangentSecondTerm l d P) U := by
  have hs : CoeffContDiffOn (fun y => ∑ i, ∑ j, C (B.inverse (l - 2) i j y) * X ^ (l - 2) *
      profileSpatialDeriv (d + 1) (e i) B.kappa (profileSpatialDeriv d (e j) B.kappa P) y) U := by
    apply CoeffContDiffOn.sum
    intro i hi
    apply CoeffContDiffOn.sum
    intro j hj
    exact ((CoeffContDiffOn.const (X ^ (l - 2)) U).C_mul (B.inverse_smooth (l - 2) i j)).mul
      ((hP.profileSpatialDeriv hU B.kappa_smooth d (e j)).profileSpatialDeriv hU B.kappa_smooth (d + 1) (e i))
  unfold tangentSecondTerm
  simpa only [zero_sub] using (CoeffContDiffOn.const 0 U).sub hs

theorem tangentFirstTerm_regular {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U) (hU : IsOpen U) (l d : ℕ) {P : Y → ℂ[X]} (hP : CoeffContDiffOn P U) :
    CoeffContDiffOn (B.tangentFirstTerm l d P) U := by
  have hs : CoeffContDiffOn (fun y => ∑ i, C (B.tangentDrift (l - 2) i y) * X ^ (l - 2) *
      profileSpatialDeriv d (e i) B.kappa P y) U := by
    apply CoeffContDiffOn.sum
    intro i hi
    exact ((CoeffContDiffOn.const (X ^ (l - 2)) U).C_mul (B.tangentDrift_smooth (l - 2) i)).mul
      (hP.profileSpatialDeriv hU B.kappa_smooth d (e i))
  unfold tangentFirstTerm
  simpa only [zero_sub] using (CoeffContDiffOn.const 0 U).sub hs

theorem forcing_regular {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U) (hU : IsOpen U) (j k : ℕ) {P : Y → ℂ[X]} (hP : CoeffContDiffOn P U) :
    CoeffContDiffOn (B.forcing j k P) U := by
  have hbase := (((B.principalTerm_regular (j - k) hP).add (B.normalTerm_regular (j - k) hP)).add
    (B.crossTerm_regular hU (j - k) (2 * k) hP)).add (B.phaseDriftTerm_regular (j - k) hP)
  unfold forcing
  dsimp only
  by_cases h : 2 ≤ j - k
  · simpa only [ite_eq_left h] using hbase.add
      ((B.tangentSecondTerm_regular hU (j - k) (2 * k) hP).add
        (B.tangentFirstTerm_regular hU (j - k) (2 * k) hP))
  · simpa only [ite_eq_right h, add_zero] using hbase

theorem forcing_zero_outside {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U) (j k : ℕ) (P : Y → ℂ[X]) {K : Set Y} (hK : IsClosed K)
    (hP0 : ∀ y ∉ K, P y = 0) {y : Y} (hy : y ∉ K) : B.forcing j k P y = 0 := by
  have hd (i : Fin n) : profileSpatialDeriv (2 * k) (EuclideanSpace.single i 1) B.kappa P y = 0 :=
    profileSpatialDeriv_zero_outside _ _ _ _ hK hP0 hy
  have hdd (i j : Fin n) : profileSpatialDeriv (2 * k + 1) (EuclideanSpace.single i 1) B.kappa
      (profileSpatialDeriv (2 * k) (EuclideanSpace.single j 1) B.kappa P) y = 0 :=
    profileSpatialDeriv_zero_outside _ _ _ _ hK
      (fun x hx => profileSpatialDeriv_zero_outside _ _ _ _ hK hP0 hx) hy
  simp [forcing, principalTerm, normalTerm, crossTerm, phaseDriftTerm, tangentSecondTerm,
    tangentFirstTerm, hP0 y hy, profileDerivative, hd, hdd]

end CalderonPatch.BoundaryLayer.BoundaryLayerCoefficients

open Polynomial Set Finset
open scoped ContDiff
namespace CalderonPatch.BoundaryLayer

theorem scalar_X_pow_mul_degree_le (c : ℂ) (l d : ℕ) (p : ℂ[X]) (hp : p.natDegree ≤ d) :
    (C c * X ^ l * p).natDegree ≤ l + d := by
  have hc : (C c * X ^ l).natDegree ≤ l :=
    (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)
  exact (natDegree_mul_le : (C c * X ^ l * p).natDegree ≤ _).trans (add_le_add hc hp)

namespace BoundaryLayerCoefficients
variable {n : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin n)
local notation "e" => EuclideanSpace.basisFun (Fin n) ℝ

theorem principalTerm_degree {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (l d : ℕ) (P : Y → ℂ[X]) {y : Y} (hp : (P y).natDegree ≤ d) :
    (B.principalTerm l P y).natDegree ≤ l + d :=
  scalar_X_pow_mul_degree_le _ _ _ _ hp

theorem normalTerm_degree {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (l d : ℕ) (P : Y → ℂ[X]) {y : Y} (hp : (P y).natDegree ≤ d) :
    (B.normalTerm l P y).natDegree ≤ l + d := by
  have he := scalar_X_pow_mul_degree_le (B.normalDrift (l - 1) y / 2) (l - 1) d
    (profileDerivative (B.kappa y) (P y)) ((profileDerivative_natDegree_le _ _).trans hp)
  exact he.trans (Nat.add_le_add_right (Nat.sub_le _ _) _)

theorem crossTerm_degree {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (l d : ℕ) (hl : 1 ≤ l) (P : Y → ℂ[X]) {y : Y} (hp : (P y).natDegree ≤ d) :
    (B.crossTerm l d P y).natDegree ≤ l + d := by
  apply (natDegree_C_mul_le _ _).trans
  apply natDegree_sum_le_of_forall_le
  intro i hi
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (scalar_X_pow_mul_degree_le _ (l - 1) (d + 1) _
    (profileSpatialDeriv_natDegree_le d (e j) B.kappa P hp)).trans (by omega)

theorem phaseDriftTerm_degree {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (l d : ℕ) (P : Y → ℂ[X]) {y : Y} (hp : (P y).natDegree ≤ d) :
    (B.phaseDriftTerm l P y).natDegree ≤ l + d := by
  apply (natDegree_C_mul_le _ _).trans
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (scalar_X_pow_mul_degree_le _ (l - 1) d _ hp).trans (by omega)

theorem tangentSecondTerm_degree {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (l d : ℕ) (hl : 2 ≤ l) (P : Y → ℂ[X]) {y : Y} (hp : (P y).natDegree ≤ d) :
    (B.tangentSecondTerm l d P y).natDegree ≤ l + d := by
  rw [tangentSecondTerm, natDegree_neg]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have h₁ := profileSpatialDeriv_natDegree_le d (e j) B.kappa P hp
  have h₂ := profileSpatialDeriv_natDegree_le (d + 1) (e i) B.kappa
    (profileSpatialDeriv d (e j) B.kappa P) h₁
  exact (scalar_X_pow_mul_degree_le _ (l - 2) (d + 1 + 1) _ h₂).trans (by omega)

theorem tangentFirstTerm_degree {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (l d : ℕ) (hl : 2 ≤ l) (P : Y → ℂ[X]) {y : Y} (hp : (P y).natDegree ≤ d) :
    (B.tangentFirstTerm l d P y).natDegree ≤ l + d := by
  rw [tangentFirstTerm, natDegree_neg]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (scalar_X_pow_mul_degree_le _ (l - 2) (d + 1) _
    (profileSpatialDeriv_natDegree_le d (e i) B.kappa P hp)).trans (by omega)

theorem forcing_degree {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (j k : ℕ) (hkj : k < j) (P : Y → ℂ[X]) {y : Y} (hp : (P y).natDegree ≤ 2 * k) :
    (B.forcing j k P y).natDegree ≤ 2 * j - 1 := by
  have hbase := natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le (B.principalTerm_degree (j - k) (2 * k) P hp)
        (B.normalTerm_degree (j - k) (2 * k) P hp))
      (B.crossTerm_degree (j - k) (2 * k) (by omega) P hp))
    (B.phaseDriftTerm_degree (j - k) (2 * k) P hp)
  have he : (B.forcing j k P y).natDegree ≤ j - k + 2 * k := by
    by_cases h : 2 ≤ j - k
    · simp only [forcing, ite_eq_left h]
      exact natDegree_add_le_of_degree_le hbase (natDegree_add_le_of_degree_le
        (B.tangentSecondTerm_degree (j - k) (2 * k) h P hp)
        (B.tangentFirstTerm_degree (j - k) (2 * k) h P hp))
    · simpa only [forcing, ite_eq_right h, add_zero] using hbase
  exact he.trans (by omega)

end BoundaryLayerCoefficients
end CalderonPatch.BoundaryLayer

open Polynomial Set Filter Topology
open scoped ContDiff
namespace CalderonPatch.BoundaryLayer
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[expose] def cutoffProfileFamily (η : ℝ → ℝ) (κ : E → ℝ) (P : E → ℂ[X]) (h : ℝ) (x : E × ℝ) : ℂ :=
  η x.2 • polynomialProfileFamily κ P (x.1, x.2 / h)

theorem cutoffProfileFamily_tsupport_subset
    (η : ℝ → ℝ) (κ : E → ℝ) (P : E → ℂ[X]) (h : ℝ)
    {K : Set E} (hK : IsClosed K) (hP0 : ∀ y ∉ K, P y = 0) :
    tsupport (cutoffProfileFamily η κ P h) ⊆ K ×ˢ tsupport η := by
  apply closure_minimal _ (hK.prod (isClosed_tsupport η))
  intro x hx
  constructor
  · by_contra hy
    have he := hP0 x.1 hy
    exact hx (by simp [cutoffProfileFamily, polynomialProfileFamily, he])
  · by_contra ht
    have he := image_eq_zero_of_notMem_tsupport ht
    exact hx (by simp [cutoffProfileFamily, he])

theorem cutoffProfileFamily_hasCompactSupport
    (η : ℝ → ℝ) (κ : E → ℝ) (P : E → ℂ[X]) (h : ℝ)
    {K : Set E} (hK : IsCompact K) (hη : HasCompactSupport η) (hP0 : ∀ y ∉ K, P y = 0) :
    HasCompactSupport (cutoffProfileFamily η κ P h) :=
  (hK.prod hη).of_isClosed_subset (isClosed_tsupport _)
    (cutoffProfileFamily_tsupport_subset η κ P h hK.isClosed hP0)

theorem cutoffProfileFamily_contDiff
    {η : ℝ → ℝ} {κ : E → ℝ} {P : E → ℂ[X]} {U : Set E} (hU : IsOpen U)
    (hη : ContDiff ℝ ∞ η) (hκ : ContDiffOn ℝ ∞ κ U) (hP : CoeffContDiffOn P U)
    (D : ℕ) (hD : ∀ y ∈ U, (P y).natDegree < D)
    {K : Set E} (hK : IsClosed K) (hKU : K ⊆ U) (hP0 : ∀ y ∉ K, P y = 0) (h : ℝ) :
    ContDiff ℝ ∞ (cutoffProfileFamily η κ P h) := by
  have hmap : ContDiff ℝ ∞ (fun x : E × ℝ => (x.1, x.2 / h)) :=
    contDiff_fst.prodMk (contDiff_snd.div_const h)
  have hOn : ContDiffOn ℝ ∞ (cutoffProfileFamily η κ P h) (U ×ˢ Set.univ) :=
    (hη.comp_contDiffOn contDiffOn_snd).smul
      ((hP.profile hκ D hD).comp hmap.contDiffOn
        (fun x (hx : x ∈ U ×ˢ (univ : Set ℝ)) => ⟨hx.1, mem_univ _⟩))
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport (cutoffProfileFamily η κ P h)
  · have hy := (cutoffProfileFamily_tsupport_subset η κ P h hK hP0 hx).1
    exact (hOn x ⟨hKU hy, mem_univ _⟩).contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hKU hy, mem_univ _⟩)
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hx)

end CalderonPatch.BoundaryLayer

open Polynomial Set Finset
open scoped ContDiff
namespace CalderonPatch.BoundaryLayer.BoundaryLayerCoefficients
variable {n : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin n)

@[expose] def transportSystem {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) (K : Set Y) (hK : IsClosed K) : TriangularLayerSystem U K where
  forcing := B.forcing
  regular j k _ P hP := B.forcing_regular hU j k hP
  degree j k hkj P hP y hy := B.forcing_degree j k hkj P (hP y hy)
  zero_outside j k _ P hP y hy := B.forcing_zero_outside j k P hK hP hy

@[expose] def transportScale {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U) (y : Y) : ℂ :=
  2 * (B.kappa y : ℂ)

theorem transportScale_smooth {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U) :
    ContDiffOn ℝ ∞ B.transportScale U :=
  contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn B.kappa_smooth)

theorem transportScale_ne_zero {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    {y : Y} (hy : y ∈ U) : B.transportScale y ≠ 0 :=
  mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (B.kappa_pos y hy).ne')

@[expose] def layerPolynomial {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (a : Y → ℂ) (j : ℕ) : Y → ℂ[X] :=
  triangularLayerPolynomial B.transportScale a B.forcing j

@[expose] def layerForcing {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (a : Y → ℂ) (j : ℕ) : Y → ℂ[X] :=
  totalLayerForcing B.transportScale a B.forcing j

theorem layerPolynomial_properties {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) {K : Set Y} (hK : IsClosed K) (a : Y → ℂ)
    (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0) (j : ℕ) :
    CoeffContDiffOn (B.layerPolynomial a j) U ∧
      (∀ y ∈ U, (B.layerPolynomial a j y).natDegree ≤ 2 * j) ∧
      (∀ y ∉ K, B.layerPolynomial a j y = 0) :=
  triangularLayerPolynomial_properties (B.transportSystem hU K hK) B.transportScale a
    B.transportScale_smooth (fun y hy => B.transportScale_ne_zero hy) ha ha0 j

theorem layerPolynomial_zero {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (a : Y → ℂ) (y : Y) : B.layerPolynomial a 0 y = C (a y) := by
  exact congrFun (triangularLayerPolynomial_zero B.transportScale a B.forcing) y

theorem layerPolynomial_transport {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) {K : Set Y} (hK : IsClosed K) (a : Y → ℂ)
    (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0)
    (j : ℕ) (hj : 0 < j) {y : Y} (hy : y ∈ U) :
    C (2 * (B.kappa y : ℂ)) * derivative (B.layerPolynomial a j y) -
      derivative (derivative (B.layerPolynomial a j y)) = B.layerForcing a j y :=
  triangularLayerPolynomial_transport (B.transportSystem hU K hK) B.transportScale a
    B.transportScale_smooth (fun y hy => B.transportScale_ne_zero hy) ha ha0 j hj hy

theorem layerPolynomial_face_zero {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (a : Y → ℂ) (j : ℕ) (hj : 0 < j) (y : Y) : (B.layerPolynomial a j y).eval 0 = 0 :=
  triangularLayerPolynomial_face_zero B.transportScale a B.forcing j hj y

@[expose] def profile {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (a : Y → ℂ) (j : ℕ) (x : Y × ℝ) : ℂ :=
  polynomialProfile (B.kappa x.1) (B.layerPolynomial a j x.1) x.2

theorem profile_contDiffOn {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) {K : Set Y} (hK : IsClosed K) (a : Y → ℂ)
    (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0) (j : ℕ) :
    ContDiffOn ℝ ∞ (B.profile a j) (U ×ˢ Set.univ) :=
  ((B.layerPolynomial_properties hU hK a ha ha0 j).1).profile B.kappa_smooth (2 * j + 1)
    (fun y hy => Nat.lt_succ_of_le ((B.layerPolynomial_properties hU hK a ha ha0 j).2.1 y hy))

theorem profile_transport {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) {K : Set Y} (hK : IsClosed K) (a : Y → ℂ)
    (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0)
    (j : ℕ) (hj : 0 < j) {y : Y} (hy : y ∈ U) (s : ℝ) :
    -deriv (deriv (fun t => B.profile a j (y, t))) s +
      B.kappa y ^ 2 • B.profile a j (y, s) = polynomialProfile (B.kappa y) (B.layerForcing a j y) s := by
  change -deriv (deriv (polynomialProfile (B.kappa y) (B.layerPolynomial a j y))) s +
    B.kappa y ^ 2 • polynomialProfile (B.kappa y) (B.layerPolynomial a j y) s = _
  rw [secondOrder_polynomialProfile, B.layerPolynomial_transport hU hK a ha ha0 j hj hy]

theorem profile_face_zero {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (a : Y → ℂ) (j : ℕ) (hj : 0 < j) (y : Y) : B.profile a j (y, 0) = 0 := by
  simp only [profile, polynomialProfile, mul_zero, Real.exp_zero, one_smul, Complex.ofReal_zero,
    B.layerPolynomial_face_zero a j hj y]

theorem cutoffProfile_contDiff {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) {K : Set Y} (hK : IsClosed K) (hKU : K ⊆ U) (a : Y → ℂ)
    (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0) (j : ℕ)
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (h : ℝ) :
    ContDiff ℝ ∞ (cutoffProfileFamily η B.kappa (B.layerPolynomial a j) h) :=
  cutoffProfileFamily_contDiff hU hη B.kappa_smooth (B.layerPolynomial_properties hU hK a ha ha0 j).1
    (2 * j + 1) (fun y hy => Nat.lt_succ_of_le ((B.layerPolynomial_properties hU hK a ha ha0 j).2.1 y hy))
    hK hKU (B.layerPolynomial_properties hU hK a ha ha0 j).2.2 h

theorem cutoffProfile_hasCompactSupport {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) {K : Set Y} (hK : IsCompact K) (a : Y → ℂ)
    (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0) (j : ℕ)
    (η : ℝ → ℝ) (hη : HasCompactSupport η) (h : ℝ) :
    HasCompactSupport (cutoffProfileFamily η B.kappa (B.layerPolynomial a j) h) :=
  cutoffProfileFamily_hasCompactSupport η B.kappa _ h hK hη
    (B.layerPolynomial_properties hU hK.isClosed a ha ha0 j).2.2

end CalderonPatch.BoundaryLayer.BoundaryLayerCoefficients

end

section

public section

noncomputable section

open Polynomial Set Finset
open scoped ContDiff
namespace CalderonPatch.BoundaryLayer

def profileBound (c : ℝ) (D : ℕ) (b : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range D, b j * (j.factorial : ℝ) / c ^ j

theorem profileBound_nonneg {c : ℝ} (hc : 0 < c) (D : ℕ) {b : ℕ → ℝ}
    (hb : ∀ j, 0 ≤ b j) : 0 ≤ profileBound c D b :=
  sum_nonneg (fun j _ => div_nonneg (mul_nonneg (hb j) (Nat.cast_nonneg _)) (pow_nonneg hc.le _))

theorem norm_polynomialProfile_le_bound {κ c s : ℝ} (hc : 0 < c) (hκ : c ≤ κ) (hs : 0 ≤ s)
    (p : ℂ[X]) (D : ℕ) (hp : p.natDegree < D) :
    ‖polynomialProfile κ p s‖ ≤ profileBound c D (fun j => ‖p.coeff j‖) := by
  have he : Real.exp (-κ * s) ≤ Real.exp (-c * s) := Real.exp_le_exp.mpr (by nlinarith)
  rw [polynomialProfile, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    eval_eq_sum_range' hp]
  calc
    Real.exp (-κ * s) * ‖∑ j ∈ range D, p.coeff j * (s : ℂ) ^ j‖ ≤
        Real.exp (-κ * s) * ∑ j ∈ range D, ‖p.coeff j * (s : ℂ) ^ j‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_nonneg _)
    _ = ∑ j ∈ range D, ‖p.coeff j‖ * (s ^ j * Real.exp (-κ * s)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs]
      ring
    _ ≤ profileBound c D (fun j => ‖p.coeff j‖) := by
      apply sum_le_sum
      intro j hj
      have hjb := (mul_le_mul_of_nonneg_left he (pow_nonneg hs j)).trans
        (pow_mul_exp_neg_mul_le hc hs j)
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hjb (norm_nonneg (p.coeff j))

theorem polynomialProfile_split_exp (κ c : ℝ) (p : ℂ[X]) (s : ℝ) :
    polynomialProfile κ p s = Real.exp (-c * s) • polynomialProfile (κ - c) p s := by
  rw [polynomialProfile, polynomialProfile, smul_smul, ← Real.exp_add]
  congr 2
  ring

theorem norm_polynomialProfile_le_exp_bound {κ c s : ℝ} (hc : 0 < c) (hκ : c ≤ κ) (hs : 0 ≤ s)
    (p : ℂ[X]) (D : ℕ) (hp : p.natDegree < D) :
    ‖polynomialProfile κ p s‖ ≤
      profileBound (c / 2) D (fun j => ‖p.coeff j‖) * Real.exp (-(c / 2) * s) := by
  rw [polynomialProfile_split_exp κ (c / 2), norm_smul,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left
    (norm_polynomialProfile_le_bound (by positivity : 0 < c / 2)
      (by linarith : c / 2 ≤ κ - c / 2) hs p D hp) (Real.exp_nonneg (-(c / 2) * s))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_positive_lower_bound_on_compact {K : Set E} (hK : IsCompact K)
    {κ : E → ℝ} (hκ : ContinuousOn κ K) (hpos : ∀ y ∈ K, 0 < κ y) :
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ K, c ≤ κ y := by
  by_cases hne : K.Nonempty
  · obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn hne hκ
    exact ⟨κ y, hpos y hy, fun z hz => hmin hz⟩
  · exact ⟨1, zero_lt_one, fun y hy => (hne ⟨y, hy⟩).elim⟩

theorem exists_uniform_polynomialProfile_exp_bound_of_lower_bound
    {U K : Set E} (hK : IsCompact K) (hKU : K ⊆ U)
    {κ : E → ℝ} {c : ℝ} (hc : 0 < c) (hcκ : ∀ y ∈ K, c ≤ κ y)
    {P : E → ℂ[X]} (hP : CoeffContDiffOn P U) (D : ℕ)
    (hD : ∀ y ∈ K, (P y).natDegree < D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ∀ s : ℝ, 0 ≤ s →
      ‖polynomialProfile (κ y) (P y) s‖ ≤ C * Real.exp (-(c / 2) * s) := by
  have hcoeff : ∀ j : ℕ, ∃ b : ℝ, ∀ y ∈ K, ‖(P y).coeff j‖ ≤ b :=
    fun j => hK.exists_bound_of_continuousOn ((hP j).continuousOn.mono hKU)
  choose b hb using hcoeff
  let B : ℕ → ℝ := fun j => max 0 (b j)
  refine ⟨profileBound (c / 2) D B,
    profileBound_nonneg (by positivity) D (fun j => le_max_left _ _), ?_⟩
  intro y hy s hs
  apply (norm_polynomialProfile_le_exp_bound hc (hcκ y hy) hs (P y) D (hD y hy)).trans
  apply mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
  apply sum_le_sum
  intro j hj
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((hb j y hy).trans (le_max_right _ _)) (Nat.cast_nonneg _))
    (pow_nonneg (by positivity : 0 ≤ c / 2) j)

theorem exists_uniform_polynomialProfile_exp_bound
    {U K : Set E} (hK : IsCompact K) (hKU : K ⊆ U)
    {κ : E → ℝ} (hκ : ContDiffOn ℝ ∞ κ U) (hpos : ∀ y ∈ U, 0 < κ y)
    {P : E → ℂ[X]} (hP : CoeffContDiffOn P U) (D : ℕ)
    (hD : ∀ y ∈ K, (P y).natDegree < D) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ y ∈ K, ∀ s : ℝ, 0 ≤ s →
      ‖polynomialProfile (κ y) (P y) s‖ ≤ C * Real.exp (-c * s) := by
  obtain ⟨c, hc, hcκ⟩ := exists_positive_lower_bound_on_compact hK
    (hκ.continuousOn.mono hKU) (fun y hy => hpos y (hKU hy))
  obtain ⟨C, hC, hbound⟩ := exists_uniform_polynomialProfile_exp_bound_of_lower_bound
    hK hKU hc hcκ hP D hD
  exact ⟨c / 2, C, by positivity, hC, hbound⟩

end CalderonPatch.BoundaryLayer

open Polynomial Set Finset
open scoped ContDiff
namespace CalderonPatch.BoundaryLayer
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_uniform_finite_profile_exp_bound
    {ι : Type*} [Fintype ι] {U K : Set E} (hK : IsCompact K) (hKU : K ⊆ U)
    {κ : E → ℝ} (hκ : ContDiffOn ℝ ∞ κ U) (hpos : ∀ y ∈ U, 0 < κ y)
    (P : ι → E → ℂ[X]) (hP : ∀ i, CoeffContDiffOn (P i) U) (D : ι → ℕ)
    (hD : ∀ i y, y ∈ K → (P i y).natDegree < D i) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ i y, y ∈ K → ∀ s : ℝ, 0 ≤ s →
      ‖polynomialProfile (κ y) (P i y) s‖ ≤ C * Real.exp (-c * s) := by
  obtain ⟨c, hc, hcκ⟩ := exists_positive_lower_bound_on_compact hK
    (hκ.continuousOn.mono hKU) (fun y hy => hpos y (hKU hy))
  have hi : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ∀ s : ℝ, 0 ≤ s →
      ‖polynomialProfile (κ y) (P i y) s‖ ≤ C * Real.exp (-(c / 2) * s) :=
    fun i => exists_uniform_polynomialProfile_exp_bound_of_lower_bound hK hKU hc hcκ (hP i) (D i) (hD i)
  choose C hC hbound using hi
  refine ⟨c / 2, ∑ i, C i, by positivity, sum_nonneg (fun i _ => hC i), ?_⟩
  intro i y hy s hs
  apply (hbound i y hy s hs).trans
  exact mul_le_mul_of_nonneg_right (single_le_sum (fun j _ => hC j) (mem_univ i)) (Real.exp_nonneg _)

theorem exists_uniform_profile_moment_exp_bound
    {U K : Set E} (hK : IsCompact K) (hKU : K ⊆ U)
    {κ : E → ℝ} (hκ : ContDiffOn ℝ ∞ κ U) (hpos : ∀ y ∈ U, 0 < κ y)
    {P : E → ℂ[X]} (hP : CoeffContDiffOn P U) (D : ℕ)
    (hD : ∀ y ∈ K, (P y).natDegree < D) (m : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ y ∈ K, ∀ s : ℝ, 0 ≤ s →
      s ^ m * ‖polynomialProfile (κ y) (P y) s‖ ≤ C * Real.exp (-c * s) := by
  let Q : E → ℂ[X] := fun y => X ^ m * P y
  have hQ : CoeffContDiffOn Q U := (CoeffContDiffOn.const (X ^ m) U).mul hP
  have hd : ∀ y ∈ K, (Q y).natDegree < m + D := by
    intro y hy
    exact (natDegree_mul_le.trans (Nat.add_le_add_right (natDegree_X_pow_le m) _)).trans_lt
      (Nat.add_lt_add_left (hD y hy) m)
  obtain ⟨c, C, hc, hC, hb⟩ := exists_uniform_polynomialProfile_exp_bound hK hKU hκ hpos hQ (m + D) hd
  refine ⟨c, C, hc, hC, ?_⟩
  intro y hy s hs
  have he : ‖polynomialProfile (κ y) (Q y) s‖ = s ^ m * ‖polynomialProfile (κ y) (P y) s‖ := by
    simp only [Q, polynomialProfile, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      eval_mul, eval_pow, eval_X, norm_mul, norm_pow, Complex.norm_real, abs_of_nonneg hs]
    ring
  rw [← he]
  exact hb y hy s hs

theorem exponential_profile_tail_bound
    {κ C c δ t h : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hδ : 0 < δ)
    (hh : 0 < h) (ht : δ ≤ t) (p : ℂ[X])
    (hp : ‖polynomialProfile κ p (t / h)‖ ≤ C * Real.exp (-c * (t / h))) (K d : ℕ) :
    ‖polynomialProfile κ p (t / h)‖ / h ^ d ≤
      (C * ((K + d).factorial : ℝ) / (c * δ) ^ (K + d)) * h ^ K := by
  have hde : δ / h ≤ t / h := div_le_div_of_nonneg_right ht hh.le
  have he : Real.exp (-c * (t / h)) ≤ Real.exp (-(c * δ) / h) := by
    apply Real.exp_le_exp.mpr
    calc
      -c * (t / h) ≤ -c * (δ / h) := mul_le_mul_of_nonpos_left hde (neg_nonpos.mpr hc.le)
      _ = -(c * δ) / h := by ring
  have hp' := hp.trans (mul_le_mul_of_nonneg_left he hC)
  have hb := exp_neg_div_div_pow_le (mul_pos hc hδ) hh K d
  calc
    ‖polynomialProfile κ p (t / h)‖ / h ^ d ≤ C * Real.exp (-(c * δ) / h) / h ^ d :=
      div_le_div_of_nonneg_right hp' (pow_nonneg hh.le d)
    _ = C * (Real.exp (-(c * δ) / h) / h ^ d) := by ring
    _ ≤ C * (((K + d).factorial : ℝ) / (c * δ) ^ (K + d) * h ^ K) :=
      mul_le_mul_of_nonneg_left hb hC
    _ = _ := by ring

end CalderonPatch.BoundaryLayer

open Polynomial Set Finset
open scoped ContDiff
namespace CalderonPatch.BoundaryLayer
variable {n : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin n)

@[expose] def tangentialPhaseRead (ξ : Fin n → ℝ) (h : ℝ) : Y →L[ℝ] ℝ :=
  h⁻¹ • ∑ i : Fin n, ξ i • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i

@[expose] def tangentialWave (ξ : Fin n → ℝ) (h : ℝ) (y : Y) : ℂ :=
  Complex.exp (Complex.I * (tangentialPhaseRead ξ h y : ℂ))

theorem tangentialWave_contDiff (ξ : Fin n → ℝ) (h : ℝ) : ContDiff ℝ ∞ (tangentialWave ξ h) :=
  (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (tangentialPhaseRead ξ h).contDiff)).cexp

theorem norm_tangentialWave (ξ : Fin n → ℝ) (h : ℝ) (y : Y) : ‖tangentialWave ξ h y‖ = 1 := by
  simp [tangentialWave, Complex.norm_exp]

namespace BoundaryLayerCoefficients

@[expose] def finiteWave {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (a : Y → ℂ) (η : ℝ → ℝ) (N : ℕ) (h : ℝ) (x : Y × ℝ) : ℂ :=
  tangentialWave ξ h x.1 * ∑ j ∈ range (N + 1),
    (h ^ j : ℂ) * cutoffProfileFamily η B.kappa (B.layerPolynomial a j) h x

theorem finiteWave_contDiff {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) {K : Set Y} (hK : IsClosed K) (hKU : K ⊆ U) (a : Y → ℂ)
    (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0)
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (N : ℕ) (h : ℝ) :
    ContDiff ℝ ∞ (B.finiteWave a η N h) := by
  apply ((tangentialWave_contDiff ξ h).comp contDiff_fst).mul
  apply ContDiff.sum
  intro j hj
  exact contDiff_const.mul (B.cutoffProfile_contDiff hU hK hKU a ha ha0 j η hη h)

theorem finiteWave_tsupport_subset {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) {K : Set Y} (hK : IsClosed K) (a : Y → ℂ)
    (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0)
    (η : ℝ → ℝ) (N : ℕ) (h : ℝ) : tsupport (B.finiteWave a η N h) ⊆ K ×ˢ tsupport η := by
  apply closure_minimal ?_ (hK.prod (isClosed_tsupport η))
  intro x hx
  by_contra hout
  have hz (j : ℕ) : cutoffProfileFamily η B.kappa (B.layerPolynomial a j) h x = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    exact hout ((cutoffProfileFamily_tsupport_subset η B.kappa _ h hK
      (B.layerPolynomial_properties hU hK a ha ha0 j).2.2) hm)
  exact hx (by simp only [finiteWave, hz, mul_zero, sum_const_zero])

theorem finiteWave_hasCompactSupport {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) {K : Set Y} (hK : IsCompact K) (a : Y → ℂ)
    (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0)
    (η : ℝ → ℝ) (hη : HasCompactSupport η) (N : ℕ) (h : ℝ) :
    HasCompactSupport (B.finiteWave a η N h) :=
  (hK.prod hη).of_isClosed_subset (isClosed_tsupport _)
    (B.finiteWave_tsupport_subset hU hK.isClosed a ha ha0 η N h)

theorem profile_face_base {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (a : Y → ℂ) (y : Y) : B.profile a 0 (y, 0) = a y := by
  simp [profile, B.layerPolynomial_zero, polynomialProfile]

theorem finiteWave_face {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (a : Y → ℂ) (η : ℝ → ℝ) (hη : η 0 = 1) (N : ℕ) (h : ℝ) (y : Y) :
    B.finiteWave a η N h (y, 0) = tangentialWave ξ h y * a y := by
  unfold finiteWave
  congr 1
  rw [sum_eq_single 0]
  · simpa only [cutoffProfileFamily, polynomialProfileFamily, polynomialProfile, profile, zero_div, hη, one_smul, pow_zero,
      Complex.ofReal_one, one_mul] using B.profile_face_base a y
  · intro j hj hj0
    have he := B.profile_face_zero a j (Nat.pos_of_ne_zero hj0) y
    simpa only [cutoffProfileFamily, polynomialProfileFamily, polynomialProfile, profile, zero_div, polynomialProfileFamily, polynomialProfile, profile, smul_zero, mul_zero] using congrArg
      (fun z : ℂ => (h ^ j : ℂ) * (η 0 • z)) he
  · intro h0
    exact (h0 (mem_range.mpr (Nat.zero_lt_succ N))).elim

end BoundaryLayerCoefficients
end CalderonPatch.BoundaryLayer

open Polynomial Set Finset
open scoped ContDiff
namespace CalderonPatch.BoundaryLayer
variable {n : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin n)

theorem hasDerivAt_cutoffProfile_normal
    (η : ℝ → ℝ) (hη : HasDerivAt η 0 0) (hη0 : η 0 = 1)
    (κ : Y → ℝ) (P : Y → ℂ[X]) (h : ℝ) (y : Y) :
    HasDerivAt (fun t => cutoffProfileFamily η κ P h (y, t))
      ((profileDerivative (κ y) (P y)).eval 0 / (h : ℂ)) 0 := by
  have hp0 : HasDerivAt (polynomialProfile (κ y) (P y))
      (polynomialProfile (κ y) (profileDerivative (κ y) (P y)) 0) ((0 : ℝ) / h) := by
    simpa only [zero_div] using hasDerivAt_polynomialProfile (κ y) (P y) 0
  have hscale : HasDerivAt (fun t : ℝ => t / h) (1 / h) 0 := by
    simpa only [id_eq] using (hasDerivAt_id (0 : ℝ)).div_const h
  have hp := hp0.scomp 0 hscale
  have hp' : HasDerivAt (fun t : ℝ => polynomialProfile (κ y) (P y) (t / h))
      ((profileDerivative (κ y) (P y)).eval 0 / (h : ℂ)) 0 := by
    have he : (1 / h) • polynomialProfile (κ y) (profileDerivative (κ y) (P y)) 0 =
        ((profileDerivative (κ y) (P y)).eval 0 / (h : ℂ)) := by
      simp [polynomialProfile, Complex.real_smul, div_eq_mul_inv, mul_comm]
    rw [he] at hp
    exact hp
  change HasDerivAt (fun t : ℝ => η t • polynomialProfile (κ y) (P y) (t / h)) _ 0
  convert hη.smul hp' using 1 <;> simp only [hη0, one_smul, zero_smul, add_zero]

namespace BoundaryLayerCoefficients

@[expose] def traceCoefficient {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (a : Y → ℂ) (j : ℕ) (y : Y) : ℂ :=
  (profileDerivative (B.kappa y) (B.layerPolynomial a j y)).eval 0

theorem traceCoefficient_zero {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (a : Y → ℂ) (y : Y) : B.traceCoefficient a 0 y = -(B.kappa y : ℂ) * a y := by
  simp [traceCoefficient, B.layerPolynomial_zero, profileDerivative]

theorem traceCoefficient_positive {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) {K : Set Y} (hK : IsClosed K) (a : Y → ℂ)
    (ha : ContDiffOn ℝ ∞ a U) (ha0 : ∀ y ∉ K, a y = 0)
    (j : ℕ) (hj : 0 < j) {y : Y} (hy : y ∈ U) :
    B.traceCoefficient a j y = polynomialTrace (2 * (B.kappa y : ℂ)) (B.layerForcing a j y) := by
  unfold traceCoefficient profileDerivative
  rw [eval_sub, eval_mul, eval_C, B.layerPolynomial_face_zero a j hj y, mul_zero, sub_zero]
  exact triangularLayerPolynomial_trace (B.transportSystem hU K hK) B.transportScale a
    B.transportScale_smooth (fun z hz => B.transportScale_ne_zero hz) ha ha0 j hj hy

theorem hasDerivAt_finiteWave_normal {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (a : Y → ℂ) (η : ℝ → ℝ) (hη : HasDerivAt η 0 0) (hη0 : η 0 = 1)
    (N : ℕ) (h : ℝ) (y : Y) :
    HasDerivAt (fun t => B.finiteWave a η N h (y, t))
      (tangentialWave ξ h y * ((∑ j ∈ range (N + 1), (h ^ j : ℂ) * B.traceCoefficient a j y) / (h : ℂ))) 0 := by
  have hs : HasDerivAt
      (fun t : ℝ => ∑ j ∈ range (N + 1), (h ^ j : ℂ) *
        cutoffProfileFamily η B.kappa (B.layerPolynomial a j) h (y, t))
      (∑ j ∈ range (N + 1), (h ^ j : ℂ) * (B.traceCoefficient a j y / (h : ℂ))) 0 := by
    apply HasDerivAt.fun_sum
    intro j hj
    exact (hasDerivAt_cutoffProfile_normal η hη hη0 B.kappa (B.layerPolynomial a j) h y).const_mul _
  convert hs.const_mul (tangentialWave ξ h y) using 1
  · rfl
  · simp only [← mul_div_assoc, sum_div]

theorem finiteWave_scaled_trace {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (a : Y → ℂ) (η : ℝ → ℝ) (hη : HasDerivAt η 0 0) (hη0 : η 0 = 1)
    (N : ℕ) {h : ℝ} (hh : h ≠ 0) (y : Y) :
    (h : ℂ) * (tangentialWave ξ h y)⁻¹ * deriv (fun t => B.finiteWave a η N h (y, t)) 0 =
      ∑ j ∈ range (N + 1), (h ^ j : ℂ) * B.traceCoefficient a j y := by
  rw [(B.hasDerivAt_finiteWave_normal a η hη hη0 N h y).deriv]
  have hw : tangentialWave ξ h y ≠ 0 := Complex.exp_ne_zero _
  have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  field_simp

end BoundaryLayerCoefficients
end CalderonPatch.BoundaryLayer

open Set Filter Topology
open scoped ContDiff
namespace CalderonPatch.BoundaryLayer
variable {n : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin n)

@[expose] def phaseRate (ξ : Fin n → ℝ) (h : ℝ) (v : Y) : ℂ :=
  Complex.I * (tangentialPhaseRead ξ h v : ℂ)

theorem tangentialPhaseRead_basis (ξ : Fin n → ℝ) (h : ℝ) (i : Fin n) :
    tangentialPhaseRead ξ h (EuclideanSpace.basisFun (Fin n) ℝ i) = ξ i / h := by
  simp [tangentialPhaseRead, EuclideanSpace.basisFun_apply, PiLp.single_apply, div_eq_mul_inv, mul_comm]

theorem fderiv_tangentialWave_direction (ξ : Fin n → ℝ) (h : ℝ) (y v : Y) :
    fderiv ℝ (tangentialWave ξ h) y v = tangentialWave ξ h y * phaseRate ξ h v := by
  have hd := ((Complex.ofRealCLM.hasFDerivAt.comp y (tangentialPhaseRead ξ h).hasFDerivAt).const_mul Complex.I).cexp
  change fderiv ℝ (fun x => Complex.exp (Complex.I * (Complex.ofRealCLM ∘ tangentialPhaseRead ξ h) x)) y v = _
  rw [hd.fderiv]
  change Complex.exp (Complex.I * (tangentialPhaseRead ξ h y : ℂ)) *
    (Complex.I * (tangentialPhaseRead ξ h v : ℂ)) = _
  rfl

theorem fderiv_tangentialWave_mul_direction (ξ : Fin n → ℝ) (h : ℝ) {f : Y → ℂ}
    {y : Y} (hf : DifferentiableAt ℝ f y) (v : Y) :
    fderiv ℝ (fun x => tangentialWave ξ h x * f x) y v =
      tangentialWave ξ h y * (phaseRate ξ h v * f y + fderiv ℝ f y v) := by
  rw [fderiv_fun_mul ((tangentialWave_contDiff ξ h).differentiable (by decide) y) hf]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [fderiv_tangentialWave_direction]
  ring

theorem fderiv_twice_tangentialWave_mul_direction
    (ξ : Fin n → ℝ) (h : ℝ) {U : Set Y} (hU : IsOpen U) {f : Y → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) {y : Y} (hy : y ∈ U) (u v : Y) :
    fderiv ℝ (fun x => fderiv ℝ (fun z => tangentialWave ξ h z * f z) x v) y u =
      tangentialWave ξ h y *
        (phaseRate ξ h u * phaseRate ξ h v * f y +
          phaseRate ξ h v * fderiv ℝ f y u + phaseRate ξ h u * fderiv ℝ f y v +
            fderiv ℝ (fun x => fderiv ℝ f x v) y u) := by
  have hdf : ContDiffOn ℝ ∞ (fun x => fderiv ℝ f x v) U :=
    (hf.fderiv_of_isOpen hU (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiffOn_const
  have hfy : DifferentiableAt ℝ f y := (hf y hy).contDiffAt (hU.mem_nhds hy) |>.differentiableAt (by decide)
  have hdfy : DifferentiableAt ℝ (fun x => fderiv ℝ f x v) y :=
    (hdf y hy).contDiffAt (hU.mem_nhds hy) |>.differentiableAt (by decide)
  have he : (fun x => fderiv ℝ (fun z => tangentialWave ξ h z * f z) x v) =ᶠ[𝓝 y]
      (fun x => tangentialWave ξ h x * (phaseRate ξ h v * f x + fderiv ℝ f x v)) := by
    filter_upwards [hU.mem_nhds hy] with x hx
    exact fderiv_tangentialWave_mul_direction ξ h
      ((hf x hx).contDiffAt (hU.mem_nhds hx) |>.differentiableAt (by decide)) v
  have hinner : DifferentiableAt ℝ (fun x => phaseRate ξ h v * f x + fderiv ℝ f x v) y :=
    (hfy.const_mul (phaseRate ξ h v)).add hdfy
  rw [he.fderiv_eq, fderiv_tangentialWave_mul_direction ξ h hinner u]
  rw [fderiv_fun_add (hfy.const_mul _) hdfy, fderiv_const_mul hfy (phaseRate ξ h v)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

end CalderonPatch.BoundaryLayer

open Polynomial Set Filter Topology Finset
open scoped ContDiff
namespace CalderonPatch.BoundaryLayer

theorem polynomialProfile_add (κ : ℝ) (p q : ℂ[X]) (s : ℝ) :
    polynomialProfile κ (p + q) s = polynomialProfile κ p s + polynomialProfile κ q s := by
  simp [polynomialProfile, smul_add]

theorem polynomialProfile_neg (κ : ℝ) (p : ℂ[X]) (s : ℝ) :
    polynomialProfile κ (-p) s = -polynomialProfile κ p s := by
  simp [polynomialProfile]

theorem polynomialProfile_sum {ι : Type*} (κ : ℝ) (A : Finset ι) (p : ι → ℂ[X]) (s : ℝ) :
    polynomialProfile κ (∑ i ∈ A, p i) s = ∑ i ∈ A, polynomialProfile κ (p i) s := by
  simp only [polynomialProfile, eval_finsetSum, smul_sum]

theorem polynomialProfile_C_X_mul (κ : ℝ) (c : ℂ) (l : ℕ) (p : ℂ[X]) (s : ℝ) :
    polynomialProfile κ (C c * X ^ l * p) s = c * (s : ℂ) ^ l * polynomialProfile κ p s := by
  simp only [polynomialProfile, eval_mul, eval_C, eval_pow, eval_X, Complex.real_smul]
  ring

theorem polynomialProfile_C_mul (κ : ℝ) (c : ℂ) (p : ℂ[X]) (s : ℝ) :
    polynomialProfile κ (C c * p) s = c * polynomialProfile κ p s := by
  simpa only [pow_zero, mul_one] using polynomialProfile_C_X_mul κ c 0 p s

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem CoeffContDiffOn.profile_slice {U : Set E} {P : E → ℂ[X]} {κ : E → ℝ}
    (hP : CoeffContDiffOn P U) (hκ : ContDiffOn ℝ ∞ κ U) (D : ℕ)
    (hD : ∀ y ∈ U, (P y).natDegree ≤ D) (s : ℝ) :
    ContDiffOn ℝ ∞ (fun y => polynomialProfile (κ y) (P y) s) U :=
  ((hκ.neg.mul contDiffOn_const).exp).smul (hP.eval_const D hD s)

theorem fderiv_twice_polynomialProfile_direction {U : Set E} (hU : IsOpen U)
    {P : E → ℂ[X]} {κ : E → ℝ} (hP : CoeffContDiffOn P U) (hκ : ContDiffOn ℝ ∞ κ U)
    (D : ℕ) (hD : ∀ x ∈ U, (P x).natDegree ≤ D) {y : E} (hy : y ∈ U) (s : ℝ) (u v : E) :
    fderiv ℝ (fun x => fderiv ℝ (fun z => polynomialProfile (κ z) (P z) s) x v) y u =
      polynomialProfile (κ y) (profileSpatialDeriv (D + 1) u κ (profileSpatialDeriv D v κ P) y) s := by
  have he : (fun x => fderiv ℝ (fun z => polynomialProfile (κ z) (P z) s) x v) =ᶠ[𝓝 y]
      (fun x => polynomialProfile (κ x) (profileSpatialDeriv D v κ P x) s) := by
    filter_upwards [hU.mem_nhds hy] with x hx
    exact fderiv_polynomialProfile_direction hU hP hκ D hD hx s v
  rw [he.fderiv_eq]
  exact fderiv_polynomialProfile_direction hU (hP.profileSpatialDeriv hU hκ D v) hκ (D + 1)
    (fun x hx => profileSpatialDeriv_natDegree_le D v κ P (hD x hx)) hy s u

end CalderonPatch.BoundaryLayer

open Polynomial Set Finset
open scoped ContDiff
namespace CalderonPatch.BoundaryLayer.BoundaryLayerCoefficients
variable {n : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin n)
local notation "e" => EuclideanSpace.basisFun (Fin n) ℝ

theorem principalTerm_read {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (l : ℕ) (P : Y → ℂ[X]) (y : Y) (s : ℝ) :
    polynomialProfile (B.kappa y) (B.principalTerm l P y) s =
      (∑ i, ∑ j, B.inverse l i j y * (ξ i : ℂ) * (ξ j : ℂ)) *
        (s : ℂ) ^ l * polynomialProfile (B.kappa y) (P y) s :=
  polynomialProfile_C_X_mul _ _ _ _ _

theorem normalTerm_read {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (l : ℕ) (P : Y → ℂ[X]) (y : Y) (s : ℝ) :
    polynomialProfile (B.kappa y) (B.normalTerm l P y) s =
      (B.normalDrift (l - 1) y / 2) * (s : ℂ) ^ (l - 1) *
        deriv (polynomialProfile (B.kappa y) (P y)) s := by
  rw [deriv_polynomialProfile]
  exact polynomialProfile_C_X_mul _ _ _ _ _

theorem crossTerm_read {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) (l d : ℕ) {P : Y → ℂ[X]} (hP : CoeffContDiffOn P U)
    (hD : ∀ y ∈ U, (P y).natDegree ≤ d) {y : Y} (hy : y ∈ U) (s : ℝ) :
    polynomialProfile (B.kappa y) (B.crossTerm l d P y) s =
      (-2 * Complex.I) * ∑ i, ∑ j,
        (B.inverse (l - 1) i j y * (ξ i : ℂ)) * (s : ℂ) ^ (l - 1) *
          fderiv ℝ (fun x => polynomialProfile (B.kappa x) (P x) s) y (e j) := by
  unfold crossTerm
  rw [polynomialProfile_C_mul, polynomialProfile_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [polynomialProfile_sum]
  apply sum_congr rfl
  intro j hj
  rw [polynomialProfile_C_X_mul, fderiv_polynomialProfile_direction hU hP B.kappa_smooth d hD hy s (e j)]

theorem phaseDriftTerm_read {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (l : ℕ) (P : Y → ℂ[X]) (y : Y) (s : ℝ) :
    polynomialProfile (B.kappa y) (B.phaseDriftTerm l P y) s =
      (-Complex.I) * ∑ i, (B.tangentDrift (l - 1) i y * (ξ i : ℂ)) *
        (s : ℂ) ^ (l - 1) * polynomialProfile (B.kappa y) (P y) s := by
  unfold phaseDriftTerm
  rw [polynomialProfile_C_mul, polynomialProfile_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  exact polynomialProfile_C_X_mul _ _ _ _ _

theorem tangentSecondTerm_read {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) (l d : ℕ) {P : Y → ℂ[X]} (hP : CoeffContDiffOn P U)
    (hD : ∀ y ∈ U, (P y).natDegree ≤ d) {y : Y} (hy : y ∈ U) (s : ℝ) :
    polynomialProfile (B.kappa y) (B.tangentSecondTerm l d P y) s =
      -(∑ i, ∑ j, B.inverse (l - 2) i j y * (s : ℂ) ^ (l - 2) *
        fderiv ℝ (fun x => fderiv ℝ (fun z => polynomialProfile (B.kappa z) (P z) s) x (e j)) y (e i)) := by
  unfold tangentSecondTerm
  rw [polynomialProfile_neg, polynomialProfile_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [polynomialProfile_sum]
  apply sum_congr rfl
  intro j hj
  rw [polynomialProfile_C_X_mul,
    fderiv_twice_polynomialProfile_direction hU hP B.kappa_smooth d hD hy s (e i) (e j)]

theorem tangentFirstTerm_read {ξ : Fin n → ℝ} {U : Set Y} (B : BoundaryLayerCoefficients ξ U)
    (hU : IsOpen U) (l d : ℕ) {P : Y → ℂ[X]} (hP : CoeffContDiffOn P U)
    (hD : ∀ y ∈ U, (P y).natDegree ≤ d) {y : Y} (hy : y ∈ U) (s : ℝ) :
    polynomialProfile (B.kappa y) (B.tangentFirstTerm l d P y) s =
      -(∑ i, B.tangentDrift (l - 2) i y * (s : ℂ) ^ (l - 2) *
        fderiv ℝ (fun x => polynomialProfile (B.kappa x) (P x) s) y (e i)) := by
  unfold tangentFirstTerm
  rw [polynomialProfile_neg, polynomialProfile_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [polynomialProfile_C_X_mul, fderiv_polynomialProfile_direction hU hP B.kappa_smooth d hD hy s (e i)]

end CalderonPatch.BoundaryLayer.BoundaryLayerCoefficients

end

public section
noncomputable section
open Polynomial Set
open scoped ContDiff
namespace CalderonPatch.BoundaryLayer.BoundaryLayerCoefficients

variable {n : ℕ}
local notation "Y" => EuclideanSpace ℝ (Fin n)

/-- A potential Taylor term first appears two orders after the profile it
multiplies, because the semiclassical equation is scaled by the frequency squared. -/
@[expose] def potentialForcing (q : ℕ → Y → ℂ) (j k : ℕ) (P : Y → ℂ[X]) : Y → ℂ[X] :=
  if 2 ≤ j - k then fun y => monomial (j - k - 2) (q (j - k - 2) y) * P y else fun _ => 0

/-- Formal transport system including a smooth complex zeroth-order coefficient. -/
@[expose] def transportSystemWithPotential {ξ : Fin n → ℝ} {U K : Set Y}
    (B : BoundaryLayerCoefficients ξ U) (hU : IsOpen U) (hK : IsClosed K)
    (q : ℕ → Y → ℂ) (hq : ∀ j, ContDiffOn ℝ ∞ (q j) U) : TriangularLayerSystem U K where
  forcing j k P y := B.forcing j k P y + potentialForcing q j k P y
  regular j k _ P hP := by
    apply (B.forcing_regular hU j k hP).add
    by_cases h : 2 ≤ j - k
    · simpa only [potentialForcing, if_pos h] using
        (CoeffContDiffOn.monomial (hq (j - k - 2)) (j - k - 2)).mul hP
    · simpa only [potentialForcing, if_neg h] using CoeffContDiffOn.const (0 : ℂ[X]) U
  degree j k hkj P hP y hy := by
    apply natDegree_add_le_of_degree_le (B.forcing_degree j k hkj P (hP y hy))
    by_cases h : 2 ≤ j - k
    · rw [potentialForcing, if_pos h]
      have hm : (monomial (j - k - 2) (q (j - k - 2) y)).natDegree ≤ j - k - 2 :=
        natDegree_monomial_le _
      have hp := hP y hy
      exact natDegree_mul_le.trans (by omega : _ ≤ 2 * j - 1)
    · simp [potentialForcing, h]
  zero_outside j k _ P hP y hy := by
    by_cases h : 2 ≤ j - k <;>
      simp [h, B.forcing_zero_outside j k P hK hP hy, potentialForcing, hP y hy]

end CalderonPatch.BoundaryLayer.BoundaryLayerCoefficients
