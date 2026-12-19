module

public import Proof.LocalCalderon.CollarF1Rellich
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib

/-! The divergence identity with a cutoff across the inner level. The
derivative of the cutoff gives a nonnegative tangential flux. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Energy
open MeasureTheory
open scoped ContDiff BigOperators
open LocalCalderon.Thm21
variable {n : ℕ}

theorem integral_coordDiv_zero {V : E n → Fin n → ℝ}
    (hV : ∀ i, ContDiff ℝ 1 (fun y => V y i))
    (hcompact : ∀ i, HasCompactSupport (fun y => V y i)) :
    ∫ x, coordDiv V x = 0 := by
  have hint (i : Fin n) : Integrable (fun x => d1 (fun y => V y i) i x) :=
    (((hV i).continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((hcompact i).fderiv_apply ℝ (axis i))
  unfold coordDiv
  rw [integral_finsetSum _ (fun i _ => hint i)]
  apply Finset.sum_eq_zero
  intro i _
  exact TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (hV i) (hcompact i) (axis i)

theorem coordDiv_scale {χ : E n → ℝ} {V : E n → Fin n → ℝ} {x : E n}
    (hχ : DifferentiableAt ℝ χ x) (hV : ∀ i, DifferentiableAt ℝ (fun y => V y i) x) :
    coordDiv (fun y i => χ y * V y i) x =
      coordDot (fun i => d1 χ i x) (V x) + χ x * coordDiv V x := by
  unfold coordDiv coordDot
  simp only [d1_mul_real hχ (hV _), Finset.sum_add_distrib, Finset.mul_sum]

theorem energyFlux_pair_symm {A : E n → Matrix (Fin n) (Fin n) ℝ} {x : E n}
    (hA : ∀ i j, A x i j = A x j i) (p q : Fin n → ℝ) :
    coordDot p (fun i => ∑ j, A x i j * q j) =
      coordDot q (fun i => ∑ j, A x i j * p j) := by
  simp only [coordDot, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hA j i]
  ring

/-- Here (p=dell) at the point and (V=w A p). If (dchi=c,dell)
and (p(V)=0), the cutoff derivative pairs with the current to give
(2cw, (p(A,du))^2). -/
theorem tangential_cutoff_flux {A : E n → Matrix (Fin n) (Fin n) ℝ} {u χ : E n → ℝ}
    {V : E n → Fin n → ℝ} {x : E n} (hA : ∀ i j, A x i j = A x j i)
    {p : Fin n → ℝ} {w c : ℝ} (hχ : ∀ i, d1 χ i x = c * p i)
    (hV : ∀ i, V x i = w * ∑ j, A x i j * p j) (htan : coordDot p (V x) = 0) :
    coordDot (fun i => d1 χ i x) (rellichCurrent A V u x) =
      2 * c * w * (coordDot p (energyFlux A u x)) ^ 2 := by
  let D := coordDot (V x) (fun j => d1 u j x)
  let F := energyFlux A u x
  have hD : D = w * coordDot p F := by
    unfold D
    simp only [coordDot, hV]
    calc _ = w * coordDot (fun i => d1 u i x) (fun i => ∑ j, A x i j * p j) := by
             unfold coordDot
             rw [Finset.mul_sum]
             apply Finset.sum_congr rfl
             intro i _
             ring
         _ = _ := congrArg (w * ·) (energyFlux_pair_symm hA (fun i => d1 u i x) p)
  have hpair :
      coordDot (fun i => d1 χ i x) (rellichCurrent A V u x) =
        (2 * c * D) * coordDot p F - (c * fluxEnergy A u x) * coordDot p (V x) := by
    simp only [coordDot, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hχ i]
    change c * p i * (2 * D * F i - V x i * fluxEnergy A u x) = _
    ring
  rw [hpair, htan, mul_zero, sub_zero, hD]
  ring

/-- The bulk expression retained after integration of the Rellich identity. -/
def rellichBulk (A : E n → Matrix (Fin n) (Fin n) ℝ) (V : E n → Fin n → ℝ)
    (u : E n → ℝ) (x : E n) : ℝ :=
  2 * coordDot (V x) (fun j => d1 u j x) * coordDiv (energyFlux A u) x +
  2 * (∑ i, (∑ j, d1 (fun y => V y j) i x * d1 u j x) * energyFlux A u x i) -
  coordDiv V x * fluxEnergy A u x -
  ∑ i, V x i * (∑ j, ∑ k, d1 (fun y => A y j k) i x * d1 u j x * d1 u k x)

theorem integral_rellich_cutoff {A : E n → Matrix (Fin n) (Fin n) ℝ}
    {V : E n → Fin n → ℝ} {u χ : E n → ℝ}
    (hA : ∀ i j, ContDiff ℝ 1 (fun y => A y i j)) (hsym : ∀ x i j, A x i j = A x j i)
    (hV : ∀ i, ContDiff ℝ 1 (fun y => V y i)) (hu : ContDiff ℝ 2 u)
    (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) :
    (∫ x, χ x * rellichBulk A V u x) =
      -(∫ x, coordDot (fun i => d1 χ i x) (rellichCurrent A V u x)) := by
  have hdu (i : Fin n) : ContDiff ℝ 1 (d1 u i) :=
    (hu.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  have hcur (i : Fin n) : ContDiff ℝ 1 (fun x => rellichCurrent A V u x i) := by
    unfold rellichCurrent fluxEnergy coordDot energyFlux
    fun_prop
  have hχcur (i : Fin n) : ContDiff ℝ 1 (fun x => χ x * rellichCurrent A V u x i) :=
    hχ.mul (hcur i)
  have hχcurc (i : Fin n) : HasCompactSupport (fun x => χ x * rellichCurrent A V u x i) :=
    hχc.mul_right
  have hdiv := integral_coordDiv_zero hχcur hχcurc
  have hpair (i : Fin n) : Integrable (fun x => d1 χ i x * rellichCurrent A V u x i) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact ((hχ.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul (hcur i).continuous
    · exact (hχc.fderiv_apply ℝ (axis i)).mul_right
  have hintF : Integrable (fun x => coordDot (fun i => d1 χ i x) (rellichCurrent A V u x)) :=
    integrable_finsetSum _ fun i _ => hpair i
  have hintDiv : Integrable (coordDiv (fun x i => χ x * rellichCurrent A V u x i)) := by
    refine integrable_finsetSum _ fun i _ => Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact ((hχcur i).continuous_fderiv one_ne_zero).clm_apply continuous_const
    · exact (hχcurc i).fderiv_apply ℝ (axis i)
  have hid (x : E n) : coordDiv (fun x i => χ x * rellichCurrent A V u x i) x =
      coordDot (fun i => d1 χ i x) (rellichCurrent A V u x) + χ x * rellichBulk A V u x := by
    rw [coordDiv_scale (hχ.differentiable one_ne_zero x)
      (fun i => (hcur i).differentiable one_ne_zero x)]
    congr 1
    rw [rellich_divergence (fun i j => (hA i j).differentiable one_ne_zero x) (hsym x)
          (fun i => (hV i).differentiable one_ne_zero x) hu.contDiffAt]
    rfl
  have hintB : Integrable (fun x => χ x * rellichBulk A V u x) := by
    refine (hintDiv.sub hintF).congr ?_
    exact Filter.Eventually.of_forall fun x => by simp [hid]
  rw [show (coordDiv (fun x i => χ x * rellichCurrent A V u x i)) = _ from funext hid,
    integral_add hintF hintB] at hdiv
  linarith

/-- A nonnegative cutoff flux permits dropping the term from the integral
identity. The condition is only needed where the Rellich current is nonzero,
so the ambient extension of the cutoff can also have an outer transition. -/
theorem integral_rellich_le_zero {A : E n → Matrix (Fin n) (Fin n) ℝ}
    {V : E n → Fin n → ℝ} {u χ : E n → ℝ}
    (hA : ∀ i j, ContDiff ℝ 1 (fun y => A y i j)) (hsym : ∀ x i j, A x i j = A x j i)
    (hV : ∀ i, ContDiff ℝ 1 (fun y => V y i)) (hu : ContDiff ℝ 2 u)
    (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    (hflux : ∀ x, (rellichCurrent A V u x = 0) ∨
      ∃ (p : Fin n → ℝ) (w c : ℝ), 0 ≤ w ∧ 0 ≤ c ∧
        (∀ i, d1 χ i x = c * p i) ∧
        (∀ i, V x i = w * ∑ j, A x i j * p j) ∧ coordDot p (V x) = 0) :
    (∫ x, χ x * rellichBulk A V u x) ≤ 0 := by
  rw [integral_rellich_cutoff hA hsym hV hu hχ hχc, neg_nonpos]
  apply integral_nonneg
  intro x
  change 0 ≤ coordDot (fun i => d1 χ i x) (rellichCurrent A V u x)
  rcases hflux x with hzero | ⟨p, w, c, hw, hc, hχ', hV', htan⟩
  · simp [hzero, coordDot]
  · rw [tangential_cutoff_flux (hsym x) hχ' hV' htan]
    positivity

end LocalCalderon.Thm21.Geom.Energy
