module

public import Proof.LocalCalderon.CollarF1CovRellich
import Proof.LocalCalderon.CollarF1BoundaryFlux
import Mathlib

/-! The tangential distance multiplier and its covariant error terms. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Energy

open LocalCalderon.Thm21
open scoped ContDiff BigOperators Matrix
variable {n : ℕ}

theorem covDerivVec_mul {g : MetricField n} {a : E n → ℝ} {V : E n → Fin n → ℝ}
    {x : E n} (ha : DifferentiableAt ℝ a x) (hV : ∀ i, DifferentiableAt ℝ (fun y => V y i) x)
    (i j : Fin n) :
    covDerivVec g (fun y k => a y * V y k) x i j =
      d1 a i x * V x j + a x * covDerivVec g V x i j := by
  simp only [covDerivVec, d1_mul_real ha (hV _), mul_add, add_assoc, Finset.mul_sum]
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem covDiv_mul {g : MetricField n} {a : E n → ℝ} {V : E n → Fin n → ℝ}
    {x : E n} (ha : DifferentiableAt ℝ a x) (hV : ∀ i, DifferentiableAt ℝ (fun y => V y i) x) :
    covDiv g (fun y k => a y * V y k) x =
      coordDot (fun i => d1 a i x) (V x) + a x * covDiv g V x := by
  simp only [covDiv, covDerivVec_mul ha hV, Finset.sum_add_distrib, Finset.mul_sum, coordDot]

theorem covDerivVec_energyFlux {g : MetricField n} {A : E n → Matrix (Fin n) (Fin n) ℝ}
    {u : E n → ℝ} {x : E n} (hA : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x)
    (hu : ContDiffAt ℝ 2 u x) (i j : Fin n) :
    covDerivVec g (energyFlux A u) x i j =
      (∑ l, covD2 g A x i j l * d1 u l x) +
        ∑ l, A x j l * (d2 u i l x - ∑ k, christoffel g x k i l * d1 u k x) := by
  have h₁ : (∑ l, (∑ k, christoffel g x j i k * A x k l) * d1 u l x) =
      ∑ k, christoffel g x j i k * energyFlux A u x k := by
    simp only [energyFlux, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have h₂ : (∑ l, (∑ k, christoffel g x l i k * A x j k) * d1 u l x) =
      ∑ k, A x j k * ∑ l, christoffel g x l i k * d1 u l x := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  simp only [covDerivVec, d1_energyFlux hA hu, covD2, add_mul, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h₁, h₂]
  ring

private theorem covHess_flux_contract (g : MetricField n) (A : E n → Matrix (Fin n) (Fin n) ℝ)
    (u l : E n → ℝ) (x : E n) (hsym : ∀ i j, A x i j = A x j i) :
    (∑ i, (∑ j, (∑ t, A x j t * (d2 l i t x - ∑ k, christoffel g x k i t * d1 l k x)) *
        d1 u j x) * energyFlux A u x i) =
      covHess g l x (energyFlux A u x) (energyFlux A u x) := by
  unfold covHess
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [energyFlux, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Finset.sum_congr rfl fun k _ => by rw [hsym k t]; ring


theorem weighted_gradient_covRellich {g : MetricField n} {A : E n → Matrix (Fin n) (Fin n) ℝ}
    {w l u : E n → ℝ} {x : E n} {w' : ℝ}
    (hA : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x)
    (hAs : ∀ i j, A x i j = A x j i)
    (hgs : ∀ᶠ y in nhds x, (g y).transpose = g y)
    (hw : DifferentiableAt ℝ w x) (hl : ContDiffAt ℝ 2 l x) (hu : ContDiffAt ℝ 2 u x)
    (hw' : ∀ i, d1 w i x = w' * d1 l i x) :
    let X := energyFlux A l
    let F := energyFlux A u
    let v := coordDot (X x) (fun i => d1 u i x)
    covDiv g (rellichCurrent A (fun y i => w y * X y i) u) x =
      2 * w x * v * covDiv g F x + 2 * w' * v ^ 2 +
      2 * w x * covHess g l x (F x) (F x) -
      (w' * coordDot (fun i => d1 l i x) (X x) + w x * covDiv g X x) * fluxEnergy A u x +
      2 * w x * (∑ i, (∑ j, (∑ k, covD2 g A x i j k * d1 l k x) * d1 u j x) * F x i) -
      w x * ∑ i, X x i * (∑ j, ∑ k, covD2 g A x i j k * d1 u j x * d1 u k x) := by
  dsimp only
  let X := energyFlux A l
  let F := energyFlux A u
  let v := coordDot (X x) (fun i => d1 u i x)
  have hX : ∀ i, DifferentiableAt ℝ (fun y => X y i) x :=
    energyFlux_diff hA hl
  have hpair (a : ℝ) (p q : Fin n → ℝ) :
      coordDot (fun i => a * p i) q = a * coordDot p q := by
    simp only [coordDot, mul_assoc, Finset.mul_sum]
  have hswap : coordDot (fun i => d1 l i x) (F x) = v := by
    calc
      _ = coordDot (fun i => d1 u i x) (X x) :=
        energyFlux_pair_symm hAs (fun i => d1 l i x) (fun i => d1 u i x)
      _ = v := Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hδ : coordDot (fun i => d1 w i x) (X x) =
      w' * coordDot (fun i => d1 l i x) (X x) := by
    simp only [hw', hpair]
  have hder :
      (∑ i, (∑ j, covDerivVec g (fun y k => w y * X y k) x i j * d1 u j x) * F x i) =
      w' * v ^ 2 + w x * (∑ i, (∑ j, covDerivVec g X x i j * d1 u j x) * F x i) := by
    simp only [covDerivVec_mul hw hX, add_mul, Finset.sum_add_distrib]
    simp only [hw', mul_assoc, ← Finset.mul_sum]
    change w' * (∑ i, d1 l i x * (v * F x i)) + _ = _
    have hh : (∑ i, d1 l i x * (v * F x i)) = v ^ 2 := by
      simp_rw [mul_left_comm (d1 l _ x) v, ← Finset.mul_sum]
      change v * coordDot (fun i => d1 l i x) (F x) = _
      rw [hswap, pow_two]
    rw [hh]
  have hder' :
      (∑ i, (∑ j, covDerivVec g X x i j * d1 u j x) * F x i) =
        (∑ i, (∑ j, (∑ k, covD2 g A x i j k * d1 l k x) * d1 u j x) * F x i) +
        covHess g l x (F x) (F x) := by
    simp only [X, covDerivVec_energyFlux hA hl, add_mul, Finset.sum_add_distrib]
    rw [covHess_flux_contract g A u l x hAs]
  have hWdiff : ∀ i, DifferentiableAt ℝ (fun y => w y * X y i) x := fun i => hw.mul (hX i)
  change covDiv g (rellichCurrent A (fun y i => w y * X y i) u) x =
    2 * w x * v * covDiv g F x + _ + _ - _ + _ - _
  rw [covRellich_divergence hA hAs hgs hWdiff hu]
  change 2 * coordDot (fun i => w x * X x i) _ * covDiv g F x + _ - _ - _ =
    2 * w x * v * covDiv g F x + _ + _ - _ + _ - _
  rw [hpair, covDiv_mul hw hX, hδ, hder, hder']
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

end LocalCalderon.Thm21.Geom.Energy
