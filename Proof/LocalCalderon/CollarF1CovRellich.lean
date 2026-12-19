module

public import Proof.LocalCalderon.CollarF1CovDiv
import Proof.LocalCalderon.CollarF1BoundaryFlux
import Proof.LocalCalderon.CollarCurvCalc
import Mathlib

/-! Covariant form of the coordinate Rellich identity. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Energy

open LocalCalderon.Thm21 Geom
open scoped ContDiff BigOperators Matrix
variable {n : ℕ}

private theorem connection_terms {G : Fin n → Fin n → Fin n → ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hG : ∀ j i k, G j i k = G j k i)
    (hA : ∀ i j, A i j = A j i) (v p : Fin n → ℝ) :
    (∑ k, v k * ∑ j, ∑ l, (∑ i, (G j k i * A i l + G l k i * A j i)) * p j * p l) =
      2 * ∑ i, (∑ j, (∑ k, G j i k * v k) * p j) * ∑ l, A i l * p l := by
  let first := fun k => ∑ j, ∑ l, (∑ i, G j k i * A i l) * p j * p l
  let second := fun k => ∑ j, ∑ l, (∑ i, G l k i * A j i) * p j * p l
  have hsecond (k : Fin n) : second k = first k := by
    unfold second first
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    simp_rw [hA l]
    ring
  have hsplit (k : Fin n) :
      (∑ j, ∑ l, (∑ i, (G j k i * A i l + G l k i * A j i)) * p j * p l) =
        first k + second k := by
    simp only [first, second, Finset.sum_add_distrib, add_mul]
  simp_rw [hsplit, hsecond, ← two_mul, mul_left_comm (v _), ← Finset.mul_sum]
  congr 1
  simp only [first, Finset.sum_mul, Finset.mul_sum]
  conv_lhs =>
    enter [2, k, 2, j]
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, k]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  conv_rhs =>
    rw [Finset.sum_comm]
    enter [2, j]
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => ?_
  rw [hG j k i]
  ring

private theorem covDiv_eq_coordDiv (g : MetricField n) (V : E n → Fin n → ℝ) (x : E n) :
    covDiv g V x = coordDiv V x + ∑ i, ∑ k, christoffel g x i i k * V x k := by
  simp only [covDiv, covDerivVec, Finset.sum_add_distrib, coordDiv]

/-- Covariant Rellich divergence for a symmetric contravariant coefficient and vector field. -/
theorem covRellich_divergence {g : MetricField n} {A : E n → Matrix (Fin n) (Fin n) ℝ}
    {V : E n → Fin n → ℝ} {u : E n → ℝ} {x : E n}
    (hA : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x)
    (hAs : ∀ i j, A x i j = A x j i)
    (hgs : ∀ᶠ y in nhds x, (g y).transpose = g y)
    (hV : ∀ i, DifferentiableAt ℝ (fun y => V y i) x) (hu : ContDiffAt ℝ 2 u x) :
    covDiv g (rellichCurrent A V u) x =
      2 * coordDot (V x) (fun j => d1 u j x) * covDiv g (energyFlux A u) x +
      2 * (∑ i, (∑ j, covDerivVec g V x i j * d1 u j x) * energyFlux A u x i) -
      covDiv g V x * fluxEnergy A u x -
      ∑ k, V x k * (∑ j, ∑ l, covD2 g A x k j l * d1 u j x * d1 u l x) := by
  let b := 2 * coordDot (V x) (fun j => d1 u j x)
  let D := fluxEnergy A u x
  let F := energyFlux A u x
  have htrace :
      (∑ i, ∑ k, christoffel g x i i k * rellichCurrent A V u x k) =
        b * (∑ i, ∑ k, christoffel g x i i k * F k) -
        (∑ i, ∑ k, christoffel g x i i k * V x k) * D := by
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, rellichCurrent]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    change _ * (b * F k - V x k * D) = _
    ring
  have hVsplit (i : Fin n) :
      (∑ j, covDerivVec g V x i j * d1 u j x) =
        (∑ j, d1 (fun y => V y j) i x * d1 u j x) +
        ∑ j, (∑ k, christoffel g x j i k * V x k) * d1 u j x := by
    simp only [covDerivVec, add_mul, Finset.sum_add_distrib]
  have hAsplit (k : Fin n) :
      (∑ j, ∑ l, covD2 g A x k j l * d1 u j x * d1 u l x) =
        (∑ j, ∑ l, d1 (fun y => A y j l) k x * d1 u j x * d1 u l x) +
        ∑ j, ∑ l, (∑ i, (christoffel g x j k i * A x i l +
                        christoffel g x l k i * A x j i)) * d1 u j x * d1 u l x := by
    simp only [covD2, add_mul, Finset.sum_add_distrib]
  have hconn := connection_terms (fun j i k => D1.cc_christoffel_symm g x hgs j i k)
    hAs (V x) (fun j => d1 u j x)
  change _ = b * covDiv g _ _ + _ - _ * D - _
  rw [covDiv_eq_coordDiv, rellich_divergence hA hAs hV hu, htrace]
  simp only [covDiv_eq_coordDiv, hVsplit, hAsplit, add_mul, mul_add, Finset.sum_add_distrib]
  change _ = 2 * ∑ i, (∑ j, (∑ k, christoffel g x j i k * V x k) * d1 u j x) * F i at hconn
  simp only [add_mul, mul_add, Finset.sum_add_distrib] at hconn
  rw [hconn]
  dsimp only [b, D, F]
  ring

end LocalCalderon.Thm21.Geom.Energy
