module

public import Proof.LocalCalderon.Thm21Defs
import Proof.LocalCalderon.CollarD1CoreHess
import Mathlib

/-! Coordinate Rellich identity for a symmetric coefficient matrix, with
the volume density included in its coefficients. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Energy

open scoped ContDiff BigOperators
open LocalCalderon.Thm21 LocalCalderon.Thm21.Geom.Construct
variable {n : ℕ}

def coordDot (v w : Fin n → ℝ) : ℝ := ∑ i, v i * w i

def coordDiv (V : E n → Fin n → ℝ) (x : E n) : ℝ := ∑ i, d1 (fun y => V y i) i x

def energyFlux (A : E n → Matrix (Fin n) (Fin n) ℝ) (u : E n → ℝ)
    (x : E n) (i : Fin n) : ℝ := ∑ j, A x i j * d1 u j x

def fluxEnergy (A : E n → Matrix (Fin n) (Fin n) ℝ) (u : E n → ℝ) (x : E n) : ℝ :=
  coordDot (fun i => d1 u i x) (energyFlux A u x)

def rellichCurrent (A : E n → Matrix (Fin n) (Fin n) ℝ) (V : E n → Fin n → ℝ)
    (u : E n → ℝ) (x : E n) (i : Fin n) : ℝ :=
  2 * coordDot (V x) (fun j => d1 u j x) * energyFlux A u x i - V x i * fluxEnergy A u x

theorem d1_mul_real {f g : E n → ℝ} {x : E n} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    d1 (fun y => f y * g y) i x = d1 f i x * g x + f x * d1 g i x := by
  rw [d1, fderiv_fun_mul hf hg]
  simp [d1, mul_comm, add_comm]

theorem d1_sum_real {ι : Type*} {f : ι → E n → ℝ} {s : Finset ι} {x : E n}
    (hf : ∀ j ∈ s, DifferentiableAt ℝ (f j) x) (i : Fin n) :
    d1 (fun y => ∑ j ∈ s, f j y) i x = ∑ j ∈ s, d1 (f j) i x := by
  classical
  simp [d1, fderiv_fun_sum hf]

theorem energyFlux_diff {A : E n → Matrix (Fin n) (Fin n) ℝ} {u : E n → ℝ} {x : E n}
    (hA : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x) (hu : ContDiffAt ℝ 2 u x) (i : Fin n) :
    DifferentiableAt ℝ (fun y => energyFlux A u y i) x := by
  unfold energyFlux
  exact DifferentiableAt.fun_sum fun j _ => (hA i j).mul (differentiableAt_d1_real hu j)

theorem d1_energyFlux {A : E n → Matrix (Fin n) (Fin n) ℝ} {u : E n → ℝ} {x : E n}
    (hA : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x) (hu : ContDiffAt ℝ 2 u x)
    (i k : Fin n) :
    d1 (fun y => energyFlux A u y i) k x =
      ∑ j, (d1 (fun y => A y i j) k x * d1 u j x + A x i j * d2 u k j x) := by
  unfold energyFlux
  rw [d1_sum_real (f := fun j y => A y i j * d1 u j y)
    (fun j _ => (hA i j).mul (differentiableAt_d1_real hu j))]
  apply Finset.sum_congr rfl
  intro j _
  exact d1_mul_real (hA i j) (differentiableAt_d1_real hu j) k

theorem fluxEnergy_diff {A : E n → Matrix (Fin n) (Fin n) ℝ} {u : E n → ℝ} {x : E n}
    (hA : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x) (hu : ContDiffAt ℝ 2 u x) :
    DifferentiableAt ℝ (fluxEnergy A u) x := by
  unfold fluxEnergy coordDot
  exact DifferentiableAt.fun_sum fun j _ =>
    (differentiableAt_d1_real hu j).mul (energyFlux_diff hA hu j)

theorem d1_fluxEnergy {A : E n → Matrix (Fin n) (Fin n) ℝ} {u : E n → ℝ} {x : E n}
    (hA : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x) (hsym : ∀ i j, A x i j = A x j i)
    (hu : ContDiffAt ℝ 2 u x) (i : Fin n) :
    d1 (fluxEnergy A u) i x = 2 * (∑ j, d2 u i j x * energyFlux A u x j) +
      ∑ j, ∑ k, d1 (fun y => A y j k) i x * d1 u j x * d1 u k x := by
  have hder (j : Fin n) :
      d1 (fun y => d1 u j y * energyFlux A u y j) i x =
        d2 u i j x * energyFlux A u x j +
          d1 u j x * (∑ k, (d1 (fun y => A y j k) i x * d1 u k x + A x j k * d2 u i k x)) := by
    rw [d1_mul_real (differentiableAt_d1_real hu j) (energyFlux_diff hA hu j), d1_energyFlux hA hu]
    rfl
  have hswap : (∑ j, ∑ k, d1 u j x * (A x j k * d2 u i k x)) =
      ∑ k, d2 u i k x * energyFlux A u x k := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    simp only [energyFlux, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hsym j k]
    ring
  have hcoeff : (∑ j, ∑ k, d1 u j x * (d1 (fun y => A y j k) i x * d1 u k x)) =
      ∑ j, ∑ k, d1 (fun y => A y j k) i x * d1 u j x * d1 u k x := by
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  unfold fluxEnergy coordDot
  rw [d1_sum_real (f := fun j y => d1 u j y * energyFlux A u y j)
    (fun j _ => (differentiableAt_d1_real hu j).mul (energyFlux_diff hA hu j))]
  simp only [hder, Finset.sum_add_distrib, Finset.mul_sum, mul_add]
  rw [hswap, hcoeff, ← Finset.mul_sum, two_mul]
  ac_rfl

theorem deriv_directional {V : E n → Fin n → ℝ} {u : E n → ℝ} {x : E n}
    (hV : ∀ j, DifferentiableAt ℝ (fun y => V y j) x)
    (hu : ContDiffAt ℝ 2 u x) (i : Fin n) :
    d1 (fun y => coordDot (V y) (fun j => d1 u j y)) i x =
      ∑ j, (d1 (fun y => V y j) i x * d1 u j x + V x j * d2 u i j x) := by
  unfold coordDot
  rw [d1_sum_real (f := fun j y => V y j * d1 u j y)
    (fun j _ => (hV j).mul (differentiableAt_d1_real hu j))]
  apply Finset.sum_congr rfl
  intro j _
  exact d1_mul_real (hV j) (differentiableAt_d1_real hu j) i

end LocalCalderon.Thm21.Geom.Energy

namespace LocalCalderon.Thm21.Geom.Energy
open scoped ContDiff BigOperators
open LocalCalderon.Thm21 LocalCalderon.Thm21.Geom.Construct
variable {n : ℕ}

/-- Coordinate divergence of the Rellich current for the vector field (V),
which may include a weight. -/
theorem rellich_divergence {A : E n → Matrix (Fin n) (Fin n) ℝ} {V : E n → Fin n → ℝ}
    {u : E n → ℝ} {x : E n} (hA : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x)
    (hsym : ∀ i j, A x i j = A x j i) (hV : ∀ i, DifferentiableAt ℝ (fun y => V y i) x)
    (hu : ContDiffAt ℝ 2 u x) :
    coordDiv (rellichCurrent A V u) x =
      2 * coordDot (V x) (fun j => d1 u j x) * coordDiv (energyFlux A u) x +
      2 * (∑ i, (∑ j, d1 (fun y => V y j) i x * d1 u j x) * energyFlux A u x i) -
      coordDiv V x * fluxEnergy A u x -
      ∑ i, V x i * (∑ j, ∑ k, d1 (fun y => A y j k) i x * d1 u j x * d1 u k x) := by
  let D := fun y => coordDot (V y) (fun j => d1 u j y)
  let F := energyFlux A u x
  let dV := fun i => ∑ j, d1 (fun y => V y j) i x * d1 u j x
  let H := fun i => ∑ j, V x j * d2 u i j x
  let B := fun i => ∑ j, d2 u i j x * F j
  let C := fun i => ∑ j, ∑ k, d1 (fun y => A y j k) i x * d1 u j x * d1 u k x
  have hD : DifferentiableAt ℝ D x :=
    DifferentiableAt.fun_sum fun j _ => (hV j).mul (differentiableAt_d1_real hu j)
  have hdD (i : Fin n) : d1 D i x = dV i + H i := by
    unfold D
    rw [deriv_directional hV hu, Finset.sum_add_distrib]
  have hder (i : Fin n) : d1 (fun y => rellichCurrent A V u y i) i x =
      2 * D x * d1 (fun y => energyFlux A u y i) i x + 2 * (dV i * F i) +
      (2 * (H i * F i) - 2 * (V x i * B i)) -
      d1 (fun y => V y i) i x * fluxEnergy A u x - V x i * C i := by
    change d1 (fun y => 2 * D y * energyFlux A u y i - V y i * fluxEnergy A u y) i x = _
    have hsub :
        d1 (fun y => 2 * D y * energyFlux A u y i - V y i * fluxEnergy A u y) i x =
          d1 (fun y => 2 * D y * energyFlux A u y i) i x -
          d1 (fun y => V y i * fluxEnergy A u y) i x := by
      have hf : DifferentiableAt ℝ (fun y => 2 * D y * energyFlux A u y i) x :=
        (hD.const_mul 2).mul (energyFlux_diff hA hu i)
      have hg : DifferentiableAt ℝ (fun y => V y i * fluxEnergy A u y) x :=
        (hV i).mul (fluxEnergy_diff hA hu)
      unfold d1
      rw [fderiv_fun_sub hf hg]
      simp
    rw [hsub, d1_mul_real (hD.const_mul 2) (energyFlux_diff hA hu i),
      d1_mul_real (hV i) (fluxEnergy_diff hA hu), d1_fluxEnergy hA hsym hu,
      d1_mul_real (differentiableAt_const (2 : ℝ)) hD, hdD]
    have hz : d1 (fun _ : E n => (2 : ℝ)) i x = 0 := by simp [d1]
    rw [hz]
    change (0 * D x + 2 * (dV i + H i)) * F i +
      2 * D x * d1 (fun y => energyFlux A u y i) i x -
      (d1 (fun y => V y i) i x * fluxEnergy A u x + V x i * (2 * B i + C i)) = _
    ring
  have hcancel : (∑ i, H i * F i) = ∑ i, V x i * B i := by
    simp only [H, B, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [d2_symm_real hu j i]
    ring
  change (∑ i, d1 (fun y => rellichCurrent A V u y i) i x) =
    2 * D x * coordDiv (energyFlux A u) x + 2 * (∑ i, dV i * F i) -
      coordDiv V x * fluxEnergy A u x - ∑ i, V x i * C i
  simp only [hder, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hcancel, sub_self, add_zero, coordDiv]

end LocalCalderon.Thm21.Geom.Energy
