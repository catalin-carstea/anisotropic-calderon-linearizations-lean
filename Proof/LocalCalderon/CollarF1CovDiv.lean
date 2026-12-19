module

public import Proof.LocalCalderon.CollarF1Density
import Proof.LocalCalderon.CollarF1BoundaryFlux
import Proof.LocalCalderon.CollarCurvCalc
import Mathlib

/-! The coordinate divergence with the Riemannian density included. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Energy

open LocalCalderon.Thm21
open scoped ContDiff BigOperators Matrix
variable {n : ℕ}

theorem d1_Jg_eq_trace_christoffel {g : MetricField n} {x : E n}
    (hg : ∀ i j, DifferentiableAt ℝ (fun z => g z i j) x) (hdet : 0 < (g x).det)
    (hsym : (g x).transpose = g x) (a : Fin n) :
    d1 (Jg g) a x = Jg g x * ∑ i, christoffel g x i a i := by
  have hi : ((g x)⁻¹).transpose = (g x)⁻¹ := by rw [Matrix.transpose_nonsing_inv, hsym]
  have hI (i j : Fin n) : (g x)⁻¹ i j = (g x)⁻¹ j i :=
    (congrFun (congrFun hi i) j).symm
  have h1 : (∑ i, ∑ j, (g x)⁻¹ i j * d1 (fun z => g z a j) i x) =
      ∑ i, ∑ j, (g x)⁻¹ i j * d1 (fun z => g z a i) j x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hI j i]
  have h2 : (∑ i, ∑ j, (g x)⁻¹ i j * d1 (fun z => g z i j) a x) =
      ∑ i, ∑ j, (g x)⁻¹ i j * d1 (fun z => g z j i) a x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hI j i]
  rw [d1_Jg hg hdet]
  simp only [christoffel, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [h1, add_sub_cancel_right, h2]
  ring

/-- Coordinate entries of the covariant derivative of a vector field. -/
def covDerivVec (g : MetricField n) (V : E n → Fin n → ℝ) (x : E n) (i j : Fin n) : ℝ :=
  d1 (fun y => V y j) i x + ∑ k, christoffel g x j i k * V x k

def covDiv (g : MetricField n) (V : E n → Fin n → ℝ) (x : E n) : ℝ :=
  ∑ i, covDerivVec g V x i i

theorem coordDiv_Jg_mul {g : MetricField n} {V : E n → Fin n → ℝ} {x : E n}
    (hg : ∀ i j, DifferentiableAt ℝ (fun z => g z i j) x) (hdet : 0 < (g x).det)
    (hsym : ∀ᶠ y in nhds x, (g y).transpose = g y)
    (hV : ∀ i, DifferentiableAt ℝ (fun z => V z i) x) :
    coordDiv (fun y i => Jg g y * V y i) x = Jg g x * covDiv g V x := by
  rw [coordDiv_scale (differentiableAt_Jg hg hdet) hV]
  have htrace :
      coordDot (fun i => d1 (Jg g) i x) (V x) =
        Jg g x * ∑ i, ∑ j, christoffel g x i i j * V x j := by
    simp only [coordDot, d1_Jg_eq_trace_christoffel hg hdet hsym.self_of_nhds]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [D1.cc_christoffel_symm g x hsym]
  simp only [htrace, covDiv, covDerivVec, coordDiv, Finset.sum_add_distrib, mul_add]
  exact add_comm _ _

theorem energyFlux_Jg_mul {g : MetricField n} {A : E n → Matrix (Fin n) (Fin n) ℝ}
    {u : E n → ℝ} (x : E n) (i : Fin n) :
    energyFlux (fun y => Jg g y • A y) u x i = Jg g x * energyFlux A u x i := by
  simp [energyFlux, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem rellichCurrent_Jg_mul {g : MetricField n} {A : E n → Matrix (Fin n) (Fin n) ℝ}
    {V : E n → Fin n → ℝ} {u : E n → ℝ} (x : E n) (i : Fin n) :
    rellichCurrent (fun y => Jg g y • A y) V u x i = Jg g x * rellichCurrent A V u x i := by
  simp only [rellichCurrent, fluxEnergy, coordDot, energyFlux_Jg_mul, mul_left_comm (d1 u _ x),
    ← Finset.mul_sum]
  ring

end LocalCalderon.Thm21.Geom.Energy
