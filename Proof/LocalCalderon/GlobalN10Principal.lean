module

public import Proof.LocalCalderon.GlobalN10OpRecovery
public import Proof.LocalCalderon.GlobalN10Conformal
import Proof.LocalCalderon.Thm21LeavesMag
import Mathlib

/-! # N10: the metric identity forced by the principal density -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.N10

open Set Matrix LocalCalderon.Thm21
open scoped ContDiff

variable {n : ℕ}

/-- The principal and first-order coefficient equalities of a smooth density match. -/
theorem matched_coefficients {U : Set (E n)} (hU : IsOpen U)
    {g₁ g₂ : E n → Matrix (Fin n) (Fin n) ℝ}
    (hg₁ : SmoothElliptic U g₁) (hg₂ : SmoothElliptic U g₂)
    {A₁ A₂ : E n → Fin n → ℂ} {q₁ q₂ a b : E n → ℂ}
    (ha : ContDiffOn ℝ ∞ a U)
    (h : ∀ u : E n → ℂ, ContDiff ℝ ∞ u → ∀ x ∈ U,
      (magOp g₂ A₂ q₂).app u x = b x * (magOp g₁ A₁ q₁).app (fun y => a y * u y) x) :
    ∀ x ∈ U,
      Dg g₂ x = (a x * b x).re • Dg g₁ x ∧
      (magOp g₂ A₂ q₂).b x = (weightedOp (magOp g₁ A₁ q₁) a b).b x ∧
      (magOp g₂ A₂ q₂).c x = (weightedOp (magOp g₁ A₁ q₁) a b).c x := by
  intro x hx
  have hs (g : E n → Matrix (Fin n) (Fin n) ℝ) (hg : SmoothElliptic U g) (A : E n → Fin n → ℂ)
      (q : E n → ℂ) (i j : Fin n) : (magOp g A q).a x i j = (magOp g A q).a x j i :=
    congrArg (fun z : ℝ => (z : ℂ)) (Dg_symm hg hx i j)
  obtain ⟨hAA, hBB, hCC⟩ := weighted_coefficients
    ((ha.contDiffAt (hU.mem_nhds hx)).of_le (by simp)) (hs g₁ hg₁ A₁ q₁) (hs g₂ hg₂ A₂ q₂)
    (fun u hu => h u hu x hx)
  refine ⟨?_, hBB, hCC⟩
  ext i j
  have hh := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => (A i j).re) hAA
  change ((Dg g₂ x i j : ℝ) : ℂ).re = (b x * a x * (Dg g₁ x i j : ℂ)).re at hh
  simpa [Complex.mul_re, mul_comm, mul_left_comm] using hh

theorem matched_metric {U : Set (E n)} (hU : IsOpen U) (hn : 3 ≤ n)
    {g₁ g₂ : E n → Matrix (Fin n) (Fin n) ℝ}
    (hg₁ : SmoothElliptic U g₁) (hg₂ : SmoothElliptic U g₂)
    {A₁ A₂ : E n → Fin n → ℂ} {q₁ q₂ a b : E n → ℂ}
    (ha : ContDiffOn ℝ ∞ a U) (hp : ∀ x ∈ U, 0 < (a x * b x).re)
    (h : ∀ u : E n → ℂ, ContDiff ℝ ∞ u → ∀ x ∈ U,
      (magOp g₂ A₂ q₂).app u x = b x * (magOp g₁ A₁ q₁).app (fun y => a y * u y) x) :
    ∀ x ∈ U, g₂ x = Real.sqrt ((a x * b x).re) ^ (4 / ((n : ℝ) - 2)) • g₁ x := by
  intro x hx
  exact metric_eq_rpow_of_density_scale hn (hg₁.2 x hx) (hg₂.2 x hx)
    (hp x hx) (matched_coefficients hU hg₁ hg₂ ha h x hx).1

end LocalCalderon.Global.N10
