module

public import Proof.LocalCalderon.GlobalN10Potential
import Mathlib

/-! # N10: the conformal, magnetic and electric identities in one chart -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.N10

open Filter Set Matrix LocalCalderon.Thm21
open scoped ContDiff Topology

variable {n : ℕ}

theorem volume_factor {G H : Matrix (Fin n) (Fin n) ℝ} {c : ℝ}
    (hc : 0 < c)
    (h : H = (c ^ (4 / ((n : ℝ) - 2))) • G) :
    Real.sqrt H.det = (c ^ (2 * (n : ℝ) / ((n : ℝ) - 2))) * Real.sqrt G.det := by
  have hpos : 0 ≤ c ^ (4 / ((n : ℝ) - 2)) := Real.rpow_nonneg hc.le _
  rw [h, Matrix.det_smul, Fintype.card_fin, Real.sqrt_mul (pow_nonneg hpos _),
    ← Real.rpow_natCast, ← Real.rpow_mul hc.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hc.le]
  congr 1
  congr 1
  ring

theorem potential_weight (hn : 3 ≤ n) {c J₁ J₂ : ℝ} (hc : 0 < c) (hJ₁ : J₁ ≠ 0)
    (hJ₂ : J₂ = c ^ (2 * (n : ℝ) / ((n : ℝ) - 2)) * J₁)
    {q₁ q₂ Δ : ℂ}
    (h : (J₂ : ℂ) * q₂ = (c : ℂ) * (-(J₁ : ℂ) * Δ + (J₁ : ℂ) * q₁ * (c : ℂ))) :
    q₂ = ((c ^ (-((n : ℝ) + 2) / ((n : ℝ) - 2)) : ℝ) : ℂ) * (-Δ + q₁ * (c : ℂ)) := by
  have hden : (n : ℝ) - 2 ≠ 0 :=
    (sub_pos.mpr (by exact_mod_cast (show 2 < n by omega))).ne'
  have hc' : c ^ (2 * (n : ℝ) / ((n : ℝ) - 2)) *
      c ^ (-((n : ℝ) + 2) / ((n : ℝ) - 2)) = c := by
    rw [← Real.rpow_add hc, ← add_div]
    have he : (2 * (n : ℝ) + -((n : ℝ) + 2)) / ((n : ℝ) - 2) = 1 := by
      apply (div_eq_iff hden).2
      ring
    rw [he, Real.rpow_one]
  have h₂ : (J₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
    (hJ₂.symm ▸ mul_ne_zero (Real.rpow_pos_of_pos hc _).ne' hJ₁)
  have hJ : (J₂ : ℂ) * ((c ^ (-((n : ℝ) + 2) / ((n : ℝ) - 2)) : ℝ) : ℂ) =
      (c : ℂ) * (J₁ : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hJ₂, mul_right_comm, hc']
  apply mul_left_cancel₀ h₂
  rw [h, ← mul_assoc, hJ]
  ring

theorem matched_local_gauge (hn : 3 ≤ n) {U : Set (E n)} (hU : IsOpen U)
    {g₁ g₂ : E n → Matrix (Fin n) (Fin n) ℝ}
    (hg₁ : SmoothElliptic U g₁) (hg₂ : SmoothElliptic U g₂)
    {A₁ A₂ : E n → Fin n → ℂ} {q₁ q₂ a b κ : E n → ℂ} {c : E n → ℝ}
    (hA₁ : ∀ i, ContDiffOn ℝ ∞ (fun z => A₁ z i) U)
    (hA₂ : ∀ i, ContDiffOn ℝ ∞ (fun z => A₂ z i) U)
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    (hc : ContDiffOn ℝ ∞ c U) (hκ : ContDiffOn ℝ ∞ κ U)
    (hpos : ∀ x ∈ U, 0 < c x) (hκ0 : ∀ x ∈ U, κ x ≠ 0)
    (hf : ∀ x ∈ U, a x = (c x : ℂ) * κ x ∧ b x = (c x : ℂ) / κ x)
    (h : ∀ u : E n → ℂ, ContDiff ℝ ∞ u → ∀ x ∈ U,
      (magOp g₂ A₂ q₂).app u x = b x * (magOp g₁ A₁ q₁).app (fun y => a y * u y) x) :
    ∀ x ∈ U, g₂ x = (c x ^ (4 / ((n : ℝ) - 2))) • g₁ x ∧
      (∀ i, A₂ x i = A₁ x i - Complex.I * (κ x)⁻¹ * d1 κ i x) ∧
      (Jg g₂ x : ℂ) * q₂ x =
        (c x : ℂ) * (-covDiv 0 (covFlux g₁ 0 (fun y => (c y : ℂ))) x +
          (Jg g₁ x : ℂ) * q₁ x * (c x : ℂ)) := by
  have hprod (x : E n) (hx : x ∈ U) : a x * b x = ((c x * c x : ℝ) : ℂ) := by
    rw [(hf x hx).1, (hf x hx).2, Complex.ofReal_mul]
    field_simp [hκ0 x hx]
  have him (x : E n) (hx : x ∈ U) : (a x * b x).im = 0 := by rw [hprod x hx]; simp
  have hco := matched_coefficients hU hg₁ hg₂ ha h
  have hcd : ContDiffOn ℝ ∞ (fun y => (c y : ℂ)) U :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hc
  have hcn : ∀ x ∈ U, (c x : ℂ) ≠ 0 := fun x hx => Complex.ofReal_ne_zero.2 (hpos x hx).ne'
  have hA := magnetic_eq_of_covector hU hcd hκ hcn hκ0
    (fun x hx => (hf x hx).1) (fun x hx => (hf x hx).2)
    (matched_magnetic_covector hU hg₁ hg₂ ha hb him h)
  have hD (x : E n) (hx : x ∈ U) (i j : Fin n) :
      (Dg g₂ x i j : ℂ) = ((c x : ℂ) * (c x : ℂ)) * (Dg g₁ x i j : ℂ) := by
    have hh := congrArg (fun B : Matrix (Fin n) (Fin n) ℝ => B i j) (hco x hx).1
    change _ = (a x * b x).re * Dg g₁ x i j at hh
    rw [hprod x hx, Complex.ofReal_re] at hh
    exact_mod_cast hh
  intro x hx
  refine ⟨?_, hA x hx, matched_potential_density hU hg₁ hg₂ hA₁ hA₂ hcd hκ hκ0
    (fun y hy => (hf y hy).1) (fun y hy => (hf y hy).2) hD hA h x hx⟩
  have hp := (hco x hx).1
  rw [hprod x hx, Complex.ofReal_re] at hp
  have hg := metric_eq_rpow_of_density_scale hn (hg₁.2 x hx) (hg₂.2 x hx)
    (mul_pos (hpos x hx) (hpos x hx)) hp
  simpa only [Real.sqrt_mul_self (hpos x hx).le] using hg

end LocalCalderon.Global.N10
