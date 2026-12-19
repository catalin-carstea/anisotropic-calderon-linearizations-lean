module

public import Proof.LocalCalderon.GlobalN1WeightedJet
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.GlobalN1.WeightedJet

open scoped ContDiff Matrix.Norms.Operator Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Contract the normal and tangential density differences against the two phases.
The factors (4\rho^2, 2\rho, 1) are the ratios of the corresponding
Laplace moments after extracting the common factor at order (k-2). -/
theorem leading_boundary_coefficient {u v : ℝ → Matrix ι ι ℝ} {x : ℝ} {k : ℕ}
    (hk : 0 < k) (hu : ContDiffAt ℝ k u x) (hv : ContDiffAt ℝ k v x)
    (hpos : 0 < (u x).det)
    (he : ∀ j < k, iteratedDeriv j u x = iteratedDeriv j v x)
    (ξ : ι → ℝ) (hξ : 0 < ξ ⬝ᵥ ((u x)⁻¹ *ᵥ ξ)) (D : ι → ℂ) (Q : ℂ) :
    let A := u x
    let H := iteratedDeriv k u x - iteratedDeriv k v x
    let ρ := Real.sqrt (ξ ⬝ᵥ (A⁻¹ *ᵥ ξ))
    let J := normalDensity A
    let ΔN := iteratedDeriv k (normalDensity ∘ u) x - iteratedDeriv k (normalDensity ∘ v) x
    let ΔG := iteratedDeriv k (tangentialDensity ∘ u) x -
      iteratedDeriv k (tangentialDensity ∘ v) x
    ((ρ ^ 2 * ΔN + ξ ⬝ᵥ (ΔG *ᵥ ξ) : ℝ) : ℂ) / (4 * (ρ : ℂ) ^ 2 * (J : ℂ)) +
      (2 * (J : ℂ) * ∑ i, D i * (((A⁻¹ *ᵥ ξ) i : ℝ) : ℂ)) / (2 * (ρ : ℂ) * (J : ℂ)) +
      ((J : ℂ) * Q) / (J : ℂ) =
    (1 / 4 : ℂ) * (((A⁻¹ * H).trace : ℝ) -
      ((ξ ⬝ᵥ ((A⁻¹ * H * A⁻¹) *ᵥ ξ) / (ξ ⬝ᵥ (A⁻¹ *ᵥ ξ)) : ℝ) : ℂ)) +
      (∑ i, D i * (((A⁻¹ *ᵥ ξ) i : ℝ) : ℂ)) / (ρ : ℂ) + Q := by
  dsimp only
  obtain ⟨hN, hG⟩ := density_highest_normal_jet hk hu hv hpos he
  rw [hN, hG]
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  set z := ξ ⬝ᵥ ((u x)⁻¹ *ᵥ ξ) with hz
  have hsq : (Real.sqrt z) ^ 2 = z := Real.sq_sqrt hξ.le
  have hJ : 0 < normalDensity (u x) := Real.sqrt_pos.2 hpos
  have hρ : ((Real.sqrt z : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hξ).ne'
  have hJ' : ((normalDensity (u x) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hJ.ne'
  have hz' : ((z : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hξ.ne'
  push_cast
  rw [← Complex.ofReal_pow, hsq]
  field_simp
  ring

/-- Read the normalized coefficient from the metric, magnetic, and electric slices
themselves. For the order-one step the electric slices can both be zero. -/
theorem leading_boundary_coefficient_of_slices
    {u v : ℝ → Matrix ι ι ℝ} {a₁ a₂ : ℝ → ι → ℂ} {q₁ q₂ : ℝ → ℂ} {x : ℝ} {k : ℕ}
    (hk : 0 < k) (hu : ContDiffAt ℝ k u x) (hv : ContDiffAt ℝ k v x)
    (hpos : 0 < (u x).det)
    (he : ∀ j < k, iteratedDeriv j u x = iteratedDeriv j v x)
    (ha₁ : ContDiffAt ℝ (↑(k - 1 : ℕ)) a₁ x) (ha₂ : ContDiffAt ℝ (↑(k - 1 : ℕ)) a₂ x)
    (hq₁ : ContDiffAt ℝ (↑(k - 2 : ℕ)) q₁ x) (hq₂ : ContDiffAt ℝ (↑(k - 2 : ℕ)) q₂ x)
    (ha : ∀ j < k - 1, iteratedDeriv j a₁ x = iteratedDeriv j a₂ x)
    (hq : ∀ j < k - 2, iteratedDeriv j q₁ x = iteratedDeriv j q₂ x)
    (ξ : ι → ℝ) (hξ : 0 < ξ ⬝ᵥ ((u x)⁻¹ *ᵥ ξ)) :
    let A := u x
    let H := iteratedDeriv k u x - iteratedDeriv k v x
    let ρ := Real.sqrt (ξ ⬝ᵥ (A⁻¹ *ᵥ ξ))
    let J := normalDensity A
    let ΔN := iteratedDeriv k (normalDensity ∘ u) x - iteratedDeriv k (normalDensity ∘ v) x
    let ΔG := iteratedDeriv k (tangentialDensity ∘ u) x -
      iteratedDeriv k (tangentialDensity ∘ v) x
    let ΔA := iteratedDeriv (k - 1)
        (fun t => 2 * ∑ i, a₁ t i * ((tangentialDensity (u t) *ᵥ ξ) i : ℝ)) x -
      iteratedDeriv (k - 1)
        (fun t => 2 * ∑ i, a₂ t i * ((tangentialDensity (v t) *ᵥ ξ) i : ℝ)) x
    let Δq := iteratedDeriv (k - 2) (fun t => (normalDensity (u t) : ℂ) * q₁ t) x -
      iteratedDeriv (k - 2) (fun t => (normalDensity (v t) : ℂ) * q₂ t) x
    let D := iteratedDeriv (k - 1) a₁ x - iteratedDeriv (k - 1) a₂ x
    let Q := iteratedDeriv (k - 2) q₁ x - iteratedDeriv (k - 2) q₂ x
    ((ρ ^ 2 * ΔN + ξ ⬝ᵥ (ΔG *ᵥ ξ) : ℝ) : ℂ) / (4 * (ρ : ℂ) ^ 2 * (J : ℂ)) +
      ΔA / (2 * (ρ : ℂ) * (J : ℂ)) + Δq / (J : ℂ) =
    (1 / 4 : ℂ) * (((A⁻¹ * H).trace : ℝ) -
      ((ξ ⬝ᵥ ((A⁻¹ * H * A⁻¹) *ᵥ ξ) / (ξ ⬝ᵥ (A⁻¹ *ᵥ ξ)) : ℝ) : ℂ)) +
      (∑ i, D i * (((A⁻¹ *ᵥ ξ) i : ℝ) : ℂ)) / (ρ : ℂ) + Q := by
  dsimp only
  rw [magnetic_highest_jet (hu.of_le (by exact_mod_cast Nat.sub_le k 1))
      (hv.of_le (by exact_mod_cast Nat.sub_le k 1)) hpos ha₁ ha₂
      (fun j hj => he j (by omega)) ha ξ,
    electric_highest_jet (hu.of_le (by exact_mod_cast Nat.sub_le k 2))
      (hv.of_le (by exact_mod_cast Nat.sub_le k 2)) hpos hq₁ hq₂
      (fun j hj => he j (by omega)) hq]
  exact leading_boundary_coefficient hk hu hv hpos he ξ hξ _ _

end LocalCalderon.GlobalN1.WeightedJet
