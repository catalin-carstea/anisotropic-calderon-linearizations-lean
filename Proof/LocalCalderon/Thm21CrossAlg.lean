module

public import Mathlib

/-! ENNReal power arithmetic of the interpolation chain (TeX 2526–2530). -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Cross
open scoped ENNReal

theorem chain_alg {σ₁ σ₂ : ℝ} (h₁0 : 0 < σ₁) (h₁1 : σ₁ < 1) (h₂0 : 0 < σ₂) (h₂1 : σ₂ < 1)
    {K₁ K₂ e q ss sw ws ww so wo oo : ℝ≥0∞} (he0 : e ≠ 0) (heT : e ≠ ⊤) (hq : q ≠ ⊤)
    (hss : ss ≤ e * q) (hsw : sw ≤ q) (hws : ws ≤ q) (hww : ww ≤ e⁻¹ * q)
    (hso : so ≤ K₂ * (ss ^ σ₂ * sw ^ (1 - σ₂))) (hwo : wo ≤ K₂ * (ws ^ σ₂ * ww ^ (1 - σ₂)))
    (hoo : oo ≤ K₁ * (so ^ σ₁ * wo ^ (1 - σ₁))) :
    oo ≤ K₁ * K₂ * (e ^ (σ₁ + σ₂ - 1) * q) := by
  have hqq : ∀ a : ℝ, 0 ≤ a → ∀ b : ℝ, 0 ≤ b → q ^ a * q ^ b = q ^ (a + b) := fun a ha b hb =>
    (ENNReal.rpow_add_of_nonneg a b ha hb).symm
  have hso' : so ≤ K₂ * (e ^ σ₂ * q) := by
    refine hso.trans (mul_le_mul' le_rfl ?_)
    calc ss ^ σ₂ * sw ^ (1 - σ₂) ≤ (e * q) ^ σ₂ * q ^ (1 - σ₂) :=
          mul_le_mul' (ENNReal.rpow_le_rpow hss h₂0.le) (ENNReal.rpow_le_rpow hsw (by linarith))
      _ = e ^ σ₂ * q := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ h₂0.le, mul_assoc, hqq _ h₂0.le _ (by linarith)]
          simp
  have hwo' : wo ≤ K₂ * ((e⁻¹) ^ (1 - σ₂) * q) := by
    refine hwo.trans (mul_le_mul' le_rfl ?_)
    calc ws ^ σ₂ * ww ^ (1 - σ₂) ≤ q ^ σ₂ * (e⁻¹ * q) ^ (1 - σ₂) :=
          mul_le_mul' (ENNReal.rpow_le_rpow hws h₂0.le) (ENNReal.rpow_le_rpow hww (by linarith))
      _ = (e⁻¹) ^ (1 - σ₂) * q := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), mul_left_comm, hqq _ h₂0.le _ (by linarith)]
          simp
  refine hoo.trans ?_
  calc K₁ * (so ^ σ₁ * wo ^ (1 - σ₁))
      ≤ K₁ * ((K₂ * (e ^ σ₂ * q)) ^ σ₁ * (K₂ * ((e⁻¹) ^ (1 - σ₂) * q)) ^ (1 - σ₁)) :=
        mul_le_mul' le_rfl (mul_le_mul' (ENNReal.rpow_le_rpow hso' h₁0.le)
          (ENNReal.rpow_le_rpow hwo' (by linarith)))
    _ = K₁ * K₂ * (e ^ (σ₁ + σ₂ - 1) * q) := by
        have e1 : (e ^ σ₂) ^ σ₁ * ((e⁻¹) ^ (1 - σ₂)) ^ (1 - σ₁) = e ^ (σ₁ + σ₂ - 1) := by
          rw [← ENNReal.rpow_mul, ENNReal.inv_rpow, ← ENNReal.rpow_neg,
            ← ENNReal.rpow_mul, ← ENNReal.rpow_add _ _ he0 heT]
          congr 1; ring
        rw [ENNReal.mul_rpow_of_nonneg _ _ h₁0.le, ENNReal.mul_rpow_of_nonneg _ _ (by linarith : (0:ℝ) ≤ 1 - σ₁),
          ENNReal.mul_rpow_of_nonneg _ _ h₁0.le, ENNReal.mul_rpow_of_nonneg _ _ (by linarith : (0:ℝ) ≤ 1 - σ₁)]
        have hK : K₂ ^ σ₁ * K₂ ^ (1 - σ₁) = K₂ := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ h₁0.le (by linarith)]; simp
        have hQ : q ^ σ₁ * q ^ (1 - σ₁) = q := by
          rw [hqq _ h₁0.le _ (by linarith)]; simp
        calc _ = K₁ * ((K₂ ^ σ₁ * K₂ ^ (1 - σ₁)) * ((e ^ σ₂) ^ σ₁ * ((e⁻¹) ^ (1 - σ₂)) ^ (1 - σ₁)) *
              (q ^ σ₁ * q ^ (1 - σ₁))) := by ring
          _ = _ := by rw [hK, hQ, e1]; ring

end LocalCalderon.Thm21.Cross
