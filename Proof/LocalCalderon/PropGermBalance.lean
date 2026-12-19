module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib

/-! The balancing of the two exponentials in the three-ball interpolation (TeX 2603–2611):
from `X ≤ C (e^{ατ} a + e^{-βτ} B)` for all `τ ≥ τ₀` one gets `X ≤ C' a^σ B^{1-σ}`,
`σ = β/(α+β)`. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.PG
open Real

theorem balance {X a B C τ₀ α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hX : 0 ≤ X) (ha : 0 ≤ a)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hXB : X ≤ B)
    (h : ∀ τ : ℝ, τ₀ ≤ τ → X ≤ C * (Real.exp (α * τ) * a + Real.exp (-(β * τ)) * B)) :
    ∃ C' : ℝ, 0 ≤ C' ∧ X ≤ C' * a ^ (β / (α + β)) * B ^ (1 - β / (α + β)) := by
  set σ := β / (α + β) with hσ
  have hαβ : 0 < α + β := by linarith
  have hσ0 : 0 < σ := div_pos hβ hαβ
  have hσ1 : σ < 1 := by rw [hσ, div_lt_one hαβ]; linarith
  have hσ' : 1 - σ = α / (α + β) := by rw [hσ]; field_simp; ring
  refine ⟨max (2 * C) (Real.exp (β * max τ₀ 0)), le_trans (by positivity) (le_max_left _ _), ?_⟩
  by_cases haz : a = 0
  · -- let `τ → ∞`
    subst haz
    have hX0 : X ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      -- choose τ large with C * exp(-βτ) * B < ε
      have hlim : Filter.Tendsto (fun τ : ℝ => C * (Real.exp (-(β * τ)) * B)) Filter.atTop
          (nhds 0) := by
        have : Filter.Tendsto (fun τ : ℝ => Real.exp (-(β * τ))) Filter.atTop (nhds 0) := by
          have h1 : Filter.Tendsto (fun τ : ℝ => β * τ) Filter.atTop Filter.atTop :=
            Filter.Tendsto.const_mul_atTop hβ Filter.tendsto_id
          exact Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
        simpa using (this.mul_const B).const_mul C
      obtain ⟨T, hT⟩ := (Filter.eventually_atTop.1 ((hlim.eventually (gt_mem_nhds hε)).and
        (Filter.eventually_ge_atTop τ₀)))
      have := h T (hT T le_rfl).2
      have h2 := (hT T le_rfl).1
      simp only [mul_zero, zero_add] at this
      linarith
    have : X = 0 := le_antisymm hX0 hX
    rw [this, Real.zero_rpow hσ0.ne']
    simp
  by_cases hBz : B = 0
  · subst hBz
    have : X = 0 := le_antisymm hXB hX
    rw [this]
    exact mul_nonneg (mul_nonneg (le_trans (by positivity) (le_max_left _ _))
      (Real.rpow_nonneg ha _)) (Real.rpow_nonneg le_rfl _)
  have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm haz)
  have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hBz)
  set τs := Real.log (B / a) / (α + β) with hτs
  have hkey1 : Real.exp (α * τs) * a = a ^ σ * B ^ (1 - σ) := by
    have e1 : Real.exp (α * τs) = (B / a) ^ (α / (α + β)) := by
      rw [Real.rpow_def_of_pos (div_pos hBpos hapos), hτs]; congr 1; field_simp
    rw [e1, Real.div_rpow hBpos.le hapos.le, hσ']
    have : a = a ^ (1 : ℝ) := (Real.rpow_one a).symm
    have h3 : a ^ (α / (α + β)) * a ^ σ = a := by
      rw [← Real.rpow_add hapos, hσ]
      have : α / (α + β) + β / (α + β) = 1 := by field_simp
      rw [this, Real.rpow_one]
    field_simp
    nlinarith [h3]
  have hkey2 : Real.exp (-(β * τs)) * B = a ^ σ * B ^ (1 - σ) := by
    have e1 : Real.exp (-(β * τs)) = (B / a) ^ (-σ) := by
      rw [Real.rpow_def_of_pos (div_pos hBpos hapos), hτs, hσ]; congr 1; field_simp
    rw [e1, Real.rpow_neg (div_pos hBpos hapos).le, Real.div_rpow hBpos.le hapos.le]
    have h3 : B ^ σ * B ^ (1 - σ) = B := by
      rw [← Real.rpow_add hBpos]; simp
    have hbs : 0 < B ^ σ := Real.rpow_pos_of_pos hBpos _
    have has : 0 < a ^ σ := Real.rpow_pos_of_pos hapos _
    rw [inv_div]
    field_simp
    nlinarith [h3]
  by_cases hτ : τ₀ ≤ τs
  · have := h τs hτ
    rw [hkey1, hkey2] at this
    have hK : 0 ≤ a ^ σ * B ^ (1 - σ) :=
      mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hB _)
    calc X ≤ C * (a ^ σ * B ^ (1 - σ) + a ^ σ * B ^ (1 - σ)) := this
      _ = (2 * C) * (a ^ σ * B ^ (1 - σ)) := by ring
      _ ≤ max (2 * C) (Real.exp (β * max τ₀ 0)) * (a ^ σ * B ^ (1 - σ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hK
      _ = _ := by ring
  · push_neg at hτ
    have hlog : Real.log (B / a) < (α + β) * τ₀ := by
      have := (div_lt_iff₀ hαβ).1 hτ
      linarith
    have hBa : B < Real.exp ((α + β) * τ₀) * a := by
      have h1 : B / a < Real.exp ((α + β) * τ₀) := by
        rw [← Real.exp_log (div_pos hBpos hapos)]
        exact Real.exp_lt_exp.2 hlog
      rwa [div_lt_iff₀ hapos] at h1
    have hBσ : B ^ σ ≤ Real.exp (β * τ₀) * a ^ σ := by
      calc B ^ σ ≤ (Real.exp ((α + β) * τ₀) * a) ^ σ :=
            Real.rpow_le_rpow hBpos.le hBa.le hσ0.le
        _ = Real.exp ((α + β) * τ₀ * σ) * a ^ σ := by
            rw [Real.mul_rpow (Real.exp_pos _).le hapos.le, ← Real.exp_mul]
        _ = Real.exp (β * τ₀) * a ^ σ := by
            congr 2; rw [hσ]; field_simp
    have h3 : B ^ σ * B ^ (1 - σ) = B := by
      rw [← Real.rpow_add hBpos]; simp
    have hB1 : 0 ≤ B ^ (1 - σ) := Real.rpow_nonneg hB _
    have hexp : Real.exp (β * τ₀) ≤ Real.exp (β * max τ₀ 0) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_max_left _ _) hβ.le)
    calc X ≤ B := hXB
      _ = B ^ σ * B ^ (1 - σ) := h3.symm
      _ ≤ (Real.exp (β * τ₀) * a ^ σ) * B ^ (1 - σ) := mul_le_mul_of_nonneg_right hBσ hB1
      _ ≤ (Real.exp (β * max τ₀ 0) * a ^ σ) * B ^ (1 - σ) := by
          refine mul_le_mul_of_nonneg_right ?_ hB1
          exact mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg ha _)
      _ ≤ max (2 * C) (Real.exp (β * max τ₀ 0)) * a ^ σ * B ^ (1 - σ) := by
          have : 0 ≤ a ^ σ * B ^ (1 - σ) :=
            mul_nonneg (Real.rpow_nonneg ha _) hB1
          nlinarith [le_max_right (2 * C) (Real.exp (β * max τ₀ 0))]

end LocalCalderon.Thm21.PG
