module

public import Proof.LocalCalderon.CollarD4Line
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.D4Local
open LocalCalderon.Thm21 Set Metric
open scoped ContDiff ENNReal
variable {n : ℕ}

/-- Uniform bounded-geometry distance estimates together with the affine localization identity. -/
theorem uniform_scaled_local (Λ : ℝ) (B : ℕ → ℝ) (hΛ : 0 < Λ) :
    ∃ ρ > (0 : ℝ), ∃ Cj : ℕ → ℝ, ∀ (h : MetricField n) (y : E n) (a b : ℝ),
      0 < a → 0 < b → ∀ Ω : Set (E n),
      let k := scaledMetric h y a b
      Metric.ball (0 : E n) 1 ⊆ {ξ | y + b⁻¹ • ξ ∈ Ω} →
      (∀ i j, ContinuousOn (fun ξ => k ξ i j) {ξ | y + b⁻¹ • ξ ∈ Ω}) →
      (∀ i j, ContDiffOn ℝ ∞ (fun ξ => k ξ i j) (Metric.ball 0 1)) →
      (∀ ξ ∈ Metric.ball (0 : E n) 1, (k ξ).IsSymm) →
      (∀ ξ ∈ Metric.ball (0 : E n) 1, ∀ v : E n,
        Λ⁻¹ * ‖v‖ ^ 2 ≤ gIn k ξ v v ∧ gIn k ξ v v ≤ Λ * ‖v‖ ^ 2) →
      (∀ j i l, ∀ ξ ∈ Metric.ball (0 : E n) 1,
        ‖iteratedFDeriv ℝ j (fun ξ => k ξ i l) ξ‖ ≤ B j) →
      ∀ x : E n, let ξ := b • (x - y)
        0 < ‖ξ‖ → ‖ξ‖ < ρ →
        let dk := fun q : P n => cdist k (Metric.ball 0 1) q.1 q.2
        dk (ξ, 0) = (a * b) * cdist h Ω x y ∧
        ContDiffAt ℝ ∞ dk (ξ, 0) ∧
        (∀ j, 1 ≤ j → ‖iteratedFDeriv ℝ j dk (ξ, 0)‖ ≤ Cj j * dk (ξ, 0) ^ (1 - (j : ℤ))) ∧
        |dk (ξ, 0) - gNorm k 0 ξ| ≤ Cj 0 * ‖ξ‖ ^ 2 ∧
        (∃ c : ℝ → E n, IsGeod k c ∧ c 0 = 0 ∧ c 1 = ξ ∧
          (∀ t ∈ Icc (0 : ℝ) 1, c t ∈ Metric.ball (0 : E n) (1 / 2)) ∧
          curveLen k c = dk (ξ, 0)) ∧
        gInner k ξ (gradVec k (fun z => dk (z, 0)) ξ)
          (gradVec k (fun z => dk (z, 0)) ξ) = 1 ∧
        (∀ v : Fin n → ℝ, |covHess k (fun z => dk (z, 0) ^ 2 / 2) ξ v v -
          gInner k ξ v v| ≤ Cj 0 * dk (ξ, 0) ^ 2 * gInner k ξ v v) := by
  obtain ⟨r, hr, Cj, H⟩ := BG.bg n Λ B hΛ
  let ρ := min r (min (1 / 4) (Real.sqrt Λ⁻¹ / (8 * Real.sqrt Λ)))
  have hrho : 0 < ρ := by
    dsimp [ρ]
    exact lt_min hr (lt_min (by norm_num) (by positivity))
  refine ⟨ρ, hrho, Cj, ?_⟩
  intro h y a b ha hb Ω k hsub hcont hs hm hell hjet x ξ hξ hξρ dk
  have hξr : ‖ξ‖ < r := hξρ.trans_le (min_le_left _ _)
  have hξquarter : ‖ξ‖ ≤ 1 / 4 := (hξρ.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have hξsmall : ‖ξ‖ < Real.sqrt Λ⁻¹ / (8 * Real.sqrt Λ) :=
    hξρ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hsqrt : 0 < Real.sqrt Λ := Real.sqrt_pos.mpr hΛ
  have hshort : Real.sqrt Λ * ‖ξ‖ < Real.sqrt Λ⁻¹ / 4 := by
    have h1 := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 8) hsqrt)).mp hξsmall
    nlinarith
  have hloc : dk (ξ, 0) = (a * b) * cdist h Ω x y := by
    exact scaled_cdist_ball_of_bounds h y ha hb (inv_pos.mpr hΛ) hΛ.le Ω x hsub hcont
      (fun z hz v => (hell z hz v).1) (fun z hz v => (hell z hz v).2) hξquarter hshort
  have hne : ξ ≠ 0 := norm_pos_iff.mp hξ
  obtain ⟨hsm, hJ, happ, hgeod, heik, hhess⟩ := H k hs hm hell hjet (ξ, 0)
    (mem_ball_zero_iff.mpr hξr) (mem_ball_zero_iff.mpr (by simpa using hr)) hne
  exact ⟨hloc, hsm, hJ, by simpa using happ, hgeod, heik, hhess⟩

end LocalCalderon.Thm21.Geom.D4Local
