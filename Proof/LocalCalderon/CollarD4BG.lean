module

public import Proof.LocalCalderon.CollarD4Jets
import Mathlib

/-! # D4: bounded geometry of the rescaled collar metric -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.D4Local
open LocalCalderon.Thm21 Set Metric
open scoped ContDiff ENNReal
variable {n : ℕ}

/-- The conclusions of `uniform_scaled_local` for a scaled metric. -/
def BGConcl (h : MetricField n) (y : E n) (a b ρ : ℝ) (Cj : ℕ → ℝ) (Ω : Set (E n)) : Prop :=
  let k := scaledMetric h y a b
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
      gInner k ξ v v| ≤ Cj 0 * dk (ξ, 0) ^ 2 * gInner k ξ v v)

/-- Uniform bounded geometry for the metric `h = r⁻² γ` rescaled at each `y ∈ Y`. -/
theorem collar_scaled_bg (K : ℕ → ℝ) :
    ∃ (Λ : ℝ) (B : ℕ → ℝ) (ρ : ℝ) (Cj : ℕ → ℝ), 0 < Λ ∧ 0 < ρ ∧
      ∀ C : Collar n, C.Bounded K → ∀ m : ℕ, m1 K ≤ m →
        ∀ s ∈ Ioc (0 : ℝ) 1, ∀ y ∈ C.Y,
          ScaledGeom C m s y Λ B (Real.sqrt (Lg n K) * C.β m s y) ∧
          BGConcl (C.h m s 0) y (C.r m s y) (Real.sqrt (Lg n K) * C.β m s y) ρ Cj
            (C.Ωc : Set (E n)) := by
  obtain ⟨Λ, hΛ, B, hB⟩ := scaled_geom (n := n) K
  obtain ⟨ρ, hρ, Cj, H⟩ := uniform_scaled_local (n := n) Λ B hΛ
  refine ⟨Λ, B, ρ, Cj, hΛ, hρ, fun C hC m hm s hs y hy => ?_⟩
  have G := hB C hC m hm s hs y hy
  refine ⟨G, ?_⟩
  exact H (C.h m s 0) y _ _ G.a_pos G.b_pos _ G.sub G.cont G.smooth G.symm G.ell G.jets


theorem BGConcl.mono {h : MetricField n} {y : E n} {a b ρ ρ' : ℝ} {Cj : ℕ → ℝ} {Ω : Set (E n)}
    (hρ : ρ' ≤ ρ) (H : BGConcl h y a b ρ Cj Ω) : BGConcl h y a b ρ' Cj Ω :=
  fun x h0 h1 => H x h0 (lt_of_lt_of_le h1 hρ)

/-- Shrunk radius: all the smallness conditions used in the local arguments. -/
theorem short_pack (K : ℕ → ℝ) :
    ∃ (Λ : ℝ) (B : ℕ → ℝ) (ρ : ℝ) (Cj : ℕ → ℝ), 0 < Λ ∧ 0 < ρ ∧ ρ ≤ 1 / 4 ∧
      Real.sqrt Λ * ρ < Real.sqrt Λ⁻¹ / 4 ∧ (|Cj 0| + 1) * ρ ≤ Real.sqrt Λ⁻¹ / 2 ∧
      ∀ C : Collar n, C.Bounded K → ∀ m : ℕ, m1 K ≤ m →
        ∀ s ∈ Ioc (0 : ℝ) 1, ∀ y ∈ C.Y,
          ScaledGeom C m s y Λ B (Real.sqrt (Lg n K) * C.β m s y) ∧
          BGConcl (C.h m s 0) y (C.r m s y) (Real.sqrt (Lg n K) * C.β m s y) ρ Cj
            (C.Ωc : Set (E n)) := by
  obtain ⟨Λ, B, ρ₀, Cj, hΛ, hρ₀, H⟩ := collar_scaled_bg (n := n) K
  have hsq : 0 < Real.sqrt Λ := Real.sqrt_pos.mpr hΛ
  have hsqi : 0 < Real.sqrt Λ⁻¹ := Real.sqrt_pos.mpr (inv_pos.mpr hΛ)
  let ρ := min ρ₀ (min (1 / 4) (min (Real.sqrt Λ⁻¹ / (8 * Real.sqrt Λ))
    (Real.sqrt Λ⁻¹ / (2 * (|Cj 0| + 1)))))
  have hρ : 0 < ρ := lt_min hρ₀ (lt_min (by norm_num) (lt_min (by positivity) (by positivity)))
  have h1 : ρ ≤ ρ₀ := min_le_left _ _
  have h2 : ρ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : ρ ≤ Real.sqrt Λ⁻¹ / (8 * Real.sqrt Λ) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h4 : ρ ≤ Real.sqrt Λ⁻¹ / (2 * (|Cj 0| + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨Λ, B, ρ, Cj, hΛ, hρ, h2, ?_, ?_, fun C hC m hm s hs y hy => ?_⟩
  · have := (le_div_iff₀ (by positivity : 0 < 8 * Real.sqrt Λ)).mp h3
    nlinarith
  · have hpos : 0 < 2 * (|Cj 0| + 1) := by positivity
    have := (le_div_iff₀ hpos).mp h4
    nlinarith
  · obtain ⟨G, Hc⟩ := H C hC m hm s hs y hy
    exact ⟨G, Hc.mono h1⟩

/-- A lower bound for the rescaled distance. -/
theorem dk_lower {Λ : ℝ} {B : ℕ → ℝ} {ρ : ℝ} {Cj : ℕ → ℝ} (hΛ : 0 < Λ)
    (hCj : (|Cj 0| + 1) * ρ ≤ Real.sqrt Λ⁻¹ / 2)
    {C : Collar n} {m : ℕ} {s : ℝ} {y : E n} {b : ℝ} (G : ScaledGeom C m s y Λ B b)
    {ξ : E n} (hξρ : ‖ξ‖ < ρ) {d : ℝ}
    (happ : |d - gNorm (scaledMetric (C.h m s 0) y (C.r m s y) b) 0 ξ| ≤ Cj 0 * ‖ξ‖ ^ 2) :
    Real.sqrt Λ⁻¹ * ‖ξ‖ / 2 ≤ d := by
  have h0 := (G.ell 0 (by simp) ξ).1
  have hg : Real.sqrt Λ⁻¹ * ‖ξ‖ ≤ gNorm (scaledMetric (C.h m s 0) y (C.r m s y) b) 0 ξ := by
    unfold gNorm
    have := Real.sqrt_le_sqrt h0
    rwa [Real.sqrt_mul (inv_nonneg.mpr hΛ.le), Real.sqrt_sq (norm_nonneg _)] at this
  have h1 := (abs_le.mp happ).1
  have h2 : Cj 0 * ‖ξ‖ ^ 2 ≤ |Cj 0| * ‖ξ‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
  have h3 : |Cj 0| * ‖ξ‖ ^ 2 ≤ Real.sqrt Λ⁻¹ * ‖ξ‖ / 2 := by
    have : |Cj 0| * ‖ξ‖ ≤ Real.sqrt Λ⁻¹ / 2 := by
      have := mul_le_mul_of_nonneg_left hξρ.le (abs_nonneg (Cj 0))
      nlinarith [abs_nonneg (Cj 0), norm_nonneg ξ]
    nlinarith [norm_nonneg ξ]
  linarith

end LocalCalderon.Thm21.Geom.D4Local
