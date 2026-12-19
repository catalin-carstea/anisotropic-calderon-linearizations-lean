module

public import Proof.LocalCalderon.CollarD4XTrace
public import Proof.LocalCalderon.CollarD4Short
import Proof.LocalCalderon.CollarD4Euclid
import Mathlib

/-! # D4: the full bounded-geometry package at both endpoints of a rescaled pair -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.D4X
open LocalCalderon.Thm21 Set Filter Metric D4Local
open scoped ContDiff Topology ENNReal
variable {n : ℕ}

/-- The ball distance of a metric. -/
def dB (k : MetricField n) (q : P n) : ℝ := cdist k (Metric.ball 0 1) q.1 q.2

/-- All conclusions of `BG.bg` at one pair. -/
def BGAt (k : MetricField n) (Cj : ℕ → ℝ) (p : P n) : Prop :=
  ContDiffAt ℝ ∞ (dB k) p ∧
  (∀ j, 1 ≤ j → ‖iteratedFDeriv ℝ j (dB k) p‖ ≤ Cj j * dB k p ^ (1 - (j : ℤ))) ∧
  |dB k p - gNorm k p.2 (p.1 - p.2)| ≤ Cj 0 * ‖p.1 - p.2‖ ^ 2 ∧
  (∃ c : ℝ → E n, IsGeod k c ∧ c 0 = p.2 ∧ c 1 = p.1 ∧
    (∀ t ∈ Icc (0 : ℝ) 1, c t ∈ Metric.ball (0 : E n) (1 / 2)) ∧ curveLen k c = dB k p) ∧
  gInner k p.1 (gradVec k (fun ξ => dB k (ξ, p.2)) p.1)
    (gradVec k (fun ξ => dB k (ξ, p.2)) p.1) = 1 ∧
  (∀ v : Fin n → ℝ, |covHess k (fun ξ => dB k (ξ, p.2) ^ 2 / 2) p.1 v v - gInner k p.1 v v| ≤
    Cj 0 * dB k p ^ 2 * gInner k p.1 v v)

theorem dB_comm (k : MetricField n) (ξ η : E n) : dB k (ξ, η) = dB k (η, ξ) :=
  cdist_comm' k _ ξ η

/-- The scale `b = √L β(y)`. -/
def bS (K : ℕ → ℝ) (C : Collar n) (m : ℕ) (s : ℝ) (y : E n) : ℝ :=
  Real.sqrt (Lg n K) * C.β m s y

/-- The rescaled metric at `y`. -/
def kS (K : ℕ → ℝ) (C : Collar n) (m : ℕ) (s : ℝ) (y : E n) : MetricField n :=
  scaledMetric (C.h m s 0) y (C.r m s y) (bS K C m s y)

theorem isRescale_kS (K : ℕ → ℝ) (C : Collar n) (m : ℕ) (s : ℝ) (y : E n)
    (ha : C.r m s y ≠ 0) (hb : bS K C m s y ≠ 0) :
    IsRescale (C.h m s 0) (kS K C m s y) y (C.r m s y) (bS K C m s y) := by
  intro x
  simp only [kS, scaledMetric, aff, smul_smul, inv_mul_cancel₀ hb, one_smul,
    add_sub_cancel, inv_mul_cancel₀ (pow_ne_zero 2 ha)]

theorem aff_self (y : E n) (b : ℝ) : aff y b y = 0 := by simp [aff]

/-- The package. -/
theorem pack (K : ℕ → ℝ) :
    ∃ (Λ : ℝ) (B : ℕ → ℝ) (ρ : ℝ) (Cj : ℕ → ℝ), 0 < Λ ∧ 0 < ρ ∧ ρ ≤ 1 / 4 ∧
      (|Cj 0| + 1) * ρ ≤ Real.sqrt Λ⁻¹ / 2 ∧
      ∀ C : Collar n, C.Bounded K → ∀ m : ℕ, m1 K ≤ m →
        ∀ s ∈ Ioc (0 : ℝ) 1, ∀ y ∈ C.Y,
          ScaledGeom C m s y Λ B (bS K C m s y) ∧
          ∀ x : E n, x ≠ y → ‖aff y (bS K C m s y) x‖ < ρ →
            BGAt (kS K C m s y) Cj (aff y (bS K C m s y) x, 0) ∧
            BGAt (kS K C m s y) Cj (0, aff y (bS K C m s y) x) ∧
            (C.ell m s =ᶠ[𝓝 (x, y)] fun q => (C.r m s y * bS K C m s y)⁻¹ *
              dB (kS K C m s y) (aff y (bS K C m s y) q.1, aff y (bS K C m s y) q.2)) := by
  obtain ⟨Λ, hΛ, B, hB⟩ := scaled_geom (n := n) K
  obtain ⟨r, hr, Cj, H⟩ := BG.bg n Λ B hΛ
  have hsq : 0 < Real.sqrt Λ := Real.sqrt_pos.mpr hΛ
  let ρ := min r (min (1 / 4) (min (Real.sqrt Λ⁻¹ / (8 * Real.sqrt Λ))
    (Real.sqrt Λ⁻¹ / (2 * (|Cj 0| + 1)))))
  have hρ : 0 < ρ := lt_min hr (lt_min (by norm_num) (lt_min (by positivity) (by positivity)))
  have h1 : ρ ≤ r := min_le_left _ _
  have h2 : ρ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : ρ ≤ Real.sqrt Λ⁻¹ / (8 * Real.sqrt Λ) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h4 : ρ ≤ Real.sqrt Λ⁻¹ / (2 * (|Cj 0| + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have h4' : (|Cj 0| + 1) * ρ ≤ Real.sqrt Λ⁻¹ / 2 := by
    have hpos : 0 < 2 * (|Cj 0| + 1) := by positivity
    have := (le_div_iff₀ hpos).mp h4
    nlinarith
  refine ⟨Λ, B, ρ, Cj, hΛ, hρ, h2, h4', fun C hC m hm s hs y hy => ?_⟩
  have G := hB C hC m hm s hs y hy
  refine ⟨G, fun x hne hξ => ?_⟩
  have ha := G.a_pos
  have hb := G.b_pos
  set a := C.r m s y
  set b := bS K C m s y
  have hb : 0 < b := G.b_pos
  set ξ := aff y b x with hξ_def
  have hξ0 : ξ ≠ 0 := by
    simp only [hξ_def, aff]
    exact smul_ne_zero hb.ne' (sub_ne_zero.mpr hne)
  have hξr : ξ ∈ Metric.ball (0 : E n) r := mem_ball_zero_iff.mpr (hξ.trans_le h1)
  have h0r : (0 : E n) ∈ Metric.ball (0 : E n) r := mem_ball_self hr
  refine ⟨H _ G.smooth G.symm G.ell G.jets (ξ, 0) hξr h0r hξ0,
    H _ G.smooth G.symm G.ell G.jets (0, ξ) h0r hξr (Ne.symm hξ0), ?_⟩
  have hx4 : ‖b • ((x, y).1 - y)‖ < 1 / 4 := hξ.trans_le h2
  have hz1 : ‖b • ((x, y).2 - y)‖ < 1 := by simp
  have hshort : Real.sqrt Λ * ‖b • ((x, y).2 - y) - b • ((x, y).1 - y)‖ <
      Real.sqrt Λ⁻¹ / 4 := by
    have : ‖b • ((x, y).2 - y) - b • ((x, y).1 - y)‖ = ‖ξ‖ := by
      simp [hξ_def, aff]
    rw [this]
    have := (le_div_iff₀ (by positivity : 0 < 8 * Real.sqrt Λ)).mp h3
    have hh : Real.sqrt Λ * ‖ξ‖ ≤ Real.sqrt Λ * ρ :=
      mul_le_mul_of_nonneg_left hξ.le hsq.le
    have : Real.sqrt Λ * ρ < Real.sqrt Λ⁻¹ / 4 := by
      have hpos : 0 < Real.sqrt Λ⁻¹ := Real.sqrt_pos.mpr (inv_pos.mpr hΛ)
      nlinarith
    linarith
  have hgerm := scaled_cdist_ball_germ (C.h m s 0) y (a := a) (b := b) (ell := Λ⁻¹) (B := Λ)
    ha hb (inv_pos.mpr hΛ) hΛ.le (C.Ωc : Set (E n)) (x, y) G.sub G.cont
    (fun ξ hξ v => (G.ell ξ hξ v).1) (fun ξ hξ v => (G.ell ξ hξ v).2) hx4 hz1 hshort
  filter_upwards [hgerm] with q hq
  change cdist (C.h m s 0) C.Ωc q.1 q.2 = _
  change cdist (scaledMetric (C.h m s 0) y a b) (Metric.ball 0 1) (b • (q.1 - y))
    (b • (q.2 - y)) = (a * b) * cdist (C.h m s 0) C.Ωc q.1 q.2 at hq
  simp only [dB, kS, aff]
  rw [hq]
  field_simp

end LocalCalderon.Thm21.Geom.D4X
