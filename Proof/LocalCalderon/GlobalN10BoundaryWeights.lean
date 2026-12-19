module

public import Proof.LocalCalderon.GlobalN10InteriorGauge
public import Proof.LocalCalderon.GlobalN10BoundaryIntegral
import Proof.LocalCalderon.Divergence
import Mathlib

/-! # N10: recover the boundary normalization from the metric and conormal identities -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.N10

open Filter Set MeasureTheory
open scoped ContDiff Manifold Topology InnerProductSpace

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {n : ℕ} [NeZero n] {M N : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace n) N] [IsManifold (𝓡∂ n) ∞ N]

local notation "J" => 𝓡∂ n
local notation "T" => TangentSpace (𝓡∂ n)
local notation "Rr" => 𝓘(ℝ, ℝ)

/-- One nonzero measured tangential metric value suffices to identify the scale. -/
theorem conformal_weight_one (hn : 3 ≤ n) {g : Metric n M} {g' : Metric n N}
    {Φ : M → N} {c : M → ℝ} {x : M} (hc : 0 < c x)
    (hconf : ∀ v w : T x, g'.inner (Φ x) (mfderiv J J Φ x v) (mfderiv J J Φ x w) =
      c x ^ (4 / ((n : ℝ) - 2)) * g.inner x v w)
    (hm : ∃ v : T x, v ≠ 0 ∧
      g'.inner (Φ x) (mfderiv J J Φ x v) (mfderiv J J Φ x v) = g.inner x v v) :
    c x = 1 := by
  obtain ⟨v, hv, h⟩ := hm
  have hP := (hconf v v).symm.trans h
  have hden : (0 : ℝ) < (n : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast (show 2 < n by omega))
  have ht : 0 < (4 : ℝ) / ((n : ℝ) - 2) := div_pos (by norm_num) hden
  have hz : c x ^ (4 / ((n : ℝ) - 2)) = 1 := by
    exact mul_right_cancel₀ (g.pos x v hv).ne' (hP.trans (one_mul _).symm)
  rcases lt_trichotomy (c x) 1 with hlt | he | hgt
  · have hh := Real.rpow_lt_rpow hc.le hlt ht
    rw [hz, Real.one_rpow] at hh
    exact False.elim (lt_irrefl _ hh)
  · exact he
  · have hh := Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 1) hgt ht
    rw [hz, Real.one_rpow] at hh
    exact False.elim (lt_irrefl _ hh)

theorem magnetic_weight_one {c : ℝ} {κ : ℂ} (hc : c = 1) (h : (c : ℂ) * κ = 1) : κ = 1 := by
  simpa [hc] using h

section Normal

variable {m : ℕ} {P : Type*} [TopologicalSpace P]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) P] [IsManifold (𝓡∂ (m + 1)) ∞ P]

local notation "Jm" => 𝓡∂ (m + 1)

theorem normalDerivative_eq_zero_of_mfderiv (g : Metric (m + 1) P) (c : P → ℝ)
    (x : (Jm).boundary P) (hc : mfderiv Jm Rr c (x : P) = 0) :
    normalDerivative g c x = 0 := by
  let := g.rb
  have := g.isContinuousRiemannianBundle
  unfold normalDerivative
  rw [Metric.rb_inner, inner_grad_left, hc]
  rfl

theorem flux_eq_zero_of_normalDerivative (g : Metric (m + 1) P) (c : P → ℝ)
    (x : (Jm).boundary P) (hc : normalDerivative g c x = 0) :
    flux g c (x : P) 0 (extChartAt Jm (x : P) (x : P)) = 0 := by
  let := g.rb
  have := g.isContinuousRiemannianBundle
  let p := (x : P)
  let y := extChartAt Jm p p
  have hy : y ∈ (extChartAt Jm p).target := mem_extChartAt_target p
  have hEq : (extChartAt Jm p).symm y = p := extChartAt_to_inv (I := Jm) p
  have hb : (extChartAt Jm p).symm y ∈ (Jm).boundary P := hEq.symm ▸ x.2
  have key : ∀ z : P, (extChartAt Jm p).symm y = z → ∀ hz : z ∈ (Jm).boundary P,
      normalDerivative g c ⟨z, hz⟩ = 0 →
      flux g c p 0 y = 0 := by
    intro z heq hb' h
    subst z
    unfold normalDerivative at h
    rw [Metric.rb_inner, inner_grad_left, outwardNormal_chart g p hy hb' c] at h
    have hpd := (coeff_posDef g p hy).inv
    have hpos : 0 < (coeff g p y)⁻¹ 0 0 := hpd.diag_pos (i := 0)
    have hne : -(Real.sqrt ((coeff g p y)⁻¹ 0 0))⁻¹ ≠ 0 :=
      neg_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.2 hpos).ne')
    have h0 := (mul_eq_zero.mp h).resolve_left hne
    change Real.sqrt (coeff g p y).det *
      (∑ j, (coeff g p y)⁻¹ 0 j * (show ℝ from
        mfderiv Jm Rr c ((extChartAt Jm p).symm y) (frame p y j))) = 0
    rw [show (∑ j, (coeff g p y)⁻¹ 0 j * (show ℝ from
        mfderiv Jm Rr c ((extChartAt Jm p).symm y) (frame p y j))) = 0 from h0, mul_zero]
  exact key p hEq x.2 hc

end Normal
end LocalCalderon.Global.N10
