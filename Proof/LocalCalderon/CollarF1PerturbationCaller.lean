module

public import Proof.LocalCalderon.CollarF1Perturbation
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Energy

open LocalCalderon.Thm21 Set
open scoped ContDiff
variable {n : ℕ}

/-- Pointwise absorption of half the coercive coefficient in the tangential bulk. -/
theorem tangential_error_for_absorption (K : ℕ → ℝ) (C₀ k : ℝ) (hk : 1 < k) :
    ∃ c > (0 : ℝ), ∃ m₀ : ℕ, ∀ m ≥ m₀,
    ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n, C.Bounded K → C.MetricBound C₀ m s →
    ∀ p ∈ C.Near m s,
    let h := C.h m s 0
    let g := C.h m s 1
    let l := C.ell m s
    let L := l p
    let r := C.r m s p.2
    let η₂ := L ^ 2 * r ^ 2 * C.β m s p.2
    1 ≤ L → ∀ u : P n → ℝ, ContDiffAt ℝ 2 u p →
    let U := WithLp.toLp 2 (dxGrad h u p)
    let V := WithLp.toLp 2 (dyGrad h u p)
    let P := gIn h p.1 U U
    let Q := gIn h p.2 V V
    let S := (fderiv ℝ l p (U,-V)) ^ 2 + L * prodHess h h l p U (-V)
    c * S ≤ tangentialBulk k h g l u p + c * η₂ * (P+Q) := by
  obtain ⟨c, hc, M, hM, H⟩ := tangential_metric_errors (n := n) K C₀ k hk
  obtain ⟨m₀, H⟩ := H (c/2) (by positivity)
  refine ⟨c/2, by positivity, m₀, ?_⟩
  intro m hm s hs C hC hMC p hp
  dsimp only
  intro hL u hu
  have h := (H m hm s hs C hC hMC p hp hL u hu).1
  linarith only [h]

end LocalCalderon.Thm21.Geom.Energy
