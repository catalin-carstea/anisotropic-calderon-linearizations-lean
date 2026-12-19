module
public import Proof.LocalCalderon.ENodeDefs
public import Proof.LocalCalderon.ENodeE5Taylor
import Mathlib

/-! # E5: pointwise algebra of jet interpolants and local operators -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.E5
open LocalCalderon.Thm21 LocalCalderon.Thm21.Geom Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal
variable {n : ℕ}

theorem integrable_mul_cont {R : E n → ℂ} (hR : Integrable R) {Ω : Set (E n)} (hΩ : IsOpen Ω)
    (hsupp : ∀ w, R w ≠ 0 → w ∈ Ω) {u : E n → ℂ} (hu : ContinuousOn u Ω) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ w ∈ Ω, ‖u w‖ ≤ B) : Integrable (fun w => R w * u w) := by
  have hm : AEStronglyMeasurable (Ω.indicator u) volume :=
    (aestronglyMeasurable_indicator_iff hΩ.measurableSet).mpr
      (hu.aestronglyMeasurable hΩ.measurableSet)
  have hb : ∀ᵐ w ∂volume, ‖Ω.indicator u w‖ ≤ B := Eventually.of_forall fun w => by
    by_cases hw : w ∈ Ω
    · simpa [hw] using hB w hw
    · simpa [hw] using hB0
  have := hR.mul_bdd hm hb
  refine this.congr (Eventually.of_forall fun w => ?_)
  by_cases hw : w ∈ Ω
  · simp [hw]
  · have : R w = 0 := by by_contra h; exact hw (hsupp w h)
    simp [this]

theorem locop_jet {l : ℕ} (hl : l ≤ 1) {T : (E n → ℂ) → E n → ℂ} (hT : LocOp l T) {q : ℕ}
    {Vf : Fin q → E n → ℂ} {coef : Fin q → ℂ} {φ : E n → ℂ} {y : E n}
    (hdiff : ∀ k, DifferentiableAt ℝ (Vf k) y) (hv : ∑ k, coef k * Vf k y = φ y)
    (hd : l = 1 → fderiv ℝ (fun x => ∑ k, coef k * Vf k x) y = fderiv ℝ φ y) :
    ∑ k, coef k * T (Vf k) y = T φ y := by
  obtain ⟨τ1, τ0, hTF, h0, h1⟩ := hT
  have hsum : HasFDerivAt (fun x => ∑ k, coef k * Vf k x)
      (∑ k, coef k • fderiv ℝ (Vf k) y) y :=
    HasFDerivAt.fun_sum fun k _ => (hdiff k).hasFDerivAt.const_mul (coef k)
  have hax : ∀ i, ∑ k, coef k * d1 (Vf k) i y = fderiv ℝ (fun x => ∑ k, coef k * Vf k x) y (axis i) := by
    intro i
    rw [hsum.fderiv]
    simp [d1]
  simp_rw [hTF, mul_add, Finset.sum_add_distrib]
  have e1 : ∑ k, coef k * ∑ i, τ1 y i * d1 (Vf k) i y =
      ∑ i, τ1 y i * ∑ k, coef k * d1 (Vf k) i y := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have e2 : ∑ k, coef k * (τ0 y * Vf k y) = τ0 y * ∑ k, coef k * Vf k y := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [e1, e2, hv]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hl with h | h
  · have : τ1 = 0 := h0 h
    subst this
    simp
  · have : τ0 = 0 := h1 h
    subst this
    have hd' := hd h
    simp only [Pi.zero_apply, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hax i, hd' ]
    rfl

end LocalCalderon.Thm21.Geom.E5
