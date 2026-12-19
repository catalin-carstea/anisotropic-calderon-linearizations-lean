module

public import Proof.LocalCalderon.GlobalN10MatchChart
import Proof.LocalCalderon.GlobalN10PreferredChart
import Proof.LocalCalderon.GlobalPatchMetric
import Mathlib

/-! # N10: recover the pointwise gauge on the interior -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.N10

open Filter Set MeasureTheory Matrix LocalCalderon.Thm21
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n : ℕ} [NeZero n] {M N : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace n) N] [IsManifold (𝓡∂ n) ∞ N]

local notation "J" => 𝓡∂ n
local notation "T" => TangentSpace (𝓡∂ n)
local notation "Ie" => 𝓘(ℝ, E n)
local notation "Cc" => 𝓘(ℝ, ℂ)
local notation "Rr" => 𝓘(ℝ, ℝ)

/-- Pointwise differential equations of a gauge. -/
def GaugeAt (g₁ : Metric n M) (g₂ : Metric n N) (A₁ : Form n M) (A₂ : Form n N)
    (q₁ : M → ℂ) (q₂ : N → ℂ) (Φ : M → N) (c : M → ℝ) (κ : M → ℂ) (x : M) : Prop :=
  (∀ v w : T x, g₂.inner (Φ x) (mfderiv J J Φ x v) (mfderiv J J Φ x w) =
    c x ^ (4 / ((n : ℝ) - 2)) * g₁.inner x v w) ∧
  (∀ v : T x, A₂ (Φ x) (mfderiv J J Φ x v) =
    A₁ x v - Complex.I * (κ x)⁻¹ * (show ℂ from mfderiv J Cc κ x v)) ∧
  q₂ (Φ x) = ((c x ^ (-((n : ℝ) + 2) / ((n : ℝ) - 2)) : ℝ) : ℂ) *
    (-(laplace g₁ c x : ℂ) + q₁ x * (c x : ℂ))

theorem chart_metric_gauge (d : CoordPatch n M) (Φ : M ≃ₘ⟮J, J⟯ N)
    (g₁ : Metric n M) (g₂ : Metric n N) {lam : ℝ} {y : E n} (hy : y ∈ d.U)
    (h : pullMetric g₂ (Φ ∘ d.φ) y = lam • pullMetric g₁ d.φ y) :
    ∀ v w : T (d.φ y), g₂.inner (Φ (d.φ y))
      (mfderiv J J Φ (d.φ y) v) (mfderiv J J Φ (d.φ y) w) =
      lam * g₁.inner (d.φ y) v w := by
  let D := mfderiv Ie J d.φ y
  have hD : Function.Surjective D :=
    LinearMap.surjective_of_injective (f := D.toLinearMap) (GP.mfderiv_injective d hy)
  have hdy := ((d.smooth y hy).contMDiffAt (d.U.isOpen.mem_nhds hy)).mdifferentiableAt (by simp)
  have hc := mfderiv_comp y (Φ.mdifferentiable (by simp) (d.φ y)) hdy
  have haxis (i j : Fin n) :
      g₂.inner (Φ (d.φ y)) (mfderiv J J Φ (d.φ y) (D (axis i)))
        (mfderiv J J Φ (d.φ y) (D (axis j))) =
        lam * g₁.inner (d.φ y) (D (axis i)) (D (axis j)) := by
    have hh := congrArg (fun B : Matrix (Fin n) (Fin n) ℝ => B i j) h
    change g₂.inner (Φ (d.φ y)) (mfderiv Ie J (Φ ∘ d.φ) y (axis i))
      (mfderiv Ie J (Φ ∘ d.φ) y (axis j)) = _ at hh
    rw [hc] at hh
    exact hh
  intro v w
  obtain ⟨v', rfl⟩ := hD v
  obtain ⟨w', rfl⟩ := hD w
  rw [eq_sum_axis v', eq_sum_axis w']
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [haxis]
    ring

theorem chart_magnetic_gauge (d : CoordPatch n M) (Φ : M ≃ₘ⟮J, J⟯ N)
    (A₁ : Form n M) (A₂ : Form n N) {κ : M → ℂ} (hκ : ContMDiff J Cc ∞ κ)
    {y : E n} (hy : y ∈ d.U)
    (h : ∀ i, pullForm A₂ (Φ ∘ d.φ) y i = pullForm A₁ d.φ y i -
      Complex.I * (κ (d.φ y))⁻¹ * d1 (κ ∘ d.φ) i y) :
    ∀ v : T (d.φ y), A₂ (Φ (d.φ y)) (mfderiv J J Φ (d.φ y) v) =
      A₁ (d.φ y) v - Complex.I * (κ (d.φ y))⁻¹ * (show ℂ from mfderiv J Cc κ (d.φ y) v) := by
  let D := mfderiv Ie J d.φ y
  have hD : Function.Surjective D :=
    LinearMap.surjective_of_injective (f := D.toLinearMap) (GP.mfderiv_injective d hy)
  have hdy := ((d.smooth y hy).contMDiffAt (d.U.isOpen.mem_nhds hy)).mdifferentiableAt (by simp)
  have hΦc := mfderiv_comp y (Φ.mdifferentiable (by simp) (d.φ y)) hdy
  have hκc := mfderiv_comp y (hκ.mdifferentiableAt (x := d.φ y) (by simp)) hdy
  have haxis (i : Fin n) :
      A₂ (Φ (d.φ y)) (mfderiv J J Φ (d.φ y) (D (axis i))) =
      A₁ (d.φ y) (D (axis i)) -
        Complex.I * (κ (d.φ y))⁻¹ * (show ℂ from mfderiv J Cc κ (d.φ y) (D (axis i))) := by
    have hh := h i
    unfold pullForm d1 at hh
    have hfd : fderiv ℝ (κ ∘ d.φ) y = (mfderiv Ie Cc (κ ∘ d.φ) y : E n →L[ℝ] ℂ) := by
      rw [mfderiv_eq_fderiv]
      rfl
    rw [hfd, hΦc, hκc] at hh
    exact hh
  intro v
  obtain ⟨v', rfl⟩ := hD v
  rw [eq_sum_axis v']
  simp only [map_sum, map_smul, haxis, Finset.sum_sub_distrib, smul_sub]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Complex.real_smul, Complex.real_smul]; ring

theorem gaugeAt_interior (hn : 3 ≤ n)
    {g₁ : Metric n M} {g₂ : Metric n N} {A₁ : Form n M} {A₂ : Form n N}
    (hA₁ : SmoothForm A₁) (hA₂ : SmoothForm A₂)
    {q₁ : M → ℂ} {q₂ : N → ℂ} (Φ : M ≃ₘ⟮J, J⟯ N) {a b κ : M → ℂ} {c : M → ℝ}
    (ha : ContMDiff J Cc ∞ a) (hb : ContMDiff J Cc ∞ b)
    (hc : ContMDiff J Rr ∞ c) (hκ : ContMDiff J Cc ∞ κ)
    (hpos : ∀ x, 0 < c x ∧ κ x ≠ 0)
    (hf : ∀ x, a x = (c x : ℂ) * κ x ∧ b x = (c x : ℂ) / κ x)
    (h : DensityGaugeOn g₁ A₁ q₁ g₂ A₂ q₂ ((J).interior M) Φ a b)
    {x : M} (hx : x ∈ (J).interior M) :
    GaugeAt g₁ g₂ A₁ A₂ q₁ q₂ Φ c κ x := by
  have hz := ((J).isInteriorPoint_iff).mp hx
  let d := preferredPatch x (extChartAt J x x) hz
  have hdx : d.φ 0 = x := by
    change (extChartAt J x).symm (0 + extChartAt J x x) = x
    rw [zero_add, (extChartAt J x).left_inv (mem_extChartAt_source x)]
  have h₀ := chart_gauge hn d hA₁ hA₂ Φ ha hb hc hκ hpos hf h 0 d.zero_mem
  have hmetric := chart_metric_gauge d Φ g₁ g₂ d.zero_mem h₀.1
  have hform := chart_magnetic_gauge d Φ A₁ A₂ hκ d.zero_mem h₀.2.1
  have hJ : Jg (pullMetric g₂ (Φ ∘ d.φ)) 0 =
      c (d.φ 0) ^ (2 * (n : ℝ) / ((n : ℝ) - 2)) * Jg (pullMetric g₁ d.φ) 0 :=
    volume_factor (hpos (d.φ 0)).1 h₀.1
  have hJ₁ : Jg (pullMetric g₁ d.φ) 0 ≠ 0 :=
    (Real.sqrt_pos.2 (GP.pullMetric_posDef g₁ d d.zero_mem).det_pos).ne'
  have hQ := h₀.2.2
  have hl : covDiv 0 (covFlux (pullMetric g₁ d.φ) 0 (fun y => (c (d.φ y) : ℂ))) 0 =
      (Jg (pullMetric g₁ d.φ) 0 : ℂ) * (laplace g₁ c x : ℂ) :=
    preferred_covDiv_laplace g₁ x hc hz
  rw [hl, ← hdx] at hQ
  have hpot := potential_weight hn (hpos (d.φ 0)).1 hJ₁ hJ (by
    simpa only [neg_mul] using hQ)
  have hAt : GaugeAt g₁ g₂ A₁ A₂ q₁ q₂ Φ c κ (d.φ 0) := ⟨hmetric, hform, hpot⟩
  simpa only [hdx] using hAt

end LocalCalderon.Global.N10
