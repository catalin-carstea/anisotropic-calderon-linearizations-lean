module

public import Proof.LocalCalderon.CollarD4Line
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.D4Local
open LocalCalderon.Thm21 Set Filter Metric
open scoped ContDiff ENNReal Topology
variable {n : ℕ}

/-- The local affine distance identity holds as a germ in both endpoints. -/
theorem scaled_cdist_ball_germ (h : MetricField n) (y : E n) {a b ell B : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hellpos : 0 < ell) (hB : 0 ≤ B)
    (Ω : Set (E n)) (p : P n)
    (hsub : Metric.ball (0 : E n) 1 ⊆ {ξ | y + b⁻¹ • ξ ∈ Ω})
    (hg : ∀ i j, ContinuousOn (fun ξ => scaledMetric h y a b ξ i j)
      {ξ | y + b⁻¹ • ξ ∈ Ω})
    (hell : ∀ ξ ∈ Metric.ball (0 : E n) 1, ∀ v : E n,
      ell * ‖v‖ ^ 2 ≤ gIn (scaledMetric h y a b) ξ v v)
    (hu : ∀ ξ ∈ Metric.ball (0 : E n) 1, ∀ v : E n,
      gIn (scaledMetric h y a b) ξ v v ≤ B * ‖v‖ ^ 2)
    (hx : ‖b • (p.1 - y)‖ < 1 / 4) (hz : ‖b • (p.2 - y)‖ < 1)
    (hshort : Real.sqrt B * ‖b • (p.2 - y) - b • (p.1 - y)‖ < Real.sqrt ell / 4) :
    (fun q : P n => cdist (scaledMetric h y a b) (Metric.ball 0 1)
      (b • (q.1 - y)) (b • (q.2 - y))) =ᶠ[𝓝 p]
      (fun q => (a * b) * cdist h Ω q.1 q.2) := by
  have hxcont : Continuous (fun q : P n => ‖b • (q.1 - y)‖) := by fun_prop
  have hzcont : Continuous (fun q : P n => ‖b • (q.2 - y)‖) := by fun_prop
  have hshortcont : Continuous (fun q : P n => Real.sqrt B *
      ‖b • (q.2 - y) - b • (q.1 - y)‖) := by fun_prop
  have he1 : ∀ᶠ q : P n in 𝓝 p, ‖b • (q.1 - y)‖ < 1 / 4 :=
    (isOpen_lt hxcont continuous_const).mem_nhds hx
  have he2 : ∀ᶠ q : P n in 𝓝 p, ‖b • (q.2 - y)‖ < 1 :=
    (isOpen_lt hzcont continuous_const).mem_nhds hz
  have he3 : ∀ᶠ q : P n in 𝓝 p,
      Real.sqrt B * ‖b • (q.2 - y) - b • (q.1 - y)‖ < Real.sqrt ell / 4 :=
    (isOpen_lt hshortcont continuous_const).mem_nhds hshort
  filter_upwards [he1, he2, he3] with q hq1 hq2 hq3
  exact scaled_cdist_ball_pair h y ha hb hellpos hB Ω q.1 q.2 hsub hg hell hu hq1.le hq2 hq3

/-- Smoothness of the local rescaled distance transfers to both original endpoints. -/
theorem smooth_of_scaled_germ (h : MetricField n) (y : E n) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (Ω : Set (E n)) (p : P n)
    (heq : (fun q : P n => cdist (scaledMetric h y a b) (Metric.ball 0 1)
      (b • (q.1 - y)) (b • (q.2 - y))) =ᶠ[𝓝 p]
      (fun q => (a * b) * cdist h Ω q.1 q.2))
    (hsm : ContDiffAt ℝ ∞ (fun q : P n => cdist (scaledMetric h y a b) (Metric.ball 0 1) q.1 q.2)
      (b • (p.1 - y), b • (p.2 - y))) :
    ContDiffAt ℝ ∞ (fun q : P n => cdist h Ω q.1 q.2) p := by
  have hmap : ContDiffAt ℝ ∞ (fun q : P n => (b • (q.1 - y), b • (q.2 - y))) p := by
    fun_prop
  have hcomp : ContDiffAt ℝ ∞ ((fun q : P n => cdist (scaledMetric h y a b) (Metric.ball 0 1) q.1 q.2) ∘
      (fun q : P n => (b • (q.1 - y), b • (q.2 - y)))) p := hsm.comp p hmap
  have hc : ContDiffAt ℝ ∞ (fun q : P n => (a * b)⁻¹ *
      cdist (scaledMetric h y a b) (Metric.ball 0 1) (b • (q.1 - y)) (b • (q.2 - y))) p :=
    contDiffAt_const.mul hcomp
  apply hc.congr_of_eventuallyEq
  filter_upwards [heq] with q hq
  rw [hq]
  rw [← mul_assoc, inv_mul_cancel₀ (mul_ne_zero ha.ne' hb.ne'), one_mul]

end LocalCalderon.Thm21.Geom.D4Local
