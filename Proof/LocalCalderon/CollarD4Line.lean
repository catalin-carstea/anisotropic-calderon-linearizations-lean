module

public import Proof.LocalCalderon.CollarD4Local
import Proof.LocalCalderon.CollarD1Elem
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.D4Local
open LocalCalderon.Thm21 Set MeasureTheory Metric
open scoped ContDiff ENNReal
variable {n : ℕ}

/-- The straight segment supplies the standard upper bound for intrinsic distance in a ball. -/
theorem cedist_ball_le (g : MetricField n) {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ i j, ContinuousOn (fun x => g x i j) (Metric.ball (0 : E n) 1))
    (hu : ∀ x ∈ Metric.ball (0 : E n) 1, ∀ v : E n, gIn g x v v ≤ B * ‖v‖ ^ 2)
    {x : E n} (hx : ‖x‖ < 1) :
    cedist g (Metric.ball 0 1) x 0 ≤ ENNReal.ofReal (Real.sqrt B * ‖x‖) := by
  let c : ℝ → E n := fun t => (1 - t) • x
  have hc : ContDiff ℝ 1 c := (contDiff_const.sub contDiff_id).smul contDiff_const
  have hder : ∀ t, deriv c t = -x := by
    intro t
    have hd := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const x
    simpa [c] using hd.deriv
  have hstay : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ Metric.ball (0 : E n) 1 := by
    intro t ht
    apply mem_ball_zero_iff.mpr
    rw [show c t = (1 - t) • x by rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht.2)]
    have : 1 - t ≤ 1 := by linarith [ht.1]
    nlinarith [norm_nonneg x]
  have hadm : c ∈ Adm (Metric.ball 0 1) x 0 := by
    refine ⟨hc, ?_, ?_, hstay⟩ <;> simp [c]
  have hF := Construct.curve_gNorm_continuousOn hg hc hstay
  have hFI : IntervalIntegrable (fun t => gNorm g (c t) (deriv c t)) volume 0 1 := hF.intervalIntegrable_of_Icc zero_le_one
  have hspeed : ∀ t ∈ Icc (0 : ℝ) 1, gNorm g (c t) (deriv c t) ≤ Real.sqrt B * ‖x‖ := by
    intro t ht
    have he := Real.sqrt_le_sqrt (hu (c t) (hstay t ht) (deriv c t))
    rw [Real.sqrt_mul hB, Real.sqrt_sq (norm_nonneg _), hder, norm_neg] at he
    simpa [gNorm, hder] using he
  have hlen : curveLen g c ≤ Real.sqrt B * ‖x‖ := by
    unfold curveLen
    calc
      (∫ t in (0 : ℝ)..1, gNorm g (c t) (deriv c t)) ≤
          ∫ _ in (0 : ℝ)..1, Real.sqrt B * ‖x‖ :=
            intervalIntegral.integral_mono_on zero_le_one hFI intervalIntegrable_const hspeed
      _ = _ := by simp
  exact (iInf₂_le c hadm).trans (ENNReal.ofReal_le_ofReal hlen)

/-- Localized affine distance identity from two-sided ellipticity and a small endpoint. -/
theorem scaled_cdist_ball_of_bounds (h : MetricField n) (y : E n) {a b ell B : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hellpos : 0 < ell) (hB : 0 ≤ B)
    (Ω : Set (E n)) (x : E n)
    (hsub : Metric.ball (0 : E n) 1 ⊆ {ξ | y + b⁻¹ • ξ ∈ Ω})
    (hg : ∀ i j, ContinuousOn (fun ξ => scaledMetric h y a b ξ i j)
      {ξ | y + b⁻¹ • ξ ∈ Ω})
    (hell : ∀ ξ ∈ Metric.ball (0 : E n) 1, ∀ v : E n,
      ell * ‖v‖ ^ 2 ≤ gIn (scaledMetric h y a b) ξ v v)
    (hu : ∀ ξ ∈ Metric.ball (0 : E n) 1, ∀ v : E n,
      gIn (scaledMetric h y a b) ξ v v ≤ B * ‖v‖ ^ 2)
    (hx : ‖b • (x - y)‖ ≤ 1 / 4)
    (hshort : Real.sqrt B * ‖b • (x - y)‖ < Real.sqrt ell / 4) :
    cdist (scaledMetric h y a b) (Metric.ball 0 1) (b • (x - y)) 0 =
      (a * b) * cdist h Ω x y := by
  apply scaled_cdist_ball h y ha hb hellpos Ω x hsub hg hell hx
  have hlt : ‖b • (x - y)‖ < 1 := by linarith
  have hg' : ∀ i j, ContinuousOn (fun ξ => scaledMetric h y a b ξ i j) (Metric.ball 0 1) :=
    fun i j => (hg i j).mono hsub
  exact (cedist_ball_le _ hB hg' hu hlt).trans_lt (ENNReal.ofReal_lt_ofReal_iff'.2 ⟨hshort, by positivity⟩)

/-- Straight-segment upper bound for two points in the unit ball. -/
theorem cedist_ball_le_pair (g : MetricField n) {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ i j, ContinuousOn (fun x => g x i j) (Metric.ball (0 : E n) 1))
    (hu : ∀ x ∈ Metric.ball (0 : E n) 1, ∀ v : E n, gIn g x v v ≤ B * ‖v‖ ^ 2)
    {x z : E n} (hx : ‖x‖ < 1) (hz : ‖z‖ < 1) :
    cedist g (Metric.ball 0 1) x z ≤ ENNReal.ofReal (Real.sqrt B * ‖z - x‖) := by
  let c : ℝ → E n := fun t => (1 - t) • x + t • z
  have hc : ContDiff ℝ 1 c := ((contDiff_const.sub contDiff_id).smul contDiff_const).add
    (contDiff_id.smul contDiff_const)
  have hder : ∀ t, deriv c t = z - x := by
    intro t
    have hd := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const x).add
      ((hasDerivAt_id t).smul_const z)
    have hfun : ((fun u : ℝ => (1 - u) • x) + (fun u : ℝ => u • z)) = c := by
      funext u; rfl
    change HasDerivAt ((fun u : ℝ => (1 - u) • x) + (fun u : ℝ => u • z)) _ _ at hd
    rw [hfun] at hd
    simpa [sub_eq_add_neg, add_comm] using hd.deriv
  have hstay : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ Metric.ball (0 : E n) 1 := by
    intro t ht
    have hh := (convex_ball (0 : E n) 1).lineMap_mem
      (mem_ball_zero_iff.mpr hx) (mem_ball_zero_iff.mpr hz) ht
    simpa [c, AffineMap.lineMap_apply_module] using hh
  have hadm : c ∈ Adm (Metric.ball 0 1) x z := by
    refine ⟨hc, ?_, ?_, hstay⟩ <;> simp [c]
  have hF := Construct.curve_gNorm_continuousOn hg hc hstay
  have hFI : IntervalIntegrable (fun t => gNorm g (c t) (deriv c t)) volume 0 1 :=
    hF.intervalIntegrable_of_Icc zero_le_one
  have hspeed : ∀ t ∈ Icc (0 : ℝ) 1,
      gNorm g (c t) (deriv c t) ≤ Real.sqrt B * ‖z - x‖ := by
    intro t ht
    have he := Real.sqrt_le_sqrt (hu (c t) (hstay t ht) (deriv c t))
    rw [Real.sqrt_mul hB, Real.sqrt_sq (norm_nonneg _), hder] at he
    simpa [gNorm, hder] using he
  have hlen : curveLen g c ≤ Real.sqrt B * ‖z - x‖ := by
    unfold curveLen
    calc
      (∫ t in (0 : ℝ)..1, gNorm g (c t) (deriv c t)) ≤
          ∫ _ in (0 : ℝ)..1, Real.sqrt B * ‖z - x‖ :=
            intervalIntegral.integral_mono_on zero_le_one hFI intervalIntegrable_const hspeed
      _ = _ := by simp
  exact (iInf₂_le c hadm).trans (ENNReal.ofReal_le_ofReal hlen)

/-- The localized affine distance identity also holds with both endpoints moving. -/
theorem scaled_cdist_ball_pair (h : MetricField n) (y : E n) {a b ell B : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hellpos : 0 < ell) (hB : 0 ≤ B)
    (Ω : Set (E n)) (x z : E n)
    (hsub : Metric.ball (0 : E n) 1 ⊆ {ξ | y + b⁻¹ • ξ ∈ Ω})
    (hg : ∀ i j, ContinuousOn (fun ξ => scaledMetric h y a b ξ i j)
      {ξ | y + b⁻¹ • ξ ∈ Ω})
    (hell : ∀ ξ ∈ Metric.ball (0 : E n) 1, ∀ v : E n,
      ell * ‖v‖ ^ 2 ≤ gIn (scaledMetric h y a b) ξ v v)
    (hu : ∀ ξ ∈ Metric.ball (0 : E n) 1, ∀ v : E n,
      gIn (scaledMetric h y a b) ξ v v ≤ B * ‖v‖ ^ 2)
    (hx : ‖b • (x - y)‖ ≤ 1 / 4) (hz : ‖b • (z - y)‖ < 1)
    (hshort : Real.sqrt B * ‖b • (z - y) - b • (x - y)‖ < Real.sqrt ell / 4) :
    cdist (scaledMetric h y a b) (Metric.ball 0 1) (b • (x - y)) (b • (z - y)) =
      (a * b) * cdist h Ω x z := by
  let k := scaledMetric h y a b
  let ξ := b • (x - y)
  let ζ := b • (z - y)
  have hlt : ‖ξ‖ < 1 := by dsimp [ξ]; linarith
  have hg' : ∀ i j, ContinuousOn (fun ξ => k ξ i j) (Metric.ball 0 1) :=
    fun i j => (hg i j).mono hsub
  have hs : cedist k (Metric.ball 0 1) ξ ζ < ENNReal.ofReal (Real.sqrt ell / 4) :=
    (cedist_ball_le_pair k hB hg' hu hlt hz).trans_lt
      (ENNReal.ofReal_lt_ofReal_iff'.2 ⟨hshort, by positivity⟩)
  have he := cedist_ball_eq k hellpos hsub hg hell hx hs
  have hf := scaled_cdist h y ha hb Ω x z
  unfold cdist at hf ⊢
  rw [← he]
  exact hf

end LocalCalderon.Thm21.Geom.D4Local
