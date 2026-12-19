module

public import Proof.LocalCalderon.CollarDefs
import Mathlib

public section

namespace LocalCalderon.Thm21.Geom.Trace

open Set Filter MeasureTheory

/-- Radial source integral in cases (i) and (ii). The estimate is independent of
the outer truncation radius. -/
theorem radial_affine_source (n : ℕ) {r b : ℝ} (hr : 0 < r) :
    let k : ℝ := n - 1 / 2
    r ^ (-k) * (∫ τ in Ioo (2 * r / 3) b, τ ^ (k - n - 1)) ≤
      (2 * (2 / 3 : ℝ) ^ (-1 / 2 : ℝ)) * r ^ (-(n : ℝ)) := by
  dsimp only
  have he : (n : ℝ) - 1 / 2 - n - 1 = -3 / 2 := by ring
  rw [he]
  have ha : 0 < 2 * r / 3 := by positivity
  have hpow : IntegrableOn (fun τ : ℝ => τ ^ (-3 / 2 : ℝ)) (Ioi (2 * r / 3)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) ha
  have hbound : ∫ τ in Ioo (2 * r / 3) b, τ ^ (-3 / 2 : ℝ) ≤
      ∫ τ in Ioi (2 * r / 3), τ ^ (-3 / 2 : ℝ) := by
    exact setIntegral_mono_set hpow (ae_restrict_of_forall_mem measurableSet_Ioi
      fun τ hτ => Real.rpow_nonneg (ha.trans hτ).le _) (Eventually.of_forall fun _ h => h.1)
  refine (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq ?_
  rw [integral_Ioi_rpow_of_lt (by norm_num) ha]
  norm_num only [show (-3 / 2 : ℝ) + 1 = -1 / 2 by norm_num]
  rw [show 2 * r / 3 = (2 / 3) * r by ring, Real.mul_rpow (by norm_num) hr.le]
  calc
    _ = (2 * (2 / 3 : ℝ) ^ (-1 / 2 : ℝ)) *
        (r ^ (-((n : ℝ) - 1 / 2)) * r ^ (-1 / 2 : ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hr]; congr 2 <;> ring_nf

/-- In case (iii), the radial exponent is integrable at the diagonal in all
dimensions (n ≥ 2). -/
theorem radial_electric_source (n : ℕ) {r z : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hz : 0 < z) (hz₁ : z ≤ 1) :
    let k : ℝ := n - 1 / 2
    let α := alphaN n
    r ^ (-k) * (∫ τ in Ioo 0 (4 * z), τ ^ (k + 4 * α - n - 1)) ≤
      (4 ^ (4 * α - 1 / 2 : ℝ) / (4 * α - 1 / 2)) * r ^ (1 / 4 - n : ℝ) := by
  dsimp only
  let p := 4 * alphaN n - 1 / 2
  have hp : 0 < p := by
    by_cases hn : 3 ≤ n <;> norm_num [p, alphaN, hn]
  have he : (n : ℝ) - 1 / 2 + 4 * alphaN n - n - 1 = p - 1 := by dsimp [p]; ring
  rw [he, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by positivity),
    integral_rpow (Or.inl (by linarith : -1 < p - 1))]
  rw [sub_add_cancel, Real.zero_rpow hp.ne', sub_zero]
  have hpow : r ^ (-((n : ℝ) - 1 / 2)) ≤ r ^ (1 / 4 - n : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hr hr₁ (by linarith)
  have hzpow : (4 * z) ^ p ≤ (4 : ℝ) ^ p :=
    Real.rpow_le_rpow (by positivity) (by linarith) hp.le
  rw [mul_comm (4 ^ _ / _) _]
  exact mul_le_mul hpow (div_le_div_of_nonneg_right hzpow hp.le) (by positivity) (by positivity)


/-- Polar integration on a Euclidean shell, for the lower integral used in
the collar source estimate. -/
theorem radial_lintegral_shell (n : ℕ) (hn : 1 ≤ n) (y : E n)
    {a b e : ℝ} (ha : 0 ≤ a)
    (hI : IntegrableOn (fun t : ℝ => t ^ (e + (n : ℝ) - 1)) (Ioo a b)) :
    (∫⁻ x in {x | ‖x - y‖ ∈ Ioo a b}, ENNReal.ofReal (‖x - y‖ ^ e)) =
      ENNReal.ofReal ((n : ℝ) * volume.real (Metric.ball (0 : E n) 1) *
        ∫ t in Ioo a b, t ^ (e + (n : ℝ) - 1)) := by
  have : Nontrivial (E n) := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    infer_instance
  let S := Ioo a b
  let f : ℝ → ℝ := S.indicator (fun t => t ^ e)
  let g : ℝ → ℝ := S.indicator (fun t => t ^ (e + (n : ℝ) - 1))
  have hS : MeasurableSet S := measurableSet_Ioo
  have hSf : S ⊆ Ioi 0 := fun t ht => ha.trans_lt ht.1
  have hpower (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      t ^ (Module.finrank ℝ (E n) - 1) • f t = g t := by
    by_cases hs : t ∈ S
    · have hp : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn]; norm_num
      have ht' : 0 < t := ht
      rw [show Module.finrank ℝ (E n) = n from finrank_euclideanSpace_fin,
        smul_eq_mul]
      dsimp [f, g]
      rw [indicator_of_mem hs, indicator_of_mem hs, ← Real.rpow_natCast,
        ← Real.rpow_add ht', hp]
      congr 1
      ring
    · simp [f, g, hs]
  have hi : IntegrableOn g (Ioi 0) :=
    ((integrable_indicator_iff hS).2 hI).integrableOn
  have hv : Integrable (fun x : E n => f ‖x‖) :=
    (integrable_fun_norm_addHaar volume).2 (hi.congr_fun (fun t ht => (hpower t ht).symm) measurableSet_Ioi)
  have hnorm : (∫ x : E n, f ‖x‖) = (n : ℝ) * volume.real (Metric.ball (0 : E n) 1) *
      ∫ t in S, t ^ (e + (n : ℝ) - 1) := by
    rw [integral_fun_norm_addHaar, finrank_euclideanSpace_fin]
    have h : ∀ t ∈ Ioi (0 : ℝ), t ^ (n - 1) • f t = g t := by
      simpa only [finrank_euclideanSpace_fin] using hpower
    rw [setIntegral_congr_fun measurableSet_Ioi h]
    dsimp [g]
    rw [setIntegral_indicator hS, inter_eq_right.mpr hSf]
    simp [nsmul_eq_mul, mul_assoc]
  have hmp : MeasurePreserving (fun x : E n => x - y) volume volume :=
    measurePreserving_sub_right volume y
  have hme := (Homeomorph.subRight y).measurableEmbedding
  have hIv : Integrable (fun x : E n => f ‖x - y‖) := by
    exact hmp.integrable_comp_of_integrable hv
  have hF : ∀ x : E n, 0 ≤ f ‖x - y‖ := by
    intro x
    by_cases hx : ‖x - y‖ ∈ S
    · simp [f, hx, Real.rpow_nonneg (norm_nonneg _)]
    · simp [f, hx]
  have hpre : MeasurableSet {x : E n | ‖x - y‖ ∈ Ioo a b} :=
    (show Measurable (fun x : E n => ‖x - y‖) by fun_prop) hS
  rw [← hnorm, ← hmp.integral_comp hme, ofReal_integral_eq_lintegral_ofReal hIv
    (Eventually.of_forall hF), ← lintegral_indicator hpre]
  apply lintegral_congr
  intro x
  by_cases hx : ‖x - y‖ ∈ S
  · have hx' : x ∈ {x : E n | ‖x - y‖ ∈ Ioo a b} := hx
    rw [indicator_of_mem hx', show f ‖x - y‖ = ‖x - y‖ ^ e from indicator_of_mem hx _]
  · have hx' : x ∉ {x : E n | ‖x - y‖ ∈ Ioo a b} := hx
    rw [indicator_of_notMem hx', show f ‖x - y‖ = 0 from indicator_of_notMem hx _, ENNReal.ofReal_zero]


/-- The singular Euclidean radial source weight on an annulus of inner
radius `c r`. The bound is independent of the outer radius. -/
theorem radial_affine_euclidean (n : ℕ) (hn : 2 ≤ n) (y : E n)
    {r c B : ℝ} (hr : 0 < r) (hc : 0 < c) :
    let k : ℝ := n - 1 / 2
    ENNReal.ofReal (r ^ (-k)) *
      (∫⁻ x in {x | ‖x - y‖ ∈ Ioo (c * r) B},
        ENNReal.ofReal (‖x - y‖ ^ (k - 2 * n))) ≤
      ENNReal.ofReal ((n : ℝ) * volume.real (Metric.ball (0 : E n) 1) *
        (2 * c ^ (-1 / 2 : ℝ)) * r ^ (-(n : ℝ))) := by
  dsimp only
  let k : ℝ := n - 1 / 2
  have he : k - 2 * n + n - 1 = -3 / 2 := by dsimp [k]; ring
  have ha : 0 < c * r := mul_pos hc hr
  have hi : IntegrableOn (fun t : ℝ => t ^ (-3 / 2 : ℝ)) (Ioi (c * r)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) ha
  have hsub : Ioo (c * r) B ⊆ Ioi (c * r) := fun _ h => h.1
  have hmono : ∫ t in Ioo (c * r) B, t ^ (-3 / 2 : ℝ) ≤
      ∫ t in Ioi (c * r), t ^ (-3 / 2 : ℝ) :=
    setIntegral_mono_set hi (ae_restrict_of_forall_mem measurableSet_Ioi
      fun t ht => Real.rpow_nonneg (ha.trans ht).le _) (Eventually.of_forall hsub)
  change ENNReal.ofReal (r ^ (-k)) * (∫⁻ x in {x | ‖x - y‖ ∈ Ioo (c * r) B},
    ENNReal.ofReal (‖x - y‖ ^ (k - 2 * n))) ≤ _
  rw [radial_lintegral_shell n (by omega) y (mul_nonneg hc.le hr.le) (by rw [he]; exact hi.mono_set hsub),
    he, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have heq : r ^ (-k) * (∫ t in Ioi (c * r), t ^ (-3 / 2 : ℝ)) =
      (2 * c ^ (-1 / 2 : ℝ)) * r ^ (-(n : ℝ)) := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) ha,
      show (-3 / 2 : ℝ) + 1 = -1 / 2 by norm_num, Real.mul_rpow hc.le hr.le]
    calc
      _ = (2 * c ^ (-1 / 2 : ℝ)) * (r ^ (-k) * r ^ (-1 / 2 : ℝ)) := by ring_nf
      _ = _ := by rw [← Real.rpow_add hr]; congr 2; dsimp [k]; ring_nf
  calc
    _ = ((n : ℝ) * volume.real (Metric.ball (0 : E n) 1)) *
        (r ^ (-k) * (∫ t in Ioo (c * r) B, t ^ (-3 / 2 : ℝ))) := by ring
    _ ≤ ((n : ℝ) * volume.real (Metric.ball (0 : E n) 1)) *
        (r ^ (-k) * (∫ t in Ioi (c * r), t ^ (-3 / 2 : ℝ))) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono (by positivity)) (by positivity)
    _ = _ := by rw [heq]; ring

/-- The electric-regime Euclidean source weight is integrable down to zero. -/
theorem radial_electric_euclidean (n : ℕ) (hn : 2 ≤ n) (y : E n)
    {r b : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hb : 0 < b) :
    let k : ℝ := n - 1 / 2
    let p := 4 * alphaN n - 1 / 2
    ENNReal.ofReal (r ^ (-k)) *
      (∫⁻ x in {x | ‖x - y‖ ∈ Ioo 0 b},
         ENNReal.ofReal (‖x - y‖ ^ (k - 2 * (n - 2 * alphaN n)))) ≤
      ENNReal.ofReal ((n : ℝ) * volume.real (Metric.ball (0 : E n) 1) *
        (b ^ p / p) * r ^ (1 / 4 - n : ℝ)) := by
  dsimp only
  let k : ℝ := n - 1 / 2
  let p := 4 * alphaN n - 1 / 2
  have hp : 0 < p := by
    by_cases hn : 3 ≤ n <;> norm_num [p, alphaN, hn]
  have he : k - 2 * (n - 2 * alphaN n) + n - 1 = p - 1 := by dsimp [k, p]; ring
  have hi : IntegrableOn (fun t : ℝ => t ^ (p - 1)) (Ioo 0 b) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hb).2 (by linarith)
  change ENNReal.ofReal (r ^ (-k)) *
    (∫⁻ x in {x | ‖x - y‖ ∈ Ioo 0 b},
      ENNReal.ofReal (‖x - y‖ ^ (k - 2 * (n - 2 * alphaN n)))) ≤ _
  rw [radial_lintegral_shell n (by omega) y le_rfl (by rw [he]; exact hi), he,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb.le,
    integral_rpow (Or.inl (by linarith : -1 < p - 1)), sub_add_cancel, Real.zero_rpow hp.ne', sub_zero,
    ← ENNReal.ofReal_mul (by positivity), mul_comm (r ^ (-k)) _]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact Real.rpow_le_rpow_of_exponent_ge hr hr₁ (by dsimp [k]; linarith)

end LocalCalderon.Thm21.Geom.Trace

#print axioms LocalCalderon.Thm21.Geom.Trace.radial_affine_source
#print axioms LocalCalderon.Thm21.Geom.Trace.radial_electric_source

#print axioms LocalCalderon.Thm21.Geom.Trace.radial_lintegral_shell

#print axioms LocalCalderon.Thm21.Geom.Trace.radial_affine_euclidean
#print axioms LocalCalderon.Thm21.Geom.Trace.radial_electric_euclidean
