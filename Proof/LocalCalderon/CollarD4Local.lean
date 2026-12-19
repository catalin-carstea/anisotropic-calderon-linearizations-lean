module

public import Proof.LocalCalderon.CollarBGU
import Proof.LocalCalderon.CollarBridge2
import Proof.LocalCalderon.CollarD1Elem
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.D4Local
open LocalCalderon.Thm21 Set MeasureTheory
open scoped ContDiff ENNReal Topology
variable {n : ℕ}

/-- The frozen conformal metric in coordinates centred at `y` and dilated by `b`. -/
def scaledMetric (h : MetricField n) (y : E n) (a b : ℝ) : MetricField n :=
  fun ξ => a ^ 2 • h (y + b⁻¹ • ξ)

/-- The corresponding change of coordinates on curves. -/
def scaledCurve (y : E n) (b : ℝ) (c : ℝ → E n) : ℝ → E n :=
  fun t => b • (c t - y)

lemma gIn_smul_vectors (h : MetricField n) (x u : E n) (b : ℝ) :
    gIn h x (b • u) (b • u) = b ^ 2 * gIn h x u u := by
  simp only [gIn, gInner, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- Under frozen rescaling, the speed is multiplied by the product of the two scales. -/
theorem scaled_speed (h : MetricField n) (y u v : E n) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) :
    gNorm (scaledMetric h y a b) (b • (u - y)) (b • v) =
      (a * b) * gNorm h u v := by
  have hid : y + b⁻¹ • (b • (u - y)) = u := by
    simp [smul_smul, hb.ne']
  change Real.sqrt (gIn (fun ξ => a ^ 2 • h (y + b⁻¹ • ξ)) (b • (u - y)) (b • v) (b • v)) = (a * b) * Real.sqrt (gIn h u v v)
  rw [BG.gIn_smul_field]
  change Real.sqrt (a ^ 2 * gIn h (y + b⁻¹ • (b • (u - y))) (b • v) (b • v)) = _
  rw [hid, gIn_smul_vectors]
  rw [show a ^ 2 * (b ^ 2 * gIn h u v v) = (a * b) ^ 2 * gIn h u v v by ring]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg ha hb.le)]

/-- The affine change of variables scales the length of every smooth curve exactly. -/
theorem scaled_curveLen (h : MetricField n) (y : E n) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) {c : ℝ → E n} (hc : ContDiff ℝ 1 c) :
    curveLen (scaledMetric h y a b) (scaledCurve y b c) =
      (a * b) * curveLen h c := by
  have hd (t : ℝ) : deriv (scaledCurve y b c) t = b • deriv c t := by
    exact (((hc.differentiable one_ne_zero t).hasDerivAt.sub_const y).const_smul b).deriv
  simp only [curveLen, hd, scaledCurve, scaled_speed h y _ _ ha hb]
  exact intervalIntegral.integral_const_mul _ _

/-- Every admissible curve remains admissible after affine rescaling. -/
theorem scaledCurve_adm (y : E n) {b : ℝ} (hb : 0 < b) {Ω : Set (E n)}
    {x z : E n} {c : ℝ → E n} (hc : c ∈ Adm Ω x z) :
    scaledCurve y b c ∈ Adm {ξ | y + b⁻¹ • ξ ∈ Ω} (b • (x - y)) (b • (z - y)) := by
  refine ⟨(hc.1.sub contDiff_const).const_smul b, ?_, ?_, ?_⟩
  · simp [scaledCurve, hc.2.1]
  · simp [scaledCurve, hc.2.2.1]
  · intro t ht
    change y + b⁻¹ • (b • (c t - y)) ∈ Ω
    simpa [smul_smul, hb.ne'] using hc.2.2.2 t ht

/-- One direction of the affine transformation law for intrinsic distance. -/
theorem scaled_cedist_le (h : MetricField n) (y : E n) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (Ω : Set (E n)) (x z : E n) :
    cedist (scaledMetric h y a b) {ξ | y + b⁻¹ • ξ ∈ Ω} (b • (x - y)) (b • (z - y)) ≤
      ENNReal.ofReal (a * b) * cedist h Ω x z := by
  have hp : 0 < a * b := mul_pos ha hb
  change _ ≤ ENNReal.ofReal (a * b) * (⨅ c ∈ Adm Ω x z, ENNReal.ofReal (curveLen h c))
  rw [ENNReal.mul_iInf_of_ne ((ENNReal.ofReal_pos.mpr hp).ne') ENNReal.ofReal_ne_top]
  refine le_iInf fun c => ?_
  rw [ENNReal.mul_iInf_of_ne ((ENNReal.ofReal_pos.mpr hp).ne') ENNReal.ofReal_ne_top]
  refine le_iInf fun hc => ?_
  calc
    cedist (scaledMetric h y a b) {ξ | y + b⁻¹ • ξ ∈ Ω} (b • (x - y)) (b • (z - y)) ≤
        ENNReal.ofReal (curveLen (scaledMetric h y a b) (scaledCurve y b c)) :=
          iInf₂_le _ (scaledCurve_adm y hb hc)
    _ = ENNReal.ofReal (a * b) * ENNReal.ofReal (curveLen h c) := by
      rw [scaled_curveLen h y ha.le hb hc.1, ENNReal.ofReal_mul hp.le]

/-- The inverse affine change takes scaled admissible curves back to the original domain. -/
theorem unscaledCurve_adm (y : E n) {b : ℝ} (hb : 0 < b) {Ω : Set (E n)}
    {x z : E n} {d : ℝ → E n}
    (hd : d ∈ Adm {ξ | y + b⁻¹ • ξ ∈ Ω} (b • (x - y)) (b • (z - y))) :
    (fun t => y + b⁻¹ • d t) ∈ Adm Ω x z := by
  refine ⟨contDiff_const.add (hd.1.const_smul b⁻¹), ?_, ?_, ?_⟩
  · simp [hd.2.1, smul_smul, hb.ne']
  · simp [hd.2.2.1, smul_smul, hb.ne']
  · exact hd.2.2.2

/-- Affine rescaling gives equality of extended intrinsic distances on the corresponding domains. -/
theorem scaled_cedist (h : MetricField n) (y : E n) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (Ω : Set (E n)) (x z : E n) :
    cedist (scaledMetric h y a b) {ξ | y + b⁻¹ • ξ ∈ Ω} (b • (x - y)) (b • (z - y)) =
      ENNReal.ofReal (a * b) * cedist h Ω x z := by
  apply le_antisymm (scaled_cedist_le h y ha hb Ω x z)
  refine le_iInf fun d => le_iInf fun hd => ?_
  let c : ℝ → E n := fun t => y + b⁻¹ • d t
  have hc : c ∈ Adm Ω x z := unscaledCurve_adm y hb hd
  have hback : scaledCurve y b c = d := by
    funext t
    simp [scaledCurve, c, smul_smul, hb.ne']
  have hl := scaled_curveLen h y ha.le hb hc.1
  rw [hback] at hl
  calc
    ENNReal.ofReal (a * b) * cedist h Ω x z ≤
        ENNReal.ofReal (a * b) * ENNReal.ofReal (curveLen h c) :=
          by gcongr; exact iInf₂_le c hc
    _ = ENNReal.ofReal (curveLen (scaledMetric h y a b) d) := by
      rw [hl, ENNReal.ofReal_mul (mul_nonneg ha.le hb.le)]

/-- The corresponding real intrinsic distances transform by the same factor. -/
theorem scaled_cdist (h : MetricField n) (y : E n) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (Ω : Set (E n)) (x z : E n) :
    cdist (scaledMetric h y a b) {ξ | y + b⁻¹ • ξ ∈ Ω} (b • (x - y)) (b • (z - y)) =
      (a * b) * cdist h Ω x z := by
  unfold cdist
  rw [scaled_cedist h y ha hb Ω x z, ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg ha.le hb.le)]

/-- If every sufficiently short ambient curve remains in the smaller domain, and the smaller
    domain has a curve below that threshold, its intrinsic distance is unchanged. -/
theorem cedist_local_eq (g : MetricField n) {U Ω : Set (E n)} (hsub : U ⊆ Ω)
    (x y : E n) (L : ℝ≥0∞) (hsmall : cedist g U x y < L)
    (hstay : ∀ c ∈ Adm Ω x y, ENNReal.ofReal (curveLen g c) < L → c ∈ Adm U x y) :
    cedist g Ω x y = cedist g U x y := by
  apply le_antisymm (BG.cedist_mono g hsub x y)
  have hambient : cedist g Ω x y < L := (BG.cedist_mono g hsub x y).trans_lt hsmall
  refine le_of_forall_gt fun r hr => ?_
  have hlt : (⨅ c ∈ Adm Ω x y, ENNReal.ofReal (curveLen g c)) < min r L :=
    lt_min hr hambient
  obtain ⟨c, hc⟩ := iInf_lt_iff.mp hlt
  obtain ⟨hc, hlen⟩ := iInf_lt_iff.mp hc
  exact (iInf₂_le c (hstay c hc (hlen.trans_le (min_le_right _ _)))).trans_lt
    (hlen.trans_le (min_le_left _ _))

/-- The local rescaled distance agrees with the original distance once short curves are
    known to stay in the coordinate ball. -/
theorem scaled_cdist_local (h : MetricField n) (y : E n) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (Ω : Set (E n)) (x : E n) (U : Set (E n))
    (hsub : U ⊆ {ξ | y + b⁻¹ • ξ ∈ Ω}) (L : ℝ≥0∞)
    (hsmall : cedist (scaledMetric h y a b) U (b • (x - y)) 0 < L)
    (hstay : ∀ c ∈ Adm {ξ | y + b⁻¹ • ξ ∈ Ω} (b • (x - y)) 0,
      ENNReal.ofReal (curveLen (scaledMetric h y a b) c) < L →
        c ∈ Adm U (b • (x - y)) 0) :
    cdist (scaledMetric h y a b) U (b • (x - y)) 0 =
      (a * b) * cdist h Ω x y := by
  have he := cedist_local_eq (scaledMetric h y a b) hsub (b • (x - y)) 0 L hsmall hstay
  have ht := scaled_cdist h y ha hb Ω x y
  simp only [sub_self, smul_zero] at ht
  unfold cdist at ht ⊢
  rw [← he]
  exact ht

/-- A continuous curve first reaches a sphere before any excursion beyond it. -/
theorem first_sphere_time {c : ℝ → E n} (hc : Continuous c) {r : ℝ}
    (hstart : ‖c 0‖ < r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hout : r ≤ ‖c t‖) :
    ∃ τ ∈ Icc (0 : ℝ) 1, r ≤ ‖c τ‖ ∧
      ∀ u ∈ Icc (0 : ℝ) τ, ‖c u‖ ≤ r := by
  let S : Set ℝ := Icc 0 1 ∩ {u | r ≤ ‖c u‖}
  have hclosed : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const hc.norm)
  have hne : S.Nonempty := ⟨t, ht, hout⟩
  have hbelow : BddBelow S := ⟨0, fun u hu => hu.1.1⟩
  let τ := sInf S
  have hτ : τ ∈ S := hclosed.csInf_mem hne hbelow
  have hle : ∀ u ∈ S, τ ≤ u := fun u hu => csInf_le hbelow hu
  have hτpos : 0 < τ := lt_of_le_of_ne hτ.1.1 (by
    intro h
    have : r ≤ ‖c 0‖ := by simpa [h] using hτ.2
    linarith)
  have hpre : ∀ u ∈ Icc (0 : ℝ) τ, u < τ → ‖c u‖ < r := by
    intro u hu huτ
    by_contra hh
    have huS : u ∈ S := ⟨⟨hu.1, hu.2.trans hτ.1.2⟩, le_of_not_gt hh⟩
    linarith [hle u huS]
  have heq : ‖c τ‖ = r := by
    apply le_antisymm _ hτ.2
    by_contra hh
    have hlt : r < ‖c τ‖ := lt_of_not_ge hh
    have hval : r ∈ Icc (‖c 0‖) (‖c τ‖) := ⟨hstart.le, hlt.le⟩
    obtain ⟨u, hu, huval⟩ := intermediate_value_Icc hτpos.le hc.norm.continuousOn hval
    have huτ : u < τ := lt_of_le_of_ne hu.2 (by
      intro he; subst u; linarith)
    have := hpre u hu huτ
    linarith
  refine ⟨τ, hτ.1, hτ.2, ?_⟩
  intro u hu
  rcases lt_or_eq_of_le hu.2 with h | h
  · exact (hpre u hu h).le
  · simpa [h, heq]

/-- A curve starting in the quarter ball and leaving the unit ball has a definite length
    whenever the metric is elliptic in the unit ball. -/
theorem exit_ball_length (g : MetricField n) {Ω : Set (E n)} {a : ℝ} (ha : 0 < a)
    (hg : ∀ i j, ContinuousOn (fun x => g x i j) Ω)
    (hell : ∀ x ∈ Metric.ball (0 : E n) 1, ∀ v : E n, a * ‖v‖ ^ 2 ≤ gIn g x v v)
    {x y : E n} (hx : ‖x‖ ≤ 1 / 4) {c : ℝ → E n} (hc : c ∈ Adm Ω x y)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hout : c t ∉ Metric.ball (0 : E n) 1) :
    Real.sqrt a / 4 ≤ curveLen g c := by
  have hout' : (1 / 2 : ℝ) ≤ ‖c t‖ := by
    have : (1 : ℝ) ≤ ‖c t‖ := by
      simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hout
    linarith
  have hstart : ‖c 0‖ < (1 / 2 : ℝ) := by rw [hc.2.1]; linarith
  obtain ⟨τ, hτ, hexit, hpath⟩ := first_sphere_time hc.1.continuous hstart ht hout'
  have hcd : Continuous (deriv c) := hc.1.continuous_deriv le_rfl
  have hintd : IntervalIntegrable (deriv c) volume 0 τ := hcd.intervalIntegrable _ _
  have hftc : ∫ u in (0 : ℝ)..τ, deriv c u = c τ - c 0 :=
    intervalIntegral.integral_deriv_eq_sub (fun u _ => (hc.1.differentiable one_ne_zero) u) hintd
  have hnorm_int : IntervalIntegrable (fun u => ‖deriv c u‖) volume 0 τ :=
    hcd.norm.intervalIntegrable _ _
  let F : ℝ → ℝ := fun u => gNorm g (c u) (deriv c u)
  have hF : ContinuousOn F (Icc (0 : ℝ) 1) :=
    Construct.curve_gNorm_continuousOn hg hc.1 hc.2.2.2
  have hFI : IntervalIntegrable F volume 0 1 := hF.intervalIntegrable_of_Icc zero_le_one
  have hFIτ : IntervalIntegrable F volume 0 τ := by
    apply hFI.mono_set
    rw [uIcc_of_le zero_le_one, uIcc_of_le hτ.1]
    exact Icc_subset_Icc le_rfl hτ.2
  have hpt : ∀ u ∈ Icc (0 : ℝ) τ, Real.sqrt a * ‖deriv c u‖ ≤ F u := by
    intro u hu
    have hball : c u ∈ Metric.ball (0 : E n) 1 := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith [hpath u hu]
    have hh := Real.sqrt_le_sqrt (hell (c u) hball (deriv c u))
    rw [Real.sqrt_mul ha.le, Real.sqrt_sq (norm_nonneg _)] at hh
    exact hh
  have hmono : ∫ u in (0 : ℝ)..τ, Real.sqrt a * ‖deriv c u‖ ≤ ∫ u in (0 : ℝ)..τ, F u :=
    intervalIntegral.integral_mono_on hτ.1 (hnorm_int.const_mul _) hFIτ hpt
  rw [intervalIntegral.integral_const_mul] at hmono
  have hnorm : ‖c τ - c 0‖ ≤ ∫ u in (0 : ℝ)..τ, ‖deriv c u‖ := by
    rw [← hftc]
    exact intervalIntegral.norm_integral_le_integral_norm hτ.1
  have hdist : (1 / 4 : ℝ) ≤ ‖c τ - c 0‖ := by
    have := norm_sub_norm_le (c τ) (c 0)
    rw [hc.2.1] at this ⊢
    linarith
  have hFrest : IntervalIntegrable F volume τ 1 := by
    apply hFI.mono_set
    rw [uIcc_of_le zero_le_one, uIcc_of_le hτ.2]
    exact Icc_subset_Icc hτ.1 le_rfl
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hFIτ hFrest
  have hrest : 0 ≤ ∫ u in τ..1, F u :=
    intervalIntegral.integral_nonneg hτ.2 (fun u _ => Real.sqrt_nonneg _)
  have hsa : 0 ≤ Real.sqrt a := Real.sqrt_nonneg _
  change Real.sqrt a / 4 ≤ ∫ u in (0 : ℝ)..1, F u
  nlinarith [mul_le_mul_of_nonneg_left hnorm hsa,
    mul_le_mul_of_nonneg_left hdist hsa]

/-- A sufficiently short curve starting in the quarter ball stays in the unit ball. -/
theorem short_curve_stays_ball (g : MetricField n) {Ω : Set (E n)} {a : ℝ} (ha : 0 < a)
    (hg : ∀ i j, ContinuousOn (fun x => g x i j) Ω)
    (hell : ∀ x ∈ Metric.ball (0 : E n) 1, ∀ v : E n, a * ‖v‖ ^ 2 ≤ gIn g x v v)
    {x y : E n} (hx : ‖x‖ ≤ 1 / 4) {c : ℝ → E n} (hc : c ∈ Adm Ω x y)
    (hlen : ENNReal.ofReal (curveLen g c) < ENNReal.ofReal (Real.sqrt a / 4)) :
    c ∈ Adm (Metric.ball 0 1) x y := by
  refine ⟨hc.1, hc.2.1, hc.2.2.1, ?_⟩
  intro t ht
  by_contra hout
  have hbound := exit_ball_length g ha hg hell hx hc ht hout
  exact (not_le_of_gt hlen) (ENNReal.ofReal_le_ofReal hbound)

/-- Localization in the unit ball under ellipticity and a short local competitor. -/
theorem cedist_ball_eq (g : MetricField n) {Ω : Set (E n)} {a : ℝ} (ha : 0 < a)
    (hsub : Metric.ball (0 : E n) 1 ⊆ Ω)
    (hg : ∀ i j, ContinuousOn (fun x => g x i j) Ω)
    (hell : ∀ x ∈ Metric.ball (0 : E n) 1, ∀ v : E n, a * ‖v‖ ^ 2 ≤ gIn g x v v)
    {x y : E n} (hx : ‖x‖ ≤ 1 / 4)
    (hsmall : cedist g (Metric.ball 0 1) x y < ENNReal.ofReal (Real.sqrt a / 4)) :
    cedist g Ω x y = cedist g (Metric.ball 0 1) x y :=
  cedist_local_eq g hsub x y _ hsmall fun _ hc hl => short_curve_stays_ball g ha hg hell hx hc hl

/-- The localized affine distance bridge, with the first-exit condition discharged by ellipticity. -/
theorem scaled_cdist_ball (h : MetricField n) (y : E n) {a b ell : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hellpos : 0 < ell) (Ω : Set (E n)) (x : E n)
    (hsub : Metric.ball (0 : E n) 1 ⊆ {ξ | y + b⁻¹ • ξ ∈ Ω})
    (hg : ∀ i j, ContinuousOn (fun ξ => scaledMetric h y a b ξ i j)
      {ξ | y + b⁻¹ • ξ ∈ Ω})
    (hell : ∀ ξ ∈ Metric.ball (0 : E n) 1, ∀ v : E n,
      ell * ‖v‖ ^ 2 ≤ gIn (scaledMetric h y a b) ξ v v)
    (hx : ‖b • (x - y)‖ ≤ 1 / 4)
    (hsmall : cedist (scaledMetric h y a b) (Metric.ball 0 1) (b • (x - y)) 0 <
      ENNReal.ofReal (Real.sqrt ell / 4)) :
    cdist (scaledMetric h y a b) (Metric.ball 0 1) (b • (x - y)) 0 =
      (a * b) * cdist h Ω x y := by
  apply scaled_cdist_local h y ha hb Ω x (Metric.ball 0 1) hsub _ hsmall
  intro c hc hl
  exact short_curve_stays_ball _ hellpos hg hell hx hc hl

end LocalCalderon.Thm21.Geom.D4Local
