module

public import Proof.LocalCalderon.CollarD5LogRay
import Proof.LocalCalderon.CollarD4Line
import Mathlib

/-! Unit normalization of the initial velocity of a reference ray. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set LocalCalderon.Thm21 D4X D4Local D1 Idx Construct
open scoped ContDiff ENNReal
variable {n : ℕ}

/-- The normal chart's radial curves have actual initial speed one
when the chart direction has metric length one. -/
theorem ray_initial_unit_speed {K : ℕ → ℝ} {C : Collar n} (hC : C.Bounded K)
    {y u : E n} (hy : y ∈ C.Y) (hu : gIn C.g y u u = 1) :
    gNorm C.g y (deriv (ray C y u) 0) = 1 := by
  have hyΩ := C.Ωc_sub ((C.Y_def ▸ hy) : _ ∧ _ ∧ _).1
  have hK := cc_K0_pos C hC hyΩ
  obtain ⟨l, hl, δ, hδ, r, hr, Λ, hΛ, hShoot⟩ := uniform_collar_shooting (n := n) K hK
  obtain ⟨hball, γ, hγ, hpd, hks, hell, hG⟩ := hShoot C hC y hy
  let k := coreK C.core y l
  let b := l⁻¹
  let A := b * (2 * Real.sqrt (ccΛ K))
  let ε := min (1 / 4) (min (δ / 4) (min r (Real.sqrt Λ⁻¹ / (4 * Real.sqrt Λ))))
  have hΛk := cc_Λ_pos C hC hyΩ
  have hb : 0 < b := inv_pos.mpr hl
  have hA : 0 < A := by dsimp [A]; positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  let τ := min C.R (ε / (2 * A))
  have hτ : 0 < τ := lt_min C.R_pos (by positivity)
  have hτR : τ < 2 * C.R := (min_le_left ..).trans_lt (by linarith [C.R_pos])
  have hτA : A * τ < ε := by
    calc
      _ ≤ A * (ε / (2 * A)) := mul_le_mul_of_nonneg_left (min_le_right ..) hA.le
      _ = ε / 2 := by field_simp [hA.ne']
      _ < _ := by linarith
  have hsmall : b * (2 * Real.sqrt (ccΛ K) * τ) < min (1 / 4) (min (δ / 4) r) := by
    rw [← mul_assoc]
    exact hτA.trans_le (min_le_min_left _ (min_le_min_left _ (min_le_left ..)))
  let x := ray C y u τ
  let ξ := aff y b x
  have hx : ‖ξ‖ ≤ A * τ := by
    change ‖b • (ray C y u τ - y)‖ ≤ A * τ
    rw [norm_smul, Real.norm_of_nonneg hb.le]
    exact (mul_le_mul_of_nonneg_left (ray_dist_le C hC hy hu hτ hτR) hb.le).trans_eq
      (by dsimp [A]; ring)
  have hx₁ : ‖ξ‖ < 1 := hx.trans_lt (hτA.trans_le (min_le_left ..)) |>.trans (by norm_num)
  have hxᵣ : ‖ξ‖ < r :=
    (hx.trans_lt hτA).trans_le ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
  obtain ⟨W, _, hW⟩ := chart_shooting_log hγ hG
  have hq : ((0 : E n), ξ) ∈ chartEndpointDomain n r := by
    refine ⟨by norm_num, ?_⟩
    simpa only [dist_zero_right] using hxᵣ
  have hlog := short_ray_chart_log hC hl hδ (o := y) hy hu (by simp [aff_self])
    hτ hτR hsmall hG hks hpd (fun q hq => (hW q hq).2.2.2.2.2)
  have hlog' : δ • W (0, ξ) = (b * τ) • deriv (ray C y u) 0 := by
    simpa only [aff_self] using hlog
  let Ωk := {z : E n | y + l • z ∈ C.Ω}
  have hsub : Metric.ball (0 : E n) 1 ⊆ Ωk := by
    intro z hz
    apply C.Ωc_sub
    apply hball
    rw [_root_.Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hl.le]
    have hz' : ‖z‖ < 1 := by simpa only [_root_.Metric.mem_ball, dist_zero_right] using hz
    simpa only [mul_one] using mul_lt_mul_of_pos_left hz' hl
  have hkc (i j : Fin n) : ContinuousOn (fun z => k z i j) Ωk :=
    (BG.g_entries_continuousOn C i j).comp (by fun_prop) (fun _ hz => hz)
  have hbnd : Real.sqrt Λ * ‖ξ‖ < Real.sqrt Λ⁻¹ / 4 := by
    have H := (hx.trans_lt hτA).trans_le
      ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))
    have HH := (lt_div_iff₀ (show 0 < 4 * Real.sqrt Λ by positivity)).1 H
    linarith only [HH, show ‖ξ‖ * (4 * Real.sqrt Λ) = 4 * (Real.sqrt Λ * ‖ξ‖) by ring]
  have hshort : cedist k (Metric.ball 0 1) 0 ξ < ENNReal.ofReal (Real.sqrt Λ⁻¹ / 4) := by
    rw [cedist_comm']
    exact (cedist_ball_le k hΛ.le (fun i j => (hks i j).continuousOn)
      (fun z hz v => (hell v z hz).2) hx₁).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hbnd)
  have hloc := cedist_ball_eq k (inv_pos.mpr hΛ) hsub hkc
    (fun z hz v => (hell v z hz).1) (by norm_num : ‖(0 : E n)‖ ≤ 1 / 4) hshort
  have hscale := scaled_cedist C.g y one_pos hb C.Ω y x
  have hk_eq : k = scaledMetric C.g y 1 b := coreK_eq_scaled C.core y (l := l)
  rw [← hk_eq, sub_self, smul_zero, one_mul, inv_inv] at hscale
  change cedist k Ωk 0 ξ = ENNReal.ofReal b * cedist C.g C.Ω y x at hscale
  rw [ray_cedist C hy hu hτ.le hτR, ← ENNReal.ofReal_mul hb.le, hloc] at hscale
  have hd : cdist k (Metric.ball 0 1) 0 ξ = b * τ := by
    rw [cdist, hscale, ENNReal.toReal_ofReal (by positivity)]
  have hn := (hW (0, ξ) hq).2.2.2.1
  rw [hlog', hd] at hn
  unfold gNorm at hn ⊢
  rw [gIn_smul_vectors] at hn
  have he : gIn k 0 (deriv (ray C y u) 0) (deriv (ray C y u) 0) =
      gIn C.g y (deriv (ray C y u) 0) (deriv (ray C y u) 0) := by
    have hkeq : k 0 = C.g y := by simp [k, coreK, Collar.core, Core.g, Collar.g, Collar.gam]
    simp only [gIn, gInner, hkeq]
  rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hb.le hτ.le)] at hn
  exact (mul_left_cancel₀ (mul_pos hb hτ).ne' (hn.trans (mul_one _).symm))

/-- The derivative of the fiberwise normal chart at zero is the physical
initial-velocity map. -/
theorem ray_deriv_zero (C : Collar n) {y u : E n} (hy : y ∈ C.Y) :
    deriv (ray C y u) 0 = fderiv ℝ (C.ex y) 0 u := by
  have hR : 0 < 2 * C.R := by linarith [C.R_pos]
  have hO : IsOpen {v : E n | gIn C.g y v v < (2 * C.R) ^ 2} :=
    isOpen_lt (continuous_gIn_self _ _) continuous_const
  have h0 : (0 : E n) ∈ {v : E n | gIn C.g y v v < (2 * C.R) ^ 2} := by
    change gIn C.g y 0 0 < (2 * C.R) ^ 2
    simpa [gIn, gInner] using pow_pos hR 2
  have h := ((normal_of C hy).1.contDiffAt (hO.mem_nhds h0)).differentiableAt (by simp)
  have hdir : HasDerivAt (fun t : ℝ => t • u) u 0 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const u
  have h' : HasFDerivAt (C.ex y) (fderiv ℝ (C.ex y) 0) ((0 : ℝ) • u) := by
    simpa only [zero_smul] using h.hasFDerivAt
  exact (h'.comp_hasDerivAt 0 hdir).deriv

/-- The chart relabeling is an isometry for the metric at the ray center. -/
theorem normal_velocity_norm {K : ℕ → ℝ} {C : Collar n} (hC : C.Bounded K)
    {y : E n} (hy : y ∈ C.Y) (v : E n) :
    gNorm C.g y (fderiv ℝ (C.ex y) 0 v) = gNorm C.g y v := by
  by_cases hv : v = 0
  · simp [hv]
  have hyΩ := C.Ωc_sub ((C.Y_def ▸ hy) : _ ∧ _ ∧ _).1
  have hpd := cc_gam_posDef C 0 hyΩ
  have hsq : 0 < gIn C.g y v v := by
    change 0 < gInner (C.gam 0) y v.ofLp v.ofLp
    rw [PG.gInner_eq]
    exact hpd.dotProduct_mulVec_pos (fun h => hv (WithLp.ofLp_injective 2 h))
  let r := gNorm C.g y v
  have hr : 0 < r := Real.sqrt_pos.mpr hsq
  have hrr : r ^ 2 = gIn C.g y v v := Real.sq_sqrt hsq.le
  let u := r⁻¹ • v
  have hu : gIn C.g y u u = 1 := by
    change gIn C.g y (r⁻¹ • v) (r⁻¹ • v) = 1
    rw [gIn_smul_vectors, ← hrr, ← mul_pow, inv_mul_cancel₀ hr.ne', one_pow]
  have hv' : v = r • u := by rw [show u = r⁻¹ • v from rfl, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hu' := ray_initial_unit_speed hC hy hu
  rw [ray_deriv_zero C hy] at hu'
  change gNorm C.g y (fderiv ℝ (C.ex y) 0 v) = r
  conv_lhs => rw [hv']
  rw [map_smul, gNorm, gIn_smul_vectors, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr.le]
  rw [← gNorm, hu', mul_one]

theorem normal_velocity_bijective {K : ℕ → ℝ} {C : Collar n} (hC : C.Bounded K)
    {y : E n} (hy : y ∈ C.Y) : Function.Bijective (fderiv ℝ (C.ex y) 0) := by
  let L := fderiv ℝ (C.ex y) 0
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv'
    have hpd := cc_gam_posDef C 0 (C.Ωc_sub ((C.Y_def ▸ hy) : _ ∧ _ ∧ _).1)
    have hsq : 0 < gIn C.g y v v := by
      change 0 < gInner (C.gam 0) y v.ofLp v.ofLp
      rw [PG.gInner_eq]
      exact hpd.dotProduct_mulVec_pos (fun h => hv' (WithLp.ofLp_injective 2 h))
    have hN := normal_velocity_norm hC hy v
    change gNorm C.g y (L v) = gNorm C.g y v at hN
    rw [hv] at hN
    simp only [gNorm, gIn, gInner, WithLp.ofLp_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
      Real.sqrt_zero] at hN
    exact (Real.sqrt_pos.mpr hsq).ne' hN.symm
  refine ⟨hinj, ?_⟩
  exact (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp hinj

end LocalCalderon.Thm21.Geom
