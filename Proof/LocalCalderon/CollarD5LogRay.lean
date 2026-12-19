module

public import Proof.LocalCalderon.CollarD5Log
import Mathlib

/-! Reference rays are straight lines in the short geodesic logarithm. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set LocalCalderon.Thm21 D4X D1 Idx Construct
open scoped ContDiff
variable {n : ℕ}

/-- The chart velocity of a reference ray is its actual initial velocity
multiplied by the distance parameter and by the spatial chart scale. -/
theorem short_ray_chart_log {C : Collar n} {K : ℕ → ℝ} (hC : C.Bounded K)
    {l δ r : ℝ} (hl : 0 < l) (hδ : 0 < δ) {o y u : E n} (hy : y ∈ C.Y)
    (hu : gIn C.g y u u = 1) (hbase : ‖aff o l⁻¹ y‖ < 1 / 4)
    {τ : ℝ} (hτ : 0 < τ) (hτR : τ < 2 * C.R)
    (hτsmall : l⁻¹ * (2 * Real.sqrt (ccΛ K) * τ) < min (1 / 4) (min (δ / 4) r))
    {γ : (E n × E n) × ℝ → E n} (H : ShootClauses δ r (coreK C.core o l) γ)
    (hks : ∀ i j, ContDiffOn ℝ ∞ (fun x => coreK C.core o l x i j) (Metric.ball 0 1))
    (hpd : ∀ x ∈ Metric.ball 0 1, (coreK C.core o l x).PosDef)
    {W : E n × E n → E n}
    (hW : ∀ q ∈ chartEndpointDomain n r,
      ∀ w ∈ Metric.ball 0 (1 / 4), γ ((q.1, w), 1) = q.2 → W q = w) :
    δ • W (aff o l⁻¹ y, aff o l⁻¹ (ray C y u τ)) = (l⁻¹ * τ) • deriv (ray C y u) 0 := by
  let b := l⁻¹
  let a := ray C y u
  let g := fun t => a (τ * t)
  let c := fun t => aff o b (g t)
  let k := coreK C.core o l
  have hb : 0 < b := inv_pos.mpr hl
  have g0 : g 0 = y := by simp [g, a, ray_zero C hy]
  have g1 : g 1 = a τ := by simp [g]
  have c0 : c 0 = aff o b y := by rw [show c 0 = aff o b (g 0) from rfl,g0]
  have c1 : c 1 = aff o b (a τ) := by rw [show c 1 = aff o b (g 1) from rfl,g1]
  have hg (t : ℝ) : g t = C.ex y (t • τ • u) := by
    simp only [g, a, ray, smul_smul]
    rw [mul_comm]
  have hgeo : IsGeod C.g g := by
    have hR : |τ| < 2 * C.R := by rwa [abs_of_pos hτ]
    have H := (normal_of C hy).2.2.2.1 (τ • u) (ray_mem C hu hR)
    have he : g = fun t => C.ex y (t • τ • u) := funext hg
    rw [he]
    exact H.1
  have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖g t - y‖ ≤ 2 * Real.sqrt (ccΛ K) * τ := by
    rcases eq_or_lt_of_le ht.1 with hzero | hpos
    · rw [← hzero, g0, sub_self, norm_zero]
      positivity
    · exact (ray_dist_le C hC hy hu (mul_pos hτ hpos)
        ((mul_le_of_le_one_right hτ.le ht.2).trans_lt hτR)).trans
        (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hτ.le ht.2) (by positivity))
  have hsmall (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖c t - aff o b y‖ ≤ b * (2 * Real.sqrt (ccΛ K) * τ) := by
    have he : c t - aff o b y = b • (g t - y) := by
      simp only [c, aff, ← smul_sub]
      congr 1
      abel
    rw [he, norm_smul, Real.norm_of_nonneg hb.le]
    exact mul_le_mul_of_nonneg_left (hbound t ht) hb.le
  have hball (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : c t ∈ Metric.closedBall 0 (3 / 4) := by
    rw [_root_.Metric.mem_closedBall, dist_zero_right]
    have he : ‖c t‖ ≤ ‖c t - aff o b y‖ + ‖aff o b y‖ := by
      simpa only [sub_add_cancel] using norm_add_le (c t - aff o b y) (aff o b y)
    have hq := hτsmall.trans_le (min_le_left _ _)
    linarith only [he, hsmall t ht, hbase, hq]
  have hrescale : IsRescale C.g k o 1 b := isRescale_coreK C.core o hl.ne'
  have hcgeo : IsGeod k c := by
    intro t ht
    have hC₂ : ContDiffAt ℝ 2 c t := ((hgeo t ht).1.sub contDiffAt_const).const_smul b
    have hIn : c t ∈ Metric.ball 0 1 := _root_.Metric.closedBall_subset_ball (by norm_num) (hball t ht)
    have hk (i j : Fin n) : DifferentiableAt ℝ (fun z => k z i j) (c t) :=
      ((hks i j).contDiffAt (_root_.Metric.isOpen_ball.mem_nhds hIn)).differentiableAt (by simp)
    refine ⟨hC₂, ?_⟩
    have hh := geod_rescale_eq one_ne_zero hb.ne' hrescale g t hk
    change deriv (deriv c) t + chr k (c t) (deriv c t) (deriv c t) = _ at hh
    rw [(hgeo t ht).2, smul_zero] at hh
    exact hh
  have hvel : deriv c 0 = (b * τ) • deriv a 0 := by
    have hcd : DifferentiableAt ℝ g 0 := (hgeo 0 ⟨le_rfl, zero_le_one⟩).1.differentiableAt (by simp)
    have hd : deriv c 0 = b • deriv g 0 := (hcd.hasDerivAt.sub_const o).const_smul b |>.deriv
    rw [hd, show deriv g 0 = τ • deriv a 0 by simp [g, deriv_comp_mul_left], smul_smul]
  have hvelSmall : ‖deriv c 0‖ < δ / 4 := by
    rw [hvel, norm_smul, Real.norm_of_nonneg (mul_nonneg hb.le hτ.le)]
    calc
      _ ≤ (b * τ) * (2 * Real.sqrt (ccΛ K)) :=
        mul_le_mul_of_nonneg_left (ray_deriv0_le C hC hy hu) (by positivity)
      _ = b * (2 * Real.sqrt (ccΛ K) * τ) := by ring
      _ < _ := hτsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hq : (c 0, c 1) ∈ chartEndpointDomain n r := by
    refine ⟨by simpa only [c0] using hbase, ?_⟩
    change dist (c 1) (c 0) < r
    rw [dist_eq_norm, c0]
    exact (hsmall 1 ⟨zero_le_one, le_rfl⟩).trans_lt
      (hτsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have H' := chart_log_along_geodesic hδ hks hpd H hcgeo hball
    (by simpa only [c0] using hbase) hvelSmall (hW _ hq)
  rw [c0, c1, hvel] at H'
  exact H'.1

end LocalCalderon.Thm21.Geom
