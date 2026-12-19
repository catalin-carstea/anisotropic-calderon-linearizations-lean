module

public import Proof.LocalCalderon.CollarD5Shoot
import TauCeti.Analysis.Calculus.InverseFunctionTheorem.Parametric
import Mathlib

/-! Parameterized initial velocity for short geodesics in a shooting chart. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set LocalCalderon.Thm21 Idx
open scoped ContDiff
variable {n : ℕ}

def chartEndpointDomain (n : ℕ) (r : ℝ) : Set (E n × E n) :=
  {q | ‖q.1‖ < 1 / 4 ∧ dist q.2 q.1 < r}

theorem chartEndpointDomain_open (n : ℕ) (r : ℝ) : IsOpen (chartEndpointDomain n r) :=
  (isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const)

/-- The minimizing shooting parameter for a short pair is jointly smooth in
its two endpoints, with the norm estimate from the shooting theorem. -/
theorem chart_shooting_log {δ r : ℝ} {k : MetricField n} {γ : (E n × E n) × ℝ → E n}
    (hγ : ContDiff ℝ ∞ γ) (H : ShootClauses δ r k γ) :
    ∃ W : E n × E n → E n, ContDiffOn ℝ ∞ W (chartEndpointDomain n r) ∧
      ∀ q ∈ chartEndpointDomain n r,
        W q ∈ Metric.ball 0 (1 / 4) ∧ γ ((q.1, W q), 1) = q.2 ∧
        curveLen k (fun t => γ ((q.1, W q), t)) = cdist k (Metric.ball 0 1) q.1 q.2 ∧
        gNorm k q.1 (δ • W q) = cdist k (Metric.ball 0 1) q.1 q.2 ∧
        ‖δ • W q‖ ≤ 2 * ‖q.2 - q.1‖ ∧
        ∀ w ∈ Metric.ball 0 (1 / 4), γ ((q.1, w), 1) = q.2 → W q = w := by
  let D := Metric.ball (0 : E n) (1 / 4) ×ˢ Metric.ball (0 : E n) (1 / 4)
  let g : E n × E n → E n := fun z => γ (z, 1)
  have hg : ContDiff ℝ ∞ g := hγ.comp (contDiff_id.prodMk contDiff_const)
  have hinj : ∀ p, InjOn (fun x => g (p, x)) (Prod.mk p ⁻¹' D) := by
    intro p a ha b hb hab
    change (p, a) ∈ D at ha
    change (p, b) ∈ D at hb
    exact (H p (show ‖p‖ ≤ 1 / 4 by exact (show ‖p‖ < 1 / 4 by simpa only [_root_.Metric.mem_ball, dist_zero_right] using ha.1).le)).2.2.1 ha.2 hb.2 hab
  let W : E n × E n → E n := fun q =>
    Function.invFunOn (fun x => g (q.1, x)) (Prod.mk q.1 ⁻¹' D) q.2
  have hW := ContDiffOn.parametric_invFunOn_of_injective_fderiv (g := g) (S := D)
    hg.contDiffOn (Metric.isOpen_ball.prod Metric.isOpen_ball) (by simp) hinj
    (fun q hq => by
      rw [injective_iff_map_eq_zero]
      exact (H q.1 (show ‖q.1‖ ≤ 1 / 4 by exact (show ‖q.1‖ < 1 / 4 by simpa only [_root_.Metric.mem_ball, dist_zero_right] using hq.1).le)).2.1 q.2 hq.2) rfl
  have hpre (q : E n × E n) (hq : q ∈ chartEndpointDomain n r) :=
    (H q.1 hq.1.le).2.2.2 q.2 hq.2
  have hsub : chartEndpointDomain n r ⊆ (fun q => (q.1, g q)) '' D := by
    intro q hq
    obtain ⟨w, hw, he, _, _, _⟩ := hpre q hq
    exact ⟨(q.1,w), ⟨(by simpa only [_root_.Metric.mem_ball, dist_zero_right] using hq.1), hw⟩, Prod.ext rfl he⟩
  have huniq (q : E n × E n) (hq : q ∈ chartEndpointDomain n r)
      (w : E n) (hw : w ∈ Metric.ball 0 (1 / 4)) (he : g (q.1,w) = q.2) : W q = w := by
    have hwD : w ∈ Prod.mk q.1 ⁻¹' D := ⟨(by simpa only [_root_.Metric.mem_ball, dist_zero_right] using hq.1), hw⟩
    change Function.invFunOn (fun x => g (q.1, x)) (Prod.mk q.1 ⁻¹' D) q.2 = w
    rw [← he]
    exact (hinj q.1).leftInvOn_invFunOn hwD
  refine ⟨W, hW.mono hsub, fun q hq => ?_⟩
  obtain ⟨w, hw, he, hlen, hnorm, hb⟩ := hpre q hq
  exact ⟨huniq q hq w hw he ▸ hw, huniq q hq w hw he ▸ he, huniq q hq w hw he ▸ hlen,
    huniq q hq w hw he ▸ hnorm.symm, huniq q hq w hw he ▸ hb, fun w' hw' he' => huniq q hq w' hw' he'⟩

/-- A short geodesic that starts with a velocity in the shooting domain is
the same curve as the one selected by the chart logarithm. -/
theorem chart_log_along_geodesic {δ r : ℝ} (hδ : 0 < δ) {k : MetricField n}
    (hk : ∀ i j, ContDiffOn ℝ ∞ (fun x => k x i j) (Metric.ball 0 1))
    (hpd : ∀ x ∈ Metric.ball 0 1, (k x).PosDef)
    {γ : (E n × E n) × ℝ → E n} (H : ShootClauses δ r k γ)
    {c : ℝ → E n} (hc : IsGeod k c)
    (hball : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ Metric.closedBall 0 (3 / 4))
    (hinit : ‖c 0‖ < 1 / 4)
    (hv : ‖deriv c 0‖ < δ / 4)
    {W : E n × E n → E n}
    (hW : ∀ w ∈ Metric.ball 0 (1 / 4), γ ((c 0, w), 1) = c 1 → W (c 0, c 1) = w) :
    δ • W (c 0, c 1) = deriv c 0 ∧
      EqOn c (fun t => γ ((c 0, W (c 0, c 1)), t)) (Icc 0 1) := by
  let w := δ⁻¹ • deriv c 0
  have hw : w ∈ Metric.ball 0 (1 / 4) := by
    rw [_root_.Metric.mem_ball, dist_zero_right]
    change ‖δ⁻¹ • deriv c 0‖ < 1 / 4
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le), inv_mul_lt_iff₀ hδ]
    linarith only [hv]
  have hvel : δ • w = deriv c 0 := by
    simp only [w, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
  obtain ⟨hg, h0, hd⟩ := (H (c 0) hinit.le).1 w hw
  let q := fun t => γ ((c 0, w), t)
  have hq (t : ℝ) (ht : t ∈ Icc 0 1) : ContDiffAt ℝ 2 q t ∧
      deriv (deriv q) t + chr k (q t) (deriv q t) (deriv q t) = 0 ∧
      q t ∈ Metric.closedBall 0 (3 / 4) := by
    have HH := hg t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨HH.1, HH.2.1, _root_.Metric.ball_subset_closedBall (_root_.Metric.ball_subset_ball (by norm_num) HH.2.2)⟩
  have he : EqOn c q (Icc 0 1) := geod_unique k hk
    (fun x hx => (hpd x hx).det_pos.ne') (fun t ht => ⟨(hc t ht).1, (hc t ht).2, hball t ht⟩)
    hq h0.symm (hd.deriv.trans hvel).symm
  have hw' := hW w hw (he ⟨zero_le_one, le_rfl⟩).symm
  rw [hw']
  exact ⟨hvel, he⟩

end LocalCalderon.Thm21.Geom
