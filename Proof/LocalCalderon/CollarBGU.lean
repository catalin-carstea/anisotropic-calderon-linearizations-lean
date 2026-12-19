module

public import Proof.LocalCalderon.CollarBG
import Proof.LocalCalderon.CollarBGUDistanceJets
import Proof.LocalCalderon.CollarBGUEikonal
import Proof.LocalCalderon.CollarBGUExpansion
import Proof.LocalCalderon.CollarBGUHessian
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.BG
open LocalCalderon.Thm21 Set Metric Filter TauCeti TauCeti.Manifold
open scoped ContDiff Topology ENNReal Manifold

set_option maxHeartbeats 1000000

/-- Proposed BG (bounded geometry), on the unit ball.  Symmetry hypothesis added after the
collar-bg (Terra) counterexample: a non-symmetric `k` with Euclidean quadratic form breaks the
eikonal clause. -/
def BGStatement (n : ℕ) : Prop :=
  ∀ (Λ : ℝ) (B : ℕ → ℝ), 0 < Λ → ∃ ρ > (0 : ℝ), ∃ Cj : ℕ → ℝ, ∀ k : MetricField n,
    (∀ a b, ContDiffOn ℝ ∞ (fun ξ => k ξ a b) (Metric.ball 0 1)) →
    (∀ ξ ∈ Metric.ball (0 : E n) 1, (k ξ).IsSymm) →
    (∀ ξ ∈ Metric.ball (0 : E n) 1, ∀ v : E n, Λ⁻¹ * ‖v‖ ^ 2 ≤ gIn k ξ v v ∧ gIn k ξ v v ≤ Λ * ‖v‖ ^ 2) →
    (∀ j a b, ∀ ξ ∈ Metric.ball (0 : E n) 1, ‖iteratedFDeriv ℝ j (fun ξ => k ξ a b) ξ‖ ≤ B j) →
    ∀ p : P n, p.1 ∈ Metric.ball (0 : E n) ρ → p.2 ∈ Metric.ball (0 : E n) ρ → p.1 ≠ p.2 →
      let dk := fun q : P n => cdist k (Metric.ball 0 1) q.1 q.2
      ContDiffAt ℝ ∞ dk p ∧
      (∀ j, 1 ≤ j → ‖iteratedFDeriv ℝ j dk p‖ ≤ Cj j * dk p ^ (1 - (j : ℤ))) ∧
      |dk p - gNorm k p.2 (p.1 - p.2)| ≤ Cj 0 * ‖p.1 - p.2‖ ^ 2 ∧
      (∃ c : ℝ → E n, IsGeod k c ∧ c 0 = p.2 ∧ c 1 = p.1 ∧
        (∀ t ∈ Icc (0 : ℝ) 1, c t ∈ Metric.ball (0 : E n) (1 / 2)) ∧ curveLen k c = dk p) ∧
      gInner k p.1 (gradVec k (fun ξ => dk (ξ, p.2)) p.1) (gradVec k (fun ξ => dk (ξ, p.2)) p.1) = 1 ∧
      (∀ v : Fin n → ℝ, |covHess k (fun ξ => dk (ξ, p.2) ^ 2 / 2) p.1 v v - gInner k p.1 v v| ≤
        Cj 0 * dk p ^ 2 * gInner k p.1 v v)

theorem bg (n : ℕ) : BGStatement n := by
  intro Λ B hΛ
  obtain ⟨rE, hrE, HE⟩ := uniform_distance_eikonal (n := n) Λ B hΛ
  obtain ⟨rJ, hrJ, J, _, HJ⟩ := uniform_distance_jets (n := n) Λ B hΛ
  obtain ⟨rA, hrA, A, hA, HA⟩ := uniform_distance_frozen_norm (n := n) Λ B hΛ
  obtain ⟨rH, hrH, K, hK, HH⟩ := uniform_distance_hessian (n := n) Λ B hΛ
  obtain ⟨rS, hrS, _, _, HS⟩ := uniform_smooth_distance_coordinates (n := n) Λ B hΛ
  let R := min (1 / 4) (min (rA / 2) (rS / 2))
  let ρ := min R (min rE (min rJ rH))
  have hρ : 0 < ρ := lt_min (lt_min (by norm_num) (lt_min (by positivity) (by positivity)))
    (lt_min hrE (lt_min hrJ hrH))
  have hR : ρ ≤ R := min_le_left _ _
  have hquarter : ρ ≤ 1 / 4 := hR.trans (min_le_left _ _)
  have hRA : ρ ≤ rA / 2 := hR.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hRS : ρ ≤ rS / 2 := hR.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hRE : ρ ≤ rE := (min_le_right _ _).trans (min_le_left _ _)
  have hRJ : ρ ≤ rJ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hRH : ρ ≤ rH := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ρ, hρ, fun j => if j = 0 then max A K else J j, ?_⟩
  intro k hs hm he hb p h1 h2 hne
  obtain ⟨hsmooth, heik⟩ := HE k hs hm he hb p
    (ball_subset_ball hRE h1) (ball_subset_ball hRE h2) hne
  have hnear {r : ℝ} (hr : ρ ≤ r / 2) {x y : E n}
      (hx : x ∈ ball (0 : E n) ρ) (hy : y ∈ ball (0 : E n) ρ) : y ∈ ball x r := by
    have hx' := (mem_ball_zero_iff.mp hx).trans_le hr
    have hy' := (mem_ball_zero_iff.mp hy).trans_le hr
    rw [mem_ball, dist_eq_norm]
    exact (norm_sub_le y x).trans_lt (by linarith)
  obtain ⟨happrox, c, hc, hc0, hc1, hcstay, hclen⟩ := HA k hs hm he hb p.2
    ((mem_ball_zero_iff.mp h2).le.trans hquarter) p.1 (hnear hRA h2 h1)
  obtain ⟨G, V, _, _, _, HD⟩ := HS k hs hm he hb
  have hs12 : (p.1, p.2) ∈ shortPairs n rS := ⟨ball_subset_ball hquarter h1, hnear hRS h1 h2⟩
  have hs21 : (p.2, p.1) ∈ shortPairs n rS := ⟨ball_subset_ball hquarter h2, hnear hRS h2 h1⟩
  have hsym : cdist k (ball 0 1) p.1 p.2 = cdist k (ball 0 1) p.2 p.1 := by
    rw [(HD _ hs12).2.1, (HD _ hs21).2.1]
    exact cdist_global_metric_comm G p.1 p.2
  refine ⟨hsmooth, ?_, ?_, ⟨c, hc, hc0, hc1, hcstay, hclen.trans hsym.symm⟩, heik, ?_⟩
  · intro j hj
    have hj0 : j ≠ 0 := by omega
    simpa only [ite_eq_right hj0] using HJ k hs hm he hb p
      (ball_subset_ball hRJ h1) (ball_subset_ball hRJ h2) hne j hj
  · change |cdist k (ball 0 1) p.1 p.2 - gNorm k p.2 (p.1 - p.2)| ≤
      max A K * ‖p.1 - p.2‖ ^ 2
    rw [hsym]
    exact happrox.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · intro v
    have hpos : 0 ≤ gInner k p.1 v v :=
      (mul_nonneg (inv_nonneg.mpr hΛ.le) (sq_nonneg ‖WithLp.toLp 2 v‖)).trans
        (he p.1 (ball_subset_ball (hquarter.trans (by norm_num)) h1) (WithLp.toLp 2 v)).1
    exact (HH k hs hm he hb p (ball_subset_ball hRH h1) (ball_subset_ball hRH h2) hne v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) hpos)

end LocalCalderon.Thm21.Geom.BG
