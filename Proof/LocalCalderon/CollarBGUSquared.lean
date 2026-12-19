module

public import Proof.LocalCalderon.CollarBGUDistance
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.BG
open LocalCalderon.Thm21 Set Metric Filter
open scoped ContDiff Topology
variable {n : ℕ}

/-- Squaring the distance removes the diagonal singularity in the shooting chart. -/
theorem squared_distance_contDiffOn (k : MetricField n) {r : ℝ}
    (hs : ∀ i j, ContDiffOn ℝ ∞ (fun x => k x i j) (ball 0 1))
    (he : ∀ x ∈ ball (0 : E n) 1, ∀ v : E n, 0 ≤ gIn k x v v)
    (V : E n × E n → E n) (hV : ContDiffOn ℝ ∞ V (shortPairs n r))
    (hd : ∀ q ∈ shortPairs n r, cdist k (ball 0 1) q.1 q.2 = gNorm k q.1 (V q)) :
    ContDiffOn ℝ ∞ (fun q : E n × E n => cdist k (ball 0 1) q.1 q.2 ^ 2)
      (shortPairs n r) := by
  have hx : MapsTo Prod.fst (shortPairs n r) (ball (0 : E n) 1) := fun q hq =>
    ball_subset_ball (by norm_num) hq.1
  have hqk (i j : Fin n) :
      ContDiffOn ℝ ∞ (fun q : E n × E n => k q.1 i j) (shortPairs n r) :=
    (hs i j).comp contDiff_fst.contDiffOn hx
  have hv (i : Fin n) :
      ContDiffOn ℝ ∞ (fun q => V q i) (shortPairs n r) :=
    (EuclideanSpace.proj i : E n →L[ℝ] ℝ).contDiff.comp_contDiffOn hV
  have hq : ContDiffOn ℝ ∞ (fun q => gIn k q.1 (V q) (V q)) (shortPairs n r) := by
    unfold gIn gInner
    exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      ((hqk i j).mul (hv i)).mul (hv j)
  refine hq.congr fun p hp => ?_
  rw [hd p hp, gNorm, Real.sq_sqrt (he p.1 (hx hp) (V p))]

/-- The distance is smooth in both endpoints away from the diagonal. -/
theorem distance_contDiffAt_of_coordinates (k : MetricField n) {r : ℝ}
    (hs : ∀ i j, ContDiffOn ℝ ∞ (fun x => k x i j) (ball 0 1))
    (a : ℝ) (ha : 0 < a)
    (he : ∀ x ∈ ball (0 : E n) 1, ∀ v : E n, a * ‖v‖ ^ 2 ≤ gIn k x v v)
    (V : E n × E n → E n) (hV : ContDiffOn ℝ ∞ V (shortPairs n r))
    (hd : ∀ q ∈ shortPairs n r, cdist k (ball 0 1) q.1 q.2 = gNorm k q.1 (V q))
    {p : E n × E n} (hp : p ∈ shortPairs n r) (hv : V p ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : E n × E n => cdist k (ball 0 1) q.1 q.2) p := by
  let D : E n × E n → ℝ := fun q => cdist k (ball 0 1) q.1 q.2
  have hsq := squared_distance_contDiffOn k hs
    (fun x hx v => (mul_nonneg ha.le (sq_nonneg ‖v‖)).trans (he x hx v)) V hV hd
  have hpos : 0 < D p := by
    change 0 < cdist k (ball 0 1) p.1 p.2
    rw [hd p hp, gNorm]
    exact Real.sqrt_pos.mpr ((mul_pos ha (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le
      (he p.1 (ball_subset_ball (by norm_num) hp.1) (V p)))
  have hroot := (hsq.contDiffAt ((isOpen_shortPairs n r).mem_nhds hp)).sqrt
    (sq_pos_of_pos hpos).ne'
  have hfun : (fun q => Real.sqrt (D q ^ 2)) = D := by
    funext q
    exact Real.sqrt_sq ENNReal.toReal_nonneg
  change ContDiffAt ℝ ∞ D p
  rw [← hfun]
  exact hroot

end LocalCalderon.Thm21.Geom.BG
