module

public import Proof.LocalCalderon.CollarBGUSmoothFlow
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.BG
open LocalCalderon.Thm21 Set Metric Filter
open scoped ContDiff Topology
variable {n : ℕ}

/-- Positive definiteness from a positive coordinate ellipticity constant. -/
theorem metric_posDef_of_elliptic (k : MetricField n) (x : E n) (a : ℝ) (ha : 0 < a)
    (hs : (k x).IsSymm) (he : ∀ v : E n, a * ‖v‖ ^ 2 ≤ gIn k x v v) :
    (k x).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr hs, ?_⟩
  intro v hv
  let w : E n := WithLp.toLp 2 v
  have hw : w ≠ 0 := fun h => hv (by simpa [w] using congrArg (WithLp.ofLp (p := 2)) h)
  have h : gIn k x w w = star v ⬝ᵥ ((k x).mulVec v) := by
    simp only [gIn, gInner, dotProduct, Matrix.mulVec, Finset.mul_sum, star_trivial, w]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [← h]
  exact (mul_pos ha (sq_pos_of_pos (norm_pos_iff.mpr hw))).trans_le (he w)

/-- The coordinate quadratic form of the identity is the Euclidean norm squared. -/
theorem gIn_identity (x v : E n) :
    gIn (fun _ => 1) x v v = ‖v‖ ^ 2 := by
  classical
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [gIn, gInner, Matrix.one_apply, ite_mul, pow_two]

/-- Extend a smooth positive-definite metric on the unit ball by blending
with the identity outside the smaller ball. -/
theorem metric_extension (k : MetricField n) (a : ℝ) (ha : 0 < a)
    (hs : ∀ i j, ContDiffOn ℝ ∞ (fun x => k x i j) (ball 0 1))
    (hp : ∀ x ∈ ball (0 : E n) 1, (k x).PosDef)
    (he : ∀ x ∈ ball (0 : E n) 1, ∀ v : E n, a * ‖v‖ ^ 2 ≤ gIn k x v v) :
    ∃ G : GMetric n, EqOn G.g k (ball 0 (5 / 8)) ∧
      ∀ x ∈ ball (0 : E n) 1, ∀ v : E n, gIn G.g x v v ≤ gIn k x v v := by
  classical
  let b : ContDiffBump (0 : E n) := ⟨5 / 8, 3 / 4, by norm_num, by norm_num⟩
  let A : Matrix (Fin n) (Fin n) ℝ := a • 1
  have hA : A.PosDef := (Matrix.PosDef.one : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef).smul ha
  let g : MetricField n := fun x => b x • k x + (1 - b x) • A
  have hzero {x : E n} (hx : x ∉ closedBall (0 : E n) (3 / 4)) : g x = A := by
    have hb : b x = 0 := b.zero_of_le_dist (le_of_lt (lt_of_not_ge hx))
    simp [g, hb]
  have hg : ∀ i j, ContDiff ℝ ∞ (fun x => g x i j) := by
    intro i j
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ closedBall (0 : E n) (3 / 4)
    · have hx' : ball (0 : E n) 1 ∈ 𝓝 x := isOpen_ball.mem_nhds (closedBall_subset_ball (by norm_num) hx)
      have hbi : ContDiffAt ℝ ∞ (fun y : E n => b y) x := b.contDiff.contDiffAt
      exact (hbi.mul ((hs i j).contDiffAt hx')).add
        ((contDiffAt_const.sub hbi).mul
          (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : E n => A i j) x))
    · apply (contDiffAt_const : ContDiffAt ℝ ∞
        (fun _ : E n => A i j) x).congr_of_eventuallyEq
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
      rw [hzero hy]
  have hpos (x : E n) : (g x).PosDef := by
    by_cases hx : x ∈ closedBall (0 : E n) (3 / 4)
    · have hk := hp x (closedBall_subset_ball (by norm_num) hx)
      by_cases hb : b x = 0
      · simpa [g, hb] using hA
      apply (hk.smul (lt_of_le_of_ne b.nonneg (Ne.symm hb))).add_posSemidef
      exact hA.posSemidef.smul (sub_nonneg.mpr b.le_one)
    · rw [hzero hx]
      exact hA
  refine ⟨⟨g, hg, fun x => Matrix.isHermitian_iff_isSymm.mp (hpos x).isHermitian, hpos⟩, ?_, ?_⟩
  · intro x hx
    have hb : b x = 1 := b.one_of_mem_closedBall (ball_subset_closedBall hx)
    simp [g, hb]
  · intro x hx v
    change gIn g x v v ≤ gIn k x v v
    have hsum : gIn g x v v =
        b x * gIn k x v v + (1 - b x) * (a * ‖v‖ ^ 2) := by
      rw [← gIn_identity x v]
      unfold gIn gInner
      simp only [g, A, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul,
        Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;>
        apply Finset.sum_congr rfl <;> intro j hj <;> ring
    rw [hsum]
    calc
      _ ≤ b x * gIn k x v v + (1 - b x) * gIn k x v v := by
        gcongr
        · exact sub_nonneg.mpr b.le_one
        · exact he x hx v
      _ = _ := by ring

/-- Christoffel symbols depend only on the germ of the metric. -/
theorem christoffel_eq_of_eventuallyEq {k g : MetricField n} {x : E n}
    (h : k =ᶠ[𝓝 x] g) (i j l : Fin n) :
    christoffel k x i j l = christoffel g x i j l := by
  have hd (a b c : Fin n) :
      d1 (fun y => k y a b) c x = d1 (fun y => g y a b) c x := by
    have he : (fun y => k y a b) =ᶠ[𝓝 x] fun y => g y a b :=
      h.mono fun y hy => congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M a b) hy
    exact congrArg (fun L : E n →L[ℝ] ℝ => L (axis c)) he.fderiv_eq
  simp only [christoffel, h.self_of_nhds, hd]

end LocalCalderon.Thm21.Geom.BG
