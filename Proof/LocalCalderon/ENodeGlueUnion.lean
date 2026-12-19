module
public import Proof.LocalCalderon.ENodeGlue
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Topology ENNReal
open LocalCalderon.Thm21
variable {n : ℕ}

/-- For positive scale parameters the radii increase with the scale. -/
theorem Collar.enode_r_mono (C : Collar n) (m : ℕ) {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) (y : E n) : C.r m s y ≤ C.r m t y := by
  have ht : 0 < t := lt_of_lt_of_le hs hst
  have hw : wS s (C.t y) ≤ wS t (C.t y) :=
    (RadiusAux.strictMonoOn_wS_delta (C.t y)).monotoneOn hs ht hst
  unfold Collar.r rS
  simp only [ne_of_gt hs, ne_of_gt ht, if_false]
  exact pow_le_pow_left₀ (RadiusAux.wS_pos s (C.t y) hs).le hw _

/-- Decreasing the positive scale enlarges the tube. -/
theorem Collar.enode_tube_antitone (C : Collar n) (m : ℕ) {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) : C.Tube m t ⊆ C.Tube m s := by
  intro p hp
  refine ⟨hp.1, hp.2.1, ?_, hp.2.2.2⟩
  apply lt_of_le_of_lt _ hp.2.2.1
  apply ENNReal.ofReal_le_ofReal
  exact min_le_min_left _ (by gcongr; exact C.enode_r_mono m hs hst p.2)

/-- The full positive-scale tube union is exhausted by the reciprocal sequence. -/
theorem Collar.enode_tube_countable (C : Collar n) (m : ℕ) :
    (⋃ s ∈ Ioc (0 : ℝ) 1, C.Tube m s) = ⋃ j : ℕ, C.Tube m (1 / (j + 1 : ℝ)) := by
  ext p
  constructor
  · intro hp
    obtain ⟨s, hs, hp⟩ := mem_iUnion₂.mp hp
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hs.1
    apply mem_iUnion.mpr
    refine ⟨j, C.enode_tube_antitone m ?_ hj.le hp⟩
    positivity
  · intro hp
    obtain ⟨j, hp⟩ := mem_iUnion.mp hp
    apply mem_iUnion₂.mpr
    refine ⟨1 / (j + 1 : ℝ), ⟨by positivity, ?_⟩, hp⟩
    rw [div_le_one (by positivity : (0 : ℝ) < j + 1)]
    linarith [Nat.cast_nonneg (α := ℝ) j]

/-- The closed sphere regions also enlarge when the scale decreases. -/
theorem Setting.enode_spheres_antitone (S : Setting n) (m : ℕ) {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) : S.spheres m t ⊆ S.spheres m s := by
  intro p hp
  refine ⟨hp.1, ?_, hp.2.2⟩
  apply le_trans _ hp.2.1
  apply ENNReal.ofReal_le_ofReal
  exact min_le_min_left _ (by gcongr; exact S.C.enode_r_mono m hs hst p.2)

end LocalCalderon.Thm21.Geom
