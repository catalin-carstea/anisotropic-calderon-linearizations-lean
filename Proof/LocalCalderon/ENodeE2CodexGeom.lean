module

public import Proof.LocalCalderon.ENodeE2Rep
import Mathlib

@[expose] public section
noncomputable section

namespace LocalCalderon.Thm21.E2Codex

open Set MeasureTheory Filter TopologicalSpace
open LocalCalderon.Thm21.E12 LocalCalderon.Thm21.Geom
open scoped ENNReal ContDiff Topology

variable {n : ℕ}

def filledBand (C : Collar n) (m : ℕ) (s : ℝ) (Q : Set (E n)) : Set (P n) :=
  {p | p.2 ∈ Q ∧ C.ed p.1 p.2 ≤ ENNReal.ofReal (3 * C.r m s p.2)}

theorem filledBand_compact (C : Collar n) {m : ℕ} {s : ℝ}
    (hsmall : ∀ y ∈ C.Y, 3 * C.r m s y < C.R)
    {Q : Set (E n)} (hQ : IsCompact Q) (hQY : Q ⊆ C.Y) :
    IsCompact (filledBand C m s Q) := by
  obtain ⟨K, hK, hKΩ, hfar⟩ := e12_far C
  let D : Set (P n) := K ×ˢ Q
  let f : P n → ℝ≥0∞ × ℝ≥0∞ := fun p =>
    (C.ed p.1 p.2, ENNReal.ofReal (3 * C.r m s p.2))
  have hf : ContinuousOn f D := by
    refine ContinuousOn.prodMk (fun p hp => ?_) ?_
    · exact (C.enode_ed_continuousAt (hKΩ hp.1) (C.Y_sub_Ω (hQY hp.2))).continuousWithinAt
    · apply ENNReal.continuous_ofReal.comp_continuousOn
      exact continuousOn_const.mul
        ((C.enode_r_continuousOn m s).comp continuousOn_snd (fun _ hp => hQY hp.2))
  have hEq : filledBand C m s Q = D ∩ f ⁻¹' {q | q.1 ≤ q.2} := by
    ext p
    constructor
    · rintro ⟨hp, he⟩
      refine ⟨⟨hfar p.2 (hQY hp) p.1 (he.trans_lt ?_), hp⟩, he⟩
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [C.R_pos])).2
        (by linarith [hsmall p.2 (hQY hp), C.R_pos])
    · rintro ⟨hp, he⟩
      exact ⟨hp.2, he⟩
  rw [hEq]
  exact (hK.prod hQ).of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed (hK.prod hQ).isClosed (isClosed_le continuous_fst continuous_snd))
    inter_subset_left

theorem filledBand_subset (C : Collar n) {m : ℕ} {s : ℝ}
    (hsmall : ∀ y ∈ C.Y, 3 * C.r m s y < C.R)
    {Q : Set (E n)} (hQ : Q ⊆ interior C.Y) :
    filledBand C m s Q ⊆ C.innerTube := by
  rintro p ⟨hp, he⟩
  exact ⟨hQ hp, he.trans_lt ((ENNReal.ofReal_lt_ofReal_iff C.R_pos).2
    (hsmall p.2 (interior_subset (hQ hp))))⟩

/-- One smooth tube cutoff works on the errors and on the diagonal over the input support. -/
theorem exists_tube_cutoff (C : Collar n) {m : ℕ} {s : ℝ}
    (hsmall : ∀ y ∈ C.Y, 3 * C.r m s y < C.R)
    {Q : Set (E n)} (hQc : IsCompact Q) (hQ : Q ⊆ interior C.Y) :
    ∃ η : P n → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ C.innerTube ∧
      ∀ p ∈ filledBand C m s Q, η =ᶠ[𝓝 p] 1 := by
  obtain ⟨η, hη, -, hone, hc, ht⟩ :=
    (filledBand_compact C hsmall hQc (hQ.trans interior_subset)).exists_contDiff_cutoff_eventuallyEq_one
      (e12_innerTube_open C) (filledBand_subset C hsmall hQ)
  exact ⟨η, hη, hc, ht, fun p hp => hone p hp⟩

#print axioms filledBand_compact
#print axioms exists_tube_cutoff

end LocalCalderon.Thm21.E2Codex
