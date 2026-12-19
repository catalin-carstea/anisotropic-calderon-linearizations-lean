module

public import Proof.LocalCalderon.GreenBdRepresentative
public import Proof.LocalCalderon.GreenBdProductMass
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open MeasureTheory TopologicalSpace Set Filter
open LocalCalderon.Thm21.GK0 LocalCalderon.Thm21.PU
open scoped ENNReal ContDiff NNReal

variable {n : ℕ}

theorem green_prepared_block (hn : 2 ≤ n) {L : Op n} {U : Opens (E n)}
    (hL : L.Admissible U) {G : P n → ℂ} (hG : GreenKernel L U G) :
    let X := ((U : Set (E n)) ×ˢ (U : Set (E n))) ∩ offDiag
    let W := (pe n).symm ⁻¹' ((U : Set (E n)) ×ˢ (U : Set (E n)))
    let V := (pe n).symm ⁻¹' X
    let F := G ∘ (pe n).symm
    ∃ S : Op (n + n), S.Admissible W ∧ VeryWeakSol S V F 0 ∧
      (ContDiffOn ℝ ∞ L.c U → ContDiffOn ℝ ∞ S.c W) ∧
      ContDiffOn ℝ 1 (prep F) V ∧ prep F =ᵐ[volume.restrict V] F ∧
      ContDiffOn ℝ 1 (prep F ∘ pe n) X ∧
      (prep F ∘ pe n) =ᵐ[volume.restrict ((U : Set (E n)) ×ˢ (U : Set (E n)))] G := by
  intro X W V F
  have hX : IsOpen X := (U.isOpen.prod U.isOpen).inter isClosed_diagonal.isOpen_compl
  let V₀ : Opens (E (n + n)) := ⟨V, hX.preimage (pe n).symm.continuous⟩
  obtain ⟨S, hSV, hF, _, hSW, hc⟩ :=
    joint_to_normalized_block hL hL hX inter_subset_left (green_joint hL hG)
  let q : ℝ≥0 := (n + n + 1 : ℕ)
  have hq : 2 ≤ q := by dsimp [q]; exact_mod_cast (show 2 ≤ n + n + 1 by omega)
  have : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨by exact_mod_cast (show 1 ≤ q by linarith)⟩
  have hnq : (↑(n + n) : ℝ≥0∞) < q := by dsimp [q]; exact_mod_cast (Nat.lt_succ_self (n + n))
  obtain ⟨hd, he⟩ := prep_contDiffOn (show 2 ≤ n + n by omega) (Ω := V₀) (W := V₀)
    hSV hF (fun _ _ _ => MemLp.zero) Subset.rfl hq hnq (fun _ _ _ => MemLp.zero)
  refine ⟨S, hSW, hF, fun hh => hc hh hh, hd, he.symm, hd.comp (pe n).contDiff.contDiffOn ?_, ?_⟩
  · intro p hp
    change (pe n).symm (pe n p) ∈ X
    simpa using hp
  · rw [← restrict_inter_offDiag (by omega : 0 < n)]
    have hmp := (pe_measurePreserving (n := n)).restrict_preimage_emb
      (pe n).toHomeomorph.measurableEmbedding V
    have hs : (pe n) ⁻¹' V = X := by ext p; simp [V]
    rw [hs] at hmp
    change prep F ∘ pe n =ᵐ[volume.restrict X] G
    filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp he.symm] with p hp
    simpa [F, Function.comp_def] using hp

end LocalCalderon.Thm21.GB
