module

-- Adapted from Proof/LocalCalderon/GreenB0Reg.lean (anisotropic-calderon-linearizations).

public import Proof.LocalCalderon.GreenBdJoint
public import Proof.LocalCalderon.GreenJoint
public import Proof.LocalCalderon.GreenB0Reg
import Mathlib
import TauCeti.Topology.Sets.Opens

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB
open Set MeasureTheory Filter TopologicalSpace Metric
open LocalCalderon.Thm21.GK0 LocalCalderon.Thm21.PU
open TauCeti TauCeti.MeasureTheory
open scoped ContDiff Topology ENNReal NNReal

variable {n : ℕ}

/-- The precise representative is continuously differentiable when the forcing
has locally integrable power strictly larger than the dimension. -/
theorem prep_contDiffOn (hn : 2 ≤ n) {M : Op n} {Ω : Opens (E n)} (hM : M.Admissible Ω)
    {u f : E n → ℂ} (hsol : VeryWeakSol M Ω u f) (hf2 : L2Loc (Ω : Set (E n)) f)
    {W : Opens (E n)} (hWΩ : (W : Set (E n)) ⊆ Ω) {r : ℝ≥0} [Fact (1 ≤ (r : ℝ≥0∞))]
    (hr : 2 ≤ r) (hnr : (n : ℝ≥0∞) < r)
    (hfr : ∀ K ⊆ (W : Set (E n)), IsCompact K → MemLp f r (volume.restrict K)) :
    ContDiffOn ℝ 1 (prep u) W ∧ u =ᵐ[volume.restrict (W : Set (E n))] prep u := by
  have hMW : M.Admissible (W : Set (E n)) := admissible_mono hM hWΩ
  have hsolW : VeryWeakSol M (W : Set (E n)) u f := veryWeakSol_mono hsol hWΩ
  obtain ⟨Du, D2u, hH2, hjet⟩ := interiorH2 n M W hMW u f (l2Loc_mono hf2 hWΩ) hsolW
  have hreg : RegW W u r := regW_exists hn hMW hH2 hjet hr hfr
  have hli : LocallyIntegrableOn u W volume := l2Loc_locallyIntegrableOn W.isOpen hsolW.1
  refine ⟨?_, ae_eq_restrict_preciseRepresentative W.isOpen hli⟩
  apply contDiffOn_of_locally_contDiffOn
  intro x hx
  obtain ⟨V, hxV, hVW, hVc⟩ := Opens.exists_mem_and_isCompact_closure hx
  obtain ⟨wr, hwr⟩ := hreg V hVc hVW Complex.reCLM
  obtain ⟨wi, hwi⟩ := hreg V hVc hVW Complex.imCLM
  have hfin : (Module.finrank ℝ (E n) : ℝ≥0∞) < (r : ℝ≥0∞) := by
    rw [finrank_euclideanSpace_fin]; exact hnr
  have cr := Wkp.contDiffOn_preciseRepresentative hfin 1 wr
  have ci := Wkp.contDiffOn_preciseRepresentative hfin 1 wi
  set g : E n → ℂ := fun z =>
    (((preciseRepresentative volume (Wkp.value 2 wr : E n → ℝ) z : ℝ)) : ℂ) +
    (((preciseRepresentative volume (Wkp.value 2 wi : E n → ℝ) z : ℝ)) : ℂ) * Complex.I
  have hg : ContDiffOn ℝ 1 g V :=
    (Complex.ofRealCLM.contDiff.contDiffOn.comp cr (Set.mapsTo_univ _ _)).add
      ((Complex.ofRealCLM.contDiff.contDiffOn.comp ci (Set.mapsTo_univ _ _)).mul contDiffOn_const)
  have hVsub : (V : Set (E n)) ⊆ W := subset_closure.trans hVW
  have hae : u =ᵐ[volume.restrict (V : Set (E n))] g := by
    have er := Wkp.ae_eq_preciseRepresentative 2 wr
    have ei := Wkp.ae_eq_preciseRepresentative 2 wi
    filter_upwards [hwr, hwi, er, ei] with z h1 h2 h3 h4
    apply Complex.ext
    · simp only [g, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
      rw [← h3, h1]; simp
    · simp only [g, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add]
      rw [← h4, h2]; simp
  have heq : EqOn (prep u) g V :=
    eqOn_preciseRepresentative_of_continuousOn V.isOpen (hli.mono_set hVsub) hae hg.continuousOn
  have hcV : ContDiffOn ℝ 1 (prep u) V := hg.congr heq
  exact ⟨V, V.isOpen, hxV, hcV.mono inter_subset_right⟩


/-- A joint solution has a continuously differentiable representative. -/
theorem joint_contDiffOn (hn : 2 ≤ n) {L₁ L₂ : Op n} {U₁ U₂ : Opens (E n)}
    (h₁ : L₁.Admissible U₁) (h₂ : L₂.Admissible U₂) {Ω : Set (P n)} (hΩ : IsOpen Ω)
    (hsub : Ω ⊆ (U₁ : Set (E n)) ×ˢ (U₂ : Set (E n))) {F : P n → ℂ}
    (hF : WeakJoint L₁.appT L₂.app Ω F) :
    ∃ F' : P n → ℂ, ContDiffOn ℝ 1 F' Ω ∧ F' =ᵐ[volume.restrict Ω] F := by
  let V : Opens (E (n + n)) := ⟨(pe n).symm ⁻¹' Ω, hΩ.preimage (pe n).symm.continuous⟩
  obtain ⟨S, hSa, hS⟩ := joint_to_block h₁ h₂ hΩ hsub hF
  let r : ℝ≥0 := (n + n + 1 : ℕ)
  have hr : 2 ≤ r := by dsimp [r]; exact_mod_cast (show 2 ≤ n + n + 1 by omega)
  have : Fact (1 ≤ (r : ℝ≥0∞)) := ⟨by exact_mod_cast (show 1 ≤ r by linarith)⟩
  have hnr : (↑(n + n) : ℝ≥0∞) < r := by dsimp [r]; exact_mod_cast (Nat.lt_succ_self (n + n))
  obtain ⟨hd, he⟩ := prep_contDiffOn (show 2 ≤ n + n by omega) (Ω := V) (W := V)
    hSa hS (fun _ _ _ => MemLp.zero) Subset.rfl hr hnr (fun _ _ _ => MemLp.zero)
  refine ⟨prep (F ∘ (pe n).symm) ∘ pe n, hd.comp (pe n).contDiff.contDiffOn ?_, ?_⟩
  · intro p hp
    change (pe n).symm (pe n p) ∈ Ω
    simpa using hp
  · have hmp := (pe_measurePreserving (n := n)).restrict_preimage_emb
      (pe n).toHomeomorph.measurableEmbedding (V : Set (E (n + n)))
    have hs : (pe n) ⁻¹' (V : Set (E (n + n))) = Ω := by ext p; simp [V]
    rw [hs] at hmp
    filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp he.symm] with p hp
    simpa [Function.comp_def] using hp

/-- Removing the diagonal preserves restricted volume in positive dimension. -/
theorem restrict_inter_offDiag (hn : 0 < n) (A : Set (P n)) :
    (volume : Measure (P n)).restrict (A ∩ offDiag) = volume.restrict A := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial (E n) := inferInstance
  have hdiag : (volume : Measure (P n)) (Set.diagonal (E n)) = 0 := by
    change ((volume : Measure (E n)).prod (volume : Measure (E n))) _ = 0
    rw [Measure.prod_apply isClosed_diagonal.measurableSet]
    have hs (x : E n) : Prod.mk x ⁻¹' Set.diagonal (E n) = {x} := by
      ext y
      simp [Set.diagonal, eq_comm]
    simp [hs]
  have hae : ∀ᵐ p ∂(volume : Measure (P n)), p ∈ offDiag :=
    ae_iff.mpr (by simpa only [offDiag, Set.mem_compl_iff, not_not, Set.setOf_mem_eq] using hdiag)
  apply Measure.restrict_congr_set
  filter_upwards [hae] with p hp
  simp [hp]

/-- The (C^1) representative agrees almost everywhere on the full product. -/
theorem green_contDiffOn (hn : 2 ≤ n) {L : Op n} {U : Opens (E n)} (hL : L.Admissible U)
    {G : P n → ℂ} (hG : GreenKernel L U G) :
    ∃ G' : P n → ℂ,
      G' =ᵐ[volume.restrict ((U : Set (E n)) ×ˢ (U : Set (E n)))] G ∧
      ContDiffOn ℝ 1 G' (((U : Set (E n)) ×ˢ (U : Set (E n))) ∩ offDiag) := by
  have ho : IsOpen (((U : Set (E n)) ×ˢ (U : Set (E n))) ∩ (offDiag : Set (P n))) :=
    (U.isOpen.prod U.isOpen).inter isClosed_diagonal.isOpen_compl
  obtain ⟨G', hd, he⟩ := joint_contDiffOn hn hL hL ho inter_subset_left (green_joint hL hG)
  rw [restrict_inter_offDiag (by omega)] at he
  exact ⟨G', he, hd⟩

end LocalCalderon.Thm21.GB
