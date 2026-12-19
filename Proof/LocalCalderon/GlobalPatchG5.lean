module

public import Proof.LocalCalderon.GlobalPatchG3
public import Proof.LocalCalderon.GlobalPatchG5Adm
public import Proof.LocalCalderon.GlobalPatchG5Ucp
public import Proof.LocalCalderon.GlobalPatchG5Patch
public import Proof.LocalCalderon.GlobalPatchReg
public import Proof.LocalCalderon.GlobalPatchMetric
public import Proof.LocalCalderon.UCP
import Mathlib

/-! # G5 : weak unique continuation on connected open subsets of the interior -/

@[expose] public section
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LocalCalderon.Global
open Bundle Set MeasureTheory Filter TopologicalSpace Matrix
open scoped ContDiff Manifold Topology ENNReal

section G5

theorem GP.ae_zero_of_local {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] {μ : Measure X} {u : X → ℂ} {S : Set X}
    (h : ∀ x ∈ S, ∃ W, IsOpen W ∧ x ∈ W ∧ u =ᵐ[μ.restrict W] 0) : u =ᵐ[μ.restrict S] 0 := by
  choose! W hWo hxW hW0 using h
  obtain ⟨t, htS, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := S) (f := W)
    (fun x hx => mem_nhdsWithin_of_mem_nhds ((hWo x hx).mem_nhds (hxW x hx)))
  have : ∀ᵐ x ∂μ.restrict (⋃ y ∈ t, W y), u x = 0 :=
    (ae_restrict_biUnion_iff W htc (fun x : X => u x = 0)).2 fun y hy => hW0 y (htS hy)
  exact ae_restrict_of_ae_restrict_of_subset hcov this

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]

local notation "J" => 𝓡∂ n
local notation "Ie" => 𝓘(ℝ, E n)

theorem ucp_interior : ucp_interiorStmt n M := by
  intro _ _ _ _ _ _ g μ hμ A hA q hq Ω hΩ hconn hΩi u Du h V hV hne hVΩ h0
  have hsc : SecondCountableTopology (EuclideanHalfSpace n) := by
    unfold EuclideanHalfSpace; infer_instance
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace n) M
  set Z : Set M := {x | ∃ W, IsOpen W ∧ x ∈ W ∧ u =ᵐ[μ.restrict W] 0} with hZ
  have hZo : IsOpen Z := by
    refine isOpen_iff_forall_mem_open.2 fun x ⟨W, hW, hxW, hW0⟩ => ⟨W, fun y hy => ⟨W, hW, hy, hW0⟩, hW, hxW⟩
  have hVZ : V ⊆ Z := fun x hx => ⟨V, hV, hx, h0⟩
  obtain ⟨v, hv⟩ := hne
  have hsub : Ω ⊆ Z := by
    refine hconn.isPreconnected.subset_of_closure_inter_subset hZo ⟨v, hVΩ hv, hVZ hv⟩ ?_
    rintro x ⟨hxc, hxΩ⟩
    obtain ⟨c, hc0, hcconn, hcΩ⟩ := GP.exists_patch (hΩi hxΩ) hΩ hxΩ
    have hSo : IsOpen (c.φ '' (c.U : Set (E n))) := c.isOpen_image
    have hx0 : x ∈ c.φ '' (c.U : Set (E n)) := ⟨0, c.zero_mem, hc0⟩
    obtain ⟨z, hzS, hzZ⟩ := mem_closure_iff.1 hxc _ hSo hx0
    obtain ⟨y1, hy1, rfl⟩ := hzS
    have hV'o : IsOpen ((c.U : Set (E n)) ∩ c.φ ⁻¹' Z) :=
      (c.smooth.continuousOn).isOpen_inter_preimage c.U.isOpen hZo
    have hloc : ∀ y ∈ (c.U : Set (E n)) ∩ c.φ ⁻¹' Z, y ∈ LocalCalderon.ZeroLoc (u ∘ c.φ) := by
      rintro y ⟨hyU, W, hW, hyW, hW0⟩
      have hNo : IsOpen ((c.U : Set (E n)) ∩ c.φ ⁻¹' W) :=
        (c.smooth.continuousOn).isOpen_inter_preimage c.U.isOpen hW
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hNo y ⟨hyU, hyW⟩
      refine ⟨ε, hε, ?_⟩
      have hP : ∀ᵐ x ∂μ.restrict (c.φ '' (c.U : Set (E n))), x ∈ W → u x = 0 :=
        ae_restrict_of_ae (ae_imp_of_ae_restrict hW0)
      have h1 := ((ae_patch n M) hμ c (fun x => x ∈ W → u x = 0)).1 hP
      have h2 := ae_restrict_of_ae_restrict_of_subset
        (fun w hw => (hball hw).1 : _root_.Metric.ball y ε ⊆ (c.U : Set (E n))) h1
      refine (ae_restrict_iff' _root_.Metric.isOpen_ball.measurableSet).2 ?_
      refine ((ae_restrict_iff' _root_.Metric.isOpen_ball.measurableSet).1 h2).mono fun w hw hwb => ?_
      exact hw hwb (hball hwb).2
    have hzero : (u ∘ c.φ) =ᵐ[volume.restrict ((c.U : Set (E n)) ∩ c.φ ⁻¹' Z)] 0 :=
      LocalCalderon.ae_zero_of_zeroLoc hloc
    have hreg := (patch_regularity : patch_regularityStmt n M)
    have hG3 := (veryWeakSol_patch : veryWeakSol_patchStmt n M) hμ hA hq (F := 0) h c hcΩ
    have hAc : ∀ i, ContDiffOn ℝ ∞ (fun y => pullForm A c.φ y i) (c.U : Set (E n)) :=
      fun i => GP.pullForm_contDiffOn c hA i
    have hg : SmoothElliptic (c.U : Set (E n)) (pullMetric g c.φ) :=
      ⟨fun i k => GP.pullMetric_contDiffOn g c i k, fun y hy => GP.pullMetric_posDef g c hy⟩
    have hadm : (patchOp c g A q).Admissible (c.U : Set (E n)) :=
      GP.magOp_admissible c.U.isOpen hg hAc (GP.lInfLoc hμ c hq)
    have hres := GP.ucp_op c.U hcconn (patchOp c g A q) hadm (u ∘ c.φ) hG3.1
      (fun φ hφ hφc hφs => by simpa using hG3.2 φ hφ hφc hφs)
      _ hV'o ⟨y1, hy1, hzZ⟩ inter_subset_left hzero
    have hu0 : u =ᵐ[μ.restrict (c.φ '' (c.U : Set (E n)))] 0 :=
      ((ae_patch n M) hμ c (fun x => u x = 0)).2 hres
    exact ⟨_, hSo, hx0, hu0⟩
  exact GP.ae_zero_of_local (fun x hx => hsub hx)

end G5

end LocalCalderon.Global
