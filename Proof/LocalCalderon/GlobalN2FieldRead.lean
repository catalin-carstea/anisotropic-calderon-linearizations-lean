module

public import Proof.LocalCalderon.GlobalCapField
import Proof.LocalCalderon.GlobalN2FieldGlue
import Mathlib

/-! # N2: read a pulled-back smooth field in the common preferred coordinates -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.N2

open Filter Set Cap
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace n) N]
  [IsManifold (𝓡∂ n) ∞ N]

local notation "J" => 𝓡∂ n
local notation "Ie" => 𝓘(ℝ, E n)

def manifoldPull (Pb : PullOp n V) (s : N → V) (Θ : M → N) : M → V :=
  fun x => Pb.P (mfderiv J J Θ x) (s (Θ x))

theorem smoothOn_manifoldPull (Pb : PullOp n V) {s : N → V} (hs : SmoothOn Pb s univ)
    {Θ : M → N} {O : Set M} (hO : IsOpen O) (hΘ : ContMDiffOn J J ∞ Θ O) :
    SmoothOn Pb (manifoldPull Pb s Θ) O := by
  intro p
  let e := extChartAt J p
  let T := e.target ∩ e.symm ⁻¹' O
  refine contDiffOn_of_locally_contDiffOn fun y hy => ?_
  let q := Θ (e.symm y)
  let f := extChartAt J q
  let O₀ := O ∩ Θ ⁻¹' f.source
  have hO₀ : IsOpen O₀ := hΘ.continuousOn.isOpen_inter_preimage hO (isOpen_extChartAt_source q)
  have hyO₀ : e.symm y ∈ O₀ := ⟨hy.2, mem_extChartAt_source q⟩
  obtain ⟨U, hU, hEq⟩ :=
    continuousOn_iff'.mp (continuousOn_extChartAt_symm (I := J) p) O₀ hO₀
  have hyU : y ∈ U := (hEq ▸ (show y ∈ e.symm ⁻¹' O₀ ∩ e.target from ⟨hyO₀, hy.1⟩)).1
  let Ψ := f ∘ Θ
  let T₀ := e.target ∩ e.symm ⁻¹' O₀
  have hfs : ContMDiffOn J Ie ∞ f f.source := by
    change ContMDiffOn J Ie ∞ (extChartAt J q) (extChartAt J q).source
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt
  have hΨ : ContMDiffOn J Ie ∞ Ψ O₀ :=
    hfs.comp (hΘ.mono inter_subset_left) inter_subset_right
  have hβ : ContDiffOn ℝ ∞ (fieldRep Pb s q) f.target := by
    simpa only [preimage_univ, inter_univ] using hs q
  have hT : T ∩ U ⊆ T₀ := fun z hz =>
    ⟨hz.1.1, (hEq.symm ▸ (show z ∈ U ∩ e.target from ⟨hz.2, hz.1.1⟩)).1⟩
  have hlocal := smoothOn_pullField_on Pb hβ hO₀ hΨ
    (fun x hx => f.map_source (show Θ x ∈ f.source from hx.2)) p
  refine ⟨U, hU, hyU, (hlocal.mono hT).congr fun z hz => ?_⟩
  have hx := (hT hz).2
  have hΘd := (hΘ.contMDiffAt (hO.mem_nhds hx.1)).mdifferentiableAt (by simp)
  have hfd : MDifferentiableAt J Ie f (Θ (e.symm z)) :=
    (hfs.contMDiffAt ((isOpen_extChartAt_source q).mem_nhds hx.2)).mdifferentiableAt (by simp)
  have hchain := mfderiv_comp (e.symm z) hfd hΘd
  change mfderiv J Ie Ψ (e.symm z) =
    (mfderiv J Ie f (Θ (e.symm z))).comp (mfderiv J J Θ (e.symm z)) at hchain
  let A : E n →L[ℝ] E n := mfderiv J Ie f (Θ (e.symm z))
  let B : E n →L[ℝ] E n := mfderiv J J Θ (e.symm z)
  let C : E n →L[ℝ] E n := mfderiv J Ie Ψ (e.symm z)
  change C = A.comp B at hchain
  change Pb.P (frameL p z) (Pb.P B (s (Θ (e.symm z)))) =
    Pb.P (frameL p z) (Pb.P C (fieldRep Pb s q (f (Θ (e.symm z)))))
  rw [hchain, Pb.comp, show Pb.P A (fieldRep Pb s q (f (Θ (e.symm z)))) = s (Θ (e.symm z))
    from pull_fieldRep Pb s q hx.2]

end LocalCalderon.Global.N2
