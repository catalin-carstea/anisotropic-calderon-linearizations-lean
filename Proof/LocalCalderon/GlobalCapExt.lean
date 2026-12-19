module

public import Proof.LocalCalderon.GlobalCapChart
public import Proof.LocalCalderon.TransportChart
import Mathlib
import TauCeti.Analysis.Sobolev.Trace.Reflection.Seeley

/-! # C3, step 1: local Seeley extension in the model half space `E n` -/

@[expose] public section
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LocalCalderon.Global.Cap
open Set Filter _root_.Metric
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n]

/-- The model half space `range (𝓡∂ n)` as `{y | 0 ≤ y 0}`. -/
theorem mem_range_modelHalf {y : LocalCalderon.E n} : y ∈ range (𝓡∂ n) ↔ 0 ≤ y 0 := by
  exact LocalCalderon.mem_range_iff

/-- Local Seeley extension: a function smooth on a neighbourhood (in the half space) of a point
of the half space extends, near the point, to a smooth function on `E n`. -/
theorem exists_contDiff_extension_halfSpace {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : LocalCalderon.E n → F} {a : LocalCalderon.E n} {s : Set (LocalCalderon.E n)}
    (hf : ContDiffOn ℝ ∞ f (s ∩ range (𝓡∂ n))) (hs : s ∈ 𝓝 a) :
    ∃ g : LocalCalderon.E n → F, ∃ r > 0, ball a r ⊆ s ∧ ContDiff ℝ ∞ g ∧
      EqOn g f (ball a r ∩ range (𝓡∂ n)) := by
  let Φ : LocalCalderon.E n ≃L[ℝ] ℝ × Zt n :=
    (splitL n).trans (ContinuousLinearEquiv.prodComm ℝ (Zt n) ℝ)
  have hΦ0 : ∀ y, (Φ y).1 = y 0 := fun y => rfl
  have hup : ∀ y, y ∈ range (𝓡∂ n) ↔ Φ y ∈ TauCeti.HalfSpaceExtension.upperHalfSpace (Zt n) := by
    intro y
    rw [mem_range_modelHalf, TauCeti.HalfSpaceExtension.mem_upperHalfSpace, hΦ0]
  have hf' : ContDiffOn ℝ ∞ (f ∘ Φ.symm) (Φ '' s ∩ TauCeti.HalfSpaceExtension.upperHalfSpace (Zt n)) := by
    refine ContDiffOn.comp (s := Φ '' s ∩ TauCeti.HalfSpaceExtension.upperHalfSpace (Zt n)) hf Φ.symm.contDiff.contDiffOn ?_
    rintro z ⟨⟨y, hy, rfl⟩, hz⟩
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    exact ⟨hy, (hup y).2 hz⟩
  have hs' : Φ '' s ∈ 𝓝 (Φ a) := by
    rw [Φ.image_eq_preimage_symm]
    exact Φ.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hs)
  obtain ⟨g', r', hr', hball, hg', heq⟩ :=
    TauCeti.HalfSpaceExtension.exists_contDiff_eqOn_upperHalfSpace hf' hs'
  have hN : Φ ⁻¹' ball (Φ a) r' ∈ 𝓝 a :=
    Φ.continuous.continuousAt.preimage_mem_nhds (by simpa using ball_mem_nhds _ hr')
  have hN2 : Φ ⁻¹' ball (Φ a) r' ∩ s ∈ 𝓝 a := inter_mem hN hs
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.mp hN
  refine ⟨g' ∘ Φ, r, hr, ?_, hg'.comp Φ.contDiff, ?_⟩
  · intro y hy
    have := hball (hrN hy)
    obtain ⟨y', hy', hyy⟩ := this
    have : y' = y := Φ.injective hyy
    exact this ▸ hy'
  · intro y ⟨hy, hy2⟩
    have := heq ⟨hrN hy, (hup y).1 hy2⟩
    simpa using this

end LocalCalderon.Global.Cap
