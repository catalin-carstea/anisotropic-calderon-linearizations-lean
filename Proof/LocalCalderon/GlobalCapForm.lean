module

public import Proof.LocalCalderon.GlobalCapGlue
import Proof.LocalCalderon.TransportExt
import Mathlib

/-! # C3: `exists_capForm`

The push-forward of a smooth one-form along `emb`, extended smoothly to the cap: locally by
Seeley extension of its chart coefficients and the local inverse of `emb` (`GlobalCapLocal`),
glued with a partition of unity (`GlobalCapGlue`). -/

@[expose] public section
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LocalCalderon.Global.Cap
open Set Filter
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n]

/-- Pull-back of `ℂ`-valued one-forms. -/
def formPull (n : ℕ) [NeZero n] : PullOp n (LocalCalderon.E n →L[ℝ] ℂ) where
  P := (ContinuousLinearMap.compL ℝ (LocalCalderon.E n) (LocalCalderon.E n) ℂ).flip
  smooth := ContinuousLinearMap.contDiff _
  comp L L' β := by
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
    rfl
  id β := by
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
    rfl

theorem formPull_apply (L : LocalCalderon.E n →L[ℝ] LocalCalderon.E n)
    (β : LocalCalderon.E n →L[ℝ] ℂ) : (formPull n).P L β = β.comp L := rfl

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M]

local notation "J" => 𝓡∂ n

theorem clm_sum_apply (B : LocalCalderon.E n →L[ℝ] ℂ)
    (L : LocalCalderon.E n →L[ℝ] LocalCalderon.E n) (v : LocalCalderon.E n) :
    B (L v) = ∑ i, v i • B (L (LocalCalderon.axis i)) := by
  conv_lhs => rw [LocalCalderon.eq_sum_axis v]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul]

theorem smoothOn_of_smoothForm {A : Form n M} (hA : SmoothForm A) :
    SmoothOn (formPull n) (fun y => (A y : LocalCalderon.E n →L[ℝ] ℂ)) univ := by
  intro p
  rw [preimage_univ, inter_univ]
  refine contDiffOn_clm_apply.mpr fun v => ?_
  have heq : ∀ z, fieldRep (formPull n) (fun y => (A y : LocalCalderon.E n →L[ℝ] ℂ)) p z v =
      ∑ i, v i • A ((extChartAt J p).symm z) (frame p z i) := by
    intro z
    exact clm_sum_apply (A ((extChartAt J p).symm z)) (frameL p z) v
  exact (ContDiffOn.sum fun i _ => (hA p i).const_smul (v i)).congr fun z _ => heq z

theorem smoothForm_of_smoothOn {A : Form n M}
    (hA : SmoothOn (formPull n) (fun y => (A y : LocalCalderon.E n →L[ℝ] ℂ)) univ) :
    SmoothForm A := by
  intro p i
  have h := hA p
  rw [preimage_univ, inter_univ] at h
  exact (h.clm_apply contDiffOn_const).congr fun z _ => rfl

/-- **C3**, for a fixed cap. -/
theorem exists_capForm_aux [CompactSpace M] {Γ : Set M} (c : Cap n Γ) {A : Form n M}
    (hA : SmoothForm A) : ∃ A' : Form n M, SmoothForm A' ∧ CapForm c A A' := by
  classical
  set W := LocalCalderon.E n →L[ℝ] ℂ
  set s : M → W := fun y => (A y : LocalCalderon.E n →L[ℝ] ℂ)
  have hs : SmoothOn (formPull n) s univ := smoothOn_of_smoothForm hA
  -- local pieces
  have hloc : ∀ x : M, ∃ O : Set M, IsOpen O ∧ c.emb x ∈ O ∧ ∃ S : M → W,
      SmoothOn (formPull n) S O ∧
      ∀ x', c.emb x' ∈ O → (formPull n).P (mfderiv J J c.emb x') (S (c.emb x')) = s x' := by
    intro x
    set e := extChartAt J x
    have hrep : ContDiffOn ℝ ∞ (fieldRep (formPull n) s x)
        ((J).symm ⁻¹' (chartAt (EuclideanHalfSpace n) x).target ∩ range J) := by
      have h := hs x
      rwa [preimage_univ, inter_univ, extChartAt_target] at h
    have hopen : (J).symm ⁻¹' (chartAt (EuclideanHalfSpace n) x).target ∈ 𝓝 (e x) := by
      refine ((chartAt (EuclideanHalfSpace n) x).open_target.preimage (J).continuous_symm).mem_nhds ?_
      have := mem_extChartAt_target (I := J) x
      rw [extChartAt_target] at this
      exact this.1
    obtain ⟨ã, r, hr, -, hã, hãeq⟩ := exists_contDiff_extension_halfSpace hrep hopen
    obtain ⟨O, hO, hxO, Ψ, -, -, -, hSm, hpush⟩ := exists_local_push (formPull n) c x hã
      (Metric.ball_mem_nhds (e x) hr)
      (fun z hz hzt => hãeq ⟨hz, extChartAt_target_subset_range x hzt⟩)
    exact ⟨O, hO, hxO, _, hSm, hpush⟩
  choose O hO hxO S hS hpush using hloc
  have hK : IsCompact (range c.emb) := isCompact_range c.smooth.continuous
  have hcov : range c.emb ⊆ ⋃ x, O x := by
    rintro _ ⟨x, rfl⟩; exact mem_iUnion.mpr ⟨x, hxO x⟩
  obtain ⟨t, ρ, hsub, hnone, hsm⟩ :=
    exists_glue (formPull n) hK O hO hcov S hS (fun _ => 0) (smoothOn_zero _ _)
  set F : M → W := fun y => ρ none y • (0 : W) + ∑ k : t, ρ (some k) y • S k y
  refine ⟨fun y => (F y : TangentSpace J y →L[ℝ] ℂ), smoothForm_of_smoothOn hsm, ?_⟩
  intro x v
  have hpull := glue_pull (formPull n) ρ hnone S (fun _ => 0) (mem_range_self x)
    (mfderiv J J c.emb x) (s x) (fun k hk => hpush k x (hsub k (subset_tsupport _ hk)))
  exact congrArg (fun T : W => T v) hpull

end LocalCalderon.Global.Cap

namespace LocalCalderon.Global
open scoped ContDiff Manifold

variable (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]

/-- **C3.** Smooth extension of forms across the cap. -/
theorem exists_capForm : exists_capFormStmt n M := by
  intro _ _ _ _ _ _ Γ c A hA
  exact Cap.exists_capForm_aux c hA

end LocalCalderon.Global
