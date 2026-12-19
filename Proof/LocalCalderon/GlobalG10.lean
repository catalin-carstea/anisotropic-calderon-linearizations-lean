module

public import Proof.LocalCalderon.GlobalDefs
import Mathlib

/-! # G10: Dirichlet solvability under injectivity (index zero) -/

@[expose] public section
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LocalCalderon.Global
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal

section G10

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [MeasurableSpace M]

/-- If the transpose kernel is trivial, the Fredholm data have dimension zero. -/
theorem G10.k_zero {μ : Measure M} {k : ℕ}
    {w : Fin k → M → ℂ} (hw : ∀ i, w i =ᵐ[μ] 0)
    (hli : ∀ c : Fin k → ℂ, (fun x => ∑ i, c i * w i x) =ᵐ[μ] 0 → c = 0) : k = 0 := by
  by_contra hk
  have i0 : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
  have h := hli (Pi.single i0 1) (by
    have hall : ∀ᵐ x ∂μ, ∀ i, w i x = 0 := ae_all_iff.2 hw
    filter_upwards [hall] with x hx
    simp [hx])
  have := congrFun h i0
  simp at this

/-- Abstract form of G10, from the Fredholm alternative for `A` and `-A`. -/
theorem G10.of_fredholm {g : Metric n M} {μ : Measure M} {A : Form n M} {q : M → ℂ}
    (hF : DirichletFredholm g μ A q) (hF' : DirichletFredholm g μ (-A) q)
    (hinj : DirichletInjective g μ A q) :
    DirichletInjective g μ (-A) q ∧
      (∀ F : M → ℂ, MemLp F 2 μ → ∃ u Du, WeakDirichlet g μ A q u Du F) ∧
      ∀ F : M → ℂ, MemLp F 2 μ → ∃ v Dv, WeakDirichlet g μ (-A) q v Dv F := by
  obtain ⟨k, z, w, Dz, Dw, hz0, hzli, hzsp, hw0, hwli, hwsp, hsolv⟩ := hF
  obtain ⟨k', z', w', Dz', Dw', hz0', hzli', hzsp', hw0', hwli', hwsp', hsolv'⟩ := hF'
  have hkz : k = 0 := G10.k_zero
    (fun i => hinj _ _ (hz0 i)) hzli
  have hkw : k' = 0 := G10.k_zero
    (fun i => hinj _ _ (by simpa using hw0' i)) hwli'
  subst hkz hkw
  refine ⟨fun u Du h => ?_, fun F hF2 => ?_, fun F hF2 => ?_⟩
  · obtain ⟨c, hc⟩ := hzsp' u Du h
    exact hc.trans (Eventually.of_forall fun x => by simp)
  · exact (hsolv F hF2).2 (fun i => i.elim0)
  · exact (hsolv' F hF2).2 (fun i => i.elim0)

end G10

section Stmt

variable (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]

theorem dirichlet_solvable : dirichlet_solvableStmt n M := by
  intro _ _ _ _ _ _ g μ hμ A hA q hq hinj
  have hA' : SmoothForm (-A) := fun p i => (hA p i).neg
  exact G10.of_fredholm (dirichletFredholm g hμ hA hq) (dirichletFredholm g hμ hA' hq) hinj

end Stmt

end LocalCalderon.Global
