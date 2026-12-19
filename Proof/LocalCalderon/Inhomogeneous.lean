module

public import Proof.LocalCalderon.Thm21Defs
import Proof.LocalCalderon.InhomBall
import Proof.LocalCalderon.InhomGeometry
import Proof.LocalCalderon.InhomTransfer
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21
open MeasureTheory Set TopologicalSpace
open scoped ENNReal

variable {n : ℕ}

/-- C7. §2.3 (TeX 705–741): on small separated products, the transpose Dirichlet problem in `y`
with a source annihilated by `A_{1,x}` has a solution annihilated by `A_{1,x}`.  Subtracting it
turns the inhomogeneous mixed equation into a joint solution. -/
theorem inhomogeneous {L₁ L₂ : Op n} {U : Opens (E n)} (h₁ : L₁.Admissible U)
    (h₂ : L₂.Admissible U) {K : Set (E n)} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ r₀ > (0 : ℝ), ∀ (O₁ : Set (E n)) (y₀ : E n) (r : ℝ), IsOpen O₁ → O₁ ⊆ K → y₀ ∈ K →
      0 < r → r < r₀ → Disjoint (closure O₁) (Metric.closedBall y₀ r) →
      ∀ s : P n → ℂ, MemLp s 2 (volume.restrict (O₁ ×ˢ Metric.ball y₀ r)) →
      (∀ φ, TestOn (O₁ ×ˢ Metric.ball y₀ r) φ → ∫ p, s p * inX L₁.appT φ p = 0) →
      ∃ Lk : P n → ℂ, MemLp Lk 2 (volume.restrict (O₁ ×ˢ Metric.ball y₀ r)) ∧
        ∀ φ, TestOn (O₁ ×ˢ Metric.ball y₀ r) φ →
          (∫ p, Lk p * inX L₁.appT φ p = 0) ∧ (∫ p, Lk p * inY L₂.app φ p = ∫ p, s p * φ p) := by
  by_cases hn : n = 0
  · subst n
    refine ⟨1, one_pos, ?_⟩
    intro O₁ y₀ r _ _ _ hr _ hdis s _ _
    have hempty : O₁ = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hxy : x = y₀ := Subsingleton.elim _ _
      exact Set.disjoint_left.mp hdis (subset_closure hx)
        (by simpa [hxy] using (Metric.mem_closedBall_self (x := y₀) hr.le))
    refine ⟨fun _ => 0, MemLp.zero, ?_⟩
    intro φ hφ
    have hzero : φ = 0 := by
      funext p
      by_contra hp
      have hp' : p ∈ O₁ ×ˢ Metric.ball y₀ r := hφ.2.2 (subset_tsupport φ hp)
      simp [hempty] at hp'
    simp [hzero]
  · let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    obtain ⟨r₀, hr₀, hR⟩ := Inhom.uniform_ball_right_inverse i₀ h₂ hK hKU
    obtain ⟨δ, hδ, hball⟩ := Inhom.uniform_closedBall_subset hK hKU
    refine ⟨min r₀ δ, lt_min hr₀ hδ, ?_⟩
    intro O₁ y₀ r hO hOK hy hr hrr _ s hs hsx
    obtain ⟨R, hRs⟩ := hR y₀ hy r hr (hrr.trans_le (min_le_left _ _))
    have hO₁f : volume O₁ ≠ ⊤ := ne_of_lt ((measure_mono hOK).trans_lt hK.measure_lt_top)
    have hBf : volume (Metric.ball y₀ r) ≠ ⊤ :=
      ne_of_lt ((measure_mono Metric.ball_subset_closedBall).trans_lt (isCompact_closedBall y₀ r).measure_lt_top)
    exact Inhom.solve_product_of_fibre_solver hO Metric.isOpen_ball hO₁f hBf
      (Inhom.admissible_subset h₁ (hOK.trans hKU))
      (Inhom.admissible_subset h₂ (Metric.ball_subset_closedBall.trans
        (hball y₀ hy r (hrr.le.trans (min_le_right _ _))))) R hRs hs hsx

end LocalCalderon.Thm21
