module

public import Proof.LocalCalderon.GreenBdPatch
import Proof.LocalCalderon.GreenBdAdmissibleSource
import Proof.LocalCalderon.InteriorH2Jet
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open MeasureTheory TopologicalSpace Set Filter TauCeti _root_.Metric
open LocalCalderon.Thm21.GK0 LocalCalderon.Thm21.Cross
open scoped ENNReal ContDiff

variable {n : ℕ}

/-- Around each center the supplied Green operator has the sharp small-ball
block norm. Both balls fit in the fixed inner patch. -/
theorem green_sharp_block (hn : 2 ≤ n) {L : Op n} {U : Opens (E n)}
    (hL : L.Admissible U) {G : P n → ℂ} (hG : GreenKernel L U G)
    {z : E n} (hz : z ∈ U) :
    ∃ ε > 0, closedBall z ε ⊆ (U : Set (E n)) ∧ ∃ C ≥ (0 : ℝ),
      ∀ (x : E n), ∀ y ∈ closedBall z ε, ∀ r ∈ Ioc (0 : ℝ) 1,
        ball x r ⊆ closedBall z ε → ball y r ⊆ closedBall z ε →
        ∀ f : E n → ℂ, MemLp f 2 volume → (∀ a ∉ ball y r, f a = 0) →
          lpNorm (kernelOp U G f) 2 (volume.restrict (ball x r)) ≤
            C * r ^ (2 * alpha n) * lpNorm f 2 volume := by
  obtain ⟨R, hR, hsource⟩ := admissible_dirichlet_small_source hn hL hz
  let ρ := R / 2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  obtain ⟨hBU, hprod⟩ := hsource ρ ⟨hρ, by dsimp [ρ]; linarith⟩
  let B : Opens (E n) := ⟨ball z ρ, _root_.Metric.isOpen_ball⟩
  let V : Opens (E n) := ⟨ball z (ρ / 4), _root_.Metric.isOpen_ball⟩
  let K := closedBall z (ρ / 8)
  let A := closedBall z (ρ / 2)
  let S := A \ ball z (ρ / 4)
  let S' := closedBall z (3 * ρ / 4) \ ball z (ρ / 5)
  have hKV : K ⊆ V := closedBall_subset_ball (by linarith)
  have hKA : K ⊆ A := closedBall_subset_closedBall (by linarith)
  have hAB : A ⊆ B := closedBall_subset_ball (by linarith)
  have hVB : V ≤ B := ball_subset_ball (by linarith)
  have hKB := hKA.trans hAB
  have hK : IsCompact K := isCompact_closedBall _ _
  have hS : IsCompact S := (isCompact_closedBall _ _).diff isOpen_ball
  have hS' : IsCompact S' := (isCompact_closedBall _ _).diff isOpen_ball
  have hS'B : S' ⊆ B := sdiff_subset.trans (closedBall_subset_ball (by linarith))
  have hSS' : S ⊆ interior S' := by
    let W := ball z (3 * ρ / 4) \ closedBall z (ρ / 5)
    have hW : IsOpen W := IsOpen.sdiff isOpen_ball isClosed_closedBall
    apply (show S ⊆ W from ?_).trans (interior_maximal ?_ hW)
    · intro a ha
      exact ⟨closedBall_subset_ball (by linarith : ρ / 2 < 3 * ρ / 4) ha.1,
        fun ha' => ha.2 (closedBall_subset_ball (by linarith : ρ / 5 < ρ / 4) ha')⟩
    · intro a ha
      exact ⟨ball_subset_closedBall ha.1, fun ha' => ha.2 (ball_subset_closedBall ha')⟩
  have hKS' : Disjoint K S' := disjoint_left.mpr fun a ha ha' =>
    ha'.2 (closedBall_subset_ball (by linarith : ρ / 8 < ρ / 5) ha)
  have hSV : Disjoint S (V : Set (E n)) := disjoint_left.mpr fun a ha hV => ha.2 hV
  obtain ⟨_, _, hex⟩ := exists_forall_contDiff_cutoff_closedBall (E := E n)
  obtain ⟨ψ, hψ, _, hψone, hψsupp, _, _⟩ := hex z (by linarith : 0 ≤ ρ / 4)
    (by linarith : ρ / 4 < ρ / 2)
  let χ : E n → ℂ := fun a => (ψ a : ℂ)
  have hχsupp : tsupport χ ⊆ A := by
    apply closure_minimal _ isClosed_closedBall
    intro a ha
    apply hψsupp
    exact subset_tsupport ψ (fun ha' => ha (by simp [χ, ha']))
  have hχ : TestFn B χ :=
    ⟨(Complex.ofRealCLM.contDiff).comp hψ, (isCompact_closedBall z (ρ / 2)).of_isClosed_subset
      (isClosed_tsupport χ) hχsupp, hχsupp.trans hAB⟩
  have hχone : EqOn χ 1 (closedBall z (ρ / 4)) := by
    intro a ha
    simp [χ, show ψ a = 1 from hψone ha]
  have h₁ (i : Fin n) : tsupport (d1 χ i) ⊆ S := by
    apply closure_minimal _ (isClosed_closedBall.sdiff isOpen_ball)
    intro a ha
    refine ⟨hχsupp (IH.tsupport_d1_subset i (subset_tsupport _ ha)), ?_⟩
    intro hVa
    have hh : χ =ᶠ[nhds a] fun _ => (1 : ℂ) :=
      (Filter.Eventually.mono (isOpen_ball.mem_nhds hVa)) fun t ht => hχone (ball_subset_closedBall ht)
    apply ha
    simp [d1, hh.fderiv_eq (𝕜 := ℝ)]
  have h₂ (i j : Fin n) : tsupport (d2 χ i j) ⊆ S :=
    (IH.tsupport_d1_subset (θ := d1 χ j) i).trans (h₁ j)
  obtain ⟨hB, D, hD, hs⟩ := hprod hK hKB
  obtain ⟨C, hC, hest⟩ := green_block_on_cutoff_patch hn hL hG (B := B) (V := V)
    hBU (hVB.trans hBU) hB (isCompact_closedBall z (ρ / 2)) (hAB.trans hBU) sdiff_subset
    hK hKB hKV hS hS' hS'B hSS' hKS' hSV hχ
    (hχone.mono (closedBall_subset_closedBall (by linarith))) h₁ h₂ hD hs
  refine ⟨ρ / 8, by positivity, hKB.trans hBU, C, hC, ?_⟩
  intro x y hy r hr hxB hyB f hf hfs
  exact hest x y hy r hr hxB hyB f ⟨hf, fun a ha => hfs a (fun hh => ha (hKA (hyB hh)))⟩ hfs

end LocalCalderon.Thm21.GB
