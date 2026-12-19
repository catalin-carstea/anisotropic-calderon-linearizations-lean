module

public import Proof.LocalCalderon.CollarBGURegularity
public import TauCeti.Analysis.ODE.GlobalSolution
import TauCeti.Analysis.ODE.InitialCondition
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.BG
open LocalCalderon.Thm21 Set Metric Filter
open scoped ContDiff Topology NNReal
variable {n : ℕ}

/-- A smooth global extension of the restricted spray, cut off inside its domain. -/
theorem scaled_spray_extension (k : MetricField n) (δ : ℝ)
    (hs : ∀ i j, ContDiffOn ℝ ∞ (fun x => k x i j) (ball 0 1))
    (hn : ∀ x ∈ ball (0 : E n) 1, (k x).det ≠ 0) :
    ∃ F : (E n × E n) → E n × E n, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      EqOn F (scaledSpray k δ) (closedBall 0 (1 / 2)) := by
  let b : ContDiffBump (0 : E n) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  let χ : (E n × E n) → ℝ := fun z => b z.1 * b z.2
  let F : (E n × E n) → E n × E n := fun z => χ z • scaledSpray k δ z
  let K := closedBall (0 : E n) (3 / 4) ×ˢ closedBall (0 : E n) (3 / 4)
  have hχ : ContDiff ℝ ∞ χ :=
    (b.contDiff.comp contDiff_fst).mul (b.contDiff.comp contDiff_snd)
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hKsub : K ⊆ ball (0 : E n) 1 ×ˢ univ :=
    fun _ hz => ⟨closedBall_subset_ball (by norm_num) hz.1, trivial⟩
  have hzero : ∀ z ∉ K, F z = 0 := by
    intro z hz
    by_cases h : z.1 ∈ closedBall (0 : E n) (3 / 4)
    · have hz₂ : z.2 ∉ closedBall (0 : E n) (3 / 4) := fun hz₂ => hz ⟨h, hz₂⟩
      have hb₂ : b z.2 = 0 := b.zero_of_le_dist (le_of_lt (lt_of_not_ge hz₂))
      simp [F, χ, hb₂]
    · have hb₁ : b z.1 = 0 := b.zero_of_le_dist (le_of_lt (lt_of_not_ge h))
      simp [F, χ, hb₁]
  refine ⟨F, contDiff_iff_contDiffAt.mpr (fun z => ?_), ?_, ?_⟩
  · by_cases hz : z ∈ K
    · have hS := (scaled_spray_contDiffOn k δ hs hn).contDiffAt
        ((isOpen_ball.prod isOpen_univ).mem_nhds (hKsub hz))
      exact hχ.contDiffAt.smul hS
    · apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : E n × E n => (0 : E n × E n)) z).congr_of_eventuallyEq
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hz] with y hy
      exact hzero y hy
  · exact hK.of_isClosed_subset isClosed_closure
      (closure_minimal (fun z hz => not_not.mp (fun h => hz (hzero z h))) hK.isClosed)
  · intro z hz
    have hnorm : ‖z‖ ≤ (1 : ℝ) / 2 := by simpa [dist_zero_right] using hz
    have h₁ : b z.1 = 1 := b.one_of_mem_closedBall (by
      simpa [b, dist_zero_right] using (norm_fst_le z).trans hnorm)
    have h₂ : b z.2 = 1 := b.one_of_mem_closedBall (by
      simpa [b, dist_zero_right] using (norm_snd_le z).trans hnorm)
    simp [F, χ, h₁, h₂]

/-- The small trajectories are restrictions of a single smooth flow in the
position, velocity and time variables. -/
theorem scaled_spray_smooth_flow (k : MetricField n) (δ : ℝ)
    (hs : ∀ i j, ContDiffOn ℝ ∞ (fun x => k x i j) (ball 0 1))
    (hn : ∀ x ∈ ball (0 : E n) 1, (k x).det ≠ 0) :
    ∃ (F : (E n × E n) → E n × E n) (K : ℝ≥0) (hL : LipschitzWith K F),
      ContDiff ℝ ∞ F ∧ EqOn F (scaledSpray k δ) (closedBall 0 (1 / 2)) ∧
      ContDiff ℝ ∞ (fun z : (E n × E n) × ℝ => ODE.globalSolution F hL z.1 z.2) ∧
      ∀ α : ℝ → E n × E n,
        (∀ t ∈ Ioo (-1 : ℝ) 2, HasDerivAt α (scaledSpray k δ (α t)) t) →
        (∀ t, ‖α t‖ ≤ 1 / 2) →
        EqOn α (ODE.globalSolution F hL (α 0)) (Ioo (-1 : ℝ) 2) := by
  obtain ⟨F, hF, hcomp, hEq⟩ := scaled_spray_extension k δ hs hn
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcomp hF (by simp)
  refine ⟨F, L, hL, hF, hEq, ?_, ?_⟩
  · simpa using ODE.contDiff_globalSolution (n := ⊤) F hL (by simpa using hF)
  · intro α hd hb
    apply ODE_solution_unique_of_mem_Ioo (v := fun _ => F) (s := fun _ => univ)
      (t₀ := 0) (fun _ _ => hL.lipschitzOnWith) (by norm_num)
    · intro t ht
      have he := hEq (show α t ∈ closedBall 0 (1 / 2) by simpa [dist_zero_right] using hb t)
      exact ⟨he ▸ hd t ht, trivial⟩
    · exact fun t _ => ⟨ODE.hasDerivAt_globalSolution F hL (α 0) t, trivial⟩
    · simp

end LocalCalderon.Thm21.Geom.BG
