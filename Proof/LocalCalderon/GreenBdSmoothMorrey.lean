module

public import Proof.LocalCalderon.GreenBdMorrey
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Seminorm
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open MeasureTheory Metric TopologicalSpace TauCeti TauCeti.MeasureTheory Set
open scoped ENNReal

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Classical value bound at the origin of the ball of radius `ρ` by the `L^p` norms of the jet through
order two, for `p > n`. -/
theorem classical_morrey (hn : 0 < n) {ρ : ℝ} (hρ : 0 < ρ) (hp : (n : ℝ≥0∞) < p) :
    ∃ C > (0 : ℝ), ∀ v : E n → ℝ, ContDiffOn ℝ 2 v (closedBall (0 : E n) ρ) →
      ‖v 0‖ ≤ C * ∑ i ∈ Finset.range 3,
        lpNorm (iteratedFDeriv ℝ i v) p (volume.restrict (ball (0 : E n) ρ)) := by
  let Ω : Opens (E n) := ⟨ball (0 : E n) ρ, isOpen_ball⟩
  have h0 : (0 : E n) ∈ ball (0 : E n) ρ := mem_ball_self hρ
  obtain ⟨C, hC, hmor⟩ := norm_first_jet_le_wkp (p := p) hn hp (Ω := Ω) (K := {(0 : E n)})
    isCompact_singleton (singleton_subset_iff.mpr h0)
  refine ⟨C, hC, fun v hv => ?_⟩
  have hcl : closure (Ω : Set (E n)) = closedBall (0 : E n) ρ := closure_ball 0 hρ.ne'
  obtain ⟨u, hu⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_closure (mu := (volume : Measure (E n)))
    (Omega := Ω) (p := p) (isCompact_closedBall (0 : E n) ρ |>.of_isClosed_subset isClosed_closure
      hcl.le) 2 (by rw [hcl]; exact hv)
  have hvO : ContDiffOn ℝ 2 v Ω := hv.mono ball_subset_closedBall
  have : IsFiniteMeasure (volume.restrict (ball (0 : E n) ρ)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hint : IntegrableAtFilter (Wkp.value 2 u : E n → ℝ) (nhds 0) volume :=
    ⟨ball (0 : E n) ρ, isOpen_ball.mem_nhds (h0),
      (Lp.memLp (Wkp.value 2 u)).integrable Fact.out⟩
  have hpr : preciseRepresentative volume (Wkp.value 2 u) 0 = v 0 :=
    preciseRepresentative_eq_of_continuousAt (V := (Ω : Set (E n)))
      (isOpen_ball.mem_nhds (h0)) hint hu
      (hvO.continuousOn.continuousAt (isOpen_ball.mem_nhds (h0)))
  have h1 := hmor u 0 rfl
  rw [hpr] at h1
  have h2 := Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn 2 u hvO hu
  calc ‖v 0‖ ≤ ‖v 0‖ + ‖fderiv ℝ (preciseRepresentative volume (Wkp.value 2 u)) 0‖ :=
        le_add_of_nonneg_right (norm_nonneg _)
    _ ≤ C * ‖u‖ := h1
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 hC.le

end LocalCalderon.Thm21.GB
