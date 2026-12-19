module

public import Proof.LocalCalderon.GreenBdSmoothUnit
public import Proof.LocalCalderon.GreenBdSmoothMorrey
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB.SM

open MeasureTheory TopologicalSpace Metric Set Filter
open scoped ContDiff ENNReal

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Unit-scale bound on the `k`-th derivative at the origin. -/
theorem unit_point (hn : 0 < n) (hp : (n : ℝ≥0∞) < p) (hpt : p ≠ ⊤) {lam K : ℝ} (hlam : 0 < lam)
    (hK : 0 ≤ K) (k : ℕ) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ {A : Matrix (Fin n) (Fin n) ℝ} {w : E n → ℂ}
      {m : E n → Matrix (Fin n) (Fin n) ℝ} {b : E n → Fin n → ℂ} {c : E n → ℂ} {N₀ : ℝ},
      Hyp lam K δ k A w m b c →
      (∀ z ∈ ball (0 : E n) (3 / 4), ‖w z‖ ≤ N₀ ∧ ‖fderiv ℝ w z‖ ≤ N₀) →
      ‖iteratedFDeriv ℝ k w 0‖ ≤ C * |N₀| := by
  have hp1' : 1 < p := lt_of_le_of_lt (by exact_mod_cast hn) hp
  obtain ⟨δ, hδ, C₁, hC₁, hu⟩ := unit_Qf (n := n) (p := p) hp1' hpt hlam hK k
  obtain ⟨Cm, hCm, hmor⟩ := GB.classical_morrey (n := n) (p := p) hn (ρ := 1 / 2) (by norm_num) hp
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  refine ⟨δ, hδ, Cm * (3 * C₁), by positivity, ?_⟩
  intro A w m b c N₀ H hbase
  have hS : IsOpen (ball (0 : E n) 1) := isOpen_ball
  have hRR : closedBall (0 : E n) (3 / 4) ⊆ ball (0 : E n) 1 := fun x hx => by
    rw [mem_ball_zero_iff]; rw [mem_closedBall_zero_iff] at hx; linarith
  have hQ := hu H hbase
  obtain ⟨ℓ, hℓ, hℓx⟩ := exists_dual_vector'' ℝ (iteratedFDeriv ℝ k w 0)
  let v : E n → ℝ := fun y => ℓ (iteratedFDeriv ℝ k w y)
  have hDk : ∀ z ∈ ball (0 : E n) 1, ContDiffAt ℝ ∞ (iteratedFDeriv ℝ k w) z := fun z hz =>
    (H.hw.contDiffAt (hS.mem_nhds hz)).iteratedFDeriv_right (m := ∞) (i := k) (by simp)
  have hv : ∀ z ∈ ball (0 : E n) 1, ContDiffAt ℝ ∞ v z := fun z hz =>
    ℓ.contDiff.contDiffAt.comp z (hDk z hz)
  have hv2 : ContDiffOn ℝ 2 v (closedBall (0 : E n) (1 / 2)) := fun z hz =>
    ((hv z (by rw [mem_ball_zero_iff]; rw [mem_closedBall_zero_iff] at hz; linarith)).of_le
      (by norm_num)).contDiffWithinAt
  have hmor' := hmor v hv2
  have hv0 : v 0 = ‖iteratedFDeriv ℝ k w 0‖ := hℓx
  have hLq := lpNorm_nonneg (f := Qf w (k + 2)) (p := p)
    (μ := volume.restrict (ball (0 : E n) (1 / 2)))
  have hterm : ∀ i ∈ Finset.range 3,
      lpNorm (iteratedFDeriv ℝ i v) p (volume.restrict (ball (0 : E n) (1 / 2))) ≤
        lpNorm (Qf w (k + 2)) p (volume.restrict (ball (0 : E n) (1 / 2))) := by
    intro i hi
    have hi3 : i ≤ 2 := by simp at hi; omega
    have hbsub : ball (0 : E n) (1 / 2) ⊆ ball (0 : E n) 1 := ball_subset_ball (by norm_num)
    have hcont : ContinuousOn (iteratedFDeriv ℝ i v) (ball (0 : E n) (1 / 2)) := fun z hz =>
      ((hv z (hbsub hz)).iteratedFDeriv_right (m := 0) (i := i) (by simp)).continuousAt
        |>.continuousWithinAt
    have hQm : MemLp (Qf w (k + 2)) p (volume.restrict (ball (0 : E n) (1 / 2))) :=
      memLp_Qf hS H.hw (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4) hRR (k + 2)
    have h := lpNorm_le_mul_lpNorm_of_ae_le_mul (c := 1)
      (hcont.aestronglyMeasurable measurableSet_ball) hQm (by
        filter_upwards [ae_restrict_mem (measurableSet_ball (x := (0 : E n)) (ε := 1 / 2))]
          with y hy
        have hy1 := hbsub hy
        have h1 := ℓ.norm_iteratedFDeriv_comp_left (hDk y hy1) (n := i) (by
          exact_mod_cast le_top)
        have h2 : iteratedFDeriv ℝ i v y = iteratedFDeriv ℝ i (ℓ ∘ iteratedFDeriv ℝ k w) y := rfl
        have h3 := TauCeti.norm_iteratedFDeriv_iteratedFDeriv (𝕜 := ℝ) w i k y
        rw [one_mul, Real.norm_of_nonneg (Qf_nonneg w _ y), h2]
        calc ‖iteratedFDeriv ℝ i (ℓ ∘ iteratedFDeriv ℝ k w) y‖
            ≤ ‖ℓ‖ * ‖iteratedFDeriv ℝ i (iteratedFDeriv ℝ k w) y‖ := h1
          _ ≤ 1 * ‖iteratedFDeriv ℝ (i + k) w y‖ := by
            rw [h3.symm.symm] ; exact mul_le_mul_of_nonneg_right hℓ (norm_nonneg _)
          _ ≤ Qf w (k + 2) y := by rw [one_mul]; exact norm_le_Qf w (by omega) y)
    simpa using h
  calc ‖iteratedFDeriv ℝ k w 0‖ = v 0 := hv0.symm
    _ ≤ ‖v 0‖ := le_abs_self _
    _ ≤ Cm * ∑ i ∈ Finset.range 3,
        lpNorm (iteratedFDeriv ℝ i v) p (volume.restrict (ball (0 : E n) (1 / 2))) := hmor'
    _ ≤ Cm * (3 * (C₁ * |N₀|)) := by
      refine mul_le_mul_of_nonneg_left ?_ hCm.le
      calc _ ≤ ∑ i ∈ Finset.range 3, (C₁ * |N₀|) :=
            Finset.sum_le_sum fun i hi => (hterm i hi).trans hQ
        _ = 3 * (C₁ * |N₀|) := by simp
    _ = Cm * (3 * C₁) * |N₀| := by ring

end LocalCalderon.Thm21.GB.SM
