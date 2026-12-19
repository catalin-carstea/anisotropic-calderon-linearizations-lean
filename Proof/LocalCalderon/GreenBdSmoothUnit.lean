module

public import Proof.LocalCalderon.GreenBdSmoothStep
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB.SM

open MeasureTheory TopologicalSpace Metric Set Filter
open scoped ContDiff ENNReal

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The hypotheses of the unit-scale higher-order estimate. -/
structure Hyp (lam K δ : ℝ) (k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (w : E n → ℂ)
    (m : E n → Matrix (Fin n) (Fin n) ℝ) (b : E n → Fin n → ℂ) (c : E n → ℂ) : Prop where
  ell : ∀ ξ : E n, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ
  hw : ContDiffOn ℝ ∞ w (ball (0 : E n) 1)
  hm : ∀ i j, Good (ball (0 : E n) 1) k K (fun z => (m z i j : ℂ))
  hb : ∀ i, Good (ball (0 : E n) 1) k K (fun z => b z i)
  hc : Good (ball (0 : E n) 1) k K c
  osc : ∀ y ∈ ball (0 : E n) 1, ∀ i j, |m y i j - A i j| ≤ δ
  eq : ∀ z ∈ ball (0 : E n) 1, ∑ i, ∑ j, (m z i j : ℂ) * jet w 2 ![i, j] z =
    ∑ i, b z i * jet w 1 ![i] z + c z * w z

/-- Unit-scale `L^p` bound for the jets through order `k + 2` on the ball of radius `1/2`. -/
theorem unit_Qf (hp : 1 < p) (hpt : p ≠ ⊤) {lam K : ℝ} (hlam : 0 < lam) (hK : 0 ≤ K) (k : ℕ) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ {A : Matrix (Fin n) (Fin n) ℝ} {w : E n → ℂ}
      {m : E n → Matrix (Fin n) (Fin n) ℝ} {b : E n → Fin n → ℂ} {c : E n → ℂ} {N₀ : ℝ},
      Hyp lam K δ k A w m b c →
      (∀ z ∈ ball (0 : E n) (3 / 4), ‖w z‖ ≤ N₀ ∧ ‖fderiv ℝ w z‖ ≤ N₀) →
      lpNorm (Qf w (k + 2)) p (volume.restrict (ball (0 : E n) (1 / 2))) ≤ C * |N₀| := by
  obtain ⟨δ, hδ, Ch, hCh, hst⟩ := step_Qf (n := n) (p := p) hp hpt hlam hK
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  set h : ℝ := 1 / (4 * ((k : ℝ) + 1)) with hh
  have hh0 : 0 < h := by positivity
  let ρ : ℕ → ℝ := fun j => 3 / 4 - j * h
  have hρk : ρ (k + 1) = 1 / 2 := by
    simp only [ρ, hh]; push_cast; field_simp; ring
  have hρle : ∀ j ≤ k + 1, 1 / 2 ≤ ρ j := fun j hj => by
    have : (j : ℝ) ≤ k + 1 := by exact_mod_cast hj
    simp only [ρ, hh]
    have : (j : ℝ) * (1 / (4 * ((k : ℝ) + 1))) ≤ 1 / 4 := by
      rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]; nlinarith
    linarith
  let V : ℝ := lpNorm (fun _ : E n => (1 : ℝ)) p (volume.restrict (ball (0 : E n) (3 / 4)))
  let fac : ℕ → ℝ := fun j => 1 + (n : ℝ) ^ (j + 2) * 2 * (Ch * (Mlen n j * K + 1)) * (h ^ 2)⁻¹
  have hfac : ∀ j, 0 ≤ fac j := fun j => by
    have : 0 ≤ Ch * (Mlen n j * K + 1) := mul_nonneg hCh (by positivity)
    simp only [fac]; positivity
  have key : ∀ j, j ≤ k + 1 → ∃ C ≥ 0, ∀ {A : Matrix (Fin n) (Fin n) ℝ} {w : E n → ℂ}
      {m : E n → Matrix (Fin n) (Fin n) ℝ} {b : E n → Fin n → ℂ} {c : E n → ℂ} {N₀ : ℝ},
      Hyp lam K δ k A w m b c →
      (∀ z ∈ ball (0 : E n) (3 / 4), ‖w z‖ ≤ N₀ ∧ ‖fderiv ℝ w z‖ ≤ N₀) →
      lpNorm (Qf w (j + 1)) p (volume.restrict (ball (0 : E n) (ρ j))) ≤ C * |N₀| := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨2 * V, mul_nonneg (by positivity) lpNorm_nonneg, ?_⟩
      intro A w m b c N₀ H hb
      have hS : IsOpen (ball (0 : E n) 1) := isOpen_ball
      have hRR : closedBall (0 : E n) (3 / 4) ⊆ ball (0 : E n) 1 := fun x hx => by
        rw [mem_ball_zero_iff]; rw [mem_closedBall_zero_iff] at hx; linarith
      have hQ := memLp_Qf (p := p) hS H.hw (le_refl (3 / 4 : ℝ)) hRR 1
      have hconst : MemLp (fun _ : E n => (1 : ℝ)) p
          (volume.restrict (ball (0 : E n) (3 / 4))) := by
        have : IsFiniteMeasure (volume.restrict (ball (0 : E n) (3 / 4))) :=
          isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
        exact memLp_const _
      have := lpNorm_le_mul_lpNorm_of_ae_le_mul (c := 2 * |N₀|) hQ.aestronglyMeasurable hconst (by
        filter_upwards [ae_restrict_mem (measurableSet_ball (x := (0 : E n)) (ε := 3 / 4))]
          with y hy
        obtain ⟨h1, h2⟩ := hb y hy
        have h3 : ‖iteratedFDeriv ℝ 1 w y‖ = ‖fderiv ℝ w y‖ := norm_iteratedFDeriv_one w
        have : Qf w 1 y = ‖w y‖ + ‖fderiv ℝ w y‖ := by
          simp [Qf, Finset.sum_range_succ, h3]
        rw [this]
        have h4 := le_abs_self N₀
        rw [norm_one, mul_one, Real.norm_of_nonneg (by positivity)]
        linarith)
      have h2 : lpNorm (Qf w (0 + 1)) p (volume.restrict (ball (0 : E n) (ρ 0))) ≤
          2 * |N₀| * V := by simpa [ρ, V] using this
      linarith
    | succ j ih =>
      intro hj
      obtain ⟨C, hC, hbound⟩ := ih (by omega)
      refine ⟨fac j * C, mul_nonneg (hfac j) hC, ?_⟩
      intro A w m b c N₀ H hb
      have hjk : j ≤ k := by omega
      have hρj : ρ j - ρ (j + 1) = h := by simp only [ρ]; push_cast; ring
      have hR : ρ j ≤ 3 / 4 := by simp only [ρ]; nlinarith [Nat.cast_nonneg (α := ℝ) j]
      have hr0 : 0 ≤ ρ (j + 1) := by linarith [hρle (j + 1) hj]
      have hrR : ρ (j + 1) < ρ j := by linarith
      have := hst H.ell H.hw H.hm H.hb H.hc H.osc H.eq hjk hr0 hrR hR
      rw [hρj] at this
      have h3 := this.trans (mul_le_mul_of_nonneg_left (hbound H hb) (hfac j))
      rw [mul_assoc]; exact h3
  obtain ⟨C, hC, hb⟩ := key (k + 1) le_rfl
  refine ⟨δ, hδ, C, hC, ?_⟩
  intro A w m b c N₀ H hbase
  have := hb H hbase
  rw [hρk] at this
  exact this

end LocalCalderon.Thm21.GB.SM
