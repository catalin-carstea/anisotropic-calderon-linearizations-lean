module

public import Proof.LocalCalderon.GreenBdSmoothBall
public import Proof.LocalCalderon.GreenBdUniformEvaluation
import Proof.LocalCalderon.InhomUniform
import Proof.LocalCalderon.GreenB0Reg
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open MeasureTheory Filter TopologicalSpace Metric Set
open LocalCalderon.Thm21.GK0 LocalCalderon.Thm21.GB.SM
open scoped ENNReal ContDiff Matrix.Norms.Elementwise

variable {n : ℕ}

/-- A common bound for finitely many compact-set bounds. -/
theorem exists_common_bound {α : Type*} [Fintype α] (B : α → ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ a, B a ≤ K :=
  ⟨∑ a, |B a|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun a =>
    (le_abs_self (B a)).trans (Finset.single_le_sum (f := fun a => |B a|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ a))⟩

/-- Uniform physical `k`-th derivative estimate on a compact family of centers. -/
theorem normalized_compact_jet (hn : 2 ≤ n) {L : Op n} {Ω : Opens (E n)}
    (hL : L.Admissible Ω) (hc : ContDiffOn ℝ ∞ L.c Ω)
    {m : E n → Matrix (Fin n) (Fin n) ℝ} (hm : SmoothElliptic Ω m)
    (hprincipal : ∀ x ∈ Ω, L.a x = cplx (m x))
    {K : Set (E n)} (hK : IsCompact K) (hKΩ : K ⊆ Ω) (k : ℕ) :
    ∃ R > 0, ∃ C ≥ 0, ∀ x ∈ K, ∀ r ∈ Ioo 0 R, ∀ {V : Opens (E n)}, V ≤ Ω →
      closedBall x r ⊆ V → ∀ {u : E n → ℂ} {Du : E n → E n →L[ℝ] ℂ}
        {D2u : E n → E n →L[ℝ] E n →L[ℝ] ℂ},
      H2Loc V u Du D2u → (∀ᵐ y ∂volume.restrict (V : Set (E n)), L.jet u Du D2u y = 0) →
      ContDiffOn ℝ ∞ u V →
      ‖iteratedFDeriv ℝ k u x‖ ≤
        C * r ^ (-(n : ℝ) / 2 - k) * Real.sqrt (∫ y in ball x r, ‖u y‖ ^ 2) := by
  obtain ⟨S, hS, hSΩ, d, hd, hballs⟩ := Inhom.compact_ball_neighborhood hK hKΩ
  have hKS : K ⊆ S := fun x hx => hballs x hx (mem_closedBall_self hd.le)
  have hmc : ContinuousOn m S := by
    intro y hy
    exact continuousWithinAt_pi.2 fun i => continuousWithinAt_pi.2 fun j =>
      ((hm.1 i j).continuousOn.mono hSΩ) y hy
  obtain ⟨lam, hlam, hell⟩ := Inhom.compact_uniform_ellipticity
    (fun i j => (hm.1 i j).continuousOn.mono hSΩ) hS (fun y hy => hm.2 y (hSΩ hy))
  -- derivative bounds on the compact set
  have hmC : ∀ (a : Fin (k + 1) × Fin n × Fin n), ∃ B : ℝ, ∀ y ∈ S,
      ‖iteratedFDeriv ℝ a.1 (fun z => (m z a.2.1 a.2.2 : ℂ)) y‖ ≤ B := fun a =>
    hS.exists_bound_of_continuousOn
      ((continuousOn_iteratedFDeriv_ball Ω.isOpen
        (Complex.ofRealCLM.contDiff.comp_contDiffOn (hm.1 a.2.1 a.2.2)) a.1).mono hSΩ)
  have hbC : ∀ (a : Fin (k + 1) × Fin n), ∃ B : ℝ, ∀ y ∈ S,
      ‖iteratedFDeriv ℝ a.1 (fun z => L.b z a.2) y‖ ≤ B := fun a =>
    hS.exists_bound_of_continuousOn
      ((continuousOn_iteratedFDeriv_ball Ω.isOpen (hL.2.1 a.2) a.1).mono hSΩ)
  have hcC : ∀ (a : Fin (k + 1)), ∃ B : ℝ, ∀ y ∈ S, ‖iteratedFDeriv ℝ a L.c y‖ ≤ B := fun a =>
    hS.exists_bound_of_continuousOn
      ((continuousOn_iteratedFDeriv_ball Ω.isOpen hc a).mono hSΩ)
  choose Bm hBm using hmC
  choose Bb hBb using hbC
  choose Bc hBc using hcC
  obtain ⟨K1, hK1, hK1'⟩ := exists_common_bound Bm
  obtain ⟨K2, hK2, hK2'⟩ := exists_common_bound Bb
  obtain ⟨K3, hK3, hK3'⟩ := exists_common_bound Bc
  let Kb : ℝ := K1 + K2 + K3
  have hKb : 0 ≤ Kb := by positivity
  obtain ⟨δ, hδ, C, hC, hest⟩ := normalized_ball_jet hn hlam hKb k
  obtain ⟨e, he, hosc⟩ :=
    Metric.uniformContinuousOn_iff.mp (hS.uniformContinuousOn_of_continuous hmc) δ hδ
  refine ⟨min (min d e) 1, lt_min (lt_min hd he) one_pos, C, hC, ?_⟩
  intro x hx r hr V hVΩ hcl u Du D2u hu heq hreg
  have hrd : r ≤ d := hr.2.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hre : r ≤ e := hr.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr1 : r ≤ 1 := hr.2.le.trans (min_le_right _ _)
  have hBS : ball x r ⊆ S := ball_subset_closedBall.trans
    ((closedBall_subset_closedBall hrd).trans (hballs x hx))
  have hA (ξ : E n) : lam * ‖ξ‖ ^ 2 ≤ (m x).toQuadraticForm' ξ := by
    rw [EuclideanSpace.norm_sq_eq]
    have hh := hell x (hKS hx) (fun i => ξ i)
    convert hh using 1
    · simp [Real.norm_eq_abs, sq_abs]
    · change Matrix.toLinearMap₂' ℝ (m x) ξ.ofLp ξ.ofLp = _
      simp only [Matrix.toLinearMap₂'_apply', IH.qf, Matrix.mulVec, dotProduct]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
  have hosc' y (hy : y ∈ ball x r) i j : |m y i j - m x i j| ≤ δ := by
    have hyx := hosc y (hBS hy) x (hKS hx) ((mem_ball.mp hy).trans_le hre)
    rw [dist_eq_norm] at hyx
    exact ((Matrix.norm_apply_le_norm (m y - m x) (i := i) (j := j)).trans hyx.le)
  exact hest hA hr.1 hr1 hcl (admissible_mono hL hVΩ)
    ⟨fun i j => (hm.1 i j).mono hVΩ, fun y hy => hm.2 y (hVΩ hy)⟩
    (fun y hy => hprincipal y (hVΩ hy)) (hc.mono hVΩ)
    (fun i j l hl y hy => by
      have h1 := hBm (⟨l, Nat.lt_succ_of_le hl⟩, i, j) y (hBS hy)
      have h2 := hK1' (⟨l, Nat.lt_succ_of_le hl⟩, i, j)
      simp only [Kb]; linarith)
    (fun i l hl y hy => by
      have h1 := hBb (⟨l, Nat.lt_succ_of_le hl⟩, i) y (hBS hy)
      have h2 := hK2' (⟨l, Nat.lt_succ_of_le hl⟩, i)
      simp only [Kb]; linarith)
    (fun l hl y hy => by
      have h1 := hBc ⟨l, Nat.lt_succ_of_le hl⟩ y (hBS hy)
      have h2 := hK3' ⟨l, Nat.lt_succ_of_le hl⟩
      simp only [Kb]; linarith)
    hosc' hu heq hreg

end LocalCalderon.Thm21.GB
