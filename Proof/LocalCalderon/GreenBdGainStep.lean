module

public import Proof.LocalCalderon.GreenBdComplexEstimate
public import Proof.LocalCalderon.GreenBdJetRestriction
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open MeasureTheory Filter TopologicalSpace Metric Set TauCeti
open scoped ENNReal NNReal InnerProductSpace

variable {n : ℕ}

/-- One quantitative exponent increment on nested balls. The smaller region
has a positive gap from the ball on which the first jet is estimated. -/
theorem normalized_value_gain_step {p q : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : 1 < (p : ℝ≥0∞)) (hpq : p ≤ q) (hgap : (p : ℝ)⁻¹ - (q : ℝ)⁻¹ ≤ (n : ℝ)⁻¹)
    {x : E n} {s R : ℝ} (hs : 0 < s) (hsR : s < R) (hR : R ≤ 1)
    {lam Λ B : ℝ} (hlam : 0 < lam) (hΛ : 0 ≤ Λ) (hB : 0 ≤ B) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ {A : Matrix (Fin n) (Fin n) ℝ},
      (∀ ξ : E n, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) →
      ∀ {Ω : Opens (E n)}, ball x R ⊆ Ω →
      ∀ {L : Op n} {m : E n → Matrix (Fin n) (Fin n) ℝ},
      (∀ y ∈ Ω, L.a y = cplx (m y)) →
      AEStronglyMeasurable m (volume.restrict (ball x R)) →
      (∀ᵐ y, y ∈ ball x R → ∀ i j, |m y i j - A i j| ≤ δ) →
      (∀ᵐ y, y ∈ ball x R → ∀ i j, |m y i j| ≤ Λ) →
      (∀ i, MemLp (fun y => L.b y i) ⊤ (volume.restrict (ball x R))) →
      MemLp L.c ⊤ (volume.restrict (ball x R)) →
      (∀ᵐ y ∂volume.restrict (ball x R), ∀ i, ‖L.b y i‖ ≤ B) →
      (∀ᵐ y ∂volume.restrict (ball x R), ‖L.c y‖ ≤ B) →
      ∀ {u : E n → ℂ} {Du : E n → E n →L[ℝ] ℂ} {D2u : E n → E n →L[ℝ] E n →L[ℝ] ℂ},
      HasWeakFDerivOn volume Ω u Du → HasWeakFDerivOn volume Ω Du D2u →
      (∀ᵐ y ∂volume.restrict (Ω : Set (E n)), L.jet u Du D2u y = 0) →
      ∀ (w : Bool → Wkp (volume : Measure (E n)) Ω (p : ℝ≥0∞) 2),
      ((Wkp.value 2 (w false) : E n → ℝ) =ᵐ[volume.restrict (Ω : Set (E n))] fun y => (u y).re) →
      ((Wkp.value 2 (w true) : E n → ℝ) =ᵐ[volume.restrict (Ω : Set (E n))] fun y => (u y).im) →
      lpNorm (fun y => (u y).re) (q : ℝ≥0∞) (volume.restrict (ball x s)) +
        lpNorm (fun y => (u y).im) (q : ℝ≥0∞) (volume.restrict (ball x s)) ≤ C *
      (lpNorm (fun y => (u y).re) (p : ℝ≥0∞) (volume.restrict (ball x R)) +
        lpNorm (fun y => (u y).im) (p : ℝ≥0∞) (volume.restrict (ball x R))) := by
  obtain ⟨δ, hδ, D, hD, hest⟩ := normalized_complex_jet_ball (n := n) hp ENNReal.coe_ne_top hlam hΛ hB
  let r := (s + R) / 2
  let U : Opens (E n) := ⟨ball x r, isOpen_ball⟩
  have hsr : s < r := by dsimp [r]; linarith
  have hrR : r < R := by dsimp [r]; linarith
  have hsub : closure (ball x s) ⊆ U := closure_ball_subset_closedBall.trans (closedBall_subset_ball hsr)
  obtain ⟨F, hF, hgain⟩ := sobolev_gain_of_restricted_first_jet hpq hgap isCompact_closure_ball hsub
  have hgap0 : 0 < R - r := sub_pos.mpr hrR
  refine ⟨δ, hδ, F * (1 + D / (R - r)), by positivity, ?_⟩
  intro A hA Ω hΩ L m hm ha hosc hmB hb hc hbB hcB u Du D2u hu hDu heq w hre him
  have hUΩ : U ≤ Ω := (ball_subset_ball hrR.le).trans hΩ
  let Z := fun t => ∑ k, lpNorm (Wkp.value 2 (w k)) (p : ℝ≥0∞) (volume.restrict (ball x t))
  let G := ∑ k, lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (w k))) (p : ℝ≥0∞)
    (volume.restrict (ball x r))
  have hj := hest hA (hs.trans hsR) hR hΩ hm ha hosc hmB hb hc hbB hcB hu hDu heq w hre him
    r ⟨hs.trans hsr, hrR⟩
  have hgrad : G ≤ D / (R - r) * Z R := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hgap0).mpr
    rw [mul_comm]
    exact le_trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => lpNorm_nonneg))) hj
  have hval : Z r ≤ Z R := Finset.sum_le_sum fun k _ => lpNorm_mono_measure
    ((Lp.memLp (Wkp.value 2 (w k))).mono_measure (Measure.restrict_mono hΩ le_rfl))
    (Measure.restrict_mono (ball_subset_ball hrR.le) le_rfl)
  have hh := Finset.sum_le_sum (s := (Finset.univ : Finset Bool))
    (fun k _ => hgain hUΩ (w k))
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hh
  have hsum : (∑ k, lpNorm (Wkp.value 2 (w k)) (q : ℝ≥0∞) (volume.restrict (ball x s))) ≤
      F * (1 + D / (R - r)) * Z R := by
    refine hh.trans ((mul_le_mul_of_nonneg_left (add_le_add hval hgrad) hF).trans_eq ?_)
    ring
  have hbs : ball x s ⊆ Ω := (ball_subset_ball hsR.le).trans hΩ
  simp only [Fintype.sum_bool, Z,
    lpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset hbs hre),
    lpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset hbs him),
    lpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset hΩ hre),
    lpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset hΩ him)] at hsum
  simpa only [add_comm] using hsum

end LocalCalderon.Thm21.GB
