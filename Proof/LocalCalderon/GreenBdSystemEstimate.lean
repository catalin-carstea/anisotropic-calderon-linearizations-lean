module

public import Proof.LocalCalderon.GreenBdLocalization
public import Proof.LocalCalderon.GreenBdAbsorb
import TauCeti.Analysis.Sobolev.Wkp.Interpolation
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open Set MeasureTheory Metric TopologicalSpace TauCeti
open scoped ENNReal InnerProductSpace

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable {ι : Type*} [Fintype ι]

/-- A uniform interior estimate for real components with a common principal
matrix and lower-order coupling bounded in (L^p). -/
theorem system_jet_ball (hp : 1 < p) (hpt : p ≠ ⊤)
    {lam Λ B : ℝ} (hlam : 0 < lam) (hΛ : 0 ≤ Λ) (hB : 0 ≤ B) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ {A : Matrix (Fin n) (Fin n) ℝ},
      (∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) →
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)} {R : ℝ},
      0 < R → R ≤ 1 → ball x R ⊆ Ω →
      ∀ {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ},
      AEStronglyMeasurable a (volume.restrict (ball x R)) →
      (∀ᵐ y, y ∈ ball x R → ∀ i j, |a y i j - A i j| ≤ δ) →
      (∀ᵐ y, y ∈ ball x R → ∀ i j, |a y i j| ≤ Λ) →
      ∀ (u : ι → Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω p 2)
        (f : ι → EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ i, MemLp (f i) p (volume.restrict (ball x R))) →
      (∀ k, ∀ᵐ y ∂volume.restrict (ball x R),
        ∑ i, ∑ j, a y i j * ⟪Wkp.iteratedGradient 1 (u k) y (EuclideanSpace.single i 1),
          EuclideanSpace.single j 1⟫_ℝ = f k y) →
      (∀ t ∈ Ioc 0 R, (∑ k, lpNorm (f k) p (volume.restrict (ball x t))) ≤
        B * ((∑ k, lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (u k))) p
          (volume.restrict (ball x t))) + ∑ k, lpNorm (Wkp.value 2 (u k)) p
          (volume.restrict (ball x R)))) →
      ∀ r ∈ Ioo 0 R, (R - r) *
        (∑ k, lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (u k))) p
          (volume.restrict (ball x r))) +
        (R - r) ^ 2 * (∑ k, lpNorm (Wkp.iteratedGradient 1 (u k)) p
          (volume.restrict (ball x r))) ≤
        C * ∑ k, lpNorm (Wkp.value 2 (u k)) p (volume.restrict (ball x R)) := by
  obtain ⟨D, δ, hδ, c, hc, hloc⟩ := principal_hessian_on_nested_balls (n := n) hp hpt
  obtain ⟨e, he, hint⟩ := Wkp.exists_lpNorm_gradient_ball_le
    (E := EuclideanSpace ℝ (Fin n)) (mu := volume) hpt
  let M : ℝ := D / lam * B + (D / lam * n ^ 2 * Λ + 1) * c
  have hM : 0 ≤ M := by dsimp [M]; positivity
  -- Choose constants from the numerical inequalities independently of the functions and radius.
  let η := (16 * (M + 1))⁻¹
  let κ := η / (16 * (e + 1))
  -- The absorption proof exposes the constant used here.
  let N : ℝ := (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) ^ 2
  let C := 2 * (4 * η * M + 2 * κ * e + 2 * N / κ) / η
  have hη : 0 < η := by dsimp [η]; positivity
  have hκ : 0 < κ := by dsimp [κ]; positivity
  refine ⟨δ * lam, mul_pos hδ hlam, C, by dsimp [C, N]; positivity, ?_⟩
  intro A hA Ω x R hR hR1 hx a ha haA haΛ u f hf hEq hLower r hr
  let G := fun s : ℝ => ∑ k, lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (u k))) p
    (volume.restrict (ball x s))
  let H := fun s : ℝ => ∑ k, lpNorm (Wkp.iteratedGradient 1 (u k)) p (volume.restrict (ball x s))
  let U := ∑ k, lpNorm (Wkp.value 2 (u k)) p (volume.restrict (ball x R))
  have hG s : 0 ≤ G s := Finset.sum_nonneg fun _ _ => lpNorm_nonneg
  have hH s : 0 ≤ H s := Finset.sum_nonneg fun _ _ => lpNorm_nonneg
  have hU : 0 ≤ U := Finset.sum_nonneg fun _ _ => lpNorm_nonneg
  have hGb : BddAbove (G '' Ico r R) := by
    refine ⟨G R, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact Finset.sum_le_sum fun k _ => lpNorm_mono_measure
      ((Lp.memLp _).mono_measure (Measure.restrict_mono hx le_rfl))
      (Measure.restrict_mono (ball_subset_ball hs.2.le) le_rfl)
  have hHb : BddAbove (H '' Ico r R) := by
    refine ⟨H R, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact Finset.sum_le_sum fun k _ => lpNorm_mono_measure
      ((Lp.memLp _).mono_measure (Measure.restrict_mono hx le_rfl))
      (Measure.restrict_mono (ball_subset_ball hs.2.le) le_rfl)
  have hCZ s (hs : s ∈ Ico r R) t (ht : t ∈ Ico r R) (hst : s < t) :
      (t - s) ^ 2 * H s ≤ M * ((t - s) * G t + U) := by
    have hs0 := hr.1.trans_le hs.1
    have ht0 := hs0.trans hst
    have hΔ := sub_pos.mpr hst
    have hΔ1 : t - s ≤ 1 := by linarith [ht.2]
    let J : ℝ := D / lam * n ^ 2 * Λ + 1
    have hJ : 0 ≤ J := by dsimp [J]; positivity
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) fun k _ =>
      hloc hlam hA hx ha le_rfl haA hΛ haΛ (u k) (hf k) (hEq k) hs0 hst ht.2.le
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    change H s ≤ D / lam * (∑ k, lpNorm (f k) p (volume.restrict (ball x t))) +
      J * (c / (t - s) * G t + c / (t - s) ^ 2 * U) at hsum
    have hmul := mul_le_mul_of_nonneg_left (hsum.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (hLower t ⟨ht0, ht.2.le⟩)
        (show 0 ≤ (D : ℝ) / lam by positivity)) _))
      (sq_nonneg (t - s))
    refine hmul.trans ?_
    have hΔ2 : (t - s) ^ 2 ≤ t - s := by nlinarith [mul_nonneg hΔ.le (sub_nonneg.mpr hΔ1)]
    have hδG := mul_le_mul_of_nonneg_right (hΔ2 : (t - s) ^ 2 ≤ t - s) (hG t)
    have hδU := mul_le_mul_of_nonneg_right (hΔ2.trans hΔ1) hU
    have heq : (t - s) ^ 2 * (D / lam * (B * (G t + U)) +
      J * (c / (t - s) * G t + c / (t - s) ^ 2 * U)) =
      D / lam * B * ((t - s) ^ 2 * G t + (t - s) ^ 2 * U) +
        J * c * ((t - s) * G t + U) := by field_simp
    rw [heq]
    unfold M
    change _ ≤ (D / lam * B + J * c) * _
    rw [add_mul (↑D / lam * B) (J * c)]
    rw [one_mul] at hδU
    exact add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add hδG hδU)
      (show 0 ≤ (D : ℝ) / lam * B by positivity)) _
  have hI s (hs : s ∈ Ico r R) t (ht : t ∈ Ico r R) (hst : s < t) ε (hε : 0 < ε) :
      G s ≤ ε * (H t + e / (t - s) * G t + e / (t - s) ^ 2 * U) + N / ε * U := by
    have hsub : ball x t ⊆ ball x R := ball_subset_ball ht.2.le
    have hv k := lpNorm_mono_measure ((Lp.memLp (Wkp.value 2 (u k))).mono_measure
      (Measure.restrict_mono hx le_rfl)) (Measure.restrict_mono hsub le_rfl)
    have hb k := hint (u k) (hr.1.trans_le hs.1) hst (hsub.trans hx) hε
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) fun k _ => hb k
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have huv : (∑ k, lpNorm (Wkp.value 2 (u k)) p (volume.restrict (ball x t))) ≤ U :=
      Finset.sum_le_sum fun k _ => hv k
    exact hsum.trans (by gcongr)
  exact absorb_first_second_norms_explicit hr.2 hU hM he (sq_nonneg _) (fun s _ => hG s)
    (fun s _ => hH s) hGb hHb hCZ hI r ⟨le_rfl, hr.2⟩

end LocalCalderon.Thm21.GB
