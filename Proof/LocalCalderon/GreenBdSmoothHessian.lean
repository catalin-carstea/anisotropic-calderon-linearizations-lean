module

public import Proof.LocalCalderon.GreenBdInterior
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Seminorm
import TauCeti.Analysis.Calculus.IteratedGradient.Multilinear
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open MeasureTheory Metric TopologicalSpace TauCeti Set
open scoped ENNReal InnerProductSpace

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Classical form of the frozen-coefficient Hessian estimate for a `C²` real function on a
closed ball. -/
theorem classical_hessian_ball (hp : 1 < p) (hpt : p ≠ ⊤)
    {lam Λ : ℝ} (hlam : 0 < lam) (hΛ : 0 ≤ Λ) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ {A : Matrix (Fin n) (Fin n) ℝ},
      (∀ ξ : E n, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) →
      ∀ {x : E n} {R r : ℝ}, 0 ≤ r → r < R → R ≤ 1 →
      ∀ {a : E n → Matrix (Fin n) (Fin n) ℝ},
      AEStronglyMeasurable a (volume.restrict (ball x R)) →
      (∀ y ∈ ball x R, ∀ i j, |a y i j - A i j| ≤ δ) →
      (∀ y ∈ ball x R, ∀ i j, |a y i j| ≤ Λ) →
      ∀ {v f : E n → ℝ}, ContDiffOn ℝ 2 v (closedBall x R) →
      (∀ y ∈ ball x R, ∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ v) y (axis i) (axis j) = f y) →
      (R - r) ^ 2 * lpNorm (fun y => ‖fderiv ℝ (fderiv ℝ v) y‖) p (volume.restrict (ball x r)) ≤
        C * (R ^ 2 * lpNorm f p (volume.restrict (ball x R)) +
          lpNorm v p (volume.restrict (ball x R))) := by
  obtain ⟨δ, hδ, C, hC, hest⟩ := uniform_scalar_hessian_ball (n := n) (p := p) hp hpt hlam hΛ
    (le_refl 0) (le_refl 0)
  refine ⟨δ, hδ, C, hC, ?_⟩
  intro A hA x R r hr hrR hR1 a ha hosc hbd v f hv heq
  have hR0 : 0 < R := hr.trans_lt hrR
  let Ω : Opens (E n) := ⟨ball x R, isOpen_ball⟩
  have hcl : closure (Ω : Set (E n)) = closedBall x R := closure_ball x hR0.ne'
  obtain ⟨u, hu⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_closure (mu := (volume : Measure (E n)))
    (Omega := Ω) (p := p) (isCompact_closedBall x R |>.of_isClosed_subset isClosed_closure
      hcl.le) 2 (by rw [hcl]; exact hv)
  have hvO : ContDiffOn ℝ 2 v Ω := hv.mono ball_subset_closedBall
  have hH := Wkp.iteratedGradient_one_single_apply_ae_eq_of_contDiffOn u hvO hu
  have hxO := ae_restrict_mem (μ := (volume : Measure (E n))) (s := ball x R) measurableSet_ball
  have hn : ∀ᵐ y ∂volume.restrict (ball x R), ∀ i j : Fin n,
      ⟪Wkp.iteratedGradient 1 u y (axis i), axis j⟫_ℝ =
        fderiv ℝ (fderiv ℝ v) y (axis i) (axis j) := by
    filter_upwards [hH, hxO] with y hy hyb i j
    have hcl' : closedBall x R ∈ nhds y :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hyb) ball_subset_closedBall
    have hsym := (hv.contDiffAt hcl').isSymmSndFDerivAt (by simp)
    have e1 : ⟪Wkp.iteratedGradient 1 u y (axis i), axis j⟫_ℝ =
        Wkp.iteratedGradient 1 u y (EuclideanSpace.single i 1) j := by
      simp only [axis]
      rw [EuclideanSpace.inner_single_right]
      simp
    rw [e1, hy j i]
    exact hsym _ _
  have heqW : ∀ᵐ y ∂volume.restrict (ball x R),
      ∑ i, ∑ j, a y i j * ⟪Wkp.iteratedGradient 1 u y (axis i), axis j⟫_ℝ +
        ⟪(fun _ => (0 : E n)) y, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) y⟫_ℝ +
        (fun _ => (0 : ℝ)) y * Wkp.value 2 u y = f y := by
    filter_upwards [hn, hxO] with y hy hyb
    simp only [inner_zero_left, zero_mul, add_zero]
    rw [← heq y hyb]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hy i j]
  have h := hest hA (Ω := Ω) (x := x) (R := R) (r := r) hr hrR hR1 (subset_refl _) ha
    (.of_forall fun y hy => hosc y hy) (.of_forall fun y hy => hbd y hy)
    (b := fun _ => 0) (c := fun _ => 0)
    aestronglyMeasurable_const (.of_forall fun _ _ => by simp) aestronglyMeasurable_const
    (.of_forall fun _ _ => by simp) u f heqW
  have hrb : ball x r ⊆ ball x R := ball_subset_ball hrR.le
  have hG := Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 u hvO hu
  have e2 : lpNorm (fun y => ‖fderiv ℝ (fderiv ℝ v) y‖) p (volume.restrict (ball x r)) =
      lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict (ball x r)) := by
    refine Eq.trans (lpNorm_congr_ae ?_) (lpNorm_norm ((Lp.aestronglyMeasurable
      (Wkp.iteratedGradient 1 u)).mono_measure (Measure.restrict_mono hrb le_rfl)) p)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hrb hG] with y hy
    rw [hy, TauCeti.norm_iteratedGradientChain, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
  have e3 : lpNorm (Wkp.value 2 u) p (volume.restrict (ball x R)) =
      lpNorm v p (volume.restrict (ball x R)) := lpNorm_congr_ae hu
  rw [e2, ← e3]
  exact h

end LocalCalderon.Thm21.GB
