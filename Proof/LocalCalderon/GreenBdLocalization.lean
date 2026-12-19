module

-- Adapted from TauCeti/Analysis/PDE/Regularity/Hessian/Interior.lean (Tau Ceti 38eb8b2).

public import TauCeti.Analysis.PDE.Regularity.Hessian.Localization
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.Wkp.Restriction
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.Analysis.Sobolev.Wkp.Interpolation
import Mathlib

@[expose] public section
noncomputable section

namespace LocalCalderon.Thm21.GB

open MeasureTheory TopologicalSpace Metric Module TauCeti
open scoped ENNReal NNReal InnerProductSpace Gradient ContDiff

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The localized estimate between concentric balls.** For `0 < s < t ≤ R`, applying the
localized Calderón–Zygmund estimate on `B_t` to a cutoff between `B_s` and `B_t` bounds `D²u` on
`B_s` by `f` and `∇u` on `B_t` and by `u` on `B_R`, with the explicit dependence on `t - s` coming
from the derivatives of the cutoff. -/
theorem principal_hessian_on_nested_balls (hp : 1 < p)
    (hp_top : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧ ∃ c : ℝ, 0 ≤ c ∧ ∀ {A : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ},
      0 < lam → (∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) →
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ},
        ball x₀ R ⊆ Omega →
      ∀ {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {ε Λ : ℝ},
        AEStronglyMeasurable a (volume.restrict (ball x₀ R)) → ε ≤ δ * lam →
        (∀ᵐ x, x ∈ ball x₀ R → ∀ i j, |a x i j - A i j| ≤ ε) → 0 ≤ Λ →
        (∀ᵐ x, x ∈ ball x₀ R → ∀ i j, |a x i j| ≤ Λ) →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p 2)
        {f : EuclideanSpace ℝ (Fin n) → ℝ}, MemLp f p (volume.restrict (ball x₀ R)) →
        (∀ᵐ x ∂(volume.restrict (ball x₀ R)),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ = f x) →
      ∀ {s t : ℝ}, 0 < s → s < t → t ≤ R →
        lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict (ball x₀ s)) ≤
          C / lam * lpNorm f p (volume.restrict (ball x₀ t)) +
            (C / lam * n ^ 2 * Λ + 1) * (c / (t - s) *
              lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p
                (volume.restrict (ball x₀ t)) +
              c / (t - s) ^ 2 * lpNorm (Wkp.value 2 u) p (volume.restrict (ball x₀ R))) := by
  obtain ⟨C, δ, hδ, hloc⟩ :=
    PDE.exists_lpNorm_smul_iteratedGradient_le_of_sum_mul_inner_eq_of_abs_sub_le hp hp_top
  obtain ⟨c, hc0, hcut⟩ := exists_forall_contDiff_cutoff_closedBall (E := EuclideanSpace ℝ (Fin n))
  refine ⟨C, δ, hδ, 4 * c, by positivity, fun {A lam} hlam hA {Omega x₀ R} hR {a ε Λ} ha hε
    haA hΛ haΛ u f hf heq s t hs hst htR => ?_⟩
  set m := (s + t) / 2 with hm
  obtain ⟨ζ, hζ, hζr, hζ1, hζts, hζg, hζh⟩ := hcut x₀ hs.le (show s < m by linarith)
  set U : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball x₀ t, isOpen_ball⟩
  have hUR : (U : Set (EuclideanSpace ℝ (Fin n))) ⊆ ball x₀ R := ball_subset_ball htR
  have hU : U ≤ Omega := fun x hx => hR (hUR hx)
  have hsU : ball x₀ s ⊆ U := ball_subset_ball hst.le
  set v := Wkp.restrictL hU 2 u with hv
  have hcpt : HasCompactSupport ζ :=
    (isCompact_closedBall x₀ m).of_isClosed_subset (isClosed_tsupport ζ) hζts
  have hζU : tsupport ζ ⊆ U := hζts.trans (closedBall_subset_ball (by linarith))
  have hζabs : ∀ x, |ζ x| ≤ 1 := fun x =>
    abs_le.2 ⟨by linarith [(hζr ⟨x, rfl⟩).1], (hζr ⟨x, rfl⟩).2⟩
  have hft : MemLp f p (volume.restrict U) := hf.mono_measure (Measure.restrict_mono hUR le_rfl)
  -- The localized estimate for the restriction `v` of `u` to `B_t`.
  have hveq : ∀ᵐ x ∂(volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))),
      ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 v x (EuclideanSpace.single i 1),
        EuclideanSpace.single j 1⟫_ℝ = hft.toLp f x := by
    filter_upwards [Wkp.iteratedGradient_restrictL_ae hU 1 u, hft.coeFn_toLp,
      ae_restrict_of_ae_restrict_of_subset hUR heq] with x h1 h2 h3
    rw [h1, h2, h3]
  have key := hloc hlam hA hζ hcpt hζU hζg hζh (ha.mono_measure (Measure.restrict_mono hUR le_rfl))
    hε (haA.mono fun x hx hxζ => hx (hUR (hζU hxζ))) hΛ
    (haΛ.mono fun x hx hxζ => hx (hUR (hζU hxζ))) v (hft.toLp f) hveq
  -- Compare each term of the localized estimate with the norms on balls.
  have hζH : MemLp (fun x => ζ x • Wkp.iteratedGradient 1 v x) p (volume.restrict U) :=
    (hζ.continuous.memLp_top_of_hasCompactSupport hcpt _).smul (Lp.memLp _)
  have hlow : lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict (ball x₀ s)) ≤
      lpNorm (fun x => ζ x • Wkp.iteratedGradient 1 v x) p (volume.restrict U) := by
    have hae : (Wkp.iteratedGradient 1 u : EuclideanSpace ℝ (Fin n) → _) =ᵐ[volume.restrict
        (ball x₀ s)] fun x => ζ x • Wkp.iteratedGradient 1 v x := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsU
        (Wkp.iteratedGradient_restrictL_ae hU 1 u), ae_restrict_mem measurableSet_ball]
        with x h1 hx
      rw [hζ1 (ball_subset_closedBall hx), h1, Pi.one_apply, one_smul]
    rw [← toReal_eLpNorm, eLpNorm_congr_ae hae]
    exact ENNReal.toReal_mono hζH.eLpNorm_ne_top
      (eLpNorm_mono_measure _ (Measure.restrict_mono hsU le_rfl))
  have hfb : lpNorm (fun x => ζ x * hft.toLp f x) p (volume.restrict U) ≤
      lpNorm f p (volume.restrict (ball x₀ t)) := by
    refine ENNReal.toReal_mono hft.eLpNorm_ne_top (eLpNorm_mono_ae
      (hζ.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)) ?_)
    filter_upwards [hft.coeFn_toLp] with x hx
    rw [hx, norm_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hζabs x)
  have hng : ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v)‖ =
      lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p (volume.restrict (ball x₀ t)) := by
    rw [hv, Wkp.lowerOrder_restrictL]
    exact Lp.norm_eq_lpNorm_of_ae_eq (Wkp.iteratedGradient_restrictL_ae hU 0 (Wkp.lowerOrder 1 u))
  have hnv : ‖Wkp.value 2 v‖ ≤ lpNorm (Wkp.value 2 u) p (volume.restrict (ball x₀ R)) := by
    rw [Lp.norm_eq_lpNorm_of_ae_eq (Wkp.value_restrictL_ae hU 2 u)]
    exact lpNorm_mono_measure
      ((Lp.memLp (Wkp.value 2 u)).mono_measure (Measure.restrict_mono hR le_rfl))
      (Measure.restrict_mono hUR le_rfl)
  have hms : m - s = (t - s) / 2 := by rw [hm]; ring
  have hts : t - s ≠ 0 := sub_ne_zero.2 hst.ne'
  have hm1 : 2 * (c / (m - s)) = 4 * c / (t - s) := by
    rw [hms]
    field_simp
    ring
  have hm2 : c / (m - s) ^ 2 = 4 * c / (t - s) ^ 2 := by
    rw [hms]
    field_simp
    ring
  rw [hm1, hm2, hng] at key
  calc _ ≤ _ := hlow
    _ ≤ _ := key
    _ ≤ _ := by gcongr

end LocalCalderon.Thm21.GB
