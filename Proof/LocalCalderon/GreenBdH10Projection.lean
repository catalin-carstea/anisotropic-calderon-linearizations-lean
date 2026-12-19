module

public import Proof.LocalCalderon.InhomEllipticity
public import Proof.LocalCalderon.GreenBdComplexH1Restriction
public import TauCeti.MeasureTheory.Function.Lp.Restriction
import Proof.LocalCalderon.InteriorH2Coords
import Proof.LocalCalderon.GreenJoint
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open MeasureTheory Filter TopologicalSpace Metric Set TauCeti
open LocalCalderon.Thm21.Inhom LocalCalderon.Thm21.GK
open scoped ENNReal ContDiff

variable {n : ℕ}

theorem coordinate_norm_le {B : Set (E n)} (hB : volume B ≠ ⊤)
    (u : euclidH10 B hB) (i : Option (Fin n)) : ‖euclidCoord hB i u‖ ≤ ‖u‖ := by
  have h : ‖euclidCoord hB i u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [jet_norm_sq]
    cases i with
    | none => exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    | some i =>
      exact (Finset.single_le_sum (f := fun j => ‖euclidCoord hB (some j) u‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left (sq_nonneg _))
  nlinarith [norm_nonneg (euclidCoord hB i u), norm_nonneg u]

set_option maxHeartbeats 1200000 in
/-- Restriction of the value component of the coercive Dirichlet space to a
small interior ball. The proof uses Sobolev on smooth tests and extends the
bound along the defining jet closure. -/
theorem euclidH10_ball_restriction (hn : 2 ≤ n) {Ω : Opens (E n)} (hΩ : (volume : Measure (E n)) (Ω : Set (E n)) ≠ ⊤)
    {S : Set (E n)} (hS : IsCompact S) (hSΩ : S ⊆ Ω) :
    ∃ C ≥ (0 : ℝ), ∀ x : E n, ∀ {r : ℝ}, 0 < r → ∀ hB : Metric.ball x r ⊆ S,
      ∀ u : euclidH10 (Ω : Set (E n)) hΩ,
        ‖Lp.restrictOfSubsetL (μ := (volume : Measure (E n))) (F := ℂ) (p := 2) (hB.trans hSΩ) (euclidCoord (B := (Ω : Set (E n))) hΩ none u)‖ ≤ C * r ^ alpha n * ‖u‖ := by
  obtain ⟨C, hC, hest⟩ := complex_h1_ball_restriction hn hS hSΩ
  refine ⟨C * (1 + (n : ℝ)), by positivity, ?_⟩
  intro x r hr hB u
  let Q : Lp ℂ 2 (volume.restrict (Ω : Set (E n))) →L[ℝ]
      Lp ℂ 2 (volume.restrict (Metric.ball x r)) := Lp.restrictOfSubsetL (μ := (volume : Measure (E n))) (F := ℂ) (p := 2) (hB.trans hSΩ)
  have hc : IsClosed {v : euclidH10 (Ω : Set (E n)) hΩ |
      ‖Q (euclidCoord (B := (Ω : Set (E n))) hΩ none v)‖ ≤ C * (1 + (n : ℝ)) * r ^ alpha n * ‖v‖} :=
    isClosed_le (Q.continuous.comp (euclidCoord (B := (Ω : Set (E n))) hΩ none).continuous).norm
      (continuous_const.mul continuous_norm)
  apply closure_minimal _ hc (dense_euclidJet hΩ u)
  rintro _ ⟨v, rfl⟩
  let w := toEuclidH10 hΩ v
  let φ := (v : E n → ℂ)
  let μ := (volume : Measure (E n)).restrict (Ω : Set (E n))
  have hv0 : MemLp φ 2 μ := (v.2.1.continuous.memLp_of_hasCompactSupport v.2.2.1).restrict Ω
  have hv1 : MemLp (fderiv ℝ φ) 2 μ :=
    ((v.2.1.fderiv_right (m := 1) (by simp)).continuous.memLp_of_hasCompactSupport
      (v.2.2.1.fderiv ℝ)).restrict Ω
  have hw := (h2Loc_smooth Ω v.2.1 v.2.2.1).1.2.2
  have hnorm0 : lpNorm φ 2 μ = ‖euclidCoord (B := (Ω : Set (E n))) hΩ none w‖ :=
    (Lp.norm_eq_lpNorm_of_ae_eq (ae_coord_toEuclidH10 hΩ none v)).symm
  have hnorm1 i : lpNorm (d1 φ i) 2 μ = ‖euclidCoord (B := (Ω : Set (E n))) hΩ (some i) w‖ :=
    (Lp.norm_eq_lpNorm_of_ae_eq (ae_coord_toEuclidH10 hΩ (some i) v)).symm
  have hvM i : MemLp (d1 φ i) 2 μ := (Lp.memLp _).ae_eq (ae_coord_toEuclidH10 hΩ (some i) v)
  let b := fun z => ∑ i, ‖d1 φ i z‖
  have hbEq : (∑ i, fun z => ‖d1 φ i z‖) = b := by
    funext z
    rw [Finset.sum_apply]
  have hbM : MemLp b 2 μ := by
    rw [← hbEq]
    exact memLp_finsetSum' Finset.univ (fun i _ => (hvM i).norm)
  have hb : lpNorm (fderiv ℝ φ) 2 μ ≤ lpNorm b 2 μ := by
    have h := lpNorm_le_mul_lpNorm_of_ae_le_mul (c := 1) hv1.aestronglyMeasurable hbM
      (.of_forall fun z => by
        rw [one_mul, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
        rw [← IH.ofCoords_fderiv (fderiv ℝ φ z)]
        exact IH.norm_ofCoords_le _)
    simpa only [one_mul] using h
  have hsum : lpNorm b 2 μ ≤ ∑ i, lpNorm (d1 φ i) 2 μ := by
    have h := lpNorm_sum_le (s := (Finset.univ : Finset (Fin n)))
      (fun i _ => (hvM i).norm) (show (1 : ℝ≥0∞) ≤ 2 by norm_num)
    simpa only [hbEq, lpNorm_norm (hvM _).aestronglyMeasurable] using h
  have htotal : lpNorm φ 2 μ + lpNorm (fderiv ℝ φ) 2 μ ≤ (1 + (n : ℝ)) * ‖w‖ := by
    rw [hnorm0, add_mul, one_mul]
    apply add_le_add (coordinate_norm_le hΩ w none)
    refine (hb.trans hsum).trans ?_
    simp only [hnorm1]
    exact (Finset.sum_le_sum (fun i _ => coordinate_norm_le hΩ w (some i))).trans_eq (by simp)
  have hQ : ‖Q (euclidCoord (B := (Ω : Set (E n))) hΩ none w)‖ = lpNorm φ 2 (volume.restrict (Metric.ball x r)) := by
    exact Lp.norm_eq_lpNorm_of_ae_eq ((Lp.coeFn_restrictOfSubsetL (μ := (volume : Measure (E n))) (hB.trans hSΩ) _).trans
      (ae_restrict_of_ae_restrict_of_subset (hB.trans hSΩ) (ae_coord_toEuclidH10 hΩ none v)))
  change ‖Q (euclidCoord (B := (Ω : Set (E n))) hΩ none w)‖ ≤ C * (1 + (n : ℝ)) * r ^ alpha n * ‖w‖
  rw [hQ]
  refine (hest x hr hB hv0 hv1 hw).trans ?_
  exact (mul_le_mul_of_nonneg_left htotal (by positivity)).trans_eq (by ring)

end LocalCalderon.Thm21.GB
