module

public import Proof.LocalCalderon.GreenBdUnitEvaluation
public import Proof.LocalCalderon.GreenBdAffine
import Proof.LocalCalderon.GreenBdJetScale
import Proof.LocalCalderon.InteriorH2
import Proof.LocalCalderon.ProductUCPTranspose
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open MeasureTheory Filter TopologicalSpace Metric Set TauCeti
open scoped ENNReal ContDiff Topology
open scoped Matrix.Norms.Elementwise

variable {n : ℕ}

/-- The physical-ball estimate for a normalized equation with uniformly bounded
coefficients and principal oscillation below the fixed threshold. -/
theorem normalized_ball_evaluation (hn : 2 ≤ n)
    {lam Λ B : ℝ} (hlam : 0 < lam) (hΛ : 0 ≤ Λ) (hB : 0 ≤ B) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ {A : Matrix (Fin n) (Fin n) ℝ},
      (∀ ξ : E n, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) →
      ∀ {x : E n} {r : ℝ}, 0 < r → r ≤ 1 →
      ∀ {Ω : Opens (E n)}, closedBall x r ⊆ Ω →
      ∀ {L : Op n} {m : E n → Matrix (Fin n) (Fin n) ℝ},
      L.Admissible Ω → SmoothElliptic Ω m → (∀ y ∈ Ω, L.a y = cplx (m y)) →
      (∀ y ∈ ball x r, ∀ i j, |m y i j - A i j| ≤ δ) →
      (∀ y ∈ ball x r, ∀ i j, |m y i j| ≤ Λ) →
      (∀ᵐ y ∂volume.restrict (ball x r), ∀ i, ‖L.b y i‖ ≤ B) →
      (∀ᵐ y ∂volume.restrict (ball x r), ‖L.c y‖ ≤ B) →
      ∀ {u : E n → ℂ} {Du : E n → E n →L[ℝ] ℂ} {D2u : E n → E n →L[ℝ] E n →L[ℝ] ℂ},
      H2Loc Ω u Du D2u →
      (∀ᵐ y ∂volume.restrict (Ω : Set (E n)), L.jet u Du D2u y = 0) →
      ContDiffOn ℝ 1 u Ω →
      ‖u x‖ + r * ‖fderiv ℝ u x‖ ≤
        C * r ^ (-(n : ℝ) / 2) * Real.sqrt (∫ y in ball x r, ‖u y‖ ^ 2) := by
  obtain ⟨δ, hδ, C, hC, hunit⟩ := normalized_unit_evaluation hn (0 : E n) hlam hΛ hB
  refine ⟨δ, hδ, C, hC, ?_⟩
  intro A hA x r hr hr1 Ω hΩ L m hL hm hprincipal hosc hbound hbB hcB u Du D2u hu heq hreg
  let Φ := affine x r
  let V : Opens (E n) := ⟨Φ ⁻¹' (Ω : Set (E n)), Ω.isOpen.preimage (affine_contDiff x r).continuous⟩
  have hmaps : MapsTo Φ V Ω := fun _ hz => hz
  let N : Op n := ⟨L.a ∘ Φ, fun z i => (r : ℂ) * L.b (Φ z) i, fun z => (r : ℂ)^2 * L.c (Φ z)⟩
  have hm' : SmoothElliptic V (m ∘ Φ) :=
    ⟨fun i j => (hm.1 i j).comp (affine_contDiff x r).contDiffOn hmaps,
      fun z hz => hm.2 _ (hmaps hz)⟩
  have hp' : ∀ z ∈ V, N.a z = cplx ((m ∘ Φ) z) := fun z hz => hprincipal _ (hmaps hz)
  have hMem {K : Set (E n)} (hK : IsCompact K) (hKV : K ⊆ V) {f : E n → ℂ}
      (hf : MemLp f ⊤ (volume.restrict (Φ '' K))) :
      MemLp (f ∘ Φ) ⊤ (volume.restrict K) :=
    (affine_memLp_pullback (x := x) hr hf).mono_measure
      (Measure.restrict_mono (subset_preimage_image _ _) le_rfl)
  have hc' : LInfLoc V N.c := by
    intro K hKV hK
    exact (hMem hK hKV (hL.2.2.1 _ ((hmaps.mono_left hKV).image_subset)
      (hK.image (affine_contDiff x r).continuous))).const_mul _
  have hN : N.Admissible V :=
    ⟨fun i j => (hL.1 i j).comp (affine_contDiff x r).contDiffOn hmaps,
      fun i => contDiffOn_const.mul ((hL.2.1 i).comp (affine_contDiff x r).contDiffOn hmaps),
      hc', fun _ => 1, m ∘ Φ, contDiffOn_const, fun _ _ => one_ne_zero, hm',
      fun z hz => by rw [hp' z hz, one_smul]⟩
  have hball : Φ ⁻¹' ball x r = ball (0 : E n) 1 := by
    simpa only [mul_one] using affine_preimage_ball x hr 1
  have hclosed : Φ ⁻¹' closedBall x r = closedBall (0 : E n) 1 := by
    simpa only [mul_one] using affine_preimage_closedBall x hr 1
  have hcl : closedBall (0 : E n) 1 ⊆ V := fun z hz => hΩ (by rwa [← hclosed] at hz)
  have hbr : ball (0 : E n) 1 ⊆ V := ball_subset_closedBall.trans hcl
  have ha : AEStronglyMeasurable (m ∘ Φ) (volume.restrict (ball (0 : E n) 1)) := by
    have hmcont : ContinuousOn (m ∘ Φ) (V : Set (E n)) := by
      intro z hz
      exact continuousWithinAt_pi.2 fun i => continuousWithinAt_pi.2 fun j =>
        (hm'.1 i j).continuousOn z hz
    letI : PseudoMetrizableSpace (Matrix (Fin n) (Fin n) ℝ) :=
      inferInstanceAs (PseudoMetrizableSpace (Fin n → Fin n → ℝ))
    exact (hmcont.mono hbr).aestronglyMeasurable measurableSet_ball
  have hbm i : MemLp (fun z => N.b z i) ⊤ (volume.restrict (ball (0 : E n) 1)) := by
    have hc₁ := PU.lInfLoc_of_continuousOn (hN.2.1 i).continuousOn (closedBall (0 : E n) 1) hcl
      (isCompact_closedBall (0 : E n) 1)
    exact hc₁.mono_measure (Measure.restrict_mono ball_subset_closedBall le_rfl)
  have hcm : MemLp N.c ⊤ (volume.restrict (ball (0 : E n) 1)) :=
    (hc' _ hcl (isCompact_closedBall (0 : E n) 1)).mono_measure
      (Measure.restrict_mono ball_subset_closedBall le_rfl)
  have hb' := affine_ae_pullback (x := x) hr hbB
  have hcB' := affine_ae_pullback (x := x) hr hcB
  rw [hball] at hb' hcB'
  have hrnorm : ‖(r : ℂ)‖ = r := by simp [Complex.norm_real, abs_of_pos hr]
  have hb'' : ∀ᵐ z ∂volume.restrict (ball (0 : E n) 1), ∀ i, ‖N.b z i‖ ≤ B :=
    hb'.mono fun z hz i => by
      change ‖(r : ℂ) * L.b (Φ z) i‖ ≤ B
      rw [norm_mul, hrnorm]
      exact (mul_le_mul_of_nonneg_left (hz i) hr.le).trans (mul_le_of_le_one_left hB hr1)
  have hcB'' : ∀ᵐ z ∂volume.restrict (ball (0 : E n) 1), ‖N.c z‖ ≤ B :=
    hcB'.mono fun z hz => by
      change ‖(r : ℂ)^2 * L.c (Φ z)‖ ≤ B
      rw [norm_mul, norm_pow, hrnorm]
      have hr2 : r ^ 2 ≤ 1 := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr1)]
      exact (mul_le_mul_of_nonneg_left hz (sq_nonneg _)).trans (mul_le_of_le_one_left hB hr2)
  have hco : UnitCoefficientBounds 0 N (m ∘ Φ) A δ Λ B :=
    ⟨ha, .of_forall (fun z hz => hosc (Φ z) (by rwa [← hball] at hz)),
      .of_forall (fun z hz => hbound (Φ z) (by rwa [← hball] at hz)), hbm, hcm, hb'', hcB''⟩
  have hEq' : ∀ᵐ z ∂volume.restrict (V : Set (E n)),
      N.jet (u ∘ Φ) (fun z => r • Du (Φ z)) (fun z => r ^ 2 • D2u (Φ z)) z = 0 := by
    filter_upwards [affine_ae_pullback (x := x) hr heq] with z hz
    have hIdent : N.jet (u ∘ Φ) (fun z => r • Du (Φ z)) (fun z => r ^ 2 • D2u (Φ z)) z =
        (r : ℂ)^2 * L.jet u Du D2u (Φ z) := by
      have hd (i : Fin n) : (r • Du (Φ z)) (axis i) = r • Du (Φ z) (axis i) := rfl
      have hh (i j : Fin n) :
          (r ^ 2 • D2u (Φ z)) (axis i) (axis j) = r ^ 2 • D2u (Φ z) (axis i) (axis j) := rfl
      simp only [N, Op.jet, Function.comp_apply, hd, hh, Complex.real_smul,
        Complex.ofReal_pow, mul_add, mul_neg, Finset.mul_sum]
      congr 1
      · congr 1
        · congr 1
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          ring
        · refine Finset.sum_congr rfl fun i _ => ?_
          ring
      · ring
    rw [hIdent, hz, mul_zero]
  have hest := hunit hA hcl hN hp' hco (affine_h2 hr hmaps hu) hEq'
    (hreg.comp ((affine_contDiff x r).of_le (by simp)).contDiffOn hmaps)
  have hux : x ∈ Ω := hΩ (mem_closedBall_self hr.le)
  have hdiff := (hreg.contDiffAt (Ω.isOpen.mem_nhds hux)).differentiableAt one_ne_zero
  have hf : MemLp (u ∘ Φ) 2 (volume.restrict (ball (0 : E n) 1)) := by
    rw [← hball]
    exact affine_memLp_pullback (x := x) hr
      ((hu.1.1 _ hΩ (isCompact_closedBall x r)).mono_measure
        (Measure.restrict_mono ball_subset_closedBall le_rfl))
  have hnrm : lpNorm (u ∘ Φ) 2 (volume.restrict (ball (0 : E n) 1)) =
      Real.sqrt (∫ z in ball (0 : E n) 1, ‖u (Φ z)‖ ^ 2) := by
    change _ = Real.sqrt (∫ z, ‖(u ∘ Φ) z‖ ^ 2 ∂volume.restrict (ball (0 : E n) 1))
    rw [int_sq_eq_gen hf, Real.sqrt_sq (ENNReal.toReal_nonneg)]
    rfl
  change ‖(u ∘ Φ) 0‖ + ‖fderiv ℝ (u ∘ Φ) 0‖ ≤ C * lpNorm (u ∘ Φ) 2 (volume.restrict (ball (0 : E n) 1)) at hest
  rw [hnrm] at hest
  apply first_order_of_unit_ball_estimate hdiff hr
  simpa only [Function.comp_def, Φ, affine, add_comm _ x, smul_zero, zero_add, add_zero] using hest

end LocalCalderon.Thm21.GB
