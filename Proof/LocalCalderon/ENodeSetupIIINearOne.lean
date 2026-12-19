module

public import Proof.LocalCalderon.Thm21Defs
public import Proof.LocalCalderon.Thm21CrossOps
import Proof.LocalCalderon.GreenBdAdmissibleSource
import Proof.LocalCalderon.GreenBdWeakEvaluation
import Proof.LocalCalderon.GreenBdH10Projection
import Proof.LocalCalderon.GreenBdScale
import Proof.LocalCalderon.GreenJoint
import Proof.LocalCalderon.GreenB0Reg
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib

@[expose] public section
noncomputable section

namespace LocalCalderon.Thm21.Geom
open Set _root_.Metric MeasureTheory Filter TopologicalSpace TauCeti
open scoped ContDiff Topology ENNReal NNReal
open GB GK0 Inhom _root_.LocalCalderon.Thm21.Cross

variable {n : ℕ}

private theorem integral_d1_zero {w : E n → ℂ} (hw : ContDiff ℝ ∞ w)
    (hwc : HasCompactSupport w) (i : Fin n) :
    (∫ x, d1 w i x) = 0 :=
  TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (hw.of_le (by simp)) hwc (axis i)

private theorem integrable_d1 {w : E n → ℂ} (hw : ContDiff ℝ ∞ w)
    (hwc : HasCompactSupport w) (i : Fin n) : Integrable (d1 w i) :=
  ((hw.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
    (hwc.fderiv_apply ℝ (axis i))

private theorem test_contDiff_mul {U : Opens (E n)} {a φ : E n → ℂ}
    (ha : ContDiffOn ℝ ∞ a U) (hφ : TestFn (U : Set (E n)) φ) :
    ContDiff ℝ ∞ (fun x => a x * φ x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact (ha.contDiffAt (U.isOpen.mem_nhds hx)).mul hφ.1.contDiffAt
  · have he := notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hφ.2.2 h))
    exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      (he.mono fun y hy => show a y * φ y = 0 from by simp [hy])

/-- Integration of a compact adjoint test against the constant one leaves only the
zeroth coefficient. -/
theorem integral_appT_eq_c {L : Op n} {U : Opens (E n)} (hL : L.Admissible U)
    {φ : E n → ℂ} (hφ : TestFn (U : Set (E n)) φ) :
    (∫ x, L.appT φ x) = ∫ x, L.c x * φ x := by
  let A := fun i k x => L.a x i k * φ x
  let B := fun i x => L.b x i * φ x
  have hA (i k) : ContDiff ℝ ∞ (A i k) := test_contDiff_mul (hL.1 i k) hφ
  have hB (i) : ContDiff ℝ ∞ (B i) := test_contDiff_mul (hL.2.1 i) hφ
  have hAc (i k) : HasCompactSupport (A i k) := hφ.2.1.mul_left
  have hBc (i) : HasCompactSupport (B i) := hφ.2.1.mul_left
  have hiA (i k) : Integrable (d2 (A i k) i k) := by
    exact integrable_d1 (((hA i k).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
      ((hAc i k).fderiv_apply ℝ (axis k)) i
  have hzA (i k) : (∫ x, d2 (A i k) i k x) = 0 := by
    exact integral_d1_zero (((hA i k).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
      ((hAc i k).fderiv_apply ℝ (axis k)) i
  have hiB (i) := integrable_d1 (hB i) (hBc i) i
  have hzB (i) := integral_d1_zero (hB i) (hBc i) i
  have hiC : Integrable (fun x => L.c x * φ x) := by
    have hmem := hL.2.2.1 _ hφ.2.2 hφ.2.1
    have hh := hφ.1.continuous.integrable_of_hasCompactSupport (μ := volume) hφ.2.1
    have hi := memLp_one_iff_integrable.mp (hmem.mul (r := 1) (memLp_one_iff_integrable.mpr (hh.restrict (s := tsupport φ))))
    change IntegrableOn (fun x => L.c x * φ x) (tsupport φ) volume at hi
    rw [← integrable_indicator_iff (isClosed_tsupport φ).measurableSet] at hi
    convert hi using 1
    funext x
    by_cases hx : x ∈ tsupport φ
    · rw [indicator_of_mem hx]
    · simp [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]
  have hI₁ : Integrable (fun x => ∑ i, ∑ k, d2 (A i k) i k x) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hiA i k
  have hI₂ : Integrable (fun x => ∑ i, d1 (B i) i x) :=
    integrable_finsetSum _ fun i _ => hiB i
  change (∫ x, -(∑ i, ∑ k, d2 (A i k) i k x) - ∑ i, d1 (B i) i x + L.c x * φ x) = _
  have hI : Integrable (fun x => -(∑ i, ∑ k, d2 (A i k) i k x) -
      ∑ i, d1 (B i) i x) := hI₁.neg.sub hI₂
  rw [integral_add hI hiC]
  have he : (∫ x, -(∑ i, ∑ k, d2 (A i k) i k x) - ∑ i, d1 (B i) i x) =
      -(∫ x, ∑ i, ∑ k, d2 (A i k) i k x) - ∫ x, ∑ i, d1 (B i) i x := by
    simpa only [Pi.sub_apply, Pi.neg_apply, integral_neg] using integral_sub hI₁.neg hI₂
  rw [he, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun k _ => hiA i k)),
    integral_finsetSum _ (fun i _ => hiB i)]
  have hzA' i : (∫ x, ∑ k, d2 (A i k) i k x) = 0 := by
    rw [integral_finsetSum _ (fun k _ => hiA i k)]
    simp [hzA]
  simp [hzA', hzB]

/-- Adding one to a correction with forcing opposite to the zeroth coefficient
gives a homogeneous weak solution where the forcing identity holds. -/
theorem homogeneous_of_correction {L : Op n} {U : Opens (E n)} (hL : L.Admissible U)
    {w F : E n → ℂ} (hw : VeryWeakSol L U w F)
    (hF : ∀ x ∈ U, F x = -L.c x) :
    VeryWeakSol L U (fun x => 1 + w x) 0 := by
  refine ⟨?_, ?_⟩
  · intro K hK hKc
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hKc.measure_lt_top (μ := volume)⟩
    exact (memLp_const (1 : ℂ)).add (hw.1 K hK hKc)
  · intro φ hφ hφc hφs
    let K := tsupport φ
    let T := L.appT φ
    have htest : TestFn (U : Set (E n)) φ := ⟨hφ, hφc, hφs⟩
    have hT := goodOp_appT hL U.isOpen
    obtain ⟨C, hC⟩ := hT.bdd φ htest
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hφc.measure_lt_top (μ := volume)⟩
    have hTop : MemLp T ⊤ (volume.restrict K) :=
      memLp_top_of_bound (hT.meas φ htest).restrict C (ae_restrict_of_ae hC)
    have hOne : IntegrableOn T K volume := hTop.integrable (by simp)
    have hMul : IntegrableOn (fun x => w x * T x) K volume :=
      (((hw.1 K hφs hφc).mul (r := 2) hTop).integrable (by norm_num))
    have hzero : ∀ x ∉ K, T x = 0 := hT.zero φ htest
    have hI₀ : Integrable T volume := by
      refine (integrable_indicator_iff (isClosed_tsupport φ).measurableSet).mpr hOne |>.congr
        (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, hzero x hx]
    have hI₁ : Integrable (fun x => w x * T x) volume := by
      refine (integrable_indicator_iff (isClosed_tsupport φ).measurableSet).mpr hMul |>.congr
        (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
      · change K.indicator (fun x => w x * T x) x = w x * T x
        rw [indicator_of_notMem hx, hzero x hx, mul_zero]
    have hsum :
        (∫ x, (1 + w x) * T x) = (∫ x, T x) + ∫ x, w x * T x := by
      simp_rw [add_mul, one_mul]
      exact integral_add hI₀ hI₁
    simp only [Pi.zero_apply, zero_mul, integral_zero]
    change (∫ x, (1 + w x) * T x) = 0
    rw [hsum, integral_appT_eq_c hL htest, hw.2 φ hφ hφc hφs]
    have he : (fun x => F x * φ x) = fun x => -(L.c x * φ x) := by
      funext x
      by_cases hx : x ∈ K
      · rw [hF x (hφs hx), neg_mul]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    rw [he, integral_neg, add_neg_cancel]

private theorem weak_zero_congr {L : Op n} {U : Opens (E n)} {u v : E n → ℂ}
    (hu : VeryWeakSol L U u 0) (he : u =ᵐ[volume.restrict U] v) :
    VeryWeakSol L U v 0 := by
  refine ⟨fun Q hQ hQc => (hu.1 Q hQ hQc).ae_eq (ae_restrict_of_ae_restrict_of_subset hQ he), ?_⟩
  intro φ hφ hφc hs
  rw [← hu.2 φ hφ hφc hs]
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' U.isOpen.measurableSet).mp he] with x hx
  by_cases hxU : x ∈ U
  · rw [hx hxU]
  · rw [Cross.appT_local L (notMem_tsupport_iff_eventuallyEq.mp (fun h => hxU (hs h))),
      mul_zero, mul_zero]

private theorem lpNorm_mono_restrict {f : E n → ℂ} {μ ν : Measure (E n)}
    (hf : MemLp f 2 μ) (hν : ν ≤ μ) : lpNorm f 2 ν ≤ lpNorm f 2 μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure f hν)

private theorem lpNorm_one_ball (hn : 0 < n) (x : E n) {r : ℝ} (hr : 0 < r) :
    lpNorm (fun _ : E n => (1 : ℂ)) 2 (volume.restrict (ball x r)) =
      (volume.real (ball (0 : E n) 1)) ^ (1/2 : ℝ) * r ^ ((n : ℝ)/2) := by
  have hμ : volume.restrict (ball x r) ≠ 0 := by
    intro h
    have hpos := isOpen_ball.measure_pos (volume : Measure (E n)) ⟨x, mem_ball_self hr⟩
    have he := congrArg (fun μ : Measure (E n) => μ univ) h
    simp only [Measure.restrict_apply_univ, FunLike.coe_zero, Pi.zero_apply] at he
    exact hpos.ne' he
  rw [lpNorm_const (by norm_num) hμ]
  rw [show ((2 : ℝ≥0∞).toReal)⁻¹ = (1/2 : ℝ) by norm_num]
  change ‖(1 : ℂ)‖ * (volume.restrict (ball x r)).real univ ^ (1/2 : ℝ) = _
  rw [norm_one, one_mul, Measure.real, Measure.restrict_apply_univ,
    ← Measure.real, volume_real_ball hn x hr, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast, ← Real.rpow_mul hr.le, mul_comm]
  congr 1
  ring

/-- A homogeneous family with an L² correction of order strictly better than
the square root of the ball volume contains a member nonzero at the center.
The homogeneous interior derivative estimate promotes that smallness to a
pointwise conclusion on a fixed fraction of the shrinking ball. -/
theorem local_solution_of_small_correction (hn : 2 ≤ n) {L : Op n} {U : Opens (E n)}
    (hL : L.Admissible U) {x₀ : E n} (hx₀ : x₀ ∈ U)
    {R D γ : ℝ} (hR : 0 < R) (hD : 0 ≤ D) (hγ : 0 < γ)
    (hsol : ∀ r ∈ Ioo 0 R, ∃ V : Opens (E n), (V : Set (E n)) = ball x₀ r ∧
      V ≤ U ∧ ∃ w : E n → ℂ, MemLp w 2 (volume.restrict V) ∧
        lpNorm w 2 (volume.restrict V) ≤ D * r ^ (γ + (n : ℝ)/2) ∧
        VeryWeakSol L V (fun x => 1 + w x) 0) :
    ∃ V : Opens (E n), x₀ ∈ V ∧ V ≤ U ∧
      ∃ u : E n → ℂ, ContDiffOn ℝ 1 u V ∧ VeryWeakSol L V u 0 ∧ u x₀ ≠ 0 := by
  obtain ⟨R₁, hR₁, hball⟩ := Metric.isOpen_iff.mp U.isOpen x₀ hx₀
  let S := closedBall x₀ (R₁ / 2)
  have hS : IsCompact S := isCompact_closedBall _ _
  have hSU : S ⊆ U := (closedBall_subset_ball (half_lt_self hR₁)).trans hball
  obtain ⟨R₂, hR₂, B₀, hB₀, hEval⟩ := veryWeak_compact_evaluation hn hL hS hSU
  let M := (volume.real (ball (0 : E n) 1)) ^ (1/2 : ℝ)
  have hM : 0 < M := by
    apply Real.rpow_pos_of_pos
    have hp := isOpen_ball.measure_pos (volume : Measure (E n)) ⟨0, mem_ball_self one_pos⟩
    exact ENNReal.toReal_pos hp.ne' isBounded_ball.measure_lt_top.ne
  let η : ℝ := 1 / 4
  have hη : 0 < η := by norm_num [η]
  let B := B₀ * η ^ (-(n : ℝ)/2) * (M + D) / η
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let θ := min η (1/(4*(B+1)))
  have hθ : 0 < θ := lt_min hη (by positivity)
  have hθB : B * θ ≤ 1/4 := by
    have h := (le_div_iff₀ (show 0 < 4*(B+1) by positivity)).mp (show θ ≤ (1 : ℝ)/(4*(B+1)) from min_le_right _ _)
    dsimp [θ] at *
    nlinarith
  let T := M * θ ^ ((n : ℝ)/2)
  have hT : 0 < T := mul_pos hM (Real.rpow_pos_of_pos hθ _)
  have hcont : ContinuousAt (fun r : ℝ => 2 * D * r ^ γ) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const 0 γ (Or.inr hγ.le))
  have hnice : ∀ᶠ r in 𝓝 (0 : ℝ), 2 * D * r ^ γ < T := by
    have hz : (fun r : ℝ => 2 * D * r ^ γ) 0 = 0 := by simp [Real.zero_rpow hγ.ne']
    rw [← hz] at hT
    exact hcont.eventually (gt_mem_nhds hT)
  obtain ⟨δ, hδ, hδnice⟩ := Metric.eventually_nhds_iff.mp hnice
  let r := min (min (R/2) (R₁/2)) (min (R₂/2) (min (δ/2) 1))
  have hr : 0 < r := lt_min (lt_min (half_pos hR) (half_pos hR₁))
    (lt_min (half_pos hR₂) (lt_min (half_pos hδ) one_pos))
  have hrR : r < R := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hR)
  have hrR₁ : r ≤ R₁/2 := (min_le_left _ _).trans (min_le_right _ _)
  have hrR₂ : r < R₂ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hR₂)
  have hrδ : r < δ := (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)).trans_lt
    (half_lt_self hδ)
  have hr1 : r ≤ 1 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hsmall := hδnice (by rw [dist_zero_right, Real.norm_of_nonneg hr.le]; exact hrδ)
  obtain ⟨V, hV, hVU, w, hwLp, hwBound, hweak⟩ := hsol r ⟨hr, hrR⟩
  let u₀ := fun x => 1 + w x
  let u := prep u₀
  have h₀ : x₀ ∈ V := by change x₀ ∈ (V : Set (E n)); rw [hV]; exact mem_ball_self hr
  let p : ℝ≥0 := n + 1
  have hp : 2 ≤ p := by dsimp [p]; exact_mod_cast (show 2 ≤ n + 1 by omega)
  have : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨by exact_mod_cast ((by norm_num : (1 : ℝ≥0) ≤ 2).trans hp)⟩
  have hnp : (n : ℝ≥0∞) < p := by dsimp [p]; exact_mod_cast Nat.lt_succ_self n
  have hLV := admissible_mono hL hVU
  obtain ⟨huc, hue⟩ := prep_contDiffOn hn hLV (u := u₀) hweak (fun _ _ _ => MemLp.zero)
    (W := V) Subset.rfl hp hnp (fun _ _ _ => MemLp.zero)
  refine ⟨V, h₀, hVU, u, huc, weak_zero_congr hweak hue, ?_⟩
  have : IsFiniteMeasure (volume.restrict (V : Set (E n))) := by
    rw [hV]
    exact ⟨by simpa using isBounded_ball.measure_lt_top (μ := (volume : Measure (E n)))⟩
  have hone : MemLp (fun _ : E n => (1 : ℂ)) 2 (volume.restrict V) := memLp_const _
  have huLp : MemLp u₀ 2 (volume.restrict V) := hone.add hwLp
  have hUpper : lpNorm u₀ 2 (volume.restrict V) ≤ (M+D) * r ^ ((n : ℝ)/2) := by
    have h1 := lpNorm_add_le (g := w) hone (by norm_num)
    change lpNorm u₀ 2 (volume.restrict V) ≤ _ at h1
    have honeNorm : lpNorm (fun _ : E n => (1 : ℂ)) 2 (volume.restrict V) =
        M * r ^ ((n : ℝ)/2) := by rw [hV, lpNorm_one_ball (by omega) x₀ hr]
    rw [honeNorm] at h1
    have hw' : lpNorm w 2 (volume.restrict V) ≤ D * r ^ ((n : ℝ)/2) := by
      rw [Real.rpow_add hr] at hwBound
      exact hwBound.trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right hD (Real.rpow_le_one hr.le hr1 hγ.le))
          (Real.rpow_nonneg hr.le _))
    exact h1.trans ((add_le_add le_rfl hw').trans_eq (by ring))
  have hgrad (x : E n) (hx : x ∈ ball x₀ (η*r)) : ‖fderiv ℝ u x‖ ≤ B/r := by
    have hηr : 0 < η*r := mul_pos hη hr
    have hc : closedBall x (η*r) ⊆ V := by
      intro y hy
      rw [hV, mem_ball]
      have h₁ := mem_closedBall.mp hy
      have h₂ := mem_ball.mp hx
      exact (dist_triangle y x x₀).trans_lt (by dsimp [η] at *; linarith)
    have hxS : x ∈ S := mem_closedBall.mpr ((mem_ball.mp hx).le.trans (by dsimp [η]; linarith))
    have h := hEval x hxS (η*r) ⟨hηr, (show η*r ≤ r by dsimp [η]; linarith).trans_lt hrR₂⟩
      hVU hc hweak
    have hLp := huLp.mono_measure (Measure.restrict_mono (ball_subset_closedBall.trans hc) le_rfl)
    rw [← lpNorm_two_eq_sqrt_integral_norm_sq hLp.aestronglyMeasurable] at h
    have hLp' := lpNorm_mono_restrict huLp (Measure.restrict_mono (ball_subset_closedBall.trans hc) le_rfl)
    have hsc : (η*r) ^ (-(n : ℝ)/2) * r ^ ((n : ℝ)/2) = η ^ (-(n : ℝ)/2) := by
      rw [Real.mul_rpow hη.le hr.le, mul_assoc, show -(n : ℝ)/2 = -((n : ℝ)/2) by ring,
        ← Real.rpow_add hr]
      simp
    have hg : (η*r) * ‖fderiv ℝ u x‖ ≤ B * η := by
      calc
        _ ≤ ‖u x‖ + (η*r) * ‖fderiv ℝ u x‖ := le_add_of_nonneg_left (norm_nonneg _)
        _ ≤ B₀ * (η*r) ^ (-(n : ℝ)/2) * lpNorm u₀ 2 (volume.restrict (ball x (η*r))) := h
        _ ≤ B₀ * (η*r) ^ (-(n : ℝ)/2) * ((M+D) * r ^ ((n : ℝ)/2)) :=
          mul_le_mul_of_nonneg_left (hLp'.trans hUpper) (by positivity)
        _ = B₀ * ((η*r) ^ (-(n : ℝ)/2) * r ^ ((n : ℝ)/2)) * (M+D) := by ring
        _ = _ := by rw [hsc]; exact (div_mul_cancel₀ _ hη.ne').symm
    exact (le_div_iff₀ hr).mpr (by
      apply le_of_mul_le_mul_left _ hη
      convert hg using 1 <;> ring)
  intro hz
  let b := ball x₀ (θ*r)
  have hbV : b ⊆ V := by rw [hV]; exact ball_subset_ball (by dsimp [θ, η]; nlinarith [min_le_left η (1/(4*(B+1)))])
  have hθr : 0 < θ*r := mul_pos hθ hr
  have hbη : b ⊆ ball x₀ (η*r) := ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le)
  have hb0 : x₀ ∈ b := mem_ball_self hθr
  have hb_small : ∀ x ∈ b, ‖u x‖ ≤ 1/4 := by
    intro x hx
    have hdiff : ∀ x ∈ b, DifferentiableAt ℝ u x := fun y hy =>
      (huc.contDiffAt (V.isOpen.mem_nhds (hbV hy))).differentiableAt (by norm_num)
    have h := (convex_ball x₀ (θ*r)).norm_image_sub_le_of_norm_fderiv_le
      hdiff (fun y hy => hgrad y (hbη hy)) hb0 hx
    rw [hz, sub_zero] at h
    refine h.trans ((mul_le_mul_of_nonneg_left
      (show ‖x-x₀‖ ≤ θ*r from (by simpa [dist_eq_norm] using (mem_ball.mp hx).le))
      (div_nonneg hB hr.le)).trans ?_)
    rw [show B/r*(θ*r) = B*θ by field_simp]
    exact hθB
  have ha := ae_restrict_of_ae_restrict_of_subset hbV hue
  have hnorm : ∀ᵐ x ∂(volume.restrict b), ‖(1 : ℂ)‖ ≤ 2 * ‖w x‖ := by
    filter_upwards [ha, ae_restrict_mem measurableSet_ball] with x hx hxb
    have hs := hb_small x hxb
    have h := norm_add_le (u x) (-w x)
    have hid : u x + -w x = 1 := by change prep u₀ x + -w x = _; rw [← hx]; dsimp [u₀]; abel
    rw [hid, norm_one, norm_neg] at h
    rw [norm_one]
    linarith
  have hlower := lpNorm_le_mul_lpNorm_of_ae_le_mul (f := fun _ : E n => (1 : ℂ))
    aestronglyMeasurable_const (hwLp.mono_measure (Measure.restrict_mono hbV le_rfl)) hnorm
  have hWb := lpNorm_mono_restrict hwLp (Measure.restrict_mono hbV le_rfl)
  have hne := (hlower.trans (mul_le_mul_of_nonneg_left (hWb.trans hwBound) (by norm_num : (0 : ℝ) ≤ 2)))
  change lpNorm (fun _ : E n => (1 : ℂ)) 2 (volume.restrict (ball x₀ (θ*r))) ≤
    2 * (D * r ^ (γ + (n : ℝ)/2)) at hne
  rw [lpNorm_one_ball (by omega) x₀ hθr, Real.mul_rpow hθ.le hr.le, Real.rpow_add hr] at hne
  have hbad : T * r ^ ((n : ℝ)/2) ≤ (2 * D * r ^ γ) * r ^ ((n : ℝ)/2) := by
    dsimp only [T, M]
    simpa only [mul_assoc] using hne
  exact (not_le_of_gt hsmall) (le_of_mul_le_mul_right hbad (Real.rpow_pos_of_pos hr _))

/-- A nonvanishing local solution exists for each admissible operator. The
coercive inverse acts on a fixed outer ball while the source support shrinks,
so its quantitative gain is uniform. -/
theorem local_nonzero_solution (hn : 2 ≤ n) {L : Op n} {U : Opens (E n)}
    (hL : L.Admissible U) {x₀ : E n} (hx₀ : x₀ ∈ U) :
    ∃ V : Opens (E n), x₀ ∈ V ∧ V ≤ U ∧
      ∃ u : E n → ℂ, ContDiffOn ℝ 1 u V ∧ VeryWeakSol L V u 0 ∧ u x₀ ≠ 0 := by
  obtain ⟨R, hR, hs⟩ := admissible_dirichlet_small_source hn hL hx₀
  let ρ := R / 2
  have hρ : 0 < ρ := half_pos hR
  obtain ⟨hBU, hSolve⟩ := hs ρ ⟨hρ, half_lt_self hR⟩
  let W : Opens (E n) := ⟨ball x₀ ρ, isOpen_ball⟩
  let S := closedBall x₀ (ρ/2)
  have hS : IsCompact S := isCompact_closedBall _ _
  have hSW : S ⊆ W := closedBall_subset_ball (half_lt_self hρ)
  obtain ⟨hB, C, hC, hRhs⟩ := hSolve hS hSW
  have hLW := admissible_mono hL hBU
  have hmem := hL.2.2.1 S (hSW.trans hBU) hS
  let B := (eLpNorm L.c ⊤ (volume.restrict S)).toReal
  have hB0 : 0 ≤ B := ENNReal.toReal_nonneg
  have hb : ∀ᵐ x ∂(volume.restrict S), ‖L.c x‖ ≤ B := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup L.c (volume.restrict S)] with x hx
    rw [← eLpNorm_exponent_top hmem.aestronglyMeasurable] at hx
    exact ENNReal.toReal_mono hmem.eLpNorm_ne_top hx
  let M := (volume.real (ball (0 : E n) 1)) ^ (1/2 : ℝ)
  have hM : 0 ≤ M := by positivity
  have hα : 0 < alpha n := by unfold alpha; split <;> norm_num
  apply local_solution_of_small_correction hn hL hx₀ (R := ρ/2) (D := C*B*M) (γ := alpha n)
    (half_pos hρ) (by positivity) hα
  intro r hr
  let V : Opens (E n) := ⟨ball x₀ r, isOpen_ball⟩
  have hVS : (V : Set (E n)) ⊆ S := ball_subset_closedBall.trans (closedBall_subset_closedBall hr.2.le)
  have hVW : V ≤ W := hVS.trans hSW
  have hν : volume.restrict (V : Set (E n)) ≤ volume.restrict S := Measure.restrict_mono hVS le_rfl
  have : IsFiniteMeasure (volume.restrict (V : Set (E n))) :=
    ⟨by simpa only [Measure.restrict_apply_univ, V, Opens.coe_mk] using isBounded_ball.measure_lt_top (μ := (volume : Measure (E n)))⟩
  let F := (V : Set (E n)).indicator (fun x => -L.c x)
  have hFv : MemLp (fun x => -L.c x) 2 (volume.restrict V) :=
    ((hmem.mono_measure hν).neg).mono_exponent (by simp)
  have hF : MemLp F 2 volume := (memLp_indicator_iff_restrict V.isOpen.measurableSet.nullMeasurableSet).mpr hFv
  have hF0 : ∀ x ∉ V, F x = 0 := fun x hx => indicator_of_notMem hx _
  have hFn : lpNorm F 2 volume ≤ B * (M * r ^ ((n : ℝ)/2)) := by
    have he : lpNorm F 2 volume = lpNorm (fun x => -L.c x) 2 (volume.restrict V) := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      exact congrArg ENNReal.toReal (eLpNorm_indicator_eq_eLpNorm_restrict V.isOpen.measurableSet.nullMeasurableSet)
    rw [he, ← lpNorm_one_ball (by omega) x₀ hr.1]
    exact lpNorm_le_mul_lpNorm_of_ae_le_mul hFv.aestronglyMeasurable (memLp_const (1 : ℂ))
      ((show ∀ᵐ x ∂(volume.restrict V), ‖L.c x‖ ≤ B from ae_mono hν hb).mono fun x hx => by simpa using hx)
  obtain ⟨w, hw, eqw⟩ := hRhs hr.1 hVS hF hF0
  let z : E n → ℂ := euclidCoord hB none w
  have hzLp : MemLp z 2 (volume.restrict W) := Lp.memLp _
  have hzNorm : lpNorm z 2 (volume.restrict W) = ‖euclidCoord hB none w‖ :=
    (Lp.norm_eq_lpNorm_of_ae_eq Filter.EventuallyEq.rfl).symm
  have hzBound : lpNorm z 2 (volume.restrict V) ≤ C * B * M * r ^ (alpha n + (n : ℝ)/2) := by
    calc
      _ ≤ lpNorm z 2 (volume.restrict W) :=
        lpNorm_mono_restrict hzLp (Measure.restrict_mono hVW le_rfl)
      _ = ‖euclidCoord hB none w‖ := hzNorm
      _ ≤ ‖w‖ := coordinate_norm_le hB w none
      _ ≤ C * r ^ alpha n * lpNorm F 2 volume := hw
      _ ≤ C * r ^ alpha n * (B * (M * r ^ ((n : ℝ)/2))) := mul_le_mul_of_nonneg_left hFn (mul_nonneg hC (Real.rpow_nonneg hr.1.le _))
      _ = _ := by rw [Real.rpow_add hr.1]; ring
  have hWeakV : VeryWeakSol L V z F := veryWeakSol_mono eqw hVW
  refine ⟨V, rfl, hVW.trans hBU, z, hzLp.mono_measure (Measure.restrict_mono hVW le_rfl), hzBound, ?_⟩
  exact homogeneous_of_correction (admissible_mono hLW hVW) hWeakV (fun x hx => indicator_of_mem hx _)

/-- Select a forward and a transpose solution nonvanishing on the same open
neighborhood of the interface point. -/
theorem local_caseIII_solutions (hn : 2 ≤ n) {L₁ L₂ : Op n} {U : Opens (E n)}
    (h₁ : L₁.Admissible U) (h₂ : L₂.Admissible U) {x₀ : E n} (hx₀ : x₀ ∈ U) :
    ∃ V : Opens (E n), x₀ ∈ V ∧ V ≤ U ∧ ∃ v u : E n → ℂ,
      ContDiffOn ℝ 1 v V ∧ ContDiffOn ℝ 1 u V ∧
      (∀ x ∈ V, v x ≠ 0) ∧ (∀ x ∈ V, u x ≠ 0) ∧
      (∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
        ∫ x, v x * L₁.app φ x = 0) ∧
      (∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
        ∫ x, u x * L₂.appT φ x = 0) := by
  obtain ⟨V₁, hx₁, hV₁, v, hv, hsolv, hv0⟩ :=
    local_nonzero_solution hn (PU.Lt_admissible U.isOpen h₁) hx₀
  obtain ⟨V₂, hx₂, hV₂, u, hu, hsolu, hu0⟩ := local_nonzero_solution hn h₂ hx₀
  let D := (V₁ : Set (E n)) ∩ v ⁻¹' ({0}ᶜ : Set ℂ)
  let D₂ := (V₂ : Set (E n)) ∩ u ⁻¹' ({0}ᶜ : Set ℂ)
  have hDo : IsOpen D := hv.continuousOn.isOpen_inter_preimage V₁.isOpen isClosed_singleton.isOpen_compl
  have hEo : IsOpen D₂ := hu.continuousOn.isOpen_inter_preimage V₂.isOpen isClosed_singleton.isOpen_compl
  let V : Opens (E n) := ⟨D ∩ D₂, hDo.inter hEo⟩
  have hV₁' : V ≤ V₁ := fun _ h => h.1.1
  have hV₂' : V ≤ V₂ := fun _ h => h.2.1
  refine ⟨V, ⟨⟨hx₁, hv0⟩, ⟨hx₂, hu0⟩⟩, hV₁'.trans hV₁, v, u, hv.mono hV₁', hu.mono hV₂',
    fun x hx => hx.1.2, fun x hx => hx.2.2, ?_, ?_⟩
  · intro φ hφ hφc hφs
    have he (x) := PU.Op.appT_Lt L₁ U.isOpen h₁.1 h₁.2.1 hφ (hφs.trans (hV₁'.trans hV₁)) x
    simpa only [he, Pi.zero_apply, zero_mul, integral_zero] using hsolv.2 φ hφ hφc (hφs.trans hV₁')
  · intro φ hφ hφc hφs
    simpa only [Pi.zero_apply, zero_mul, integral_zero] using hsolu.2 φ hφ hφc (hφs.trans hV₂')

end LocalCalderon.Thm21.Geom
