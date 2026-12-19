module

public import Proof.LocalCalderon.GreenBdGreenOperator
public import Proof.LocalCalderon.GreenBdScale
import Proof.LocalCalderon.GreenBdWeakEvaluation
import Proof.LocalCalderon.InhomUniform
import Proof.LocalCalderon.InteriorH2
import TauCeti.MeasureTheory.Function.PreciseRepresentative
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open MeasureTheory Filter TopologicalSpace Metric Set
open LocalCalderon.Thm21.GK0
open TauCeti.MeasureTheory
open scoped ENNReal ContDiff NNReal

variable {n : ℕ}

/-- Data supported away from a fixed compact observation region produce a
locally bounded homogeneous correction. The small observation ball contributes
its volume to the resulting (L^2) estimate. -/
theorem green_shell_l2_on_ball (hn : 2 ≤ n) {L : Op n} {U : Opens (E n)}
    (hL : L.Admissible U) {G : P n → ℂ} (hG : GreenKernel L U G)
    {A K : Set (E n)} (hA : IsCompact A) (hAU : A ⊆ U)
    {V : Opens (E n)} (hV : V ≤ U) (hK : IsCompact K) (hKV : K ⊆ V) :
    ∃ C ≥ (0 : ℝ), ∀ {e : E n → ℂ}, AdmD A e → (∀ z ∈ V, e z = 0) →
      ∀ {x : E n} {r : ℝ}, 0 < r → ball x r ⊆ K →
        lpNorm (kernelOp U G e) 2 (volume.restrict (ball x r)) ≤
          C * r ^ ((n : ℝ) / 2) * lpNorm e 2 volume := by
  obtain ⟨R, hR, C, hC, hest⟩ := veryWeak_compact_evaluation hn hL hK (hKV.trans hV)
  obtain ⟨S, hS, hSV, d, hd, hball⟩ := Inhom.compact_ball_neighborhood hK hKV
  let t := min (R / 2) d
  have ht : 0 < t := lt_min (half_pos hR) hd
  have htR : t < R := (min_le_left _ _).trans_lt (half_lt_self hR)
  have hB x (hx : x ∈ K) : closedBall x t ⊆ S :=
    (closedBall_subset_closedBall (min_le_right _ _)).trans (hball x hx)
  have hOp := green_solOp hG hA hAU
  obtain ⟨D, hD⟩ := hOp.bd S (hSV.trans hV) hS
  let M := C * t ^ (-(n : ℝ) / 2) * max D 0
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let E₀ := Real.sqrt ((volume : Measure (E n)).real (ball 0 1))
  refine ⟨M * E₀, by positivity, ?_⟩
  intro e he he0 x r hr hsub
  let u := kernelOp U G e
  have hsol := hOp.sol e he
  have hVsol : VeryWeakSol L V u 0 := by
    refine ⟨l2Loc_mono hsol.1 hV, ?_⟩
    intro φ hφ hφc hs
    rw [hsol.2 φ hφ hφc (hs.trans hV)]
    simp only [Pi.zero_apply, zero_mul, integral_zero]
    apply integral_eq_zero_of_ae
    exact .of_forall fun y => by
      change e y * φ y = 0
      by_cases hy : y ∈ V
      · rw [he0 y hy, zero_mul]
      · rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hs h)), mul_zero]
  have hpoint y (hy : y ∈ K) : ‖prep u y‖ ≤ M * lpNorm e 2 volume := by
    have hyt := (hB y hy).trans hSV
    have hnorm := hest y hy t ⟨ht, htR⟩ hV hyt hVsol
    have hbS := ball_subset_closedBall.trans (hB y hy)
    have hSm := hsol.1 S (hSV.trans hV) hS
    have hBm := hSm.mono_measure (Measure.restrict_mono hbS le_rfl)
    have hnormB : Real.sqrt (∫ z in ball y t, ‖u z‖ ^ 2) =
        (eLpNorm u 2 (volume.restrict (ball y t))).toReal := by
      change Real.sqrt (∫ z, ‖u z‖ ^ 2 ∂volume.restrict (ball y t)) = _
      rw [int_sq_eq_gen hBm, Real.sqrt_sq ENNReal.toReal_nonneg]
    rw [hnormB] at hnorm
    have hle := (ENNReal.toReal_mono hSm.eLpNorm_ne_top (eLpNorm_mono_measure u
      (Measure.restrict_mono hbS le_rfl))).trans
      (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top he.1.eLpNorm_ne_top) (hD e he))
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal'] at hle
    change _ ≤ max D 0 * lpNorm e 2 volume at hle
    exact ((le_add_of_nonneg_right (mul_nonneg ht.le (norm_nonneg _))).trans hnorm).trans
      ((mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by dsimp [M]; ring))
  have hae : u =ᵐ[volume.restrict (V : Set (E n))] prep u :=
    ae_eq_restrict_preciseRepresentative V.isOpen
      (l2Loc_locallyIntegrableOn V.isOpen hVsol.1)
  have hvB : ball x r ⊆ V := hsub.trans hKV
  have hb : ∀ᵐ y ∂volume.restrict (ball x r), ‖u y‖ ≤ M * lpNorm e 2 volume := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hvB hae,
      ae_restrict_mem measurableSet_ball] with y hy hyB
    rw [hy]
    exact hpoint y (hsub hyB)
  have huc : MemLp u 2 (volume.restrict (ball x r)) :=
    ((hsol.1 K (hKV.trans hV) hK).mono_measure
      (Measure.restrict_mono hsub le_rfl))
  have hconst : 0 ≤ M * lpNorm e 2 volume := mul_nonneg hM lpNorm_nonneg
  have hZ : (∫ y in ball x r, ‖u y‖ ^ 2) ≤
      (M * lpNorm e 2 volume) ^ 2 * (volume : Measure (E n)).real (ball x r) := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    haveI : IsFiniteMeasure ((volume : Measure (E n)).restrict (ball x r)) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    exact integral_mono_ae huc.norm.integrable_sq
      (integrable_const _)
      (hb.mono fun y hy => pow_le_pow_left₀ (norm_nonneg _) hy 2)
  have hEq : lpNorm u 2 (volume.restrict (ball x r)) =
      Real.sqrt (∫ y in ball x r, ‖u y‖ ^ 2) := by
    change _ = Real.sqrt (∫ y, ‖u y‖ ^ 2 ∂volume.restrict (ball x r))
    rw [int_sq_eq_gen huc, Real.sqrt_sq ENNReal.toReal_nonneg]
    rfl
  change lpNorm u 2 (volume.restrict (ball x r)) ≤ _
  rw [hEq]
  refine (Real.sqrt_le_sqrt hZ).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hconst, volume_real_ball (by omega) x hr,
    Real.sqrt_mul (pow_nonneg hr.le _)]
  have hp : Real.sqrt (r ^ n) = r ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    congr 1
    ring
  rw [hp]
  dsimp [E₀]
  ring

end LocalCalderon.Thm21.GB
