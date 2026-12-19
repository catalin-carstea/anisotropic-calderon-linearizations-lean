module
public import Proof.LocalCalderon.GreenBdAlpha
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic

-- Adapted from papers/calderon-theorem-1-1/batches/scratch/work/Proof/CalderonN/EuclideanVolume.lean (calderon-theorem-1-1)
@[expose] public section
noncomputable section
open Set Metric MeasureTheory
open scoped Pointwise ENNReal
namespace LocalCalderon.Thm21.GB
variable {n : ℕ}

private theorem image_translate_ball_zero (x : E n) (r : ℝ) :
    (fun z => x + z) '' ball (0 : E n) r = ball x r := by
  ext z
  constructor
  · rintro ⟨v,hv,rfl⟩
    simpa [Metric.mem_ball,dist_eq_norm] using hv
  · intro hz
    refine ⟨z-x,?_,by change x+(z-x) = z; rw [add_comm,sub_add_cancel]⟩
    simpa [Metric.mem_ball,dist_eq_norm] using hz

/-- Change of variables for a translation and positive dilation of a ball. -/
theorem setIntegral_comp_affine_ball
    (f : E n → ℝ) (x : E n) {s : ℝ} (hs : 0 < s) (r : ℝ) :
    (∫ z in ball (0 : E n) r, f (x + s • z)) =
      (s ^ n)⁻¹ * ∫ z in ball x (s*r), f z := by
  let T := Homeomorph.addLeft x
  let D := ball x (s*r)
  have hEq : T '' (s • ball (0 : E n) r) = D := by
    rw [_root_.smul_ball hs.ne',smul_zero,Real.norm_eq_abs,abs_of_pos hs]
    exact image_translate_ball_zero x (s*r)
  have hPre : T ⁻¹' D = s • ball (0 : E n) r := by
    rw [← hEq,preimage_image_eq _ T.injective]
  have hTrans : (∫ z in s • ball (0 : E n) r, f (x+z)) = ∫ z in D, f z := by
    have ht := (measurePreserving_add_left (volume : Measure (E n)) x).setIntegral_preimage_emb
      T.measurableEmbedding f D
    change (∫ z in T ⁻¹' D, f (x+z)) = _ at ht
    rw [hPre] at ht
    exact ht
  have hdim : Module.finrank ℝ (E n) = n := by simp [E]
  change (∫ z in ball (0 : E n) r, (fun v => f (x+v)) (s • z)) = _
  rw [Measure.setIntegral_comp_smul_of_pos volume (fun v => f (x+v)) (ball (0 : E n) r) hs,
    hdim,hTrans,smul_eq_mul]

/-- Transfer a unit-ball evaluation estimate and a physical L² bound to the correct
power of the physical radius. This applies to complex-valued functions. -/
theorem norm_le_rpow_of_rescaled_L2_bound {f : E n → ℂ} (x : E n)
    {r C D β : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hL : (∫ z in ball x (r / 2), ‖f z‖ ^ 2) ≤ C * r ^ (2 * β + (n : ℝ)))
    (hPoint : ‖f x‖ ≤ D * Real.sqrt (∫ z in ball (0 : E n) (1 / 2), ‖f (x + r • z)‖ ^ 2)) :
    ‖f x‖ ≤ D * Real.sqrt C * r ^ β := by
  have hscale : (r ^ n)⁻¹ * (C * r ^ (2 * β + (n : ℝ))) = C * r ^ (2 * β) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hr.le]
    calc
      _ = C * (r ^ (-(n : ℝ)) * r ^ (2 * β + (n : ℝ))) := by ring
      _ = _ := by
        rw [← Real.rpow_add hr]
        congr 2
        ring
  have hbound :
      (∫ z in ball (0 : E n) (1 / 2), ‖f (x + r • z)‖ ^ 2) ≤ C * r ^ (2 * β) := by
    rw [setIntegral_comp_affine_ball (fun z => ‖f z‖ ^ 2) x hr, mul_one_div, ← hscale]
    exact mul_le_mul_of_nonneg_left hL (by positivity)
  apply hPoint.trans
  calc
    _ ≤ D * Real.sqrt (C * r ^ (2 * β)) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hbound) hD
    _ = _ := by
      rw [Real.sqrt_mul hC, Real.sqrt_eq_rpow (r ^ (2 * β)),
        ← Real.rpow_mul hr.le, mul_assoc]
      have he : 2 * (β * (1 / 2)) = β := by ring
      rw [he]
      ring

/-- A unit-ball evaluation estimate scales to a physical ball with the
usual factor `r^(-n/2)`. The unit estimate is supplied by the PDE analysis. -/
theorem norm_le_of_unit_ball_estimate {f : E n → ℂ} (x : E n)
    {r D : ℝ} (hr : 0 < r)
    (hPoint : ‖f x‖ ≤ D * Real.sqrt (∫ z in ball (0 : E n) (1 : ℝ), ‖f (x + r • z)‖ ^ 2)) :
    ‖f x‖ ≤ D * r ^ (-(n : ℝ) / 2) *
      Real.sqrt (∫ z in ball x r, ‖f z‖ ^ 2) := by
  have h := hPoint
  rw [setIntegral_comp_affine_ball (fun z => ‖f z‖ ^ 2) x hr, mul_one] at h
  have hrpow : Real.sqrt ((r ^ n)⁻¹) = r ^ (-(n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_neg hr.le, ← Real.rpow_mul hr.le]
    congr 1
    ring
  rwa [Real.sqrt_mul (inv_nonneg.mpr (pow_nonneg hr.le n)), hrpow, ← mul_assoc] at h

/-- Euclidean volume of balls, with its explicit power of the radius. -/
theorem volume_real_ball (hn : 0 < n) (y : E n) {r : ℝ} (hr : 0 < r) :
    (volume : Measure (E n)).real (ball y r) =
      r ^ n * (volume : Measure (E n)).real (ball 0 1) := by
  let : NeZero n := ⟨hn.ne'⟩
  rw [measureReal_def, Measure.addHaar_ball (volume : Measure (E n)) y hr.le,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  simp only [E, finrank_euclideanSpace, Fintype.card_fin, measureReal_def]

end LocalCalderon.Thm21.GB
