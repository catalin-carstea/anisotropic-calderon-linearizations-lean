module

public import Proof.LocalCalderon.CollarD4IdxCS
import Mathlib

/-! # D4 index bound: the one-dimensional lower bound in a parallel frame -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Idx
open Set Filter Topology MeasureTheory LocalCalderon.Thm21 LocalCalderon.Thm21.Geom.D1
open scoped ContDiff
variable {n : ℕ}

theorem cd_sub (G : MetricField n) (c : ℝ → E n) {U W : ℝ → E n} {t : ℝ}
    (hU : DifferentiableAt ℝ U t) (hW : DifferentiableAt ℝ W t) :
    cd G c (fun s => U s - W s) t = cd G c U t - cd G c W t := by
  unfold cd
  rw [deriv_fun_sub hU hW, cc_chr_sub_right]
  abel

theorem lin_left (a I : ℝ) : ∫ x in (0 : ℝ)..1 / 4, (a / 2 - x * I) = a / 8 - I / 32 := by
  rw [intervalIntegral.integral_sub (by simp) (by apply Continuous.intervalIntegrable; fun_prop)]
  simp [intervalIntegral.integral_mul_const, integral_id]
  ring

theorem lin_right (a I : ℝ) : ∫ x in (3 / 4 : ℝ)..1, (a / 2 - (1 - x) * I) = a / 8 - I / 32 := by
  have h : ∫ x in (3 / 4 : ℝ)..1, (1 - x) = 1 / 32 := by
    rw [intervalIntegral.integral_sub (by simp) (by apply Continuous.intervalIntegrable; fun_prop)]
    simp [integral_id]; norm_num
  rw [intervalIntegral.integral_sub (by simp) (by apply Continuous.intervalIntegrable; fun_prop)]
  simp [intervalIntegral.integral_mul_const, h]
  ring

namespace CurveOK
variable {G : MetricField n} {c : ℝ → E n} (hc : CurveOK G c)
  (hsym : ∀ t ∈ Icc (0 : ℝ) 1, (G (c t)).transpose = G (c t))
  {V : ℝ → E n} (hV : ContDiff ℝ 1 V) (hDV : ContinuousOn (cd G c V) (Icc 0 1))
include hc hsym hV hDV

theorem cd_sub_cont {W : ℝ → E n} (hW : ContDiff ℝ 1 W) (hDW : ContinuousOn (cd G c W) (Icc 0 1)) :
    ContinuousOn (cd G c (fun s => V s - W s)) (Icc 0 1) := by
  have : cd G c (fun s => V s - W s) = fun t => cd G c V t - cd G c W t := by
    funext t
    exact cd_sub G c (hV.differentiable (by simp) t) (hW.differentiable (by simp) t)
  rw [this]
  exact hDV.sub hDW

theorem gIn_nonneg' {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (v : E n) : 0 ≤ gIn G (c t) v v :=
  hc.nonneg t ht v

theorem sq_le_two {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (V' U : E n) :
    gIn G (c t) (V' - U) (V' - U) ≤ 2 * gIn G (c t) V' V' + 2 * gIn G (c t) U U := by
  have h := hc.nonneg t ht (V' + U)
  have hs := cc_gIn_symm G (c t) (hsym t ht)
  simp only [cc_gIn_sub_left, cc_gIn_sub_right, cc_gIn_add_left, cc_gIn_add_right] at h ⊢
  rw [hs U V'] at h ⊢
  linarith

theorem int_mono {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∫ s in (0 : ℝ)..t, gIn G (c s) (cd G c V s) (cd G c V s)) ≤
      ∫ s in (0 : ℝ)..1, gIn G (c s) (cd G c V s) (cd G c V s) := by
  have hcont := hc.continuousOn_gIn hDV hDV
  refine intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 ?_ ?_
  · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun s hs => ?_)
    exact hc.nonneg s ⟨hs.1.le, hs.2⟩ _
  · exact (hcont.intervalIntegrable_of_Icc zero_le_one)

theorem lower_left {W : ℝ → E n} (hW : ContDiff ℝ 1 W)
    (hW0 : ∀ t ∈ Icc (0 : ℝ) 1, cd G c W t = 0) (hWV : W 0 = V 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 / 2) * gIn G (c 0) (V 0) (V 0) - t * ∫ s in (0 : ℝ)..1, gIn G (c s) (cd G c V s) (cd G c V s) ≤
      gIn G (c t) (V t) (V t) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hDW : ContinuousOn (cd G c W) (Icc 0 1) := continuousOn_const.congr (fun s hs => hW0 s hs)
  have hU := hV.sub hW
  have hDU := hc.cd_sub_cont hsym hV hDV hW hDW
  have hU0 : (fun s => V s - W s) 0 = 0 := by simp [hWV]
  have hcs := hc.cs_left hsym hU hDU hU0 ht
  have hcdU : ∀ s ∈ Icc (0 : ℝ) 1, cd G c (fun s => V s - W s) s = cd G c V s := by
    intro s hs
    rw [cd_sub G c (hV.differentiable (by simp) s) (hW.differentiable (by simp) s), hW0 s hs, sub_zero]
  have hint : (∫ s in (0 : ℝ)..t, gIn G (c s) (cd G c (fun s => V s - W s) s)
      (cd G c (fun s => V s - W s) s)) =
      ∫ s in (0 : ℝ)..t, gIn G (c s) (cd G c V s) (cd G c V s) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1] at hs
    simp only [hcdU s ⟨hs.1, hs.2.trans ht.2⟩]
  rw [hint] at hcs
  have hI := hc.int_mono hsym hV hDV ht
  have hWt : gIn G (c t) (W t) (W t) = gIn G (c 0) (V 0) (V 0) := by
    rw [hc.norm_par hW hW0 ht, hWV]
  have hsq := hc.sq_le_two hsym hV hDV ht (V t) (V t - W t)
  have hWe : V t - (V t - W t) = W t := by abel
  rw [hWe, hWt] at hsq
  have : t * ∫ s in (0 : ℝ)..t, gIn G (c s) (cd G c V s) (cd G c V s) ≤
      t * ∫ s in (0 : ℝ)..1, gIn G (c s) (cd G c V s) (cd G c V s) :=
    mul_le_mul_of_nonneg_left hI ht.1
  linarith

theorem lower_right {W : ℝ → E n} (hW : ContDiff ℝ 1 W)
    (hW0 : ∀ t ∈ Icc (0 : ℝ) 1, cd G c W t = 0) (hWV : W 1 = V 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 / 2) * gIn G (c 1) (V 1) (V 1) - (1 - t) *
      ∫ s in (0 : ℝ)..1, gIn G (c s) (cd G c V s) (cd G c V s) ≤ gIn G (c t) (V t) (V t) := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hDW : ContinuousOn (cd G c W) (Icc 0 1) := continuousOn_const.congr (fun s hs => hW0 s hs)
  have hU := hV.sub hW
  have hDU := hc.cd_sub_cont hsym hV hDV hW hDW
  have hU1 : (fun s => V s - W s) 1 = 0 := by simp [hWV]
  have hcs := hc.cs_right hsym hU hDU hU1 ht
  have hcdU : ∀ s ∈ Icc (0 : ℝ) 1, cd G c (fun s => V s - W s) s = cd G c V s := by
    intro s hs
    rw [cd_sub G c (hV.differentiable (by simp) s) (hW.differentiable (by simp) s), hW0 s hs, sub_zero]
  have hint : (∫ s in t..1, gIn G (c s) (cd G c (fun s => V s - W s) s)
      (cd G c (fun s => V s - W s) s)) =
      ∫ s in t..1, gIn G (c s) (cd G c V s) (cd G c V s) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.2] at hs
    simp only [hcdU s ⟨ht.1.trans hs.1, hs.2⟩]
  rw [hint] at hcs
  have hcont := hc.continuousOn_gIn hDV hDV
  have hI : (∫ s in t..1, gIn G (c s) (cd G c V s) (cd G c V s)) ≤
      ∫ s in (0 : ℝ)..1, gIn G (c s) (cd G c V s) (cd G c V s) := by
    refine intervalIntegral.integral_mono_interval ht.1 ht.2 le_rfl ?_ ?_
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun s hs => ?_)
      exact hc.nonneg s ⟨hs.1.le, hs.2⟩ _
    · exact (hcont.intervalIntegrable_of_Icc zero_le_one)
  have hWt : gIn G (c t) (W t) (W t) = gIn G (c 1) (V 1) (V 1) := by
    rw [hc.norm_par hW hW0 ht, ← hc.norm_par hW hW0 h1, hWV]
  have hsq := hc.sq_le_two hsym hV hDV ht (V t) (V t - W t)
  have hWe : V t - (V t - W t) = W t := by abel
  rw [hWe, hWt] at hsq
  have : (1 - t) * ∫ s in t..1, gIn G (c s) (cd G c V s) (cd G c V s) ≤
      (1 - t) * ∫ s in (0 : ℝ)..1, gIn G (c s) (cd G c V s) (cd G c V s) :=
    mul_le_mul_of_nonneg_left hI (by linarith [ht.2])
  linarith


/-- The one-dimensional lower bound. -/
theorem lower_bound {Z : ℝ → E n} (hZ : ContDiff ℝ 1 Z)
    (hZ0 : ∀ t ∈ Icc (0 : ℝ) 1, cd G c Z t = 0) (hZ1 : Z 1 = V 1) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    (1 / 8) * (gIn G (c 0) (V 0 - Z 0) (V 0 - Z 0) +
      μ * (gIn G (c 0) (V 0) (V 0) + gIn G (c 1) (V 1) (V 1))) ≤
      (∫ s in (0 : ℝ)..1, gIn G (c s) (cd G c V s) (cd G c V s)) +
        μ * ∫ s in (0 : ℝ)..1, gIn G (c s) (V s) (V s) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  set I0 := ∫ s in (0 : ℝ)..1, gIn G (c s) (cd G c V s) (cd G c V s) with hI0
  set a0 := gIn G (c 0) (V 0) (V 0)
  set a1 := gIn G (c 1) (V 1) (V 1)
  have hI0nn : 0 ≤ I0 := intervalIntegral.integral_nonneg zero_le_one fun s hs => hc.nonneg s hs _
  -- (a)
  have hDZ : ContinuousOn (cd G c Z) (Icc 0 1) := continuousOn_const.congr (fun s hs => hZ0 s hs)
  have hU := hV.sub hZ
  have hDU := hc.cd_sub_cont hsym hV hDV hZ hDZ
  have hcs := hc.cs_right hsym hU hDU (by simp [hZ1]) h0
  have hcdU : ∀ s ∈ Icc (0 : ℝ) 1, cd G c (fun s => V s - Z s) s = cd G c V s := by
    intro s hs
    rw [cd_sub G c (hV.differentiable (by simp) s) (hZ.differentiable (by simp) s), hZ0 s hs, sub_zero]
  have hint : (∫ s in (0 : ℝ)..1, gIn G (c s) (cd G c (fun s => V s - Z s) s)
      (cd G c (fun s => V s - Z s) s)) = I0 := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le zero_le_one] at hs
    simp only [hcdU s hs]
  rw [hint] at hcs
  simp only [sub_zero, one_mul] at hcs
  -- (b)
  obtain ⟨W0, hW0, hW0p, hW0v⟩ := exists_parallel G c h0 hc.cont (V 0)
  obtain ⟨W1, hW1, hW1p, hW1v⟩ := exists_parallel G c h1 hc.cont (V 1)
  have hf : ContinuousOn (fun s => gIn G (c s) (V s) (V s)) (Icc 0 1) :=
    hc.continuousOn_gIn hV.continuous.continuousOn hV.continuous.continuousOn
  have hfI : IntervalIntegrable (fun s => gIn G (c s) (V s) (V s)) volume 0 1 :=
    hf.intervalIntegrable_of_Icc zero_le_one
  have hI1 : IntervalIntegrable (fun s => gIn G (c s) (V s) (V s)) volume 0 (1 / 4) :=
    hfI.mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le (by norm_num)]
                     exact Icc_subset_Icc le_rfl (by norm_num))
  have hI2 : IntervalIntegrable (fun s => gIn G (c s) (V s) (V s)) volume (1 / 4) (3 / 4) :=
    hfI.mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le (by norm_num)]
                     exact Icc_subset_Icc (by norm_num) (by norm_num))
  have hI3 : IntervalIntegrable (fun s => gIn G (c s) (V s) (V s)) volume (3 / 4) 1 :=
    hfI.mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le (by norm_num)]
                     exact Icc_subset_Icc (by norm_num) le_rfl)
  have hsplit : (∫ s in (0 : ℝ)..1, gIn G (c s) (V s) (V s)) =
      (∫ s in (0 : ℝ)..1 / 4, gIn G (c s) (V s) (V s)) +
      (∫ s in (1 / 4 : ℝ)..3 / 4, gIn G (c s) (V s) (V s)) +
      ∫ s in (3 / 4 : ℝ)..1, gIn G (c s) (V s) (V s) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hI1 hI2,
      intervalIntegral.integral_add_adjacent_intervals (hI1.trans hI2) hI3]
  have hmid : 0 ≤ ∫ s in (1 / 4 : ℝ)..3 / 4, gIn G (c s) (V s) (V s) :=
    intervalIntegral.integral_nonneg (by norm_num) fun s hs =>
      hc.nonneg s ⟨by linarith [hs.1], by linarith [hs.2]⟩ _
  have hL : ∫ s in (0 : ℝ)..1 / 4, (a0 / 2 - s * I0) ≤
      ∫ s in (0 : ℝ)..1 / 4, gIn G (c s) (V s) (V s) := by
    refine intervalIntegral.integral_mono_on (by norm_num) ?_ hI1 fun s hs => ?_
    · apply Continuous.intervalIntegrable; fun_prop
    · have := hc.lower_left hsym hV hDV hW0 hW0p hW0v ⟨hs.1, by linarith [hs.2]⟩
      linarith
  have hR : ∫ s in (3 / 4 : ℝ)..1, (a1 / 2 - (1 - s) * I0) ≤
      ∫ s in (3 / 4 : ℝ)..1, gIn G (c s) (V s) (V s) := by
    refine intervalIntegral.integral_mono_on (by norm_num) ?_ hI3 fun s hs => ?_
    · apply Continuous.intervalIntegrable; fun_prop
    · have := hc.lower_right hsym hV hDV hW1 hW1p hW1v ⟨by linarith [hs.1], hs.2⟩
      linarith
  rw [lin_left] at hL
  rw [lin_right] at hR
  have hD : gIn G (c 0) (V 0 - Z 0) (V 0 - Z 0) ≤ I0 := hcs
  nlinarith [mul_nonneg hμ0 hI0nn, mul_nonneg (sub_nonneg.2 hμ1) hI0nn]

end CurveOK

end LocalCalderon.Thm21.Geom.Idx
