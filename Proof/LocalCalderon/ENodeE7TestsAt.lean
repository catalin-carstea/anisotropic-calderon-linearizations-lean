module

public import Proof.LocalCalderon.ENodeE7Fields
import Mathlib

/-! # E7: (smalltests) at the contact points

`|j³ ℰ(x^ν)(y_*)| = o(d₀)` for `|ν| ≤ 3` when `m ≥ 2n + 12` (TeX 1343–1357). -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.E7
open Set Filter Topology Metric MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ}

theorem exp_ineq {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {m : ℕ} (hm : 2 * n + 12 ≤ m) :
    (ε ^ m) ^ ((n : ℝ) / 2 + 1) * (ε⁻¹) ^ (n + 5) ≤ ε * (ε ^ m) ^ pe n := by
  have h1 : (ε ^ m) ^ ((n : ℝ) / 2 + 1) = ε ^ ((m : ℝ) * ((n : ℝ) / 2 + 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]
  have h2 : (ε⁻¹) ^ (n + 5) = ε ^ (-((n : ℝ) + 5)) := by
    rw [Real.rpow_neg hε.le, inv_pow]
    congr 1
    rw [← Real.rpow_natCast]; push_cast; rfl
  have h3 : (ε ^ m) ^ pe n = ε ^ ((m : ℝ) * pe n) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]
  rw [h1, h2, h3, ← Real.rpow_add hε]
  rw [show ε * ε ^ ((m : ℝ) * pe n) = ε ^ (1 + (m : ℝ) * pe n) by
    rw [Real.rpow_add hε, Real.rpow_one]]
  refine Real.rpow_le_rpow_of_exponent_ge hε hε1 ?_
  have hm' : (2 * n + 12 : ℝ) ≤ m := by exact_mod_cast hm
  unfold pe
  nlinarith

theorem pow_N_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (m : ℕ) :
    ε ^ (m * (n + 1) + 1) ≤ ε * (ε ^ m) ^ pe n := by
  rw [pow_succ, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ hε.le
  have h3 : (ε ^ m) ^ pe n = ε ^ ((m : ℝ) * pe n) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]
  rw [h3, ← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_ge hε hε1 ?_
  unfold pe
  push_cast
  have : (0 : ℝ) ≤ m * (n + 1) := by positivity
  nlinarith

/-- The constant of `test_at`. -/
def Ctest (n : ℕ) (K : ℕ → ℝ) (m : ℕ) (Cm' Cη M Iη : ℝ) : ℝ :=
  4 * (n : ℝ) ^ 3 * (max Cm' 0 * ((1 + max (K 1) 0) ^ m) ^ ((n : ℝ) / 2 + 1) *
    (1 + Rmax m * (volume (ball (0 : E n) (K 0))).toReal) ^ (1 / 2 : ℝ) * (3 * max Cη 0) +
      max M 0 * Iη)

/-- Pointwise form of (smalltests) at one contact point. -/
theorem smooth_gE {F : CaseI n} {u : E n → ℂ} (hu : ContDiffOn ℝ ∞ u F.S.C.Ω) :
    ContDiffOn ℝ ∞ (gE F u) F.S.C.Ω := by
  have hO := F.S.C.Ω.isOpen
  unfold gE
  exact (((smooth_opA 1 hu).sub (smooth_opA 0 hu)).add (smooth_opA 0 (smooth_T hu))).sub
    (ContDiffOn.sum fun l _ => so_d1 hO (((F.smooth.2.2.2.2.2 l).mul (smooth_opA 1 hu))) l)

theorem test_at (hn : 1 ≤ n) (F : CaseI n) {K : ℕ → ℝ} {Kc : ℝ} (hStd : F.S.Std K Kc) {m : ℕ}
    (hm : 2 * n + 12 ≤ m) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hadm : ∀ z ∈ F.S.C.Y, F.Jr z ≤ F.S.C.r m s z ^ pe n) {Cm' : ℝ}
    (hTB : F.S.TestBound F.T F.Sop m s 1 0 F.S.C.Y F.Jc 0 Cm') {y : E n} (hyh : y ∈ F.S.C.Yh)
    {ε : ℝ} (hεd : ε = wS s (F.S.C.ψ y - F.S.C.t₀)) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hερ : ε < (K 0)⁻¹ / 2) {η : E n → ℝ} (hη : GoodBump (m * (n + 1)) η) {Cη : ℝ}
    (hCη : ∀ a ≤ 5, ∀ w, ‖iteratedFDeriv ℝ a η w‖ ≤ Cη) {u : E n → ℂ} (hu : ContDiff ℝ ∞ u)
    (ν : Fin n → ℕ) (hν : ∑ i, ν i ≤ 3) (hun : u = mono ν) {M : ℝ}
    (hM : ∀ z ∈ F.S.C.Ω, jn (m * (n + 1) + 4) (gE F u) z ≤ M) :
    jn 3 (gE F u) y ≤ Ctest n K m Cm' Cη M (∫ w, |η w|) * ε * (ε ^ m) ^ pe n := by
  have hB := hStd.bounded
  have hyY : y ∈ F.S.C.Y := Yh_sub_Y _ hyh
  have hK0 : 0 < K 0 := lt_of_le_of_lt (norm_nonneg y) (by
    simpa using hB.2.2.2.2.2.1 (F.S.C.Ωc_sub (Y_sub_Ωc _ hyY)))
  set ρ := (K 0)⁻¹ with hρ
  have hρp : 0 < ρ := inv_pos.2 hK0
  have hballY₀ : ball y ρ ⊆ F.S.C.Y₀ := hStd.marg y hyh
  have hballΩc : ball y ρ ⊆ F.S.C.Ωc := hballY₀.trans ((Y₀_sub_Y _).trans (Y_sub_Ωc _))
  have hballΩ : ball y (ρ / 2) ⊆ F.S.C.Ω :=
    (ball_subset_ball (by linarith)).trans (hballΩc.trans F.S.C.Ωc_sub)
  have hCη0 : 0 ≤ Cη := (norm_nonneg _).trans (hCη 0 (by norm_num) 0)
  set d := (ε ^ m) ^ pe n with hd
  have hd0 : 0 ≤ d := Real.rpow_nonneg (pow_nonneg hε.le _) _
  set A0 := 1 + Rmax m * (volume (ball (0 : E n) (K 0))).toReal with hA0
  have hRm : 0 ≤ Rmax m := pow_nonneg (Real.log_nonneg (by linarith [Real.add_one_le_exp 1])) _
  have hA00 : 0 ≤ A0 := by positivity
  set e : ℝ := (n : ℝ) / 2 + ((1 : ℕ) : ℝ) with he
  have he1 : e = (n : ℝ) / 2 + 1 := by rw [he]; push_cast; ring
  have he0 : 0 ≤ e := by rw [he1]; positivity
  set CA := max Cm' 0 * ((1 + max (K 1) 0) ^ m) ^ ((n : ℝ) / 2 + 1) * A0 ^ (1 / 2 : ℝ) *
    (3 * max Cη 0) with hCA
  have hK1 : 0 ≤ 1 + max (K 1) 0 := by linarith [le_max_right (K 1) 0]
  have hCA0 : 0 ≤ CA := by positivity
  -- the tests
  have htest : ∀ k ≤ 3, ∀ q : Fin k → Fin n,
      ‖∫ x, gE F u x * dR k q (bumpS η y ε) x‖ ≤ CA * ε * d := by
    intro k hk q
    set φ := dR k q (bumpS η y ε) with hφdef
    have hφs : tsupport φ ⊆ closedBall y ε :=
      (tsupport_dR k q _).trans (tsupport_bumpS hη.supp y hε)
    have hφ : ContDiff ℝ ∞ φ := contDiff_dR k q (contDiff_bumpS hη.smooth y ε)
    have hcs : HasCompactSupport φ :=
      (isCompact_closedBall y ε).of_isClosed_subset (isClosed_tsupport _) hφs
    have hsub : tsupport φ ⊆ F.S.C.Y₀ :=
      hφs.trans ((closedBall_subset_ball (by linarith)).trans hballY₀)
    have hT := hTB φ hφ hcs hsub ν hν
    have hE := epair_eq (F := F) hε (by linarith : ε < ρ / 2) hballΩ hu hφ hφs
    rw [← hun] at hT
    rw [hE] at hT
    have hr := rsup_le F.S.C hB m hs hε.le (by linarith : ε < ρ) hballΩc (le_of_eq hεd.symm) hφs
    have hA := As2_le F hB m hs hs1 hadm
    have hc := c2norm_dR_bumpS_le hη.smooth hCη y hε hε1 hk q
    set R1 := ((1 + max (K 1) 0) * ε) ^ m with hR1
    have hR10 : 0 ≤ R1 := by positivity
    set C2 := 3 * Cη * (ε⁻¹) ^ (n + 5) with hC2
    have hC20 : 0 ≤ C2 := by positivity
    have hbound : ‖∫ x, gE F u x * φ x‖ₑ ≤
        ENNReal.ofReal (max Cm' 0 * R1 ^ e * A0 ^ (1 / 2 : ℝ) * C2) := by
      refine hT.trans ?_
      calc ENNReal.ofReal Cm' * F.S.C.rsup m s φ ^ e * F.S.C.As2 m s 0 F.S.C.Y F.Jc 0 ^ (1 / 2 : ℝ) *
            c2norm φ
          ≤ ENNReal.ofReal (max Cm' 0) * ENNReal.ofReal R1 ^ e * ENNReal.ofReal A0 ^ (1 / 2 : ℝ) *
            ENNReal.ofReal C2 := by
            gcongr
            exact le_max_left _ _
      _ = _ := by
            rw [ENNReal.ofReal_rpow_of_nonneg hR10 he0,
              ENNReal.ofReal_rpow_of_nonneg hA00 (by norm_num), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    have hB0 : 0 ≤ max Cm' 0 * R1 ^ e * A0 ^ (1 / 2 : ℝ) * C2 := by positivity
    rw [← ofReal_norm] at hbound
    have hb := (ENNReal.ofReal_le_ofReal_iff hB0).1 hbound
    refine hb.trans ?_
    have hsplit : R1 ^ e = ((1 + max (K 1) 0) ^ m) ^ ((n : ℝ) / 2 + 1) *
        (ε ^ m) ^ ((n : ℝ) / 2 + 1) := by
      rw [hR1, mul_pow, Real.mul_rpow (pow_nonneg hK1 _) (pow_nonneg hε.le _), he1]
    have hkey := exp_ineq (n := n) hε hε1 hm
    rw [hsplit, hC2]
    calc max Cm' 0 * (((1 + max (K 1) 0) ^ m) ^ ((n : ℝ) / 2 + 1) *
          (ε ^ m) ^ ((n : ℝ) / 2 + 1)) * A0 ^ (1 / 2 : ℝ) * (3 * Cη * (ε⁻¹) ^ (n + 5))
        = (max Cm' 0 * ((1 + max (K 1) 0) ^ m) ^ ((n : ℝ) / 2 + 1) * A0 ^ (1 / 2 : ℝ) *
          (3 * Cη)) * ((ε ^ m) ^ ((n : ℝ) / 2 + 1) * (ε⁻¹) ^ (n + 5)) := by ring
      _ ≤ CA * (ε * d) := by
          refine mul_le_mul ?_ hkey (by positivity) hCA0
          rw [hCA]
          gcongr
          exact le_max_left _ _
      _ = CA * ε * d := by ring
  -- jets of `ℰ u` at `y`
  have hG : ContDiffOn ℝ ∞ (gE F u) (ball y (ρ / 2)) :=
    (smooth_gE hu.contDiffOn).mono hballΩ
  set Iη := ∫ w, |η w| with hIη
  have hIη0 : 0 ≤ Iη := integral_nonneg fun _ => abs_nonneg _
  have hk : ∀ k ≤ 3, ‖iteratedFDeriv ℝ k (gE F u) y‖ ≤
      (n : ℝ) ^ 3 * (CA + max M 0 * Iη) * ε * d := by
    intro k hk
    have hj := hη.jet_bound hε (by linarith : ε < ρ / 2) hG k (M := max M 0) (fun z hz =>
      (norm_le_jn (by omega) _ _).trans ((hM z (hballΩ hz)).trans (le_max_left _ _)))
      (htest k hk)
    refine hj.trans ?_
    have hN := pow_N_le (n := n) hε hε1 m
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hnk : (n : ℝ) ^ k ≤ (n : ℝ) ^ 3 := pow_le_pow_right₀ hn1 hk
    have hM0 := le_max_right M 0
    calc (n : ℝ) ^ k * (CA * ε * d + max M 0 * ε ^ (m * (n + 1) + 1) * Iη)
        ≤ (n : ℝ) ^ 3 * (CA * ε * d + max M 0 * (ε * d) * Iη) := by
          gcongr
      _ = _ := by ring
  unfold jn
  calc ∑ a ∈ Finset.range (3 + 1), ‖iteratedFDeriv ℝ a (gE F u) y‖
      ≤ ∑ a ∈ Finset.range (3 + 1), (n : ℝ) ^ 3 * (CA + max M 0 * Iη) * ε * d :=
        Finset.sum_le_sum fun a ha => hk a (by simp at ha; omega)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Ctest]
        push_cast; ring

end LocalCalderon.Thm21.Geom.E7
