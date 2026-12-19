module

public import Proof.LocalCalderon.CollarDefs
import Proof.LocalCalderon.CollarF2Radius
import Proof.LocalCalderon.CollarD4Dist
import Proof.LocalCalderon.CollarD4Jets
public import Proof.LocalCalderon.CollarD4Comp
import Proof.LocalCalderon.CollarD1Radius
import Proof.LocalCalderon.CutRegRadius
import Proof.LocalCalderon.CollarBridge2
public import Proof.LocalCalderon.ENodeE1Cut
import Mathlib.Tactic

public section

namespace LocalCalderon.Thm21.Geom.Trace

open Set MeasureTheory ENNReal
open LocalCalderon.Thm21

variable {n : ℕ}

/-- The cutoff energy domain lies in the tube, and contains the inner annulus
where the distance cutoff is one. -/
theorem cutoff_domains (K : ℕ → ℝ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n, C.Bounded K →
      (∀ p ∈ C.Ωs m s, ENNReal.ofReal (2 * C.r m s p.2 / 3) < C.ed p.1 p.2) ∧
      C.Ωs m s ⊆ C.Tube m s ∧
      ∀ p ∈ E12.e12Bd C m s, p ∈ C.Ωs m s ∧ C.d p.1 p.2 ≤ C.z m s p.2 := by
  by_cases hK : 0 < K 0
  · let ρ := min ((K 0)⁻¹ / 4) (1 / 4)
    have hρ : 0 < ρ := lt_min (by positivity) (by norm_num)
    obtain ⟨mr, hmr⟩ := radius_small (n := n) (ρ ^ 18) (by positivity)
    obtain ⟨ml, hml⟩ := D4Local.short_dist_local (n := n) K (1 / 4) (by norm_num)
    refine ⟨max mr ml, fun m hm s hs C hC => ?_⟩
    have hR := hC.2.2.2.2.2.2.2.2.2.2.1
    have hz (y : E n) (hy : y ∈ C.Y) :
        0 < C.z m s y ∧ 4 * C.z m s y < 2 * C.R ∧ 3 * C.r m s y ≤ C.z m s y := by
      have hr := BG.Collar_r_pos C (m := m) hs.1 y
      have hzr : 0 < C.z m s y := Real.rpow_pos_of_pos hr _
      have hzr' : C.z m s y < ρ := by
        unfold Collar.z
        have h := Real.rpow_lt_rpow hr.le (hmr m ((le_max_left _ _).trans hm) s hs C y hy)
          (by norm_num : 0 < (1 / 18 : ℝ))
        have he : (ρ ^ 18) ^ (1 / 18 : ℝ) = ρ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le]
          norm_num
        rwa [he] at h
      have hR' : 4 * C.z m s y < 2 * C.R := by
        linarith [hR, C.R_pos, min_le_left ((K 0)⁻¹ / 4) (1 / 4)]
      have hzr₄ : C.z m s y ≤ 1 / 4 := hzr'.le.trans (min_le_right _ _)
      have hexp : C.z m s y ^ 18 = C.r m s y := by
        unfold Collar.z
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
        norm_num
      have hpow : C.z m s y ^ 17 ≤ C.z m s y :=
        by simpa only [pow_one] using (pow_le_pow_of_le_one hzr.le
          (by linarith : C.z m s y ≤ 1) (by norm_num : 1 ≤ 17))
      refine ⟨hzr, hR', ?_⟩
      rw [← hexp, pow_succ]
      nlinarith [mul_le_mul_of_nonneg_right hpow hzr.le,
        mul_le_mul_of_nonneg_right hzr₄ hzr.le]
    have hell (p : P n) (hy : p.2 ∈ C.Y) (hne : p.1 ≠ p.2)
        (hd : C.ed p.1 p.2 ≤ ENNReal.ofReal (10 * C.z m s p.2)) :
        |C.ell m s p - C.d p.1 p.2 / C.r m s p.2| ≤
          1 / 4 * (C.d p.1 p.2 / C.r m s p.2) :=
      hml m ((le_max_right _ _).trans hm) s hs C hC p.1 p.2 hy hne hd
    have hinner (p : P n) (hp : p ∈ C.Ωs m s) :
        ENNReal.ofReal (2 * C.r m s p.2 / 3) < C.ed p.1 p.2 := by
      have hy := interior_subset hp.1
      have hne : p.1 ≠ p.2 := by
        intro heq
        have hzero : C.ell m s p = 0 := by
          unfold Collar.ell cdist
          rw [heq, BG.cedist_self _ (CutReg.Y_sub_Ωc C hy)]
          simp
        linarith [hp.2.2.1]
      have hnear : C.ed p.1 p.2 ≤ ENNReal.ofReal (10 * C.z m s p.2) := hp.2.2.2.le.trans
        (ENNReal.ofReal_le_ofReal (by linarith [(hz p.2 hy).1]))
      have hcmp := (abs_le.mp (hell p hy hne hnear)).2
      have hr := BG.Collar_r_pos C (m := m) hs.1 p.2
      have hdiv : 2 / 3 < C.d p.1 p.2 / C.r m s p.2 := by linarith [hp.2.2.1]
      apply (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (hp.2.2.2.trans ENNReal.ofReal_lt_top).ne).2
      have h := (lt_div_iff₀ hr).1 hdiv
      change 2 * C.r m s p.2 / 3 < C.d p.1 p.2
      linarith
    refine ⟨hinner, ?_, ?_⟩
    · intro p hp
      have hy := interior_subset hp.1
      exact ⟨hp.1, hp.2.1, (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans_lt (hinner p hp),
        hp.2.2.2.trans ((ENNReal.ofReal_lt_ofReal_iff (by linarith [C.R_pos])).2 (hz p.2 hy).2.1)⟩
    · intro p hp
      have hy := interior_subset hp.1
      obtain ⟨hz₀, hzR, hrz⟩ := hz p.2 hy
      have hnear : C.ed p.1 p.2 ≤ ENNReal.ofReal (10 * C.z m s p.2) :=
        hp.2.2.trans (ENNReal.ofReal_le_ofReal (by linarith))
      have hfinite := (hnear.trans_lt ENNReal.ofReal_lt_top).ne
      have hne : p.1 ≠ p.2 := by
        intro heq
        have h0 := C.enode_ed_self (C.Y_sub_Ω hy)
        have h := hp.2.1
        rw [heq, h0] at h
        exact absurd (ENNReal.ofReal_eq_zero.1 (le_antisymm h bot_le)) (by linarith [BG.Collar_r_pos C (m := m) hs.1 p.2])
      have hcmp := (abs_le.mp (hell p hy hne hnear)).1
      have hr := BG.Collar_r_pos C (m := m) hs.1 p.2
      have hd : 2 * C.r m s p.2 ≤ C.d p.1 p.2 :=
        (ENNReal.ofReal_le_iff_le_toReal hfinite).1 hp.2.1
      have hdiv : 2 ≤ C.d p.1 p.2 / C.r m s p.2 := (le_div_iff₀ hr).2 hd
      refine ⟨⟨hp.1, E12.e12_mem_Ω_of_ed_lt C hfinite.lt_top, by linarith,
        hp.2.2.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))⟩, ?_⟩
      exact (ENNReal.toReal_le_of_le_ofReal hz₀.le
        (hp.2.2.trans (ENNReal.ofReal_le_ofReal hrz)))
  · exact ⟨0, fun _ _ _ _ C hC => (hK (D4Local.K0_pos C hC)).elim⟩


/-- Pointwise inner-annulus domination by the mass term of F1. -/
theorem annulus_pointwise_control {C : Collar n} {m : ℕ} (hm : 1 ≤ m)
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (hn : 2 ≤ n)
    {p : P n} (hp : p ∈ E12.e12Bd C m s) (hΩ : p ∈ C.Ωs m s)
    {V H : P n → ℂ} (hV : V p = (C.χ p.2 : ℂ) * H p) :
    ENNReal.ofReal (C.χ p.2 ^ 2) * ENNReal.ofReal ((C.r m s p.2 ^ 2)⁻¹) * ‖H p‖ₑ ^ 2 ≤
      ENNReal.ofReal (9 / D4Local.cβ) * ENNReal.ofReal
        (C.W₀ m s p * C.β m s p.2 * ((C.d p.1 p.2)⁻¹ ^ 2 * ‖V p‖ ^ 2)) := by
  have hy := interior_subset hp.1
  have hr := BG.Collar_r_pos C (m := m) hs.1 p.2
  have hβ := D4Local.beta_ge C hm hs.1 hs.2 (D4Local.t_le_of_mem_Y C hy)
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hβ₀ : D4Local.cβ ≤ C.β m s p.2 := by nlinarith [D4Local.cβ_pos]
  have hW : 1 ≤ C.W₀ m s p := by
    apply Real.one_le_rpow hΩ.2.2.1.le
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hfin : C.ed p.1 p.2 ≠ (∞ : ℝ≥0∞) := (hp.2.2.trans_lt ENNReal.ofReal_lt_top).ne
  have hd₀ : 0 < C.d p.1 p.2 :=
    (show 0 < 2 * C.r m s p.2 by positivity).trans_le ((ENNReal.ofReal_le_iff_le_toReal hfin).1 hp.2.1)
  have hd : C.d p.1 p.2 ≤ 3 * C.r m s p.2 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hp.2.2
  have hsq : (C.r m s p.2 ^ 2)⁻¹ ≤ 9 * (C.d p.1 p.2)⁻¹ ^ 2 := by
    rw [← inv_pow]
    have hi := inv_anti₀ hd₀ hd
    have hbase : (C.r m s p.2)⁻¹ ≤ 3 * (C.d p.1 p.2)⁻¹ := by
      calc
        _ = 3 * (3 * C.r m s p.2)⁻¹ := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hi (by norm_num)
    simpa only [mul_pow, show (3 : ℝ) ^ 2 = 9 by norm_num] using
      pow_le_pow_left₀ (inv_nonneg.2 hr.le) hbase 2
  have hβW : D4Local.cβ ≤ C.W₀ m s p * C.β m s p.2 := by
    calc
      _ ≤ C.β m s p.2 := hβ₀
      _ = 1 * C.β m s p.2 := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hW (D4Local.cβ_pos.le.trans hβ₀)
  have hχ : 0 ≤ C.χ p.2 := (C.χ_range p.2).1
  have hnrm : ‖V p‖ ^ 2 = C.χ p.2 ^ 2 * ‖H p‖ ^ 2 := by
    rw [hV, norm_mul, Complex.norm_real, Real.norm_of_nonneg hχ, mul_pow]
  have hconst : 0 ≤ 9 / D4Local.cβ := div_nonneg (by norm_num) D4Local.cβ_pos.le
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hnrm]
  apply ENNReal.ofReal_le_ofReal
  have hb : 9 ≤ 9 / D4Local.cβ * (C.W₀ m s p * C.β m s p.2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ D4Local.cβ_pos]
    linarith
  calc
    _ ≤ C.χ p.2 ^ 2 * (9 * (C.d p.1 p.2)⁻¹ ^ 2) * ‖H p‖ ^ 2 := by gcongr
    _ = 9 * ((C.d p.1 p.2)⁻¹ ^ 2 * (C.χ p.2 ^ 2 * ‖H p‖ ^ 2)) := by ring
    _ ≤ (9 / D4Local.cβ * (C.W₀ m s p * C.β m s p.2)) *
        ((C.d p.1 p.2)⁻¹ ^ 2 * (C.χ p.2 ^ 2 * ‖H p‖ ^ 2)) := by gcongr
    _ = _ := by ring

end LocalCalderon.Thm21.Geom.Trace

#print axioms LocalCalderon.Thm21.Geom.Trace.cutoff_domains

#print axioms LocalCalderon.Thm21.Geom.Trace.annulus_pointwise_control
