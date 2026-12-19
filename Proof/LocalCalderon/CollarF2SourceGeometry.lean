module
public import Proof.LocalCalderon.CollarDefs
public import Proof.LocalCalderon.CollarF2b
import Proof.LocalCalderon.CollarF2bGeom
import Proof.LocalCalderon.CollarD4Dist
import Proof.LocalCalderon.CollarF2Radius
import Proof.LocalCalderon.CutRegRadius
import Proof.LocalCalderon.CollarBridge2
import Proof.LocalCalderon.CollarD4Comp
import Mathlib.Tactic

public section
namespace LocalCalderon.Thm21.Geom.Trace
open Set MeasureTheory ENNReal LocalCalderon.Thm21
variable {n : ℕ}

/-- Euclidean comparison throughout the source region. -/
theorem source_region_distance (hn : 2 ≤ n) (K : ℕ → ℝ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ (C : Collar n), C.Bounded K →
      ∀ y ∈ C.Y, ∀ x, ENNReal.ofReal (2 * C.r m s y / 3) < C.ed x y →
        C.ed x y < ENNReal.ofReal (4 * C.z m s y) →
        F2b.aK K * ‖x - y‖ ≤ C.d x y ∧ C.d x y ≤ F2b.bK K n * ‖x - y‖ ∧
          2 * C.r m s y / (3 * F2b.bK K n) < ‖x - y‖ ∧
          ‖x - y‖ < 4 * C.z m s y / F2b.aK K ∧ C.z m s y ≤ 1 := by
  by_cases hK : 0 < K 0
  · let a := F2b.aK K
    let b := F2b.bK K n
    have ha : 0 < a := F2b.aK_pos hK
    have hb : 0 < b := F2b.bK_pos hK (by omega : 1 ≤ n)
    have hρ := F2b.ρK_pos (n := n) hK (by omega)
    let z₀ := min 1 (a * F2b.ρK K n / 4)
    have hz₀ : 0 < z₀ := lt_min one_pos (by positivity)
    obtain ⟨m₀, hm₀⟩ := radius_small (n := n) (z₀ ^ 18) (by positivity)
    refine ⟨m₀, fun m hm s hs C hC y hy x hlo hhi => ?_⟩
    have hr := BG.Collar_r_pos C (m := m) hs.1 y
    have hz : 0 < C.z m s y := Real.rpow_pos_of_pos hr _
    have hzle : C.z m s y ≤ z₀ := by
      have hzlt := Real.rpow_lt_rpow hr.le (hm₀ m hm s hs C y hy)
        (by norm_num : 0 < (1 / 18 : ℝ))
      have he : (z₀ ^ 18) ^ (1 / 18 : ℝ) = z₀ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hz₀.le]
        norm_num
      rw [he] at hzlt
      exact hzlt.le
    have hz1 : C.z m s y ≤ 1 := hzle.trans (min_le_left _ _)
    have hfin := (hhi.trans ENNReal.ofReal_lt_top).ne
    obtain ⟨-, hgeom, hdist⟩ := F2b.geom_pack hn K hK C hC hy
    have hnorm : a * ‖x - y‖ < 4 * C.z m s y :=
      hdist x (4 * C.z m s y) (by positivity) hhi
    have hball : ‖x - y‖ < F2b.ρK K n := by
      have hz2 := hzle.trans (min_le_right 1 (a * F2b.ρK K n / 4))
      have hh : a * ‖x - y‖ < a * F2b.ρK K n := by linarith
      exact lt_of_mul_lt_mul_left hh ha.le
    have hlow : a * ‖x - y‖ ≤ C.d x y :=
      (ENNReal.ofReal_le_iff_le_toReal hfin).1
        (F2b.ed_ge_euc C (F2b.lK_pos hK) (F2b.ellip K hK C hC).1 x y)
    have hzero : ‖y - y‖ < F2b.ρK K n := by simpa using hρ
    have hup : C.d x y ≤ b * ‖x - y‖ :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) (hgeom x y hball hzero)
    have hlo' : 2 * C.r m s y / 3 < C.d x y :=
      (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hfin).1 hlo
    have hlx : 2 * C.r m s y / (3 * b) < ‖x - y‖ := by
      apply (div_lt_iff₀ (by positivity)).2
      linarith [hlo'.trans_le hup]
    have hux : ‖x - y‖ < 4 * C.z m s y / a :=
      (lt_div_iff₀ ha).2 (by rw [mul_comm]; exact hnorm)
    exact ⟨hlow, hup, hlx, hux, hz1⟩
  · exact ⟨0, fun _ _ _ _ C hC => (hK (D4Local.K0_pos C hC)).elim⟩

/-- Upper comparison of the product-energy weight on its domain. -/
theorem source_region_weight (hn : 2 ≤ n) (K : ℕ → ℝ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ (C : Collar n), C.Bounded K →
      ∀ p ∈ C.Ωs m s, C.W₀ m s p ≤ (5 / 4 : ℝ) ^ ((n : ℝ) - 1 / 2) *
        (C.d p.1 p.2 / C.r m s p.2) ^ ((n : ℝ) - 1 / 2) := by
  obtain ⟨m₀, hmd⟩ := D4Local.short_dist_local (n := n) K (1 / 4) (by norm_num)
  refine ⟨m₀, fun m hm s hs C hC p hp => ?_⟩
  have hy := interior_subset hp.1
  have hne : p.1 ≠ p.2 := by
    intro h
    have hzero : C.ell m s p = 0 := by
      unfold Collar.ell cdist
      rw [h, BG.cedist_self _ (CutReg.Y_sub_Ωc C hy)]
      simp
    linarith [hp.2.2.1]
  have hz : 0 < C.z m s p.2 := Real.rpow_pos_of_pos (BG.Collar_r_pos C hs.1 p.2) _
  have hnear : C.ed p.1 p.2 ≤ ENNReal.ofReal (10 * C.z m s p.2) :=
    hp.2.2.2.le.trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hcmp := (abs_le.mp (hmd m hm s hs C hC p.1 p.2 hy hne hnear)).2
  have hℓ : 0 < C.ell m s p := zero_lt_one.trans hp.2.2.1
  have hk : 0 ≤ (n : ℝ) - 1 / 2 := by
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  unfold Collar.W₀
  have hd0 : 0 ≤ C.d p.1 p.2 / C.r m s p.2 :=
    div_nonneg ENNReal.toReal_nonneg (BG.Collar_r_pos C hs.1 p.2).le
  rw [← Real.mul_rpow (show (0 : ℝ) ≤ 5 / 4 by norm_num) hd0]
  exact Real.rpow_le_rpow hℓ.le (by linarith) hk

end LocalCalderon.Thm21.Geom.Trace
#print axioms LocalCalderon.Thm21.Geom.Trace.source_region_distance
#print axioms LocalCalderon.Thm21.Geom.Trace.source_region_weight
