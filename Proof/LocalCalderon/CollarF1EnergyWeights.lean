module

public import Proof.LocalCalderon.CollarDefs
import Proof.LocalCalderon.CollarD4ShortDist
import Proof.LocalCalderon.CollarD4Jets
import Proof.LocalCalderon.CollarD4Comp
import Proof.LocalCalderon.CollarBGU
import Proof.LocalCalderon.CollarBridge2
import Proof.LocalCalderon.CutRegRadius
import Proof.LocalCalderon.ENodeGlueDistance
import Proof.LocalCalderon.ENodeE1Reg
import Mathlib

public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Energy

open LocalCalderon.Thm21 Set MeasureTheory TopologicalSpace Filter
open scoped ENNReal ContDiff Topology
variable {n : ℕ}

/-- The open region in which the smooth approximants are supported. -/
@[expose] def energyOuter (C : Collar n) (m : ℕ) (s : ℝ) : Opens (P n) :=
  ⟨{p | p.2 ∈ interior C.Y ∧ C.ed p.1 p.2 < ENNReal.ofReal (4 * C.z m s p.2)}, by
    rw [isOpen_iff_mem_nhds]
    rintro p ⟨hpY, hpd⟩
    have hrad : ContinuousOn (C.z m s) C.Y :=
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 18)).continuousOn.comp
        (C.enode_r_continuousOn m s) (mapsTo_univ _ _)
    have hY : C.Y ∈ 𝓝 p.2 := Filter.mem_of_superset (isOpen_interior.mem_nhds hpY)
      interior_subset
    have hz : ContinuousAt (fun q : P n => ENNReal.ofReal (4 * C.z m s q.2)) p :=
      ENNReal.continuous_ofReal.continuousAt.comp
        (((hrad p.2 (interior_subset hpY)).continuousAt hY).const_mul 4 |>.comp
          continuous_snd.continuousAt)
    obtain ⟨a, ha, haz⟩ := exists_between hpd
    filter_upwards [(isOpen_interior.preimage continuous_snd).mem_nhds hpY,
      (C.enode_ed_isOpen_lt a).mem_nhds ha, hz.preimage_mem_nhds (Ioi_mem_nhds haz)]
      with q hqY hqd hqz
    exact ⟨hqY, hqd.trans hqz⟩⟩

/-- The collar weights have finite pointwise bounds for each fixed positive smoothing parameter. -/
theorem fixed_collar_weight_bounds (K : ℕ → ℝ) (hn : 2 ≤ n) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n, C.Bounded K →
      ∃ W B D : ℝ, 0 ≤ W ∧ 0 ≤ B ∧ 0 ≤ D ∧
        ∀ p ∈ C.Ωs m s, 0 ≤ C.W₀ m s p ∧ C.W₀ m s p ≤ W ∧
          0 ≤ C.β m s p.2 ∧ C.β m s p.2 ≤ B ∧ |(C.d p.1 p.2)⁻¹| ≤ D := by
  obtain ⟨m₁, hm₁⟩ := short_dist (n := n) K (1 / 2) (by norm_num)
  refine ⟨max 1 m₁, fun m hm s hs C hC => ?_⟩
  let w := wS s (-1 / 16)
  let a := w ^ m
  have hw : 0 < w := RadiusAux.wS_pos s _ hs.1
  have ha : 0 < a := pow_pos hw _
  have hkn : 0 ≤ (n : ℝ) - 1 / 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  refine ⟨(6 / a) ^ ((n : ℝ) - 1 / 2), (m : ℝ) / w, (2 * a / 3)⁻¹,
    Real.rpow_nonneg (by positivity) _, by positivity, by positivity, ?_⟩
  intro p hp
  have hy := interior_subset hp.1
  have hell := hp.2.2.1
  have hne : p.1 ≠ p.2 := by
    intro h
    have hz : C.ell m s p = 0 := by
      rw [Collar.ell, cdist, h, BG.cedist_self _ (CutReg.Y_sub_Ωc C hy)]
      simp
    linarith
  have hr := BG.Collar_r_pos (m := m) C hs.1 p.2
  have hz : 0 < C.z m s p.2 := Real.rpow_pos_of_pos hr _
  have hnear : p ∈ C.Near m s := ⟨hy, hne,
    hp.2.2.2.le.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩
  have ht : -1 / 16 ≤ C.t p.2 := by
    rw [C.Y_def] at hy
    unfold Collar.t
    linarith [(abs_le.mp hy.2.2).1, C.t₀_small]
  have hww : w ≤ wS s (C.t p.2) := BG.wS_mono hs.1 ht
  have hrr : a ≤ C.r m s p.2 := by
    rw [BG.Collar_r_eq C hs.1]
    exact pow_le_pow_left₀ hw.le hww _
  have hr1 : C.r m s p.2 ≤ 1 := by
    rw [BG.Collar_r_eq C hs.1]
    exact pow_le_one₀ (RadiusAux.wS_pos s _ hs.1).le
      ((BG.wS_le_W0 hs.1 hs.2 (D4Local.t_le_of_mem_Y C (interior_subset hp.1))).trans
        BG.W0_lt_one.le)
  have hz1 : C.z m s p.2 ≤ 1 := Real.rpow_le_one hr.le hr1 (by norm_num)
  have hd : C.d p.1 p.2 ≤ 4 := (ENNReal.toReal_le_of_le_ofReal (by positivity)
    hp.2.2.2.le).trans (by linarith)
  have hshort := (abs_le.mp (hm₁ m ((le_max_right _ _).trans hm) s hs C hC p hnear)).2
  have hℓ : C.ell m s p ≤ (3 / 2 : ℝ) * (C.d p.1 p.2 / C.r m s p.2) := by linarith
  have hD : 2 * a / 3 ≤ C.d p.1 p.2 := by
    have hd' : C.r m s p.2 ≤ (3 / 2 : ℝ) * C.d p.1 p.2 := by
      have hh := mul_le_mul_of_nonneg_right hℓ hr.le
      rw [mul_assoc, div_mul_cancel₀ _ hr.ne'] at hh
      linarith only [hh, mul_le_mul_of_nonneg_right hell.le hr.le]
    linarith
  have hD0 : 0 < C.d p.1 p.2 := lt_of_lt_of_le (by positivity) hD
  have hW₀ : C.ell m s p ≤ 6 / a := hℓ.trans (by
    have hh : C.d p.1 p.2 / C.r m s p.2 ≤ (4 : ℝ) / a := by
      apply div_le_div₀ (by norm_num) hd ha hrr
    convert mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 3 / 2) using 1 <;> ring)
  have hβ0 := (D4Local.beta_pos_Y C (m := m) (by omega) hs (interior_subset hp.1)).le
  have hβ : C.β m s p.2 ≤ (m : ℝ) / w := by
    unfold Collar.β
    have hr' : Real.exp (C.t p.2 / s) / (1 + Real.exp (C.t p.2 / s)) ≤ 1 :=
      (div_le_one (by positivity)).2 (by linarith)
    refine div_le_div₀ (Nat.cast_nonneg _) ?_ hw hww
    simpa using mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  refine ⟨Real.rpow_nonneg (by linarith) _, Real.rpow_le_rpow (by linarith) hW₀ hkn, hβ0, hβ, ?_⟩
  rw [abs_of_pos (inv_pos.2 hD0)]
  exact inv_anti₀ (by positivity) hD

end LocalCalderon.Thm21.Geom.Energy
