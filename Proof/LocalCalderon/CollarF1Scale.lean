module

public import Proof.LocalCalderon.CollarBGU
import Proof.LocalCalderon.CollarD1Elem
import Proof.LocalCalderon.CollarD4Jets
import Proof.LocalCalderon.CollarD4Comp
import Proof.LocalCalderon.CollarD4ShortDist
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.D4Local
open LocalCalderon.Thm21 Set Filter
open scoped ContDiff Topology ENNReal
variable {n : ℕ}

/-- Uniformly on the collar band, the scale `m² z / w²` tends to zero. -/
theorem scale_sq_small (ε : ℝ) (hε : 0 < ε) :
    ∃ m₀ : ℕ, 54 ≤ m₀ ∧ ∀ m ≥ m₀, ∀ w : ℝ, 0 < w → w ≤ BG.W0 →
      (m : ℝ) ^ 2 * (w ^ m) ^ (1 / 18 : ℝ) ≤ ε * w ^ 2 := by
  set q : ℝ := BG.W0 ^ (1 / 18 : ℝ) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos BG.W0_pos _
  have hq1 : q < 1 := Real.rpow_lt_one BG.W0_pos.le BG.W0_lt_one (by norm_num)
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (r := q)
    (by rw [abs_of_pos hq0]; exact hq1)
  have hev : ∀ᶠ m : ℕ in atTop, (m : ℝ) ^ 2 * q ^ m < BG.W0 ^ 2 * ε :=
    ht.eventually (gt_mem_nhds (mul_pos (sq_pos_of_pos BG.W0_pos) hε))
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.1 hev
  refine ⟨max m₁ 54, le_max_right _ _, fun m hm w hw hwW => ?_⟩
  have hm1 := hm₁ m (le_of_max_le_left hm)
  have hm54 : (54 : ℝ) ≤ m := by exact_mod_cast le_of_max_le_right hm
  rw [BG.pow_rpow_18 hw.le]
  have hsplit : w ^ ((m : ℝ) / 18) = w ^ 2 * w ^ ((m : ℝ) / 18 - 2) := by
    rw [← Real.rpow_two w, ← Real.rpow_add hw]; ring_nf
  have hle : w ^ ((m : ℝ) / 18 - 2) ≤ BG.W0 ^ ((m : ℝ) / 18 - 2) :=
    Real.rpow_le_rpow hw.le hwW (by linarith)
  have hW : BG.W0 ^ ((m : ℝ) / 18 - 2) = q ^ m / BG.W0 ^ 2 := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul BG.W0_pos.le, Real.rpow_sub BG.W0_pos,
      Real.rpow_two]; ring_nf
  have h3 : (m : ℝ) ^ 2 * BG.W0 ^ ((m : ℝ) / 18 - 2) ≤ ε := by
    rw [hW, mul_div_assoc', div_le_iff₀ (sq_pos_of_pos BG.W0_pos)]
    nlinarith
  rw [hsplit]
  calc (m : ℝ) ^ 2 * (w ^ 2 * w ^ ((m : ℝ) / 18 - 2)) =
        w ^ 2 * ((m : ℝ) ^ 2 * w ^ ((m : ℝ) / 18 - 2)) := by ring
    _ ≤ w ^ 2 * ((m : ℝ) ^ 2 * BG.W0 ^ ((m : ℝ) / 18 - 2)) := by gcongr
    _ ≤ w ^ 2 * ε := by gcongr
    _ = ε * w ^ 2 := mul_comm _ _

/-- The dimensionless collar scale `β(y)² z(y)` tends uniformly to zero on `Y`. -/
theorem beta_sq_z_small (ε : ℝ) (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n,
      ∀ y ∈ C.Y, C.β m s y ^ 2 * C.z m s y ≤ ε := by
  obtain ⟨m₀, _, hscale⟩ := scale_sq_small ε hε
  refine ⟨m₀, fun m hm s hs C y hy => ?_⟩
  have hy' := hy
  rw [C.Y_def] at hy'
  have hty : C.t y ≤ 1 / 16 := by
    have hψ := hy'.2.2
    rw [abs_le] at hψ
    simp only [Collar.t]
    linarith [C.t₀_pos, C.t₀_small]
  let w := wS s (C.t y)
  have hw : 0 < w := RadiusAux.wS_pos s _ hs.1
  have hwW : w ≤ BG.W0 := BG.wS_le_W0 hs.1 hs.2 hty
  have hz : C.z m s y = (w ^ m) ^ (1 / 18 : ℝ) := by
    simp [Collar.z, BG.Collar_r_eq C hs.1, w]
  have hstep := hscale m hm w hw hwW
  have hratio : Real.exp (C.t y / s) / (1 + Real.exp (C.t y / s)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hβ : C.β m s y ≤ (m : ℝ) / w := by
    change (m : ℝ) * (Real.exp (C.t y / s) / (1 + Real.exp (C.t y / s))) / w ≤ _
    apply div_le_div_of_nonneg_right _ hw.le
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hz0 : 0 ≤ C.z m s y := by rw [hz]; positivity
  calc C.β m s y ^ 2 * C.z m s y ≤ ((m : ℝ) / w) ^ 2 * C.z m s y :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (beta_pos_Y C (m := m) (by omega) hs hy).le hβ 2) hz0
    _ = ((m : ℝ) ^ 2 * (w ^ m) ^ (1 / 18 : ℝ)) / w ^ 2 := by rw [hz]; ring
    _ ≤ ε := by rw [div_le_iff₀ (sq_pos_of_pos hw)]; exact hstep


/-- Small dimensionless factors used to absorb the unequal-metric and
Laplacian-divergence errors uniformly on the collar. -/
theorem energy_scales_small (K : ℕ → ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n, C.Bounded K →
      ∀ p ∈ C.Near m s,
        1 ≤ C.β m s p.2 ∧ (C.β m s p.2)⁻¹ ≤ ε ∧
        C.ell m s p * C.r m s p.2 * C.β m s p.2 ^ 2 ≤ ε := by
  obtain ⟨m₁, hscale⟩ := beta_sq_z_small (ε / 15) (by positivity)
  obtain ⟨m₂, hshort⟩ := short_dist (n := n) K (1 / 2) (by norm_num)
  obtain ⟨m₃, hm₃⟩ := exists_nat_ge (max 1 ε⁻¹ / cβ)
  refine ⟨1 + m₁ + m₂ + m₃, fun m hm s hs C hC p hp => ?_⟩
  have hy := hp.1
  rw [C.Y_def] at hy
  have ht : C.t p.2 ≤ 1 / 16 := by
    have habs := (abs_le.mp hy.2.2).2
    simp only [Collar.t]
    linarith [C.t₀_small]
  have hβ := beta_ge C (m := m) (by omega) hs.1 hs.2 ht
  have hm' : (m₃ : ℝ) ≤ m := by exact_mod_cast (show m₃ ≤ m by omega)
  have hβmin := ((div_le_iff₀ cβ_pos).mp (hm₃.trans hm')).trans hβ
  have hβ1 := (le_max_left _ _).trans hβmin
  have hβ₂ := (le_max_right _ _).trans hβmin
  have hβpos : 0 < C.β m s p.2 := zero_lt_one.trans_le hβ1
  refine ⟨hβ1, (inv_le_comm₀ hβpos hε).2 hβ₂, ?_⟩
  have hr := BG.Collar_r_pos C (m := m) hs.1 p.2
  have hz : 0 < C.z m s p.2 := Real.rpow_pos_of_pos hr _
  have hd : C.d p.1 p.2 ≤ 10 * C.z m s p.2 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hp.2.2
  have hL := (abs_le.mp (hshort m (by omega) s hs C hC p hp)).2
  have hL' : C.ell m s p * C.r m s p.2 ≤ 15 * C.z m s p.2 := by
    have h := mul_le_mul_of_nonneg_right hL hr.le
    field_simp at h
    linarith only [h, hd]
  have hmul := mul_le_mul_of_nonneg_right hL' (sq_nonneg (C.β m s p.2))
  have hbad := hscale m (by omega) s hs C p.2 hp.1
  linarith only [hmul, hbad]

end LocalCalderon.Thm21.Geom.D4Local
