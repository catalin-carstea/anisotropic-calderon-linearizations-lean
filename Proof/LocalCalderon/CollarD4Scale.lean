module

public import Proof.LocalCalderon.CollarBGU
import Proof.LocalCalderon.CollarD1Elem
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.D4Local
open LocalCalderon.Thm21 Set Filter
open scoped ContDiff Topology
variable {n : ℕ}

/-- Uniformly on the collar band, the scale `m z / w` tends to zero. -/
theorem scale_small (ε : ℝ) (hε : 0 < ε) :
    ∃ m₀ : ℕ, 36 ≤ m₀ ∧ ∀ m ≥ m₀, ∀ w : ℝ, 0 < w → w ≤ BG.W0 →
      (m : ℝ) * (w ^ m) ^ (1 / 18 : ℝ) ≤ ε * w := by
  set q : ℝ := BG.W0 ^ (1 / 18 : ℝ) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos BG.W0_pos _
  have hq1 : q < 1 := Real.rpow_lt_one BG.W0_pos.le BG.W0_lt_one (by norm_num)
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 (r := q)
    (by rw [abs_of_pos hq0]; exact hq1)
  have hev : ∀ᶠ m : ℕ in atTop, (m : ℝ) ^ 1 * q ^ m < BG.W0 * ε :=
    ht.eventually (gt_mem_nhds (mul_pos BG.W0_pos hε))
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.1 hev
  refine ⟨max m₁ 36, le_max_right _ _, fun m hm w hw hwW => ?_⟩
  have hm1 := hm₁ m (le_of_max_le_left hm)
  have hm36 : (36 : ℝ) ≤ m := by exact_mod_cast le_of_max_le_right hm
  rw [BG.pow_rpow_18 hw.le]
  have hsplit : w ^ ((m : ℝ) / 18) = w * w ^ ((m : ℝ) / 18 - 1) := by
    rw [← Real.rpow_one_add' hw.le (by linarith)]; ring_nf
  have hle : w ^ ((m : ℝ) / 18 - 1) ≤ BG.W0 ^ ((m : ℝ) / 18 - 1) :=
    Real.rpow_le_rpow hw.le hwW (by linarith)
  have hW : BG.W0 ^ ((m : ℝ) / 18 - 1) = q ^ m / BG.W0 := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul BG.W0_pos.le, Real.rpow_sub BG.W0_pos,
      Real.rpow_one]; ring_nf
  have h3 : (m : ℝ) * BG.W0 ^ ((m : ℝ) / 18 - 1) ≤ ε := by
    rw [hW, mul_div_assoc', div_le_iff₀ BG.W0_pos]
    simp at hm1
    nlinarith
  rw [hsplit]
  calc (m : ℝ) * (w * w ^ ((m : ℝ) / 18 - 1)) =
        w * ((m : ℝ) * w ^ ((m : ℝ) / 18 - 1)) := by ring
    _ ≤ w * ((m : ℝ) * BG.W0 ^ ((m : ℝ) / 18 - 1)) := by gcongr
    _ ≤ w * ε := by gcongr
    _ = ε * w := mul_comm _ _

/-- The dimensionless collar scale `β(y) z(y)` tends uniformly to zero on `Y`. -/
theorem beta_z_small (ε : ℝ) (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n,
      ∀ y ∈ C.Y, C.β m s y * C.z m s y ≤ ε := by
  obtain ⟨m₀, _, hscale⟩ := scale_small ε hε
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
  calc C.β m s y * C.z m s y ≤ ((m : ℝ) / w) * C.z m s y :=
        mul_le_mul_of_nonneg_right hβ hz0
    _ = ((m : ℝ) * (w ^ m) ^ (1 / 18 : ℝ)) / w := by rw [hz]; ring
    _ ≤ ε := by rw [div_le_iff₀ hw]; exact hstep

/-- Points in `Near` become uniformly close in the `β(y)`-scaled Euclidean coordinates. -/
theorem near_scaled_small (K : ℕ → ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n, C.Bounded K →
      ∀ p ∈ C.Near m s, C.β m s p.2 * ‖p.1 - p.2‖ < ε := by
  by_cases hK : 0 < K 0
  · let a : ℝ := (K 0)⁻¹ * Real.exp (-2 * (K 0) * (K 0))
    have ha : 0 < a := by dsimp [a]; positivity
    obtain ⟨m₀, hm₀⟩ := beta_z_small (n := n) (ε * Real.sqrt a / 22) (by positivity)
    refine ⟨m₀, fun m hm s hs C hC p hp => ?_⟩
    have hεK : C.ε ≤ K 0 := hC.2.2.2.2.2.2.1
    have hell : ∀ x ∈ C.Ω, ∀ v : E n, a * ‖v‖ ^ 2 ≤ gIn C.g x v v := by
      intro x hx v
      rw [show C.g = fun z => Real.exp (-2 * (C.ε * z C.vert)) • C.gm 0 z from rfl,
        BG.gIn_smul_field]
      have hq := hC.2.1 0 x hx v
      have hxv : |x C.vert| ≤ K 0 := Construct.abs_apply_le_of_mem_ball (hC.2.2.2.2.2.1 hx) C.vert
      have hexp : Real.exp (-2 * (K 0) * (K 0)) ≤ Real.exp (-2 * (C.ε * x C.vert)) := by
        apply Real.exp_le_exp.mpr
        have := (abs_le.mp hxv).2
        nlinarith [C.ε_pos, mul_nonneg C.ε_pos.le hK.le, mul_nonneg (sub_nonneg.mpr hεK) hK.le]
      have hnon : 0 ≤ (K 0)⁻¹ * ‖v‖ ^ 2 := by positivity
      calc a * ‖v‖ ^ 2 = Real.exp (-2 * (K 0) * (K 0)) * ((K 0)⁻¹ * ‖v‖ ^ 2) := by dsimp [a]; ring
        _ ≤ Real.exp (-2 * (C.ε * x C.vert)) * ((K 0)⁻¹ * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hexp hnon
        _ ≤ _ := mul_le_mul_of_nonneg_left hq (Real.exp_pos _).le
    have hz : 0 < C.z m s p.2 := by
      unfold Collar.z
      exact Real.rpow_pos_of_pos (BG.Collar_r_pos C hs.1 _) _
    have hlt : C.ed p.1 p.2 < ENNReal.ofReal (11 * C.z m s p.2) :=
      hp.2.2.trans_lt (ENNReal.ofReal_lt_ofReal_iff'.2 ⟨by linarith, by positivity⟩)
    have hdist := Construct.cedist_lt_dist ha (BG.g_entries_continuousOn C) hell hlt
    have hnorm : ‖p.1 - p.2‖ < 11 * C.z m s p.2 / Real.sqrt a := by
      simpa [dist_eq_norm] using hdist
    have hβ0 : 0 ≤ C.β m s p.2 := by
      unfold Collar.β
      have hwpos := RadiusAux.wS_pos s (C.t p.2) hs.1
      positivity
    have hβz := hm₀ m hm s hs C p.2 hp.1
    have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
    have hweak : C.β m s p.2 * ‖p.1 - p.2‖ ≤
        C.β m s p.2 * (11 * C.z m s p.2 / Real.sqrt a) :=
      mul_le_mul_of_nonneg_left hnorm.le hβ0
    rw [show C.β m s p.2 * (11 * C.z m s p.2 / Real.sqrt a) =
      11 * (C.β m s p.2 * C.z m s p.2) / Real.sqrt a by ring] at hweak
    have hbound : 11 * (C.β m s p.2 * C.z m s p.2) / Real.sqrt a ≤ ε / 2 := by
      rw [div_le_iff₀ hsa]
      nlinarith
    linarith
  · refine ⟨0, fun m hm s hs C hC p hp => ?_⟩
    have : C.ε ≤ K 0 := hC.2.2.2.2.2.2.1
    linarith [C.ε_pos]

end LocalCalderon.Thm21.Geom.D4Local
