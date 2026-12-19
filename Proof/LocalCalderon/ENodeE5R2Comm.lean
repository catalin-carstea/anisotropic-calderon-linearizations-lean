module
public import Proof.LocalCalderon.ENodeE5Meas
public import Proof.LocalCalderon.ENodeE5R1Pt
import Proof.LocalCalderon.ENodeGlue
import Proof.LocalCalderon.ENodeGlueMetric
import Proof.LocalCalderon.ENodeGlueDistance
import Proof.LocalCalderon.CutRegRadius
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.E5
open LocalCalderon.Thm21 LocalCalderon.Thm21.Geom Set Filter MeasureTheory Metric
open LocalCalderon.Thm21.Geom.CutReg
open scoped ContDiff Topology ENNReal
variable {n : ℕ}


/-- The second commutator estimate once the remainder and its first derivative
have been bounded on the annulus. -/
theorem r2_comm_bound {K : ℕ → ℝ} {Kc : ℝ} (S : Setting n) (hStd : S.Std K Kc) {θ₀ : ℝ → ℝ}
    {m : ℕ} {s Cc : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) {H' R₁ R₂c : P n → ℂ}
    (hE : S.Errors θ₀ m s Cc H' R₁ R₂c)
    (h1 : ((m : ℝ) * BG.W0 ^ (m - 1) * |K 1|) * EC n K ≤ 1 / 2)
    (h2 : EC n K * BG.W0 ^ m < RhoE n K)
    {Φ : P n → ℂ} (hΦ : Measurable Φ)
    (hQ : ∃ Q : Set (E n), IsCompact Q ∧ Q ⊆ interior S.C.Y ∧ ∀ p : P n, Φ p ≠ 0 → p.2 ∈ Q)
    (hΦc : ∀ x, ContDiffOn ℝ 1 (fun y => Φ (x, y)) {y | (x, y) ∈ S.C.annWideP m s})
    {l : ℕ} {A ρ : ℝ} (hA : 0 ≤ A) (hρ : 0 ≤ ρ)
    (hjet : ∀ p ∈ S.C.annP m s,
      ‖Φ p‖ ≤ A * S.C.r m s p.2 ^ (1+l) ∧
      ‖fderiv ℝ (fun y => Φ (p.1,y)) p.2‖ ≤ A * S.C.r m s p.2 ^ l)
    (h0 : ∀ p ∈ S.C.annP m s, p.2 ∉ D2 S.C m s ρ →
      Φ p = 0 ∧ fderiv ℝ (fun y => Φ (p.1,y)) p.2 = 0)
    {X : ℝ≥0∞}
    (hM : ∫⁻ y in S.C.Y, ENNReal.ofReal (S.C.χ y ^ 2) * S.C.M2 m s H' y ≤ X) :
    ‖∫ p, R₂c p * Φ p‖ₑ ≤ ENNReal.ofReal Cc *
      (ENNReal.ofReal (2 * A * EC n K ^ ((n : ℝ) / 2) * (2 * ρ) ^ ((n : ℝ) / 2 + l)) *
        volume (ball (0 : E n) 1) ^ (1 / 2 : ℝ) *
        (volume (D2 S.C m s ρ) ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ))) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hp2⟩ := hE
  refine (hp2 Φ hΦ hQ hΦc).trans (mul_le_mul' le_rfl ?_)
  let D := D2 S.C m s ρ
  let V := volume (ball (0 : E n) 1)
  let k := fun y => ENNReal.ofReal ((S.C.r m s y ^ 2)⁻¹ * (A * S.C.r m s y ^ (1 + l)) +
      (S.C.r m s y)⁻¹ * (A * S.C.r m s y ^ l))
  let f : P n → ℝ≥0∞ := fun p => ‖H' p‖ₑ *
    ENNReal.ofReal ((S.C.r m s p.2 ^ 2)⁻¹ * ‖Φ p‖ +
      (S.C.r m s p.2)⁻¹ * ‖fderiv ℝ (fun y => Φ (p.1,y)) p.2‖)
  have hAm : MeasurableSet (S.C.annP m s) := by
    let Y := {p : P n | p.2 ∈ S.C.Y}
    have hY : MeasurableSet Y := S.C.Y_compact.isClosed.measurableSet.preimage measurable_snd
    have hr : ContinuousOn (fun p : P n => S.C.r m s p.2) Y :=
      (S.C.enode_r_continuousOn m s).comp continuous_snd.continuousOn (fun _ h => h)
    have hb (k : ℝ) : Measurable (fun p : Y => ENNReal.ofReal (k * S.C.r m s p.1.2)) :=
      (ENNReal.continuous_ofReal.continuousOn.comp (hr.const_mul k) (mapsTo_univ _ _)).domRestrict.measurable
    have he : Measurable (fun p : Y => S.C.ed p.1.1 p.1.2) :=
      S.C.enode_ed_measurable.comp measurable_subtypeVal
    have h := (MeasurableEmbedding.subtypeVal hY).measurableSet_image.mpr
      ((measurableSet_lt (hb 2) he).inter (measurableSet_lt he (hb 3)))
    convert h using 1
    ext p
    constructor
    · exact fun h => ⟨⟨p, h.1⟩, h.2, rfl⟩
    · rintro ⟨⟨q, hq⟩, h, rfl⟩
      exact ⟨hq, h⟩
  have hDm : MeasurableSet D := D2_meas _ _ _ _
  let w : P n → ℝ≥0∞ := fun p => D.indicator (fun y =>
    (S.C.ann m s y).indicator (fun x => ‖H' (x,y)‖ₑ * k y) p.1) p.2
  have hle : ∀ p, (S.C.annP m s).indicator f p ≤ w p := by
    intro p
    by_cases hp : p ∈ S.C.annP m s
    · rw [indicator_of_mem hp]
      by_cases hd : p.2 ∈ D
      · rw [show w p = ‖H' p‖ₑ * k p.2 by
          simp only [w, indicator_of_mem hd, indicator_of_mem hp.2]]
        have hr := BG.Collar_r_pos S.C (m := m) hs.1 p.2
        exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
          (add_le_add
            (mul_le_mul_of_nonneg_left (hjet p hp).1 (by positivity))
            (mul_le_mul_of_nonneg_left (hjet p hp).2 (by positivity))))
      · obtain ⟨hz, hz'⟩ := h0 p hp hd
        simp [w, hd, f, hz, hz']
    · simp [hp]
  rw [← lintegral_indicator hAm]
  refine (lintegral_mono hle).trans ((lintegral_swap_le w).trans ?_)
  have hw : (fun y => ∫⁻ x, w (x,y)) =
      D.indicator (fun y => ∫⁻ x in S.C.ann m s y, ‖H' (x,y)‖ₑ * k y) := by
    funext y
    by_cases hy : y ∈ D
    · simp only [w, indicator_of_mem hy]
      exact lintegral_indicator (ann_measurable S.C hStd.bounded hs (D2_sub_Y _ _ _ _ hy) h1 h2) _
    · simp [w, hy]
  rw [hw, lintegral_indicator hDm]
  refine (setLIntegral_mono' hDm fun y hy => ?_).trans
    (Kr_int S.C hs l (E := EC n K) (V := V) hA (EC_pos (n := n) K) hρ
      (measure_ball_lt_top (μ := (volume : Measure (E n))) (x := (0 : E n)) (r := 1)).ne H' hM)
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]
  exact mul_le_mul' le_rfl
    (ann_hoelder S.C hStd.bounded hs (D2_sub_Y _ _ _ _ hy) h1 h2 H')

end LocalCalderon.Thm21.Geom.E5
