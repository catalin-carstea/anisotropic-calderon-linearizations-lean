module
public import Proof.LocalCalderon.ENodeE1PairX
import Mathlib

/-! # E1: the bound `pair2` for the masked `y`-commutator

`R₂c = 1_{Bd ∩ {x ∈ X'}} e12F2` with `X'` a set of good `x`-slices: Fubini, the slice bound
`e12_pairX_slice` and Tonelli (the envelope is a.e.-measurable on the open band `e12A2`). -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.E12
open Set MeasureTheory Filter TopologicalSpace LocalCalderon.Thm21 LocalCalderon.Thm21.Geom
  LocalCalderon.Thm21.PU
open scoped ContDiff Topology ENNReal

variable {n : ℕ}

/-- The masked `y`-commutator. -/
def e12R2 (S : Setting n) (θ₀ : ℝ → ℝ) (m : ℕ) (s : ℝ) (X' : Set (E n)) (H : P n → ℂ)
    (DH : P n → P n →L[ℝ] ℂ) : P n → ℂ :=
  {p : P n | p ∈ e12Bd S.C m s ∧ p.1 ∈ X'}.indicator (e12F2 S θ₀ m s H DH)

theorem e12_pair2 (S : Setting n) {θ₀ : ℝ → ℝ} (hθ : IsStep θ₀) {m : ℕ} {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) (hsmall : ∀ y ∈ S.C.Y, 3 * S.C.r m s y < S.C.R)
    (hreg : ContDiffOn ℝ ∞ (S.C.cut θ₀ m s) (e12Z S.C)) {Cj : ℕ → ℝ}
    (hbd : ∀ k : ℕ, ∀ p : P n, p.2 ∈ interior S.C.Y →
      ‖iteratedFDeriv ℝ k (S.C.cut θ₀ m s) p‖ ≤ Cj k * S.C.r m s p.2 ^ (-(k : ℝ)))
    {Kc : ℝ} (hcoef : S.CoeffBound Kc) (hn : 0 < n) {O : Opens (P n)}
    (hBO : e12Bd S.C m s ⊆ O) {H : P n → ℂ} {DH : P n → P n →L[ℝ] ℂ}
    (hD : TauCeti.HasWeakFDerivOn volume O H DH) {X' : Set (E n)}
    (hX' : X' ⊆ e12GX O H DH) {Φ : P n → ℂ} (hΦm : Measurable Φ)
    (hQ : ∃ Q : Set (E n), IsCompact Q ∧ Q ⊆ interior S.C.Y ∧ ∀ p : P n, Φ p ≠ 0 → p.2 ∈ Q)
    (hΦ : ∀ x, ContDiffOn ℝ 1 (fun y => Φ (x, y)) {y | (x, y) ∈ S.C.annWideP m s}) :
    ‖∫ p, e12R2 S θ₀ m s X' H DH p * Φ p‖ₑ ≤ ENNReal.ofReal (e12Cc n Kc Cj) *
      ∫⁻ p in S.C.annP m s, ‖H p‖ₑ *
        ENNReal.ofReal ((S.C.r m s p.2 ^ 2)⁻¹ * ‖Φ p‖ +
          (S.C.r m s p.2)⁻¹ * ‖fderiv ℝ (fun y => Φ (p.1, y)) p.2‖) := by
  obtain ⟨Q, hQc, hQY, hΦQ⟩ := hQ
  have hs0 : 0 < s := hs.1
  set cw : ℝ := n * (2 * |Kc| * |Cj 1|) with hcw
  set cv : ℝ := n * (n * (|Kc| * |Cj 2|)) + n * ((2 * n + 1) * |Kc| * |Cj 1|) with hcv
  set A2 := e12A2 S.C m s with hA2
  let G : P n → ℝ≥0∞ := fun p => ‖H p‖ₑ * ENNReal.ofReal
    (cw * (S.C.r m s p.2)⁻¹ * (∑ k, ‖fderiv ℝ (fun y => Φ (p.1, y)) p.2 (axis k)‖) +
      cv * ((S.C.r m s p.2) ^ 2)⁻¹ * ‖Φ p‖)
  have hA2m : MeasurableSet A2 := (e12_A2_open S.C hs0).measurableSet
  -- measurability of the envelope
  have hd : ∀ p ∈ A2, DifferentiableAt ℝ (fun y => Φ (p.1, y)) p.2 := fun p hp => by
    have hB := e12_A2_sub_Bd S.C hp
    have hιc : Continuous (fun y : E n => (p.1, y)) := continuous_const.prodMk continuous_id
    have h := (hιc.tendsto p.2).eventually (e12_wide_nhds S.C hs0 hsmall hB)
    refine ((hΦ p.1).contDiffAt ?_).differentiableAt one_ne_zero
    exact Filter.mem_of_superset h fun w hw => ⟨hw.1, hw.2.1, hw.2.2⟩
  have hHloc : LocallyIntegrableOn H O :=
    (TauCeti.hasWeakLineDerivOn_iff_testFunction.1 (TauCeti.hasWeakFDerivOn_iff.1 hD 0)).2.1
  have hA2O : A2 ⊆ O := fun p hp => hBO (e12_A2_sub_Bd S.C hp)
  have hHm : AEStronglyMeasurable H (volume.restrict A2) :=
    hHloc.aestronglyMeasurable.mono_measure (Measure.restrict_mono hA2O le_rfl)
  have hrm : AEMeasurable (fun p : P n => S.C.r m s p.2) (volume.restrict A2) :=
    ((S.C.enode_r_continuousOn m s).comp continuous_snd.continuousOn
      (fun p hp => interior_subset (show p ∈ e12A2 S.C m s from hp).1)).aemeasurable hA2m
  have hpm : ∀ k : Fin n, AEMeasurable
      (fun p : P n => fderiv ℝ (fun y => Φ (p.1, y)) p.2 (axis k)) (volume.restrict A2) :=
    fun k => e12_aemeas_partial hΦm hA2m hd (axis k)
  have hGm : AEMeasurable G (volume.restrict A2) := by
    refine hHm.eNorm.mul (ENNReal.measurable_ofReal.comp_aemeasurable ?_)
    refine (((aemeasurable_const.mul hrm.inv).mul
      (Finset.aemeasurable_fun_sum _ fun k _ => (hpm k).norm)).add
      ((aemeasurable_const.mul (hrm.pow_const 2).inv).mul hΦm.aemeasurable.norm))
  have hAGm : AEMeasurable (A2.indicator G) (volume.prod volume) :=
    (aemeasurable_indicator_iff hA2m).2 hGm
  -- the slices
  have hslice : ∀ x, ‖∫ y, e12R2 S θ₀ m s X' H DH (x, y) * Φ (x, y)‖ₑ ≤
      ∫⁻ y, A2.indicator G (x, y) := fun x => by
    by_cases hx : x ∈ X'
    · have e : ∫ y, e12R2 S θ₀ m s X' H DH (x, y) * Φ (x, y) =
          ∫ y, e12F2 S θ₀ m s H DH (x, y) * Φ (x, y) := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only
        by_cases hB : (x, y) ∈ e12Bd S.C m s
        · rw [e12R2, indicator_of_mem (show (x, y) ∈ {p : P n | p ∈ e12Bd S.C m s ∧ p.1 ∈ X'}
            from ⟨hB, hx⟩)]
        · rw [e12R2, indicator_of_notMem (show (x, y) ∉ {p : P n | p ∈ e12Bd S.C m s ∧ p.1 ∈ X'}
            from fun h => hB h.1)]
          by_cases hΦ0 : Φ (x, y) = 0
          · simp [hΦ0]
          · have hyY := hQY (hΦQ _ hΦ0)
            obtain ⟨c, -, hc, -⟩ := e12_cut_locConst hθ S.C hs0 hsmall (p := (x, y)) hyY hB
            have hF : e12F2 S θ₀ m s H DH (x, y) = 0 := by
              unfold e12F2
              exact e12_F_zero_of_loc (c := (c : ℂ))
                (by filter_upwards [hc] with q hq; simp [e12Th, hq])
            rw [hF]
      rw [e]
      exact e12_pairX_slice S hθ hs hsmall hreg hbd hcoef hn hBO (hX' hx) hQc hQY hΦQ (hΦ x)
    · have e : ∫ y, e12R2 S θ₀ m s X' H DH (x, y) * Φ (x, y) = 0 := by
        refine (integral_congr_ae (Eventually.of_forall fun y => ?_)).trans (integral_zero _ _)
        show e12R2 S θ₀ m s X' H DH (x, y) * Φ (x, y) = 0
        rw [e12R2, indicator_of_notMem (show (x, y) ∉ {p : P n | p ∈ e12Bd S.C m s ∧ p.1 ∈ X'}
          from fun h => hx h.2)]
        simp
      rw [e]; simp
  -- assembly
  by_cases hint : Integrable (fun p => e12R2 S θ₀ m s X' H DH p * Φ p)
  · have hint' : Integrable (fun p => e12R2 S θ₀ m s X' H DH p * Φ p)
        ((volume : Measure (E n)).prod volume) := by
      rw [← Measure.volume_eq_prod]; exact hint
    have hfub : ∫ p, e12R2 S θ₀ m s X' H DH p * Φ p =
        ∫ x, ∫ y, e12R2 S θ₀ m s X' H DH (x, y) * Φ (x, y) := by
      rw [Measure.volume_eq_prod]; exact integral_prod _ hint'
    have hton : ∫⁻ p, A2.indicator G p = ∫⁻ x, ∫⁻ y, A2.indicator G (x, y) := by
      rw [Measure.volume_eq_prod]; exact lintegral_prod _ hAGm
    rw [hfub]
    calc ‖∫ x, ∫ y, e12R2 S θ₀ m s X' H DH (x, y) * Φ (x, y)‖ₑ
        ≤ ∫⁻ x, ‖∫ y, e12R2 S θ₀ m s X' H DH (x, y) * Φ (x, y)‖ₑ :=
          eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ x, ∫⁻ y, A2.indicator G (x, y) := lintegral_mono hslice
      _ = ∫⁻ p, A2.indicator G p := hton.symm
      _ ≤ ∫⁻ p in A2, G p := lintegral_indicator_le _ _
      _ ≤ ∫⁻ p in A2, ENNReal.ofReal (e12Cc n Kc Cj) * (‖H p‖ₑ *
            ENNReal.ofReal ((S.C.r m s p.2 ^ 2)⁻¹ * ‖Φ p‖ +
              (S.C.r m s p.2)⁻¹ * ‖fderiv ℝ (fun y => Φ (p.1, y)) p.2‖)) := by
          refine lintegral_mono fun p => ?_
          simp only [G]
          rw [mul_left_comm, ← ENNReal.ofReal_mul (e12_Cc_nonneg n Kc Cj)]
          refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
          exact e12_pt_est (by positivity) (by positivity) (BG.Collar_r_pos S.C hs0 p.2)
            (e12_norm_sum_axis_le _) (norm_nonneg _) (norm_nonneg _)
      _ = ENNReal.ofReal (e12Cc n Kc Cj) * ∫⁻ p in A2, ‖H p‖ₑ *
            ENNReal.ofReal ((S.C.r m s p.2 ^ 2)⁻¹ * ‖Φ p‖ +
              (S.C.r m s p.2)⁻¹ * ‖fderiv ℝ (fun y => Φ (p.1, y)) p.2‖) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by
          refine mul_le_mul_right (lintegral_mono_set fun p hp => ?_) _
          exact ⟨interior_subset hp.1, hp.2⟩
  · rw [integral_undef hint]; simp

end LocalCalderon.Thm21.E12
