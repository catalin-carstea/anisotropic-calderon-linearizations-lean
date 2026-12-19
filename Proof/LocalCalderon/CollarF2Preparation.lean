module

public import Proof.LocalCalderon.ENodeDefs
import Proof.LocalCalderon.CollarD4Comp
import Proof.LocalCalderon.CollarBG
import Proof.LocalCalderon.ENodeGlueTubeGeometry
import Mathlib.Tactic

public section
namespace LocalCalderon.Thm21.Geom.Trace
open Set Filter MeasureTheory ENNReal LocalCalderon.Thm21
open scoped Topology
variable {n : ℕ}

/-- On the differentiated center cutoff, every nonexterior center has
positive collar depth uniformly bounded from below. -/
theorem cutoff_support_depth (C : Collar n) {y : E n}
    (hy : y ∈ C.Y) (hdχ : y ∈ tsupport (fderiv ℝ C.χ)) (hW : y ∉ C.W) :
    C.t₀ / 2 < C.t y := by
  obtain ⟨N, hN, hYN, hχ⟩ := C.χ_one
  have hyh : y ∉ C.Yh := by
    intro h
    have hyN := hYN (subset_closure (C.Yh_sub h))
    have heq : (fderiv ℝ C.χ) =ᶠ[𝓝 y] 0 := by
      filter_upwards [hN.mem_nhds hyN] with z hz
      have h : C.χ =ᶠ[𝓝 z] fun _ => (1 : ℝ) :=
        (show ∀ᶠ w in 𝓝 z, w ∈ N from hN.mem_nhds hz).mono hχ
      simp [h.fderiv_eq]
    exact (notMem_tsupport_iff_eventuallyEq.2 heq) hdχ
  exact (C.outer ⟨hy, hyh⟩).resolve_left hW

/-- The center-cutoff derivative term in Caccioppoli is controlled by the
preparation norm. The constant can depend on the fixed collar power. -/
theorem cutoff_preparation_mass {K : ℕ → ℝ} (m : ℕ) (q : ℝ) (hq : q ≤ 0) :
    ∃ B ≥ 0, ∀ (C : Collar n), C.Bounded K → ∀ s > 0, ∀ (D : Set (P n)),
        MeasurableSet D → D ⊆ C.Tube m s → ∀ (H : P n → ℂ)
        (DH : P n → P n →L[ℝ] ℂ) (Cprep : ℝ),
        (H =ᵐ[volume.restrict {p : P n | p ∈ C.Tube m s ∧ p.2 ∈ C.W}] 0) →
        (∫⁻ p in {p : P n | p ∈ C.Tube m s ∧ p.2 ∈ tsupport (fderiv ℝ C.χ) ∧ p.2 ∉ C.W},
          ‖H p‖ₑ ^ 2 + ‖DH p‖ₑ ^ 2) ≤ ENNReal.ofReal Cprep →
        (∫⁻ p in D, ENNReal.ofReal ((C.r m s p.2 ^ q * ‖fderiv ℝ C.χ p.2‖) ^ 2) *
          ‖H p‖ₑ ^ 2) ≤ ENNReal.ofReal B * ENNReal.ofReal Cprep := by
  by_cases hK : 0 < K 0
  · let r₀ := ((K 0)⁻¹ / 2) ^ m
    have hr₀ : 0 < r₀ := by positivity
    let B := (r₀ ^ q * |K 1|) ^ 2
    refine ⟨B, by positivity, fun C hC s hs D hD hDT H DH Cprep hW hprep => ?_⟩
    let S := {p : P n | p ∈ C.Tube m s ∧ p.2 ∈ tsupport (fderiv ℝ C.χ) ∧ p.2 ∉ C.W}
    have hS : MeasurableSet S := (C.enode_tube_open m s).measurableSet.inter
      (((isClosed_tsupport (fderiv ℝ C.χ)).measurableSet.preimage measurable_snd).inter
        (C.W_open.measurableSet.preimage measurable_snd).compl)
    have hTW : MeasurableSet {p : P n | p ∈ C.Tube m s ∧ p.2 ∈ C.W} :=
      (C.enode_tube_open m s).measurableSet.inter (C.W_open.measurableSet.preimage measurable_snd)
    have hW' := (ae_restrict_iff' hTW).1 hW
    let F := fun p : P n => ENNReal.ofReal ((C.r m s p.2 ^ q * ‖fderiv ℝ C.χ p.2‖) ^ 2) * ‖H p‖ₑ ^ 2
    let G := fun p : P n => ENNReal.ofReal B * (‖H p‖ₑ ^ 2 + ‖DH p‖ₑ ^ 2)
    calc
      _ = ∫⁻ p, D.indicator F p := (lintegral_indicator hD F).symm
      _ ≤ ∫⁻ p, S.indicator G p := by
        apply lintegral_mono_ae
        filter_upwards [hW'] with p hp
        by_cases hpD : p ∈ D
        · have hpT := hDT hpD
          rw [indicator_of_mem hpD]
          by_cases hw : p.2 ∈ C.W
          · have hzero : H p = 0 := hp ⟨hpT, hw⟩
            simp [F, hzero]
          by_cases hχ : p.2 ∈ tsupport (fderiv ℝ C.χ)
          · have hpS : p ∈ S := ⟨hpT, hχ, hw⟩
            rw [indicator_of_mem hpS]
            have hy := interior_subset hpT.1
            have ht := cutoff_support_depth C hy hχ hw
            have htlower : (K 0)⁻¹ ≤ C.t₀ := hC.2.2.2.2.2.2.2.2.2.2.2.1
            have hpow : r₀ ≤ C.r m s p.2 := by
              rw [BG.Collar_r_eq C hs]
              apply pow_le_pow_left₀ (by positivity) _
              exact (show (K 0)⁻¹ / 2 ≤ C.t p.2 by linarith).trans (RadiusAux.le_wS s _ hs)
            have hqr : C.r m s p.2 ^ q ≤ r₀ ^ q :=
              Real.rpow_le_rpow_of_nonpos hr₀ hpow hq
            have hDχ : ‖fderiv ℝ C.χ p.2‖ ≤ |K 1| := by
              rw [← norm_iteratedFDeriv_one]
              exact (hC.2.2.2.2.1 1 p.2).trans (le_abs_self _)
            have hQ := mul_le_mul hqr hDχ (norm_nonneg _) (Real.rpow_nonneg hr₀.le _)
            have hcoef : ENNReal.ofReal ((C.r m s p.2 ^ q * ‖fderiv ℝ C.χ p.2‖) ^ 2) ≤ ENNReal.ofReal B :=
              ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
                (mul_nonneg (Real.rpow_nonneg (BG.Collar_r_pos C hs _).le _) (norm_nonneg _)) hQ _)
            exact mul_le_mul hcoef le_self_add bot_le bot_le
          · simp [F, image_eq_zero_of_notMem_tsupport hχ]
        · simp [hpD]
      _ = ENNReal.ofReal B * ∫⁻ p in S, ‖H p‖ₑ ^ 2 + ‖DH p‖ₑ ^ 2 := by
        rw [lintegral_indicator hS]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := mul_le_mul le_rfl hprep bot_le bot_le
  · exact ⟨0, le_rfl, fun C hC => (hK (D4Local.K0_pos C hC)).elim⟩

end LocalCalderon.Thm21.Geom.Trace
#print axioms LocalCalderon.Thm21.Geom.Trace.cutoff_preparation_mass
