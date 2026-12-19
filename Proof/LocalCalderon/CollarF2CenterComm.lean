module
public import Proof.LocalCalderon.CollarF2NormComm
import Proof.LocalCalderon.CollarF2Preparation
import Proof.LocalCalderon.CollarF2WeakExterior
import Proof.LocalCalderon.CollarF2SourceGeometry
import Proof.LocalCalderon.CollarF2Omega
import Proof.LocalCalderon.CollarF2Domains
import Proof.LocalCalderon.CollarD4Comp
import Proof.LocalCalderon.CollarD4Scale
import Proof.LocalCalderon.CollarBG
import Proof.LocalCalderon.CollarBridge2
import Proof.LocalCalderon.CutRegRadius
import Proof.LocalCalderon.ENodeGlueTubeGeometry
import Mathlib

public section
namespace LocalCalderon.Thm21.Geom.Trace
open Set Filter MeasureTheory ENNReal LocalCalderon.Thm21
open scoped Topology ContDiff
variable {n : ℕ}

/-- The center commutator costs only the preparation norm. Its constant can
depend on m, while remaining uniform in the dilation and sweep parameter. -/
theorem centerComm_preparation {n : ℕ} (hn : 2 ≤ n) (K : ℕ → ℝ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ B ≥ 0, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ (C : Collar n), C.Bounded K →
      ∀ (σ CF CH Cprep : ℝ) (L₁ L₂ : Op n) (H F₀ : P n → ℂ)
        (DH : P n → P n →L[ℝ] ℂ) (D2H : P n → P n →L[ℝ] P n →L[ℝ] ℂ) (J a : E n → ℂ),
        C.TraceHyp m s σ CF CH Cprep L₁ L₂ H F₀ DH D2H J a →
        (∫⁻ p in C.Ωs m s, ENNReal.ofReal (C.W₀ m s p * (centerCommMajorant C m s H DH p) ^ 2)) ≤
          ENNReal.ofReal B * ENNReal.ofReal Cprep := by
  by_cases hK : 0 < K 0
  · obtain ⟨m₁, A, hA, hrad⟩ := energyRadialCutoff_jets (n := n) K
    obtain ⟨m₂, hW⟩ := source_region_weight hn K
    obtain ⟨m₃, hΩ⟩ := energy_domain_isOpen (n := n) K
    obtain ⟨m₄, hdom⟩ := cutoff_domains (n := n) K
    let k : ℝ := (n : ℝ) - 1 / 2
    have hk : 0 ≤ k := by
      have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
      dsimp [k]
      linarith
    refine ⟨max (max m₁ m₂) (max m₃ m₄), fun m hm => ?_⟩
    let rmin := ((K 0)⁻¹ / 2) ^ m
    let zmin := rmin ^ (1 / 18 : ℝ)
    let U := max |K 1| (|K 2| + |K 1| * (1 + 2 * (A * zmin⁻¹)))
    let V := (5 / 4 : ℝ) ^ k * (4 / rmin) ^ k
    let B := 2 * V * U ^ 2
    have hrmin : 0 < rmin := by dsimp [rmin]; positivity
    have hzmin : 0 < zmin := Real.rpow_pos_of_pos hrmin _
    have hU : 0 ≤ U := (abs_nonneg _).trans (le_max_left _ _)
    have hV : 0 ≤ V := by dsimp [V]; positivity
    have hB : 0 ≤ B := by dsimp [B]; positivity
    refine ⟨B, hB, fun s hs C hC σ CF CH Cprep L₁ L₂ H F₀ DH D2H J a hT => ?_⟩
    have hmL := (le_max_left (max m₁ m₂) (max m₃ m₄)).trans hm
    have hmR := (le_max_right (max m₁ m₂) (max m₃ m₄)).trans hm
    have hΩm := (hΩ m ((le_max_left _ _).trans hmR) s hs C hC).measurableSet
    have hΩT := (hdom m ((le_max_right _ _).trans hmR) s hs C hC).2.1
    let S := {p : P n | p ∈ C.Tube m s ∧ p.2 ∈ tsupport (fderiv ℝ C.χ) ∧ p.2 ∉ C.W}
    have hSm : MeasurableSet S := (C.enode_tube_open m s).measurableSet.inter
      (((isClosed_tsupport (fderiv ℝ C.χ)).measurableSet.preimage measurable_snd).inter
        (C.W_open.measurableSet.preimage measurable_snd).compl)
    let W := {p : P n | p ∈ C.Tube m s ∧ p.2 ∈ C.W}
    have hWm : MeasurableSet W :=
      (C.enode_tube_open m s).measurableSet.inter (C.W_open.measurableSet.preimage measurable_snd)
    have hHz := (ae_restrict_iff' hWm).1 hT.2.2.2.2.1
    have hDHz := (ae_restrict_iff' hWm).1 (traceHyp_exterior_jets C m s σ CF CH Cprep L₁ L₂
      H F₀ DH D2H J a hT)
    let f := fun p : P n => ENNReal.ofReal (C.W₀ m s p * (centerCommMajorant C m s H DH p) ^ 2)
    let g := fun p : P n => ‖H p‖ₑ ^ 2 + ‖DH p‖ₑ ^ 2
    have hpoint : ∀ᵐ p, (C.Ωs m s).indicator f p ≤
        S.indicator (fun q => ENNReal.ofReal B * g q) p := by
      filter_upwards [hHz, hDHz] with p hHzp hDHzp
      by_cases hp : p ∈ C.Ωs m s
      · rw [indicator_of_mem hp]
        have hpT := hΩT hp
        by_cases hw : p.2 ∈ C.W
        · have hh : H p = 0 := hHzp ⟨hpT, hw⟩
          have hdh : DH p = 0 := hDHzp ⟨hpT, hw⟩
          simp [f, centerCommMajorant, hh, hdh, norm_zero]
        by_cases hχ : p.2 ∈ tsupport (fderiv ℝ C.χ)
        · have hpS : p ∈ S := ⟨hpT, hχ, hw⟩
          rw [indicator_of_mem hpS]
          have hy := interior_subset hp.1
          have hr := BG.Collar_r_pos C hs.1 p.2 (m := m)
          have hz : 0 < C.z m s p.2 := Real.rpow_pos_of_pos hr _
          have hdep := cutoff_support_depth C hy hχ hw
          have hrp : rmin ≤ C.r m s p.2 := by
            rw [BG.Collar_r_eq C hs.1]
            apply pow_le_pow_left₀ (by positivity) _
            exact (show (K 0)⁻¹ / 2 ≤ C.t p.2 by
              linarith [hC.2.2.2.2.2.2.2.2.2.2.2.1]).trans (RadiusAux.le_wS s _ hs.1)
          have hzp : zmin ≤ C.z m s p.2 :=
            Real.rpow_le_rpow hrmin.le hrp (by norm_num)
          have hne : p.1 ≠ p.2 := by
            intro he
            have hzero : C.ell m s p = 0 := by
              rw [Collar.ell, cdist, he, BG.cedist_self _ (CutReg.Y_sub_Ωc C hy)]
              simp
            linarith [hp.2.2.1]
          have hDr : ‖fderiv ℝ (energyRadialCutoff C m s) p‖ ≤ A * zmin⁻¹ := by
            have hj := (hrad m ((le_max_left _ _).trans hmL) s hs C hC p hp.1 hne hp.2.2.2).2
            have h₁ := (hj 1 (by constructor <;> norm_num)).1
            rw [norm_iteratedFDeriv_one, Int.natCast_one, zpow_neg_one] at h₁
            exact h₁.trans (mul_le_mul_of_nonneg_left (inv_anti₀ hzmin hzp) hA)
          have hDz : C.z m s p.2 ≤ 1 := by
            rw [Collar.z, BG.Collar_r_eq C hs.1]
            exact Real.rpow_le_one (pow_nonneg (RadiusAux.wS_pos s _ hs.1).le _)
              (pow_le_one₀ (RadiusAux.wS_pos s _ hs.1).le
                ((BG.wS_le_W0 hs.1 hs.2 (CutReg.t_le_of_mem_Y C hy)).trans BG.W0_lt_one.le))
              (by norm_num)
          have hdist : C.d p.1 p.2 ≤ 4 := by
            exact (ENNReal.toReal_le_of_le_ofReal (by positivity) hp.2.2.2.le).trans (by linarith)
          have hweight : C.W₀ m s p ≤ V := by
            refine (hW m ((le_max_right _ _).trans hmL) s hs C hC p hp).trans ?_
            exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg ENNReal.toReal_nonneg hr.le)
              (div_le_div_of_nonneg_left (by norm_num) hrmin hrp |>.trans'
                (div_le_div_of_nonneg_right hdist hr.le)) hk) (by positivity)
          have hDχ := (hC.2.2.2.2.1 1 p.2).trans (le_abs_self _)
          have hD2χ := (hC.2.2.2.2.1 2 p.2).trans (le_abs_self _)
          have hU' : centerCommMajorant C m s H DH p ≤ U * (‖DH p‖ + ‖H p‖) := by
            dsimp [centerCommMajorant]
            rw [mul_add U]
            apply add_le_add
            · exact mul_le_mul_of_nonneg_right (hDχ.trans (le_max_left _ _)) (norm_nonneg _)
            · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
              refine (add_le_add hD2χ (mul_le_mul hDχ (by linarith [hDr])
                (by positivity) (abs_nonneg _))).trans (le_max_right _ _)
          have hU0 : 0 ≤ centerCommMajorant C m s H DH p := by
            dsimp [centerCommMajorant]
            positivity
          have hsq := pow_le_pow_left₀ hU0 hU' 2
          have hsq' : (U * (‖DH p‖ + ‖H p‖)) ^ 2 ≤
              2 * U ^ 2 * (‖H p‖ ^ 2 + ‖DH p‖ ^ 2) := by
            nlinarith only [sq_nonneg (U * (‖DH p‖ - ‖H p‖))]
          have hb := mul_le_mul hweight (hsq.trans hsq') (sq_nonneg _) hV
          change f p ≤ ENNReal.ofReal B * g p
          dsimp [f, g]
          rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
            ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
            ← ENNReal.ofReal_mul hB]
          exact ENNReal.ofReal_le_ofReal (hb.trans_eq (by dsimp [B]; ring))
        · have hdz := fderiv_of_notMem_tsupport (𝕜 := ℝ) hχ
          have hd₁ : ‖iteratedFDeriv ℝ 1 C.χ p.2‖ = 0 := by
            rw [norm_iteratedFDeriv_one]
            exact norm_eq_zero.2 (image_eq_zero_of_notMem_tsupport hχ)
          have hd₂ : ‖iteratedFDeriv ℝ 2 C.χ p.2‖ = 0 := by
            rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
            exact norm_eq_zero.2 hdz
          change ENNReal.ofReal (C.W₀ m s p * (centerCommMajorant C m s H DH p) ^ 2) ≤ _
          unfold centerCommMajorant
          dsimp only
          rw [hd₁, hd₂]
          simp
      · simp [hp]
    rw [← lintegral_indicator hΩm]
    refine (lintegral_mono_ae hpoint).trans ?_
    rw [lintegral_indicator hSm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right hT.2.2.2.2.2 _
  · exact ⟨0, fun _ _ => ⟨0, le_rfl, fun _ _ C hC => (hK (D4Local.K0_pos C hC)).elim⟩⟩

end LocalCalderon.Thm21.Geom.Trace
#print axioms LocalCalderon.Thm21.Geom.Trace.centerComm_preparation
