module

public import Proof.LocalCalderon.GreenBdComplexMorrey
import Proof.LocalCalderon.GreenBdJetRestriction
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open MeasureTheory Filter TopologicalSpace Metric Set TauCeti
open LocalCalderon.Thm21.GK0
open scoped ContDiff ENNReal NNReal

variable {n : ℕ}

private theorem small_exponent_step (hn : 0 < n) (i : ℕ) :
    ((2 + (i : ℝ) / n) : ℝ)⁻¹ - (2 + ((i + 1 : ℕ) : ℝ) / n)⁻¹ ≤ (n : ℝ)⁻¹ := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let a : ℝ := 2 + (i : ℝ) / n
  let b : ℝ := 2 + ((i + 1 : ℕ) : ℝ) / n
  have ha : 2 ≤ a := by exact le_add_of_nonneg_right (by positivity)
  have hb : 2 ≤ b := by exact le_add_of_nonneg_right (by positivity)
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hba : b - a = (n : ℝ)⁻¹ := by
    dsimp [a,b]
    push_cast
    ring
  change a⁻¹ - b⁻¹ ≤ (n : ℝ)⁻¹
  have he : a⁻¹ - b⁻¹ = (b - a) / (a * b) := by field_simp
  rw [he, hba]
  apply div_le_self (by positivity)
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

set_option maxHeartbeats 1000000 in
/-- The normalized interior (L^2)-to-(C^1) estimate on the unit ball.
The oscillation threshold depends only on the uniform coefficient bounds
and the dimension. -/
theorem normalized_unit_evaluation (hn : 2 ≤ n) (x : E n)
    {lam Λ B : ℝ} (hlam : 0 < lam) (hΛ : 0 ≤ Λ) (hB : 0 ≤ B) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ {A : Matrix (Fin n) (Fin n) ℝ},
      (∀ ξ : E n, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) →
      ∀ {Ω : Opens (E n)}, closedBall x 1 ⊆ Ω →
      ∀ {L : Op n} {m : E n → Matrix (Fin n) (Fin n) ℝ},
      L.Admissible Ω → (∀ y ∈ Ω, L.a y = cplx (m y)) → UnitCoefficientBounds x L m A δ Λ B →
      ∀ {u : E n → ℂ} {Du : E n → E n →L[ℝ] ℂ} {D2u : E n → E n →L[ℝ] E n →L[ℝ] ℂ},
      H2Loc Ω u Du D2u →
      (∀ᵐ y ∂volume.restrict (Ω : Set (E n)), L.jet u Du D2u y = 0) →
      ContDiffOn ℝ 1 u Ω →
      ‖u x‖ + ‖fderiv ℝ u x‖ ≤ C * lpNorm u 2 (volume.restrict (ball x 1)) := by
  let j := n * n
  let P : ℕ → ℝ≥0 := fun i => 2 + (i : ℝ≥0) / n
  let ρ : ℕ → ℝ := fun i => 1 / 2 + 1 / (2 * ((i : ℝ) + 1))
  have hP i : 1 < (P i : ℝ≥0∞) := by
    exact_mod_cast (show (1 : ℝ≥0) < 2 + (i : ℝ≥0) / n from
      (by norm_num : (1 : ℝ≥0) < 2).trans_le le_self_add)
  have hpq i : P i ≤ P (i + 1) := by
    dsimp [P]
    gcongr
    omega
  have hρ i : 0 < ρ i ∧ ρ i ≤ 1 := by
    constructor
    · dsimp [ρ]; positivity
    · have h : 1 / (2 * ((i : ℝ) + 1)) ≤ 1 / 2 := by
        apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        linarith [Nat.cast_nonneg (α := ℝ) i]
      dsimp [ρ]
      linarith
  have hρmono i : ρ (i + 1) < ρ i := by
    dsimp [ρ]
    push_cast
    apply add_lt_add_right
    apply div_lt_div_of_pos_left (by norm_num) (by positivity)
    linarith
  have hq : P j = (n : ℝ≥0) + 2 := by
    have hn0 : (n : ℝ≥0) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    dsimp [P, j]
    push_cast
    rw [mul_div_cancel_right₀ _ hn0, add_comm]
  have hfin : (n : ℝ≥0∞) < (P j : ℝ≥0∞) := by
    rw [hq]
    exact_mod_cast (show (n : ℝ≥0) < n + 2 by exact lt_add_of_pos_right _ (by norm_num))
  obtain ⟨δ₁, hδ₁, C₁, hC₁, hchain⟩ := normalized_value_gain_chain (j := j) P ρ
    (fun i _ => hP i) (fun i _ => hpq i) (fun i _ => by
      simpa only [P, NNReal.coe_add, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_ofNat]
        using small_exponent_step (show 0 < n by omega) i)
    (fun i _ => hρ i) (fun i _ => hρmono i) (x := x) hlam hΛ hB
  have : Fact (1 ≤ (P j : ℝ≥0∞)) := ⟨(hP j).le⟩
  obtain ⟨δ₂, hδ₂, C₂, hC₂, hjet⟩ :=
    normalized_complex_jet_ball (n := n) (hP j) ENNReal.coe_ne_top hlam hΛ hB
  let R := ρ j
  let r := R / 2
  let V : Opens (E n) := ⟨ball x r, isOpen_ball⟩
  have hr : 0 < r := half_pos (hρ j).1
  have hrR : r < R := half_lt_self (hρ j).1
  obtain ⟨C₃, hC₃, hmorrey⟩ := complex_morrey_of_components (p := (P j : ℝ≥0∞))
    (show 0 < n by omega) hfin (Ω := V) isCompact_singleton
    (singleton_subset_iff.mpr (mem_ball_self hr))
  let M := max ((R - r)⁻¹) ((R - r) ^ 2)⁻¹
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have origin : ∀ {A : Matrix (Fin n) (Fin n) ℝ},
      (∀ ξ : E n, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) →
      ∀ {Ω : Opens (E n)}, closedBall x 1 ⊆ Ω →
      ∀ {L : Op n} {m : E n → Matrix (Fin n) (Fin n) ℝ},
      L.Admissible Ω → (∀ y ∈ Ω, L.a y = cplx (m y)) →
      UnitCoefficientBounds x L m A (min δ₁ δ₂) Λ B →
      ∀ {u : E n → ℂ} {Du : E n → E n →L[ℝ] ℂ} {D2u : E n → E n →L[ℝ] E n →L[ℝ] ℂ},
      H2Loc Ω u Du D2u →
      (∀ᵐ y ∂volume.restrict (Ω : Set (E n)), L.jet u Du D2u y = 0) →
      ContDiffOn ℝ 1 u Ω →
      ‖u x‖ + ‖fderiv ℝ u x‖ ≤
        (C₃ * (1 + M * C₂) * C₁ * 2) * lpNorm u 2 (volume.restrict (ball x 1)) := by
    intro A hA Ω hΩ L m hL hm hc u Du D2u hu heq hg
    let W : Opens (E n) := ⟨ball x 1, isOpen_ball⟩
    have hWΩ : W ≤ Ω := ball_subset_closedBall.trans hΩ
    have hrep (i : ℕ) [Fact (1 ≤ (P i : ℝ≥0∞))] : ComponentRepresentatives W (P i : ℝ≥0∞) u := by
      have hpi : 2 ≤ P i := by dsimp [P]; exact le_self_add
      have hreg := regW_exists hn hL hu (f := fun _ => 0) heq hpi (fun _ _ _ => MemLp.zero)
      have hcl : closure (W : Set (E n)) ⊆ Ω := closure_ball_subset_closedBall.trans hΩ
      obtain ⟨wr, hwr⟩ := hreg W isCompact_closure_ball hcl Complex.reCLM
      obtain ⟨wi, hwi⟩ := hreg W isCompact_closure_ball hcl Complex.imCLM
      exact ⟨fun k => if k then wi else wr, hwr, hwi⟩
    have hcoeff₁ : UnitCoefficientBounds x L m A δ₁ Λ B :=
      ⟨hc.meas, hc.osc.mono fun y hy hyB i k => (hy hyB i k).trans (min_le_left _ _),
        hc.principal_bound, hc.drift_mem, hc.potential_mem, hc.drift_bound, hc.potential_bound⟩
    have hweak₁ := hu.1.2.2.mono hWΩ
    have hweak₂ := hu.2.2.mono hWΩ
    have hEq := ae_restrict_of_ae_restrict_of_subset hWΩ heq
    have hch := hchain hA (Ω := W) Subset.rfl (fun y hy => hm y (hWΩ hy)) hcoeff₁
      hweak₁ hweak₂ hEq (fun i _ _ => hrep i)
    have hP0 : (P 0 : ℝ≥0∞) = 2 := by norm_num [P]
    have hρ0 : ρ 0 = 1 := by norm_num [ρ]
    rw [hP0, hρ0] at hch
    obtain ⟨w, hwr, hwi⟩ := hrep j
    have hRW : ball x R ⊆ W := ball_subset_ball (hρ j).2
    have hμ := Measure.restrict_mono (μ := (volume : Measure (E n))) hRW le_rfl
    have hj := hjet hA (hρ j).1 (hρ j).2 hRW (fun y hy => hm y (hWΩ hy))
      (hc.meas.mono_measure hμ)
      (hc.osc.mono fun y hy hyB i k => (hy (hRW hyB) i k).trans (min_le_right _ _))
      (hc.principal_bound.mono fun y hy hyB => hy (hRW hyB))
      (fun k => (hc.drift_mem k).mono_measure hμ) (hc.potential_mem.mono_measure hμ)
      (ae_mono hμ hc.drift_bound) (ae_mono hμ hc.potential_bound)
      hweak₁ hweak₂ hEq w hwr hwi r ⟨hr, hrR⟩
    let Q := fun t => ∑ k, lpNorm (Wkp.value 2 (w k)) (P j : ℝ≥0∞) (volume.restrict (ball x t))
    let G := ∑ k, lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (w k))) (P j : ℝ≥0∞)
      (volume.restrict (ball x r))
    let H := ∑ k, lpNorm (Wkp.iteratedGradient 1 (w k)) (P j : ℝ≥0∞) (volume.restrict (ball x r))
    have hGV : 0 ≤ G := Finset.sum_nonneg fun _ _ => lpNorm_nonneg
    have hHV : 0 ≤ H := Finset.sum_nonneg fun _ _ => lpNorm_nonneg
    have hG' : G ≤ M * ((R - r) * G) := by
      have hh := mul_le_mul_of_nonneg_right (le_max_left ((R - r)⁻¹) (((R - r)^2)⁻¹))
        (mul_nonneg (sub_nonneg.mpr hrR.le) hGV)
      rwa [← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hrR.ne'), one_mul] at hh
    have hH' : H ≤ M * ((R - r) ^ 2 * H) := by
      have hh := mul_le_mul_of_nonneg_right (le_max_right ((R - r)⁻¹) (((R - r)^2)⁻¹))
        (mul_nonneg (sq_nonneg (R - r)) hHV)
      rwa [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (sub_ne_zero.mpr hrR.ne')), one_mul] at hh
    have hGH : G + H ≤ M * (C₂ * Q R) := by
      apply (add_le_add hG' hH').trans
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left hj hM
    have hV : V ≤ W := (ball_subset_ball hrR.le).trans hRW
    let z := fun k => Wkp.restrictL hV 2 (w k)
    have hnorm : ‖z false‖ + ‖z true‖ ≤ Q r + G + H := by
      have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset Bool))
        (fun k _ => second_order_restrict_norm hV (w k))
      simp only [Finset.sum_add_distrib] at hsum
      change (∑ k, ‖z k‖) ≤ Q r + G + H at hsum
      rw [Fintype.sum_bool] at hsum
      exact (le_of_eq (add_comm _ _)).trans hsum
    have hQr : Q r ≤ Q R := Finset.sum_le_sum fun k _ => lpNorm_mono_measure
      ((Lp.memLp (Wkp.value 2 (w k))).mono_measure hμ)
      (Measure.restrict_mono (ball_subset_ball hrR.le) le_rfl)
    have hval : Q R ≤ C₁ * (lpNorm (fun y => (u y).re) 2 (volume.restrict (ball x 1)) +
        lpNorm (fun y => (u y).im) 2 (volume.restrict (ball x 1))) := by
      unfold Q
      simp only [Fintype.sum_bool,
        lpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset hRW hwr),
        lpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset hRW hwi)]
      simpa only [add_comm] using hch
    have hmor := hmorrey (hg.mono (hV.trans hWΩ)) z
      ((Wkp.value_restrictL_ae hV 2 (w false)).trans (ae_restrict_of_ae_restrict_of_subset hV hwr))
      ((Wkp.value_restrictL_ae hV 2 (w true)).trans (ae_restrict_of_ae_restrict_of_subset hV hwi))
      x (mem_singleton _)
    have huM := hu.1.1 _ hΩ (isCompact_closedBall x 1)
    have huB : MemLp u 2 (volume.restrict (ball x 1)) := huM.mono_measure (Measure.restrict_mono ball_subset_closedBall le_rfl)
    have hre := lpNorm_le_mul_lpNorm_of_ae_le_mul (c := 1)
      (Complex.continuous_re.comp_aestronglyMeasurable huB.aestronglyMeasurable) huB
      (.of_forall fun y => by simpa using Complex.abs_re_le_norm (u y))
    have him := lpNorm_le_mul_lpNorm_of_ae_le_mul (c := 1)
      (Complex.continuous_im.comp_aestronglyMeasurable huB.aestronglyMeasurable) huB
      (.of_forall fun y => by simpa using Complex.abs_im_le_norm (u y))
    have hnorm' : ‖z false‖ + ‖z true‖ ≤ (1 + M * C₂) * Q R := by
      refine hnorm.trans ?_
      rw [add_mul, one_mul, mul_assoc]
      exact (add_assoc _ _ _).le.trans (add_le_add hQr hGH)
    refine hmor.trans ((mul_le_mul_of_nonneg_left hnorm' hC₃.le).trans ?_)
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left
      (hval.trans (mul_le_mul_of_nonneg_left (by simpa only [one_mul, two_mul] using add_le_add hre him) hC₁))
      (by positivity)).trans_eq (by ring)
  exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, C₃ * (1 + M * C₂) * C₁ * 2, by positivity, origin⟩

end LocalCalderon.Thm21.GB
