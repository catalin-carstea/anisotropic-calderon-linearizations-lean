module

public import Proof.LocalCalderon.CollarF2EnergyInput
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Energy

open LocalCalderon.Thm21 Set MeasureTheory Trace
open scoped ENNReal ContDiff
variable {n : ℕ}
set_option maxSynthPendingDepth 4
set_option synthInstance.maxHeartbeats 250000

abbrev FirstJet (n : ℕ) := P n →L[ℝ] ℂ
abbrev SecondJet (n : ℕ) := P n →L[ℝ] FirstJet n
abbrev Jet (n : ℕ) := ℂ × (FirstJet n × SecondJet n)

abbrev jetValue (n : ℕ) : Jet n →L[ℝ] ℂ :=
  ContinuousLinearMap.fst ℝ _ _
abbrev jetFirst (n : ℕ) : Jet n →L[ℝ] FirstJet n :=
  (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
abbrev jetSecond (n : ℕ) : Jet n →L[ℝ] SecondJet n :=
  (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)

/-- The expression used in the weak factor equation is linear in the full jet. -/
def factorJetLinear (L : Op n) (x : E n) (directions : Fin n → P n) : Jet n →L[ℝ] ℂ :=
  -(∑ i, ∑ k, (ContinuousLinearMap.mul ℝ ℂ (L.a x i k)).comp
    ((ContinuousLinearMap.apply ℝ ℂ (directions k)).comp
      ((ContinuousLinearMap.apply ℝ (FirstJet n) (directions i)).comp (jetSecond n)))) +
  (∑ i, (ContinuousLinearMap.mul ℝ ℂ (L.b x i)).comp
    ((ContinuousLinearMap.apply ℝ ℂ (directions i)).comp (jetFirst n))) +
  (ContinuousLinearMap.mul ℝ ℂ (L.c x)).comp (jetValue n)

theorem factorJetLinear_apply (L : Op n) (project : P n → E n) (directions : Fin n → P n)
    (u : P n → ℂ) (Du : P n → FirstJet n) (D2u : P n → SecondJet n) (p : P n) :
    factorJetLinear L (project p) directions (u p, Du p, D2u p) =
      factorJet L project directions u Du D2u p := by
  simp [factorJetLinear, factorJet]

theorem factorJetLinear_bound (L : Op n) (x : E n) (directions : Fin n → P n) {ka kb : ℝ}
    (ha : 0 ≤ ka) (hb : 0 ≤ kb) (hd : ∀ i, ‖directions i‖ ≤ 1)
    (hA : ∀ i k, ‖L.a x i k‖ ≤ ka) (hB : ∀ i, ‖L.b x i‖ ≤ kb) (hC : ‖L.c x‖ ≤ kb) :
    ‖factorJetLinear L x directions‖ ≤ (n : ℝ) ^ 2 * ka + (n + 1 : ℝ) * kb := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  rintro ⟨v, Dv, D2v⟩
  let J : Jet n := (v, Dv, D2v)
  have hv : ‖v‖ ≤ ‖J‖ := le_max_left _ _
  have hDv : ‖Dv‖ ≤ ‖J‖ := (le_max_left _ _).trans (le_max_right _ _)
  have hD2v : ‖D2v‖ ≤ ‖J‖ := (le_max_right _ _).trans (le_max_right _ _)
  have h1 (i : Fin n) : ‖Dv (directions i)‖ ≤ ‖J‖ := by
    refine (Dv.le_opNorm _).trans ?_
    calc
      _ ≤ ‖Dv‖ * 1 := mul_le_mul_of_nonneg_left (hd i) (norm_nonneg _)
      _ ≤ ‖J‖ := by simpa using hDv
  have h2 (i k : Fin n) : ‖D2v (directions i) (directions k)‖ ≤ ‖J‖ := by
    refine ((D2v (directions i)).le_opNorm _).trans ?_
    have hd' : ‖D2v (directions i)‖ ≤ ‖J‖ := by
      refine (D2v.le_opNorm _).trans ?_
      calc
        _ ≤ ‖D2v‖ * 1 := mul_le_mul_of_nonneg_left (hd i) (norm_nonneg _)
        _ ≤ ‖J‖ := by simpa using hD2v
    calc
      _ ≤ ‖D2v (directions i)‖ * 1 := mul_le_mul_of_nonneg_left (hd k) (norm_nonneg _)
      _ ≤ ‖J‖ := by simpa using hd'
  let A := fun i k => L.a x i k * D2v (directions i) (directions k)
  let B := fun i => L.b x i * Dv (directions i)
  let C := L.c x * v
  have hA' (i k) : ‖A i k‖ ≤ ka * ‖J‖ := by
    dsimp [A]
    exact (norm_mul _ _).le.trans (mul_le_mul (hA i k) (h2 i k) (norm_nonneg _) ha)
  have hB' (i) : ‖B i‖ ≤ kb * ‖J‖ := by
    dsimp [B]
    exact (norm_mul _ _).le.trans (mul_le_mul (hB i) (h1 i) (norm_nonneg _) hb)
  have hC' : ‖C‖ ≤ kb * ‖J‖ := by
    dsimp [C]
    exact (norm_mul _ _).le.trans (mul_le_mul hC hv (norm_nonneg _) hb)
  have hsumA : ‖∑ i, ∑ k, A i k‖ ≤ (n : ℝ) ^ 2 * (ka * ‖J‖) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin n, ∑ _k : Fin n, ka * ‖J‖ :=
        Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun k _ => hA' i k)
      _ = _ := by simp; ring
  have hsumB : ‖∑ i, B i‖ ≤ (n : ℝ) * (kb * ‖J‖) := by
    simpa using (norm_sum_le Finset.univ B).trans (Finset.sum_le_sum fun i _ => hB' i)
  calc
    ‖factorJetLinear L x directions J‖ = ‖-(∑ i, ∑ k, A i k) + (∑ i, B i) + C‖ := by
      simp [J, factorJetLinear, A, B, C]
    _ ≤ ‖∑ i, ∑ k, A i k‖ + ‖∑ i, B i‖ + ‖C‖ := by
      exact (norm_add_le _ _).trans (add_le_add_left
        (by simpa only [norm_neg] using norm_add_le (-(∑ i, ∑ k, A i k)) (∑ i, B i)) _)
    _ ≤ _ := by linarith only [hsumA, hsumB, hC']

/-- The first-order and zeroth-order terms in the left side of F1. -/
def inputJetLinear (w d : ℝ) : Jet n →L[ℝ] (FirstJet n × ℂ) :=
  Real.sqrt w • (jetFirst n).prod (d⁻¹ • jetValue n)

/-- The two weighted factor equations in the right side of F1. -/
def outputJetLinear (C : Collar n) (m : ℕ) (s : ℝ) (L₁ L₂ : Op n) (p : P n) :
    Jet n →L[ℝ] (ℂ × ℂ) :=
  Real.sqrt (C.W₀ m s p) •
    (factorJetLinear L₁ p.1 axisLeft).prod (factorJetLinear L₂ p.2 axisRight)

theorem inputJetLinear_bound (w d : ℝ) {W D : ℝ} (hw : w ≤ W) (hD : 0 ≤ D)
    (hd : |d⁻¹| ≤ D) :
    ‖inputJetLinear (n := n) w d‖ ≤ √W * max 1 D := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro J
  change ‖√w • (J.2.1, d⁻¹ • J.1)‖ ≤ _
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Prod.norm_def (x := (J.2.1, _))]
  have h1 : ‖J.2.1‖ ≤ ‖J‖ := (le_max_left _ _).trans (le_max_right _ _)
  have h0 : ‖J.1‖ ≤ ‖J‖ := le_max_left _ _
  apply (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hw) (by positivity)).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply max_le
  · exact h1.trans (by simpa using mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) D) (norm_nonneg J))
  · calc
      _ ≤ D * ‖J‖ := mul_le_mul hd h0 (norm_nonneg _) hD
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

end LocalCalderon.Thm21.Geom.Energy
