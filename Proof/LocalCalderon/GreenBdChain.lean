module

public import Proof.LocalCalderon.GreenBdGainStep
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open MeasureTheory Filter TopologicalSpace Metric Set TauCeti
open scoped ENNReal NNReal

variable {n : ℕ}

/-- Fixed coefficient bounds on the unit ball. The normalized equation itself
is used on an ambient open set so that every ball in the finite chain has room. -/
structure UnitCoefficientBounds (x : E n) (L : Op n)
    (m : E n → Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (δ Λ B : ℝ) : Prop where
  meas : AEStronglyMeasurable m (volume.restrict (ball x 1))
  osc : ∀ᵐ y, y ∈ ball x 1 → ∀ i j, |m y i j - A i j| ≤ δ
  principal_bound : ∀ᵐ y, y ∈ ball x 1 → ∀ i j, |m y i j| ≤ Λ
  drift_mem : ∀ i, MemLp (fun y => L.b y i) ⊤ (volume.restrict (ball x 1))
  potential_mem : MemLp L.c ⊤ (volume.restrict (ball x 1))
  drift_bound : ∀ᵐ y ∂volume.restrict (ball x 1), ∀ i, ‖L.b y i‖ ≤ B
  potential_bound : ∀ᵐ y ∂volume.restrict (ball x 1), ‖L.c y‖ ≤ B

/-- Real and imaginary Sobolev representatives of a single complex value. -/
def ComponentRepresentatives (Ω : Opens (E n)) (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : E n → ℂ) : Prop :=
  ∃ w : Bool → Wkp (volume : Measure (E n)) Ω p 2,
    ((Wkp.value 2 (w false) : E n → ℝ) =ᵐ[volume.restrict (Ω : Set (E n))] fun y => (u y).re) ∧
    ((Wkp.value 2 (w true) : E n → ℝ) =ᵐ[volume.restrict (Ω : Set (E n))] fun y => (u y).im)

private theorem finite_gain_compose {Data : Type*} {a : ℕ → Data → ℝ}
    {ok : ℝ → Data → Prop} (hmono : ∀ {d e z}, d ≤ e → ok d z → ok e z)
    {j : ℕ}
    (hstep : ∀ i < j, ∃ δ > 0, ∃ C ≥ 0, ∀ z, ok δ z → a (i + 1) z ≤ C * a i z) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ z, ok δ z → a j z ≤ C * a 0 z := by
  induction j with
  | zero => exact ⟨1, one_pos, 1, zero_le_one, fun z _ => by rw [one_mul]⟩
  | succ j ih =>
    obtain ⟨δ₁, hδ₁, C₁, hC₁, h₁⟩ := ih (fun i hi => hstep i (hi.trans (Nat.lt_succ_self j)))
    obtain ⟨δ₂, hδ₂, C₂, hC₂, h₂⟩ := hstep j (Nat.lt_succ_self _)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, C₂ * C₁, mul_nonneg hC₂ hC₁, fun z hz => ?_⟩
    exact (h₂ z (hmono (min_le_right _ _) hz)).trans
      ((mul_le_mul_of_nonneg_left (h₁ z (hmono (min_le_left _ _) hz)) hC₂).trans_eq
        (mul_assoc _ _ _).symm)

private structure ChainData (x : E n) (P : ℕ → ℝ≥0) (A : Matrix (Fin n) (Fin n) ℝ) (Λ B : ℝ) (j : ℕ) where
  Ω : Opens (E n)
  room : ball x 1 ⊆ Ω
  L : Op n
  m : E n → Matrix (Fin n) (Fin n) ℝ
  normalized : ∀ y ∈ Ω, L.a y = cplx (m y)
  u : E n → ℂ
  Du : E n → E n →L[ℝ] ℂ
  D2u : E n → E n →L[ℝ] E n →L[ℝ] ℂ
  weak₁ : HasWeakFDerivOn volume Ω u Du
  weak₂ : HasWeakFDerivOn volume Ω Du D2u
  eqn : ∀ᵐ y ∂volume.restrict (Ω : Set (E n)), L.jet u Du D2u y = 0
  reps : ∀ i < j, ∀ [Fact (1 ≤ ((P i : ℝ≥0) : ℝ≥0∞))], ComponentRepresentatives Ω (P i : ℝ≥0∞) u

/-- Quantitative finite exponent chain with one oscillation threshold. -/
theorem normalized_value_gain_chain {j : ℕ} (P : ℕ → ℝ≥0) (ρ : ℕ → ℝ)
    (hP : ∀ i ≤ j, 1 < (P i : ℝ≥0∞)) (hPmono : ∀ i < j, P i ≤ P (i + 1))
    (hgap : ∀ i < j, (P i : ℝ)⁻¹ - (P (i + 1) : ℝ)⁻¹ ≤ (n : ℝ)⁻¹)
    (hρ : ∀ i ≤ j, 0 < ρ i ∧ ρ i ≤ 1) (hρmono : ∀ i < j, ρ (i + 1) < ρ i)
    {x : E n} {lam Λ B : ℝ} (hlam : 0 < lam) (hΛ : 0 ≤ Λ) (hB : 0 ≤ B) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ {A : Matrix (Fin n) (Fin n) ℝ},
      (∀ ξ : E n, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) →
      ∀ {Ω : Opens (E n)}, ball x 1 ⊆ Ω →
      ∀ {L : Op n} {m : E n → Matrix (Fin n) (Fin n) ℝ},
      (∀ y ∈ Ω, L.a y = cplx (m y)) → UnitCoefficientBounds x L m A δ Λ B →
      ∀ {u : E n → ℂ} {Du : E n → E n →L[ℝ] ℂ} {D2u : E n → E n →L[ℝ] E n →L[ℝ] ℂ},
      HasWeakFDerivOn volume Ω u Du → HasWeakFDerivOn volume Ω Du D2u →
      (∀ᵐ y ∂volume.restrict (Ω : Set (E n)), L.jet u Du D2u y = 0) →
      (∀ i < j, ∀ [Fact (1 ≤ ((P i : ℝ≥0) : ℝ≥0∞))], ComponentRepresentatives Ω (P i : ℝ≥0∞) u) →
      lpNorm (fun y => (u y).re) (P j : ℝ≥0∞) (volume.restrict (ball x (ρ j))) +
        lpNorm (fun y => (u y).im) (P j : ℝ≥0∞) (volume.restrict (ball x (ρ j))) ≤ C *
      (lpNorm (fun y => (u y).re) (P 0 : ℝ≥0∞) (volume.restrict (ball x (ρ 0))) +
        lpNorm (fun y => (u y).im) (P 0 : ℝ≥0∞) (volume.restrict (ball x (ρ 0)))) := by
  -- The thresholds and constants from the one-step lemma do not depend on the
  -- frozen matrix; include matrices together with their ellipticity in the data.
  let Data := (Σ A : {A : Matrix (Fin n) (Fin n) ℝ //
    ∀ ξ : E n, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ}, ChainData x P A.1 Λ B j)
  let ok : ℝ → Data → Prop := fun δ z => UnitCoefficientBounds x z.2.L z.2.m z.1.1 δ Λ B
  let a : ℕ → Data → ℝ := fun i z =>
    lpNorm (fun y => (z.2.u y).re) (P i : ℝ≥0∞) (volume.restrict (ball x (ρ i))) +
    lpNorm (fun y => (z.2.u y).im) (P i : ℝ≥0∞) (volume.restrict (ball x (ρ i)))
  have hm {d e : ℝ} {z : Data} (h : d ≤ e) (hz : ok d z) : ok e z :=
    ⟨hz.meas, hz.osc.mono fun y hy hyB i k => (hy hyB i k).trans h, hz.principal_bound,
      hz.drift_mem, hz.potential_mem, hz.drift_bound, hz.potential_bound⟩
  have hstep i (hi : i < j) : ∃ δ > 0, ∃ C ≥ 0, ∀ z, ok δ z →
      a (i + 1) z ≤ C * a i z := by
    have hi' : i + 1 ≤ j := hi
    have hp := hP i hi.le
    have : Fact (1 ≤ (P i : ℝ≥0∞)) := ⟨hp.le⟩
    obtain ⟨δ, hδ, C, hC, hgain⟩ := normalized_value_gain_step hp (hPmono i hi) (hgap i hi)
      (x := x) (hρ _ hi').1 (hρmono i hi) (hρ _ hi.le).2 hlam hΛ hB
    refine ⟨δ, hδ, C, hC, fun z hz => ?_⟩
    have hball := ball_subset_ball (hρ i hi.le).2 (x := x)
    have hμ := Measure.restrict_mono (μ := (volume : Measure (E n))) hball le_rfl
    obtain ⟨w, hwr, hwi⟩ := z.2.reps i hi
    exact hgain z.1.2 (hball.trans z.2.room) z.2.normalized (hz.meas.mono_measure hμ)
      (hz.osc.mono fun y hy hyB => hy (hball hyB))
      (hz.principal_bound.mono fun y hy hyB => hy (hball hyB))
      (fun k => (hz.drift_mem k).mono_measure hμ) (hz.potential_mem.mono_measure hμ)
      (ae_mono hμ hz.drift_bound) (ae_mono hμ hz.potential_bound) z.2.weak₁ z.2.weak₂ z.2.eqn
      w hwr hwi
  obtain ⟨δ, hδ, C, hC, h⟩ := finite_gain_compose (a := a) (ok := ok) (j := j) (fun {d e z} => hm (z := z)) hstep
  refine ⟨δ, hδ, C, hC, ?_⟩
  intro A hA Ω hΩ L m hm hc u Du D2u hu hDu heq hw
  exact h ⟨⟨A, hA⟩, ⟨Ω, hΩ, L, m, hm, u, Du, D2u, hu, hDu, heq, hw⟩⟩ hc

end LocalCalderon.Thm21.GB
