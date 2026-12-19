module
public import Proof.LocalCalderon.CollarF2WeakComm
public import Proof.LocalCalderon.CollarF2MultiplierJets
import Proof.LocalCalderon.CollarF2Density
import Proof.LocalCalderon.CollarD4Comp
import Proof.LocalCalderon.PropGermInterp
import Mathlib

public section
namespace LocalCalderon.Thm21.Geom.Trace
open Set Filter LocalCalderon.Thm21
open scoped Topology ContDiff
variable {n : ℕ}

/-- The two groups of cutoff commutator terms retain the center cutoff in the
radial contribution. -/
@[expose] noncomputable def radialCommMajorant (C : Collar n) (m : ℕ) (s : ℝ)
    (H : P n → ℂ) (DH : P n → P n →L[ℝ] ℂ) (p : P n) : ℝ :=
  let ζ := energyRadialCutoff C m s
  let Dr := ‖fderiv ℝ ζ p‖
  let D2r := ‖fderiv ℝ (fderiv ℝ ζ) p‖
  C.χ p.2 * (Dr * ‖DH p‖ + (D2r + Dr) * ‖H p‖)

@[expose] noncomputable def centerCommMajorant (C : Collar n) (m : ℕ) (s : ℝ)
    (H : P n → ℂ) (DH : P n → P n →L[ℝ] ℂ) (p : P n) : ℝ :=
  let Dr := ‖fderiv ℝ (energyRadialCutoff C m s) p‖
  let Dχ := ‖iteratedFDeriv ℝ 1 C.χ p.2‖
  let D2χ := ‖iteratedFDeriv ℝ 2 C.χ p.2‖
  Dχ * ‖DH p‖ + (D2χ + Dχ * (1 + 2 * Dr)) * ‖H p‖

private theorem normComm_of_jet_bounds (C : Collar n) (m : ℕ) (s : ℝ)
    (L : Op n) (project : P n → E n) (directions : Fin n → P n)
    (φ : P n → ℝ) (H : P n → ℂ) (DH : P n → P n →L[ℝ] ℂ) (p : P n)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ i j, ‖L.a (project p) i j‖ ≤ A) (hb : ∀ i, ‖L.b (project p) i‖ ≤ B)
    (hd : ∀ i, ‖directions i‖ ≤ 1)
    (heq : φ =ᶠ[𝓝 p] energyMultiplier C m s)
    (hr : ContDiffAt ℝ ∞ (energyRadialCutoff C m s) p) :
    ‖factorCutoffComm L project directions φ H DH p‖ ≤
      (2 * ((n : ℝ) ^ 2 * A) + (n : ℝ) * B) *
        (radialCommMajorant C m s H DH p + centerCommMajorant C m s H DH p) := by
  let ζ := energyRadialCutoff C m s
  let Dr := ‖fderiv ℝ ζ p‖
  let D2r := ‖fderiv ℝ (fderiv ℝ ζ) p‖
  let Dχ := ‖iteratedFDeriv ℝ 1 C.χ p.2‖
  let D2χ := ‖iteratedFDeriv ℝ 2 C.χ p.2‖
  let A' : ℝ := (n : ℝ) ^ 2 * A
  let B' : ℝ := (n : ℝ) * B
  have hA' : 0 ≤ A' := by dsimp [A']; positivity
  have hB' : 0 ≤ B' := by dsimp [B']; positivity
  have hχ := (C.χ_range p.2).1
  have hDχ : 0 ≤ Dχ := norm_nonneg _
  have hD2χ : 0 ≤ D2χ := norm_nonneg _
  have hDr : 0 ≤ Dr := norm_nonneg _
  have hD2r : 0 ≤ D2r := by dsimp [D2r]; positivity
  have hfirst : 0 ≤ C.χ p.2 * Dr + Dχ := by positivity
  have hsecond : 0 ≤ C.χ p.2 * D2r + 2 * Dχ * Dr + D2χ := by positivity
  obtain ⟨h₁, h₂⟩ := energy_multiplier_jet_split hr
  have hφ₁ : ‖fderiv ℝ φ p‖ ≤ C.χ p.2 * Dr + Dχ := by rw [heq.fderiv_eq]; exact h₁
  have hφ₂ : ‖fderiv ℝ (fderiv ℝ φ) p‖ ≤ C.χ p.2 * D2r + 2 * Dχ * Dr + D2χ := by
    rw [heq.fderiv.fderiv_eq]
    exact h₂
  calc
    _ ≤ 2 * A' * ‖fderiv ℝ φ p‖ * ‖DH p‖ +
        (A' * ‖fderiv ℝ (fderiv ℝ φ) p‖ + B' * ‖fderiv ℝ φ p‖) * ‖H p‖ :=
      factorCutoffComm_norm L project directions φ H DH p hA hB ha hb hd
    _ ≤ 2 * A' * (C.χ p.2 * Dr + Dχ) * ‖DH p‖ +
        (A' * (C.χ p.2 * D2r + 2 * Dχ * Dr + D2χ) + B' * (C.χ p.2 * Dr + Dχ)) * ‖H p‖ := by
      gcongr
    _ ≤ (2 * A' + B') * ((C.χ p.2 * Dr + Dχ) * ‖DH p‖ +
        ((C.χ p.2 * D2r + 2 * Dχ * Dr + D2χ) + (C.χ p.2 * Dr + Dχ)) * ‖H p‖) := by
      rw [mul_add (2 * A' + B')]
      apply add_le_add
      · rw [mul_assoc (2 * A')]
        exact mul_le_mul_of_nonneg_right (by linarith)
          (mul_nonneg hfirst (norm_nonneg _))
      · rw [← mul_assoc (2 * A' + B')]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        rw [mul_add (2 * A' + B')]
        exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) hsecond)
          (mul_le_mul_of_nonneg_right (by linarith) hfirst)
    _ = _ := by dsimp [radialCommMajorant, centerCommMajorant, Dr, D2r, Dχ, D2χ, ζ, A', B']; ring

/-- The two normalized factor jets of the localized kernel are controlled
pointwise by the source, radial commutator, and center preparation terms. -/
theorem normalized_cutoff_factor_jets (C : Collar n) (m : ℕ) (s : ℝ) {K : ℕ → ℝ}
    (hC : C.Bounded K) (Kc : ℝ) (L₁ L₂ : Op n) (hL₁ : C.NormOp 0 Kc L₁)
    (hL₂ : C.NormOp 1 Kc L₂) {φ : P n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (H F₀ : P n → ℂ) (DH : P n → P n →L[ℝ] ℂ)
    (D2H : P n → P n →L[ℝ] P n →L[ℝ] ℂ) (p : P n)
    (hx : p.1 ∈ C.Ω) (hy : p.2 ∈ C.Ω)
    (heq : φ =ᶠ[𝓝 p] energyMultiplier C m s)
    (hr : ContDiffAt ℝ ∞ (energyRadialCutoff C m s) p)
    (h₁ : factorJet L₁ Prod.fst axisLeft H DH D2H p = 0)
    (h₂ : factorJet L₂ Prod.snd axisRight H DH D2H p = F₀ p) :
    let V := fun q => φ q • H q
    let DV := cutoffJetFirst φ H DH
    let D2V := cutoffJetSecond φ H DH D2H
    let B := 2 * ((n : ℝ) ^ 2 * K 0) + (n : ℝ) * max 0 Kc
    ‖factorJet L₁ Prod.fst axisLeft V DV D2V p‖ ^ 2 +
        ‖factorJet L₂ Prod.snd axisRight V DV D2V p‖ ^ 2 ≤
      2 * ‖(C.χ p.2 : ℂ) * (energyRadialCutoff C m s p : ℂ) * F₀ p‖ ^ 2 +
      6 * B ^ 2 * ((radialCommMajorant C m s H DH p) ^ 2 +
        (centerCommMajorant C m s H DH p) ^ 2) := by
  let B := 2 * ((n : ℝ) ^ 2 * K 0) + (n : ℝ) * max 0 Kc
  let u := radialCommMajorant C m s H DH p
  let v := centerCommMajorant C m s H DH p
  let f := ‖(C.χ p.2 : ℂ) * (energyRadialCutoff C m s p : ℂ) * F₀ p‖
  obtain ⟨-, -, hA₁, hA₂, -, -⟩ := normalized_density_bounds C hC (p := p) hx hy
  have hK := (D4Local.K0_pos C hC).le
  have hb := le_max_right 0 Kc
  have hc₁ := normComm_of_jet_bounds C m s L₁ Prod.fst axisLeft φ H DH p hK (le_max_left 0 Kc)
    (fun i j => by
      rw [(hL₁ p.1 hx).1]
      simpa [cplx, Complex.norm_real, Real.norm_eq_abs] using hA₁ i j)
    (fun i => ((hL₁ p.1 hx).2.1 i).trans hb)
    (fun i => by simp [axisLeft, Prod.norm_def, PG.norm_axis]) heq hr
  have hc₂ := normComm_of_jet_bounds C m s L₂ Prod.snd axisRight φ H DH p hK (le_max_left 0 Kc)
    (fun i j => by
      rw [(hL₂ p.2 hy).1]
      simpa [cplx, Complex.norm_real, Real.norm_eq_abs] using hA₂ i j)
    (fun i => ((hL₂ p.2 hy).2.1 i).trans hb)
    (fun i => by simp [axisRight, Prod.norm_def, PG.norm_axis]) heq hr
  dsimp only
  rw [factorJet_cutoff _ _ _ hφ, factorJet_cutoff _ _ _ hφ, h₁, h₂, smul_zero, zero_add]
  have hsrc : ‖φ p • F₀ p‖ = f := by
    rw [heq.eq_of_nhds, Complex.real_smul]
    dsimp [f, energyMultiplier]
    rw [Complex.ofReal_mul]
  have hsq₁ := pow_le_pow_left₀ (norm_nonneg _) hc₁ 2
  have hsq₂ := pow_le_pow_left₀ (norm_nonneg _)
    ((norm_add_le _ _).trans (add_le_add (le_of_eq hsrc) hc₂)) 2
  have hsq₃ : (B * (u + v)) ^ 2 + (f + B * (u + v)) ^ 2 ≤
      2 * f ^ 2 + 6 * B ^ 2 * (u ^ 2 + v ^ 2) := by
    nlinarith [sq_nonneg (f - B * (u + v)), sq_nonneg (B * (u - v))]
  exact (add_le_add hsq₁ hsq₂).trans hsq₃

end LocalCalderon.Thm21.Geom.Trace
#print axioms LocalCalderon.Thm21.Geom.Trace.normalized_cutoff_factor_jets
