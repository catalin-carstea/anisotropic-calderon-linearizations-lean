module
public import Proof.LocalCalderon.CollarF2EnergySupport
import Proof.LocalCalderon.CutReg
import Mathlib

public section
namespace LocalCalderon.Thm21.Geom.Trace
open Set Filter LocalCalderon.Thm21
open scoped Topology ContDiff ENNReal
variable {n : ℕ}

/-- First and second product jet bounds at a point of local smoothness. -/
theorem scalar_cutoff_product_jets {f g : P n → ℝ} {p : P n}
    (hf : ContDiffAt ℝ ∞ f p) (hg : ContDiffAt ℝ ∞ g p) :
    ‖fderiv ℝ (fun q => f q * g q) p‖ ≤
      |f p| * ‖fderiv ℝ g p‖ + |g p| * ‖fderiv ℝ f p‖ ∧
    ‖fderiv ℝ (fderiv ℝ (fun q => f q * g q)) p‖ ≤
      |f p| * ‖fderiv ℝ (fderiv ℝ g) p‖ + 2 * ‖fderiv ℝ f p‖ * ‖fderiv ℝ g p‖ +
        |g p| * ‖fderiv ℝ (fderiv ℝ f) p‖ := by
  have hf' : ContDiffAt ℝ 2 f p := hf.of_le (by norm_num)
  have hg' : ContDiffAt ℝ 2 g p := hg.of_le (by norm_num)
  obtain ⟨U, hU, hUo, hpU⟩ := mem_nhds_iff.1
    ((hf'.eventually (by norm_num)).and (hg'.eventually (by norm_num)))
  have hs : UniqueDiffOn ℝ U := hUo.uniqueDiffOn
  have hfo : ContDiffOn ℝ 2 f U := fun q hq => (hU hq).1.contDiffWithinAt
  have hgo : ContDiffOn ℝ 2 g U := fun q hq => (hU hq).2.contDiffWithinAt
  have h₁ := norm_iteratedFDerivWithin_mul_le hfo hgo hs hpU (n := 1) (by norm_num)
  have h₂ := norm_iteratedFDerivWithin_mul_le hfo hgo hs hpU (n := 2) (by norm_num)
  simp only [iteratedFDerivWithin_of_isOpen _ hUo hpU, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add] at h₁ h₂
  simp only [Nat.reduceSub, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one,
    one_mul, norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one,
    Real.norm_eq_abs] at h₁ h₂
  have hnorm (f : P n → ℝ) :
      ‖iteratedFDeriv ℝ 2 f p‖ = ‖fderiv ℝ (fderiv ℝ f) p‖ := by
    rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
  simp only [hnorm, Nat.choose_one_right, Nat.cast_ofNat] at h₂
  exact ⟨h₁.trans_eq (by ring), h₂.trans_eq (by ring)⟩

/-- The full collar multiplier splits into the radial jets and two center
cutoff jets. These estimates carry the factors of χ needed for absorption. -/
theorem energy_multiplier_jet_split {C : Collar n} {m : ℕ} {s : ℝ} {p : P n}
    (hr : ContDiffAt ℝ ∞ (energyRadialCutoff C m s) p) :
    let Dχ := ‖iteratedFDeriv ℝ 1 C.χ p.2‖
    let D2χ := ‖iteratedFDeriv ℝ 2 C.χ p.2‖
    let Dr := ‖fderiv ℝ (energyRadialCutoff C m s) p‖
    let D2r := ‖fderiv ℝ (fderiv ℝ (energyRadialCutoff C m s)) p‖
    ‖fderiv ℝ (energyMultiplier C m s) p‖ ≤ C.χ p.2 * Dr + Dχ ∧
    ‖fderiv ℝ (fderiv ℝ (energyMultiplier C m s)) p‖ ≤
      C.χ p.2 * D2r + 2 * Dχ * Dr + D2χ := by
  let χp := fun q : P n => C.χ q.2
  let ζ := energyRadialCutoff C m s
  have hχ : ContDiffAt ℝ ∞ χp p := (C.χ_smooth.contDiffAt (x := p.2)).comp p contDiffAt_snd
  have hχ₁ := CutReg.norm_iteratedFDeriv_snd_le (Ω := univ) isOpen_univ C.χ_smooth.contDiffOn
    (x := p.1) (y := p.2) (mem_univ _) 1
  have hχ₂ := CutReg.norm_iteratedFDeriv_snd_le (Ω := univ) isOpen_univ C.χ_smooth.contDiffOn
    (x := p.1) (y := p.2) (mem_univ _) 2
  rw [Prod.mk.eta, norm_iteratedFDeriv_one] at hχ₁
  rw [Prod.mk.eta, ← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at hχ₂
  have hr0 : ζ p ∈ Icc (0 : ℝ) 1 := energyCutoff_range (C.d p.1 p.2 / C.z m s p.2)
  have habs : |ζ p| ≤ 1 := by rw [abs_of_nonneg hr0.1]; exact hr0.2
  obtain ⟨h₁, h₂⟩ := scalar_cutoff_product_jets hχ hr
  have hχabs : |χp p| = C.χ p.2 := abs_of_nonneg (C.χ_range _).1
  rw [hχabs] at h₁ h₂
  refine ⟨h₁.trans (add_le_add_right ?_ _), h₂.trans (add_le_add ?_ ?_)⟩
  · simpa only [one_mul] using mul_le_mul habs hχ₁ (norm_nonneg _) zero_le_one
  · exact add_le_add_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hχ₁ (by norm_num)) (norm_nonneg _)) _
  · simpa only [one_mul] using mul_le_mul habs hχ₂ (norm_nonneg _) zero_le_one

end LocalCalderon.Thm21.Geom.Trace
#print axioms LocalCalderon.Thm21.Geom.Trace.scalar_cutoff_product_jets
#print axioms LocalCalderon.Thm21.Geom.Trace.energy_multiplier_jet_split
