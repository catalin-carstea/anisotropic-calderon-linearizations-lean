module

public import Proof.LocalCalderon.GreenBdSmoothCompact
public import Proof.LocalCalderon.GreenBdWeakEvaluation
public import Proof.LocalCalderon.GreenBdSmoothRepresentative
import Proof.LocalCalderon.ProductUCPTranspose
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open MeasureTheory Filter TopologicalSpace Metric Set
open LocalCalderon.Thm21.GK0 LocalCalderon.Thm21.PU
open scoped ENNReal NNReal ContDiff

variable {n : ℕ}

private theorem weak_homogeneous_congr' {L : Op n} {U : Opens (E n)}
    {u v : E n → ℂ} (he : u =ᵐ[volume.restrict (U : Set (E n))] v)
    (hu : VeryWeakSol L U u 0) : VeryWeakSol L U v 0 := by
  refine ⟨fun K hK hKc => (hu.1 K hK hKc).ae_eq (ae_restrict_of_ae_restrict_of_subset hK he), ?_⟩
  intro φ hφ hφc hs
  rw [← hu.2 φ hφ hφc hs]
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' U.isOpen.measurableSet).mp he] with x hx
  by_cases hxU : x ∈ U
  · rw [hx hxU]
  · have hzero := (app_appT_zero L (fun h => hxU (hs h))).2
    rw [hzero, mul_zero, mul_zero]

/-- Higher-order evaluation for every homogeneous very weak solution of an admissible operator
with smooth potential. -/
theorem veryWeak_compact_jet (hn : 2 ≤ n) {L : Op n} {Ω : Opens (E n)}
    (hL : L.Admissible Ω) (hcs : ContDiffOn ℝ ∞ L.c Ω) {K : Set (E n)} (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) (k : ℕ) :
    ∃ R > 0, ∃ C ≥ 0, ∀ x ∈ K, ∀ r ∈ Ioo 0 R, ∀ {V : Opens (E n)}, V ≤ Ω →
      closedBall x r ⊆ V → ∀ {u : E n → ℂ}, VeryWeakSol L V u 0 →
      ‖iteratedFDeriv ℝ k (prep u) x‖ ≤
        C * r ^ (-(n : ℝ) / 2 - k) * Real.sqrt (∫ y in ball x r, ‖u y‖ ^ 2) := by
  obtain ⟨κ, hκ, hκ0, ha, hb, hc, m, hm, hprincipal⟩ := Nrm_data hL
  let N := Nrm κ L
  have hN : N.Admissible Ω :=
    ⟨ha, hb, hc, fun _ => 1, m, contDiffOn_const, fun _ _ => one_ne_zero, hm,
      fun y hy => by rw [hprincipal y hy, one_smul]⟩
  have hcN : ContDiffOn ℝ ∞ N.c Ω := (hκ.inv hκ0).mul hcs
  obtain ⟨R, hR, C, hC, hest⟩ := normalized_compact_jet hn hN hcN hm hprincipal hK hKΩ k
  refine ⟨R, hR, C, hC, ?_⟩
  intro x hx r hr V hV hcl u hu
  have hNor : VeryWeakSol N V u 0 := by
    refine ⟨hu.1, ?_⟩
    intro φ hφ hφc hs
    have hψ : ContDiff ℝ ∞ (fun z => (κ z)⁻¹ * φ z) :=
      contDiff_inv_mul V.isOpen (hκ.mono hV) (fun y hy => hκ0 y (hV hy)) hφ hs
    have hsupport : tsupport (fun z => (κ z)⁻¹ * φ z) ⊆ V :=
      tsupport_mul_subset_right.trans hs
    change (∫ y, u y * (Nrm κ L).appT φ y) = _
    rw [Nrm_appT]
    simpa only [Pi.zero_apply, zero_mul, integral_zero] using hu.2 _ hψ hφc.mul_left hsupport
  let p : ℝ≥0 := (n + 1 : ℕ)
  have hp : 2 ≤ p := by dsimp [p]; exact_mod_cast (show 2 ≤ n + 1 by omega)
  have : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨by exact_mod_cast ((by norm_num : (1 : ℝ≥0) ≤ 2).trans hp)⟩
  have hnp : (n : ℝ≥0∞) < p := by dsimp [p]; exact_mod_cast Nat.lt_succ_self n
  have hNv := admissible_mono hN hV
  obtain ⟨hdiff, hae⟩ := prep_contDiffOn hn hNv hNor (fun _ _ _ => MemLp.zero)
    (W := V) Subset.rfl hp hnp (fun _ _ _ => MemLp.zero)
  have hsol := weak_homogeneous_congr' hae hNor
  obtain ⟨Du, D2u, hH, hJ⟩ := interiorH2 n N V hNv (prep u) 0 (fun _ _ _ => MemLp.zero) hsol
  have hsm : ContDiffOn ℝ ∞ (prep u) V :=
    normalized_prep_smooth hNv (hcN.mono hV) ⟨fun i j => (hm.1 i j).mono hV, fun y hy => hm.2 y (hV hy)⟩ (fun y hy => hprincipal y (hV hy)) hNor
  have hnorm : (∫ y in ball x r, ‖prep u y‖ ^ 2) = ∫ y in ball x r, ‖u y‖ ^ 2 :=
    integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset (ball_subset_closedBall.trans hcl)
      hae.symm).mono fun _ h => congrArg (fun z : ℂ => ‖z‖ ^ 2) h)
  rw [← hnorm]
  exact hest x hx r hr hV hcl hH hJ hsm

end LocalCalderon.Thm21.GB
