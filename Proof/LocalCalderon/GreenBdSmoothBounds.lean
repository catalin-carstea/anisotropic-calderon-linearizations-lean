module

public import Proof.LocalCalderon.GreenBdPrepared
public import Proof.LocalCalderon.GreenBdSmoothWeak
import Proof.LocalCalderon.GreenBdCompact
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21

open MeasureTheory TopologicalSpace Set Filter _root_.Metric
open LocalCalderon.Thm21.GB LocalCalderon.Thm21.GK0 LocalCalderon.Thm21.PU
open scoped ContDiff

variable {n : ℕ}

/-- B1'. Higher-order (Greenbounds) for smooth coefficients (TeX 669), used in case (i). -/
theorem greenBounds_smooth (hn : 3 ≤ n) {L : Op n} {U : Opens (E n)} (hL : L.Admissible U)
    (hc : ContDiffOn ℝ ∞ L.c U) {G : P n → ℂ} (hG : GreenKernel L U G) :
    ∃ G' : P n → ℂ,
      G' =ᵐ[volume.restrict ((U : Set (E n)) ×ˢ (U : Set (E n)))] G ∧
      ContDiffOn ℝ ∞ G' (((U : Set (E n)) ×ˢ (U : Set (E n))) ∩ offDiag) ∧
      ∀ K ⊆ (U : Set (E n)), IsCompact K → ∀ k : ℕ, ∃ C : ℝ, ∀ x ∈ K, ∀ y ∈ K, x ≠ y →
        ‖iteratedFDeriv ℝ k G' (x, y)‖ ≤ C * ‖x - y‖ ^ ((2 : ℝ) - n - k) := by
  let X := ((U : Set (E n)) ×ˢ (U : Set (E n))) ∩ offDiag
  have hX : IsOpen X := (U.isOpen.prod U.isOpen).inter isClosed_diagonal.isOpen_compl
  let V : Opens (E (n + n)) := ⟨(pe n).symm ⁻¹' X, hX.preimage (pe n).symm.continuous⟩
  let W : Opens (E (n + n)) := ⟨(pe n).symm ⁻¹' ((U : Set (E n)) ×ˢ (U : Set (E n))),
    (U.isOpen.prod U.isOpen).preimage (pe n).symm.continuous⟩
  have hVW : V ≤ W := preimage_mono inter_subset_left
  let F := G ∘ (pe n).symm
  let g := prep F ∘ pe n
  obtain ⟨S, hSW, hF, hcS, _, hFe, _, hge⟩ := green_prepared_block (by omega : 2 ≤ n) hL hG
  have hcSW : ContDiffOn ℝ ∞ S.c W := hcS hc
  have hVsm : ContDiffOn ℝ ∞ (prep F) V :=
    veryWeak_prep_smooth (Ω := V) (admissible_mono hSW hVW) (hcSW.mono hVW) hF
  have hgd : ContDiffOn ℝ ∞ g X := hVsm.comp (pe n).contDiff.contDiffOn (by
    intro p hp
    change (pe n).symm (pe n p) ∈ X
    simpa using hp)
  refine ⟨g, hge, hgd, ?_⟩
  intro K hKU hK k
  let T := pe n '' (K ×ˢ K)
  have hT : IsCompact T := (hK.prod hK).image (pe n).continuous
  have hTW : T ⊆ W := by
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    change (pe n).symm (pe n (x, y)) ∈ (U : Set (E n)) ×ˢ (U : Set (E n))
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact ⟨hKU hx, hKU hy⟩
  obtain ⟨R, hR, D, hD, heval⟩ := veryWeak_compact_jet (show 2 ≤ n + n by omega)
    (Ω := W) hSW hcSW hT hTW k
  obtain ⟨a, ha, δ, hδ, B, hB, hmass⟩ := green_compact_product_mass (by omega) hL hG hge
    hgd.continuousOn hK hKU
  have hα : alpha n = 1 := GB.alpha_of_three_le hn
  let A := ‖(pe n).toContinuousLinearMap‖ ^ k
  let C := A * D * B / a ^ (-(n : ℝ) - k)
  apply green_higher_order_globalize U.isOpen hKU hK hgd k
    (r := min δ (a * R)) (C := C) (lt_min hδ (mul_pos ha hR))
  intro x hx y hy hxy hnear
  rw [← dist_eq_norm] at hnear ⊢
  let d := dist x y
  have hd : 0 < d := dist_pos.mpr hxy
  let t := d / a
  have ht : 0 < t := div_pos hd ha
  have htR : t < R := (div_lt_iff₀ ha).2
    ((hnear.trans_le (min_le_right _ _)).trans_eq (mul_comm a R))
  let p := pe n (x, y)
  have hpT : p ∈ T := ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  obtain ⟨hball, hmass'⟩ := hmass x hx y hy hxy (hnear.trans_le (min_le_left _ _))
  have hev := heval p hpT t ⟨ht, htR⟩ hVW hball hF
  have hEq : (∫ w in ball p t, ‖F w‖ ^ 2) =
      ∫ w in ball p t, ‖g ((pe n).symm w)‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_closedBall.trans hball) hFe]
      with w hw
    change ‖F w‖ ^ 2 = ‖prep F (pe n ((pe n).symm w))‖ ^ 2
    rw [ContinuousLinearEquiv.apply_symm_apply, hw]
  rw [hEq] at hev
  have hpV : p ∈ (V : Set (E (n + n))) := hball (mem_closedBall_self ht.le)
  have hder : ‖iteratedFDeriv ℝ k g (x, y)‖ ≤
      ‖iteratedFDeriv ℝ k (prep F) p‖ * A :=
    SM.norm_iteratedFDeriv_clm_comp_le (pe n).toContinuousLinearMap V.isOpen hVsm hpV k
  have hpw : t ^ (-((n + n : ℕ) : ℝ) / 2 - k) = d ^ (-(n : ℝ) - k) / a ^ (-(n : ℝ) - k) := by
    dsimp [t]
    push_cast
    rw [show -((n : ℝ) + n) / 2 - k = -(n : ℝ) - k by ring, Real.div_rpow hd.le ha.le]
  have hA : 0 ≤ A := by positivity
  calc
    _ ≤ ‖iteratedFDeriv ℝ k (prep F) p‖ * A := hder
    _ ≤ (D * t ^ (-((n + n : ℕ) : ℝ) / 2 - k) *
          Real.sqrt (∫ w in ball p t, ‖g ((pe n).symm w)‖ ^ 2)) * A :=
        mul_le_mul_of_nonneg_right hev hA
    _ ≤ (D * t ^ (-((n + n : ℕ) : ℝ) / 2 - k) * (B * d ^ (2 * alpha n))) * A :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hmass' (mul_nonneg hD (Real.rpow_nonneg ht.le _))) hA
    _ = C * d ^ ((2 : ℝ) - n - k) := by
      rw [hpw, hα, show (2 : ℝ) - n - k = -(n : ℝ) - k + 2 by ring, Real.rpow_add hd]
      dsimp [C]
      rw [mul_one]
      norm_num
      ring

end LocalCalderon.Thm21
