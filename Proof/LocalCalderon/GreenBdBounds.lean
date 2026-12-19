module

public import Proof.LocalCalderon.GreenBdPrepared
import Proof.LocalCalderon.GreenBdWeakEvaluation
import Proof.LocalCalderon.GreenBdCompact
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21

open MeasureTheory TopologicalSpace Set Filter _root_.Metric
open LocalCalderon.Thm21.GB LocalCalderon.Thm21.GK0 LocalCalderon.Thm21.PU

variable {n : ℕ}

/-- B1. (Greenbounds), TeX 665–688, derived locally from the operator properties: a
representative `C¹` off the diagonal with `|G| + d|∂G| ≤ C d^{2α-n}` on compact sets. -/
theorem greenBounds (hn : 2 ≤ n) {L : Op n} {U : Opens (E n)} (hL : L.Admissible U)
    {G : P n → ℂ} (hG : GreenKernel L U G) :
    ∃ G' : P n → ℂ,
      G' =ᵐ[volume.restrict ((U : Set (E n)) ×ˢ (U : Set (E n)))] G ∧
      ContDiffOn ℝ 1 G' (((U : Set (E n)) ×ˢ (U : Set (E n))) ∩ offDiag) ∧
      ∀ K ⊆ (U : Set (E n)), IsCompact K → ∃ C : ℝ, ∀ x ∈ K, ∀ y ∈ K, x ≠ y →
        ‖G' (x, y)‖ + ‖x - y‖ * ‖fderiv ℝ G' (x, y)‖ ≤ C * ‖x - y‖ ^ (2 * alpha n - n) := by
  let X := ((U : Set (E n)) ×ˢ (U : Set (E n))) ∩ offDiag
  have hX : IsOpen X := (U.isOpen.prod U.isOpen).inter isClosed_diagonal.isOpen_compl
  let V : Opens (E (n + n)) := ⟨(pe n).symm ⁻¹' X, hX.preimage (pe n).symm.continuous⟩
  let W : Opens (E (n + n)) := ⟨(pe n).symm ⁻¹' ((U : Set (E n)) ×ˢ (U : Set (E n))),
    (U.isOpen.prod U.isOpen).preimage (pe n).symm.continuous⟩
  have hVW : V ≤ W := preimage_mono inter_subset_left
  let F := G ∘ (pe n).symm
  let g := prep F ∘ pe n
  obtain ⟨S, hSW, hF, _, hFd, hFe, hgd, hge⟩ := green_prepared_block hn hL hG
  refine ⟨g, hge, hgd, ?_⟩
  intro K hKU hK
  let T := pe n '' (K ×ˢ K)
  have hT : IsCompact T := (hK.prod hK).image (pe n).continuous
  have hTW : T ⊆ W := by
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    change (pe n).symm (pe n (x, y)) ∈ (U : Set (E n)) ×ˢ (U : Set (E n))
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact ⟨hKU hx, hKU hy⟩
  obtain ⟨R, hR, D, hD, heval⟩ := veryWeak_compact_evaluation (show 2 ≤ n + n by omega)
    (Ω := W) hSW hT hTW
  obtain ⟨a, ha, δ, hδ, B, hB, hmass⟩ := green_compact_product_mass hn hL hG hge
    hgd.continuousOn hK hKU
  let A := max 1 (a * ‖(pe n).toContinuousLinearMap‖)
  let C := A * D * B / a ^ (-(n : ℝ))
  apply green_first_order_globalize U.isOpen hKU hK hgd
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
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_closedBall.trans hball) hFe] with w hw
    change ‖F w‖ ^ 2 = ‖prep F (pe n ((pe n).symm w))‖ ^ 2
    rw [ContinuousLinearEquiv.apply_symm_apply, hw]
  rw [hEq] at hev
  have hder : ‖fderiv ℝ g (x, y)‖ ≤
      ‖fderiv ℝ (prep F) p‖ * ‖(pe n).toContinuousLinearMap‖ := by
    have hpV : p ∈ V := hball (mem_closedBall_self ht.le)
    have hdiff := (hFd.contDiffAt (V.isOpen.mem_nhds hpV)).differentiableAt (by norm_num)
    have hcomp := hdiff.hasFDerivAt.comp (x, y) (pe n).toContinuousLinearMap.hasFDerivAt
    rw [show fderiv ℝ g (x, y) = _ from hcomp.fderiv]
    exact ContinuousLinearMap.opNorm_comp_le _ _
  have hA : 1 ≤ A := le_max_left _ _
  have hAn : 0 ≤ A := zero_le_one.trans hA
  have hvalue : ‖g (x, y)‖ ≤ A * ‖prep F p‖ := by
    change ‖prep F p‖ ≤ _
    exact le_mul_of_one_le_left (norm_nonneg _) hA
  have hgrad : d * ‖fderiv ℝ g (x, y)‖ ≤ A * (t * ‖fderiv ℝ (prep F) p‖) := by
    refine (mul_le_mul_of_nonneg_left hder hd.le).trans ?_
    have hmul := mul_le_mul_of_nonneg_right (le_max_right 1 (a * ‖(pe n).toContinuousLinearMap‖))
      (mul_nonneg ht.le (norm_nonneg (fderiv ℝ (prep F) p)))
    have hdt : d = a * t := by dsimp [t]; field_simp
    calc
      d * (‖fderiv ℝ (prep F) p‖ * ‖(pe n).toContinuousLinearMap‖) =
          a * ‖(pe n).toContinuousLinearMap‖ * (t * ‖fderiv ℝ (prep F) p‖) := by rw [hdt]; ring
      _ ≤ _ := hmul
  have hpw : t ^ (-((n + n : ℕ) : ℝ) / 2) = d ^ (-(n : ℝ)) / a ^ (-(n : ℝ)) := by
    dsimp [t]
    push_cast
    rw [show -((n : ℝ) + n) / 2 = -(n : ℝ) by ring, Real.div_rpow hd.le ha.le]
  calc
    _ ≤ A * (‖prep F p‖ + t * ‖fderiv ℝ (prep F) p‖) := by
      rw [mul_add]
      exact add_le_add hvalue hgrad
    _ ≤ A * (D * t ^ (-((n + n : ℕ) : ℝ) / 2) * (B * d ^ (2 * alpha n))) :=
      mul_le_mul_of_nonneg_left
        (hev.trans (mul_le_mul_of_nonneg_left hmass' (mul_nonneg hD (Real.rpow_nonneg ht.le _)))) hAn
    _ = C * d ^ (2 * alpha n - n) := by
      rw [hpw, show 2 * alpha n - (n : ℝ) = -(n : ℝ) + 2 * alpha n by ring, Real.rpow_add hd]
      dsimp [C]
      ring

end LocalCalderon.Thm21
