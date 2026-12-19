module

public import Proof.LocalCalderon.CollarBGUSquaredJets
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.BG
open LocalCalderon.Thm21 Set Metric Filter TauCeti
open scoped ContDiff Topology
variable {n : ℕ}

/-- Recover the singular distance jet estimates from smooth squared-distance
bounds by normalizing the square-root function at the value one. -/
theorem exists_distance_jet_bound_of_sq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (C : ℕ → ℝ) (hC : ∀ j, 0 ≤ C j) (K : ℝ) (hK : 0 ≤ K) :
    ∃ J : ℕ → ℝ, (∀ j, 0 ≤ J j) ∧ ∀ (D : X → ℝ) (p : X),
      (∀ q, 0 ≤ D q) → 0 < D p → D p ≤ 1 → ContDiffAt ℝ ∞ D p →
      ‖fderiv ℝ D p‖ ≤ K →
      (∀ j, 2 ≤ j → ‖iteratedFDeriv ℝ j (fun q => D q ^ 2) p‖ ≤ C j) →
      ∀ j, 1 ≤ j → ‖iteratedFDeriv ℝ j D p‖ ≤ J j * D p ^ (1 - (j : ℤ)) := by
  let A j := ∑ i ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ i Real.sqrt (1 : ℝ)‖
  let B j := 2 * K + ∑ i ∈ Finset.range (j + 1), C i
  have hA j : 0 ≤ A j := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hB j : 0 ≤ B j := add_nonneg (mul_nonneg (by norm_num) hK)
    (Finset.sum_nonneg fun i _ => hC i)
  let J j := max 1 (B j) ^ j * (Fintype.card (OrderedFinpartition j) : ℝ) * A j
  refine ⟨J, fun j => by dsimp [J]; positivity, ?_⟩
  intro D p hn hp hple hD hder hsq j hj
  let d := D p
  let f : X → ℝ := fun q => d⁻¹ • D q ^ 2
  let L : ℝ →L[ℝ] ℝ := d⁻¹ • ContinuousLinearMap.id ℝ ℝ
  let H : ℝ → ℝ := fun x => d • Real.sqrt (L x)
  have hd : 0 < d := hp
  have hdi : 0 < d⁻¹ := inv_pos.mpr hd
  have hfp : f p = d := by
    change d⁻¹ * d ^ 2 = d
    field_simp
  have hLp : L d = 1 := inv_mul_cancel₀ hd.ne'
  have hf : ContDiffAt ℝ ∞ f p := (hD.pow 2).const_smul _
  have hroot : ContDiffAt ℝ ∞ Real.sqrt (L d) := by
    rw [hLp]
    exact Real.contDiffAt_sqrt one_ne_zero
  have hH : ContDiffAt ℝ ∞ H d :=
    (hroot.comp d L.contDiff.contDiffAt).const_smul _
  have hDcomp : H ∘ f = D := by
    funext q
    change d * Real.sqrt (d⁻¹ * (d⁻¹ * D q ^ 2)) = D q
    have hh : d⁻¹ * (d⁻¹ * D q ^ 2) = (d⁻¹ * D q) ^ 2 := by ring
    rw [hh, Real.sqrt_sq (mul_nonneg hdi.le (hn q)), ← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
  have hFbound k (hk : 1 ≤ k) (hkj : k ≤ j) :
      d ^ (k - 1) * ‖iteratedFDeriv ℝ k f p‖ ≤ B j := by
    have hpow : ContDiffAt ℝ k (fun q => D q ^ 2) p := (hD.pow 2).of_le (by simp)
    rw [show iteratedFDeriv ℝ k f p =
      d⁻¹ • iteratedFDeriv ℝ k (fun q => D q ^ 2) p from iteratedFDeriv_const_smul_apply' hpow,
      norm_smul, Real.norm_eq_abs, abs_of_pos hdi, ← mul_assoc]
    rcases Nat.eq_or_lt_of_le hk with h1 | h2
    · subst k
      rw [norm_iteratedFDeriv_one, fderiv_fun_pow 2 (hD.differentiableAt (by simp)), norm_smul,
        Real.norm_eq_abs]
      norm_num only [Nat.reduceSub, pow_one, two_nsmul, pow_zero, one_mul]
      change d⁻¹ * (|d + d| * ‖fderiv ℝ D p‖) ≤ _
      rw [abs_of_nonneg (add_nonneg hd.le hd.le)]
      have hh : d⁻¹ * ((d + d) * ‖fderiv ℝ D p‖) = 2 * ‖fderiv ℝ D p‖ := by field_simp; ring
      rw [hh]
      exact (mul_le_mul_of_nonneg_left hder (by norm_num)).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hC i))
    · have he : d ^ (k - 1) * d⁻¹ = d ^ (k - 2) := by
        have hk' : k - 1 = (k - 2) + 1 := by omega
        rw [hk', pow_succ, mul_assoc, mul_inv_cancel₀ hd.ne', mul_one]
      rw [he]
      have hh := mul_le_mul (pow_le_one₀ (n := k - 2) hd.le hple) (hsq k h2)
        (norm_nonneg _) zero_le_one
      refine (by simpa only [one_mul] using hh : _ ≤ C k).trans ?_
      exact (Finset.single_le_sum (fun i _ => hC i)
        (Finset.mem_range.mpr (by omega) : k ∈ Finset.range (j + 1))).trans
        (le_add_of_nonneg_left (mul_nonneg (by norm_num) hK))
  have hHbound k (hk : k ≤ j) :
      d ^ k * ‖iteratedFDeriv ℝ k H (f p)‖ ≤ d * A j := by
    rw [hfp]
    have hl : ContDiffAt ℝ k (Real.sqrt ∘ L) d :=
      (hroot.comp d L.contDiff.contDiffAt).of_le (by simp)
    rw [show iteratedFDeriv ℝ k H d = d • iteratedFDeriv ℝ k (Real.sqrt ∘ L) d from
        iteratedFDeriv_const_smul_apply' hl, norm_smul, Real.norm_eq_abs, abs_of_pos hd]
    let U := L.toContinuousAffineMap
    have hU : ContDiffAt ℝ k Real.sqrt (U d) := hroot.of_le (by simp)
    change d ^ k * (d * ‖iteratedFDeriv ℝ k (Real.sqrt ∘ U) d‖) ≤ _
    rw [U.iteratedFDeriv_comp_right hU le_rfl]
    have hb' : ‖iteratedFDeriv ℝ k Real.sqrt (U d)‖ ≤ A j := by
      change ‖iteratedFDeriv ℝ k Real.sqrt (L d)‖ ≤ _
      rw [hLp]
      exact Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i Real.sqrt (1 : ℝ)‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega) : k ∈ Finset.range (j + 1))
    have hLn : ‖U.contLinear‖ ≤ d⁻¹ := by
      change ‖d⁻¹ • ContinuousLinearMap.id ℝ ℝ‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hdi]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le hdi.le
    have hM := (iteratedFDeriv ℝ k Real.sqrt (U d)).norm_compContinuousLinearMap_le
      (fun _ => U.contLinear)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hM
    have hh := hM.trans (mul_le_mul hb' (pow_le_pow_left₀ (norm_nonneg _) hLn k)
      (pow_nonneg (norm_nonneg _) _) (hA j))
    calc
      _ ≤ d ^ k * (d * (A j * (d⁻¹) ^ k)) := by gcongr
      _ = d * A j := by
        calc
          _ = (d * A j) * (d ^ k * (d⁻¹) ^ k) := by ring
          _ = _ := by rw [← mul_pow, mul_inv_cancel₀ hd.ne', one_pow, mul_one]
  have hHH : ContDiffAt ℝ j H (f p) := hfp.symm ▸ hH.of_le (by simp)
  have h := hHH.pow_mul_norm_iteratedFDeriv_comp_le (hf.of_le (by simp)) hd.le hFbound hHbound
  rw [hDcomp] at h
  have hnorm : ‖iteratedFDeriv ℝ j D p‖ ≤ (J j * d) / d ^ j := by
    apply (le_div_iff₀ (pow_pos hd j)).mpr
    rw [mul_comm]
    exact h.trans_eq (by dsimp [J]; ring)
  refine hnorm.trans_eq ?_
  rw [zpow_sub₀ hd.ne', zpow_one, zpow_natCast]
  ring

/-- All positive-order distance jets have the required scale-invariant bounds. -/
theorem uniform_distance_jets (Λ : ℝ) (B : ℕ → ℝ) (hΛ : 0 < Λ) :
    ∃ ρ > (0 : ℝ), ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧ ∀ k : MetricField n,
      (∀ a b, ContDiffOn ℝ ∞ (fun x => k x a b) (ball 0 1)) →
      (∀ x ∈ ball (0 : E n) 1, (k x).IsSymm) →
      (∀ x ∈ ball (0 : E n) 1, ∀ v : E n,
        Λ⁻¹ * ‖v‖ ^ 2 ≤ gIn k x v v ∧ gIn k x v v ≤ Λ * ‖v‖ ^ 2) →
      (∀ j a b, ∀ x ∈ ball (0 : E n) 1, ‖iteratedFDeriv ℝ j (fun y => k y a b) x‖ ≤ B j) →
      ∀ p : E n × E n, p.1 ∈ ball (0 : E n) ρ → p.2 ∈ ball (0 : E n) ρ → p.1 ≠ p.2 →
        let d := fun q : E n × E n => cdist k (ball 0 1) q.1 q.2
        ∀ j, 1 ≤ j → ‖iteratedFDeriv ℝ j d p‖ ≤ C j * d p ^ (1 - (j : ℤ)) := by
  obtain ⟨r, hr, C, hC, HQ⟩ := uniform_squared_distance_jets (n := n) Λ B hΛ
  obtain ⟨s, hs, HD⟩ := uniform_distance_first_jet (n := n) Λ B hΛ
  obtain ⟨r', hr', _, _, HV⟩ := uniform_smooth_distance_coordinates (n := n) Λ B hΛ
  obtain ⟨J, hJ, HJ⟩ := exists_distance_jet_bound_of_sq (X := E n × E n) C hC
    (2 * Real.sqrt Λ) (by positivity)
  let R := min (1 / 4) (min (r / 2) (r' / 2))
  let S := (8 * (1 + Real.sqrt Λ))⁻¹
  let ρ := min R (min s S)
  have hρ : 0 < ρ := lt_min (lt_min (by norm_num) (lt_min (by positivity) (by positivity)))
    (lt_min hs (by dsimp [S]; positivity))
  refine ⟨ρ, hρ, J, hJ, ?_⟩
  intro k hsm hm he hb p h1 h2 hne
  have hR : ρ ≤ R := min_le_left _ _
  have hs' : ρ ≤ s := (min_le_right _ _).trans (min_le_left _ _)
  have hS : ρ ≤ S := (min_le_right _ _).trans (min_le_right _ _)
  have h1' := mem_ball_zero_iff.mp h1
  have h2' := mem_ball_zero_iff.mp h2
  have hsep : ‖p.2 - p.1‖ < 2 * ρ := by linarith [norm_sub_le p.2 p.1]
  have hx : p.1 ∈ ball (0 : E n) (1 / 4) := ball_subset_ball (hR.trans (min_le_left _ _)) h1
  have hsep' (t : ℝ) (ht : ρ ≤ t / 2) : p.2 ∈ ball p.1 t := by
    apply mem_ball.mpr
    rw [dist_eq_norm]
    linarith
  have hp : p ∈ shortPairs n r := ⟨hx, hsep' r (hR.trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have hp' : p ∈ shortPairs n r' := ⟨hx, hsep' r' (hR.trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
  obtain ⟨G, V, hG, hV, -, hd⟩ := HV k hsm hm he hb
  have hv : V p ≠ 0 := fun hh => hne ((hd p hp').2.2.2.1 hh).symm
  have hpos : 0 < cdist k (ball 0 1) p.1 p.2 := by
    rw [(hd p hp').1, gNorm]
    exact Real.sqrt_pos.mpr ((mul_pos (inv_pos.mpr hΛ) (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le
      (he p.1 (ball_subset_ball (by norm_num) hx) (V p)).1)
  have hle : cdist k (ball 0 1) p.1 p.2 ≤ 1 := by
    rw [(hd p hp').1, gNorm]
    have hroot := Real.sqrt_le_sqrt (he p.1 (ball_subset_ball (by norm_num) hx) (V p)).2
    rw [Real.sqrt_mul hΛ.le, Real.sqrt_sq (norm_nonneg _)] at hroot
    have hvel := (hd p hp').2.2.1
    have h' : Real.sqrt Λ * (2 * (2 * S)) ≤ 1 := by
      dsimp [S]
      have hp' : 0 < 8 * (1 + Real.sqrt Λ) := by positivity
      apply (le_of_eq (show Real.sqrt Λ * (2 * (2 * (8 * (1 + Real.sqrt Λ))⁻¹)) =
          (4 * Real.sqrt Λ) / (8 * (1 + Real.sqrt Λ)) by ring)).trans
      exact (div_le_one₀ hp').mpr (by linarith [Real.sqrt_nonneg Λ])
    exact hroot.trans (le_trans (by gcongr; exact hvel.trans (by gcongr; linarith)) h')
  have hf := distance_contDiffAt_of_coordinates k hsm Λ⁻¹ (inv_pos.mpr hΛ)
    (fun x hx v => (he x hx v).1) V hV (fun q hq => (hd q hq).1) hp' hv
  have hD := HD k hsm hm he hb p (ball_subset_ball hs' h1) (ball_subset_ball hs' h2) hne
  rw [norm_iteratedFDeriv_one] at hD
  exact HJ _ p (fun _ => ENNReal.toReal_nonneg) hpos hle hf hD
    (fun j hj => (HQ k hsm hm he hb).2 j (by omega) p hp)

end LocalCalderon.Thm21.Geom.BG
