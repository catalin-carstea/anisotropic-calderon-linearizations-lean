module

public import Mathlib

/-! # Cut regularity: abstract Faà di Bruno estimate for `θ (d / R)` -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.CutReg
open Set
open scoped ContDiff

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem iterDeriv_inv_one (i : ℕ) (c : ℝ) :
    ‖iteratedFDeriv ℝ i (fun x : ℝ => c * x⁻¹) 1‖ = |c| * i.factorial := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs,
    iteratedDeriv_const_mul_field, iteratedDeriv_eq_iterate]
  have := iter_deriv_inv (𝕜 := ℝ) i 1
  have h2 : (deriv^[i] fun x : ℝ => x⁻¹) 1 = (-1) ^ i * i.factorial * 1 ^ (-1 - (i : ℤ)) := this
  rw [h2, abs_mul, one_zpow, mul_one, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    Nat.abs_cast]

/-- Jets of `1 / R` at a point where `R = r` and `‖D^i R‖ ≤ C₁^i / r^(i-1)`. -/
theorem inv_jets (n : ℕ) {V : Set X} (hV : IsOpen V) {p : X} (hp : p ∈ V) {R : X → ℝ}
    (hR : ContDiffOn ℝ n R V) (hpos : ∀ q ∈ V, 0 < R q) {r : ℝ} (hr : 0 < r) (hRp : R p = r)
    {C₁ : ℝ}
    (hRj : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i R p‖ ≤ C₁ ^ i / r ^ (i - 1)) :
    ‖iteratedFDeriv ℝ n (fun q => (R q)⁻¹) p‖ ≤
      n.factorial * (r⁻¹ * n.factorial) * (C₁ / r) ^ n := by
  let Rt : X → ℝ := fun q => r⁻¹ * R q
  let g : ℝ → ℝ := fun x => r⁻¹ * x⁻¹
  have hRt : ContDiffOn ℝ n Rt V := contDiffOn_const.mul hR
  have hg : ContDiffOn ℝ n g (Ioi 0) := by
    refine contDiffOn_const.mul ((contDiffOn_inv (𝕜 := ℝ)).mono ?_)
    intro x hx; exact ne_of_gt hx
  have hmaps : MapsTo Rt V (Ioi 0) := fun q hq => mul_pos (inv_pos.mpr hr) (hpos q hq)
  have hRtp : Rt p = 1 := by simp only [Rt, hRp]; field_simp
  have hn : (n : ℕ∞ω) ≤ n := le_rfl
  have hC : ∀ i, i ≤ n → ‖iteratedFDerivWithin ℝ i g (Ioi 0) (Rt p)‖ ≤ r⁻¹ * n.factorial := by
    intro i hi
    rw [hRtp, iteratedFDerivWithin_of_isOpen i isOpen_Ioi (show (1 : ℝ) ∈ Ioi 0 from one_pos)]
    have := iterDeriv_inv_one i r⁻¹
    rw [show (iteratedFDeriv ℝ i g 1) = iteratedFDeriv ℝ i (fun x : ℝ => r⁻¹ * x⁻¹) 1 from rfl, this,
      abs_of_pos (inv_pos.mpr hr)]
    have : (i.factorial : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hi
    gcongr
  have hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDerivWithin ℝ i Rt V p‖ ≤ (C₁ / r) ^ i := by
    intro i hi1 hin
    rw [iteratedFDerivWithin_of_isOpen i hV hp]
    have hfun : Rt = fun q => r⁻¹ • R q := by funext q; simp [Rt]
    rw [hfun, iteratedFDeriv_const_smul_apply' ((hR.contDiffAt (hV.mem_nhds hp)).of_le
      (by exact_mod_cast hin)), norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    have h1 := hRj i hi1 hin
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at h1
    calc r⁻¹ * ‖iteratedFDeriv ℝ (i' + 1) R p‖ ≤ r⁻¹ * (C₁ ^ (i' + 1) / r ^ i') := by gcongr
      _ = (C₁ / r) ^ (i' + 1) := by rw [div_pow]; field_simp; ring
  have hcomp := norm_iteratedFDerivWithin_comp_le (g := g) (f := Rt) (n := n) (s := V) (t := Ioi 0)
    (x := p) hg hRt hn isOpen_Ioi.uniqueDiffOn hV.uniqueDiffOn hmaps hp hC hD
  have hfun2 : (g ∘ Rt) = fun q => (R q)⁻¹ := by
    funext q
    simp only [Function.comp, g, Rt, mul_inv, inv_inv]
    field_simp
  rw [hfun2, iteratedFDerivWithin_of_isOpen n hV hp] at hcomp
  exact hcomp


/-- The constant of `fdb_cut`. -/
def fdbConst (k : ℕ) (Θ Cd C₁ : ℝ) : ℝ :=
  k.factorial * Θ * (max 3 Cd * (k.factorial * k.factorial * (1 + C₁) ^ k) * 2 ^ k + 1) ^ k

theorem fdb_cut (k : ℕ) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {Θ : ℝ}
    (hΘ : ∀ i ≤ k, ∀ u, ‖iteratedFDeriv ℝ i θ u‖ ≤ Θ) {Cd C₁ : ℝ} (hCd : 0 ≤ Cd) (hC₁ : 0 ≤ C₁)
    {V : Set X} (hV : IsOpen V) {p : X} (hp : p ∈ V) {d R : X → ℝ}
    (hd : ContDiffOn ℝ k d V) (hR : ContDiffOn ℝ k R V) (hpos : ∀ q ∈ V, 0 < R q)
    {r : ℝ} (hr : 0 < r) (hRp : R p = r)
    (hd0 : ‖d p‖ ≤ 3 * r)
    (hdj : ∀ j : ℕ, 1 ≤ j → j ≤ k → ‖iteratedFDeriv ℝ j d p‖ ≤ Cd * r ^ (1 - (j : ℤ)))
    (hRj : ∀ i : ℕ, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i R p‖ ≤ C₁ ^ i / r ^ (i - 1)) :
    ‖iteratedFDeriv ℝ k (fun q => θ (d q / R q)) p‖ ≤
      fdbConst k Θ Cd C₁ * r ^ (-(k : ℤ)) := by
  have hΘ0 : 0 ≤ Θ := (norm_nonneg _).trans (hΘ 0 (Nat.zero_le _) 0)
  have hkf : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k)
  let ρ : X → ℝ := fun q => (R q)⁻¹
  let Bρ : ℝ := k.factorial * k.factorial * (1 + C₁) ^ k
  let Dm : ℝ := max 3 Cd
  let Bu : ℝ := Dm * Bρ * 2 ^ k
  have hBρ : 0 ≤ Bρ := by positivity
  have hDm : 0 ≤ Dm := (by norm_num : (0 : ℝ) ≤ 3).trans (le_max_left _ _)
  have hBu : 0 ≤ Bu := by positivity
  -- Step 1: jets of the inverse
  have hρ : ∀ i ≤ k, ‖iteratedFDeriv ℝ i ρ p‖ ≤ Bρ * r ^ (-1 - (i : ℤ)) := by
    intro i hi
    have h := inv_jets i hV hp (hR.of_le (by exact_mod_cast hi)) hpos hr hRp (C₁ := C₁) (fun i' h1 h2 => hRj i' h1 (h2.trans hi))
    refine h.trans ?_
    have e : (r⁻¹ * (C₁ / r) ^ i) = C₁ ^ i * r ^ (-1 - (i : ℤ)) := by
      rw [show (-1 - (i : ℤ)) = -((i + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast, div_pow, pow_succ]
      field_simp
    have hfi : (i.factorial : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_le hi
    have hCi : C₁ ^ i ≤ (1 + C₁) ^ k :=
      (pow_le_pow_left₀ hC₁ (by linarith) i).trans (pow_le_pow_right₀ (by linarith) hi)
    calc (i.factorial : ℝ) * (r⁻¹ * i.factorial) * (C₁ / r) ^ i
        = (i.factorial * i.factorial) * (r⁻¹ * (C₁ / r) ^ i) := by ring
      _ = (i.factorial * i.factorial) * C₁ ^ i * r ^ (-1 - (i : ℤ)) := by rw [e]; ring
      _ ≤ (k.factorial * k.factorial) * (1 + C₁) ^ k * r ^ (-1 - (i : ℤ)) := by
          gcongr
  -- Step 2: jets of the quotient
  have hρsm : ContDiffOn ℝ k ρ V := hR.inv (fun q hq => (hpos q hq).ne')
  have hu : ContDiffOn ℝ k (fun q => d q * ρ q) V := hd.mul hρsm
  have hu_eq : (fun q => d q / R q) = fun q => d q * ρ q := by funext q; simp [ρ, div_eq_mul_inv]
  have hdb : ∀ j : ℕ, j ≤ k → ‖iteratedFDeriv ℝ j d p‖ ≤ Dm * r ^ (1 - (j : ℤ)) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with h0 | hj1
    · subst h0
      simp only [iteratedFDeriv_zero_apply, Nat.cast_zero, sub_zero, zpow_one]
      rw [norm_iteratedFDeriv_zero]
      exact hd0.trans (by gcongr; exact le_max_left _ _)
    · exact (hdj j hj1 hj).trans (by gcongr; exact le_max_right _ _)
  have hubound : ∀ i ≤ k, ‖iteratedFDeriv ℝ i (fun q => d q * ρ q) p‖ ≤ Bu * r ^ (-(i : ℤ)) := by
    intro i hi
    have hmul := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (N := k) (f := d) (g := ρ) (s := V)
      hd hρsm hV.uniqueDiffOn hp (n := i) (by exact_mod_cast hi)
    rw [iteratedFDerivWithin_of_isOpen _ hV hp] at hmul
    simp only [iteratedFDerivWithin_of_isOpen _ hV hp] at hmul
    refine hmul.trans ?_
    have hterm : ∀ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j d p‖ *
        ‖iteratedFDeriv ℝ (i - j) ρ p‖ ≤ (i.choose j : ℝ) * (Dm * Bρ) * r ^ (-(i : ℤ)) := by
      intro j hj
      have hj' : j ≤ i := by simpa [Nat.lt_succ_iff] using hj
      have h1 := hdb j (hj'.trans hi)
      have h2 := hρ (i - j) (by omega)
      have e : r ^ (1 - (j : ℤ)) * r ^ (-1 - ((i - j : ℕ) : ℤ)) = r ^ (-(i : ℤ)) := by
        rw [← zpow_add₀ hr.ne']; congr 1; push_cast [Nat.cast_sub hj']; ring
      calc (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j d p‖ * ‖iteratedFDeriv ℝ (i - j) ρ p‖
          ≤ (i.choose j : ℝ) * (Dm * r ^ (1 - (j : ℤ))) * (Bρ * r ^ (-1 - ((i - j : ℕ) : ℤ))) := by
            gcongr
        _ = (i.choose j : ℝ) * (Dm * Bρ) * (r ^ (1 - (j : ℤ)) * r ^ (-1 - ((i - j : ℕ) : ℤ))) := by ring
        _ = _ := by rw [e]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    have hs : ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) = 2 ^ i := by
      exact_mod_cast Nat.sum_range_choose i
    rw [hs]
    have h2i : (2 : ℝ) ^ i ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hi
    have hrp : 0 < r ^ (-(i : ℤ)) := zpow_pos hr _
    calc (2 : ℝ) ^ i * (Dm * Bρ) * r ^ (-(i : ℤ)) ≤ 2 ^ k * (Dm * Bρ) * r ^ (-(i : ℤ)) := by
          gcongr
      _ = Bu * r ^ (-(i : ℤ)) := by simp only [Bu]; ring
  -- Step 3: composition with θ
  have hcomp := norm_iteratedFDerivWithin_comp_le (g := θ) (f := fun q => d q * ρ q) (n := k)
    (s := V) (t := univ) (x := p) (N := k) (hθ.contDiffOn.of_le (by exact_mod_cast le_top)) hu le_rfl uniqueDiffOn_univ
    hV.uniqueDiffOn (mapsTo_univ _ _) hp (C := Θ) (D := (Bu + 1) * r⁻¹)
    (fun i hi => by rw [iteratedFDerivWithin_univ]; exact hΘ i hi _)
    (fun i hi1 hik => by
      rw [iteratedFDerivWithin_of_isOpen _ hV hp]
      refine (hubound i hik).trans ?_
      have hrp : 0 ≤ r ^ (-(i : ℤ)) := (zpow_pos hr _).le
      rw [show ((Bu + 1) * r⁻¹) ^ i = (Bu + 1) ^ i * r ^ (-(i : ℤ)) by
        rw [mul_pow, inv_pow, zpow_neg, zpow_natCast]]
      have : Bu + 1 ≤ (Bu + 1) ^ i := le_self_pow₀ (by linarith) (by omega)
      calc Bu * r ^ (-(i : ℤ)) ≤ (Bu + 1) * r ^ (-(i : ℤ)) := by gcongr; linarith
        _ ≤ (Bu + 1) ^ i * r ^ (-(i : ℤ)) := by gcongr
        _ = _ := by simp)
  rw [iteratedFDerivWithin_of_isOpen _ hV hp] at hcomp
  have hfe : (fun q => θ (d q / R q)) = θ ∘ fun q => d q * ρ q := by
    funext q; simp [ρ, div_eq_mul_inv]
  rw [hfe]
  refine hcomp.trans ?_
  unfold fdbConst
  rw [show ((Bu + 1) * r⁻¹) ^ k = (Bu + 1) ^ k * r ^ (-(k : ℤ)) by
    rw [mul_pow, inv_pow, zpow_neg, zpow_natCast]]
  simp only [Bu, Bρ, Dm]
  apply le_of_eq; ring

end LocalCalderon.Thm21.Geom.CutReg
