module

public import Mathlib

/-! # C8 levels `c > 0`: the exact positivity estimate behind the mixed test

For a symmetric positive semidefinite `G` and `q(ω) = 1`, the transversal form
`P(w) = q(w) - ⟨ω, w⟩²` (the `d`-rescaled Hessian of `‖x - y‖_G`).  `lemA`: for the configuration of
the level function `ρ_c = f ‖x - y‖_{G₀} - ρ_I(y)` with `y` lower (`⟨ω, ∇ρ_I⟩ ≥ -θ`), the mixed-test
vectors satisfy `P(a₁ + a₂) + P(v₁ - v₂) ≥ muA > 0` up to defect `θ ≤ thA`. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.C8.MT
open Matrix

variable {n : ℕ}

/-- `u ⬝ G v`. -/
def bf (G : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) : ℝ := u ⬝ᵥ (G *ᵥ v)

/-- `u ⬝ G u`. -/
def qd (G : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) : ℝ := bf G u u

section
variable (G : Matrix (Fin n) (Fin n) ℝ)

theorem bf_add_left (u w v : Fin n → ℝ) : bf G (u + w) v = bf G u v + bf G w v := by
  simp [bf, add_dotProduct]
theorem bf_add_right (u w v : Fin n → ℝ) : bf G v (u + w) = bf G v u + bf G v w := by
  simp [bf, mulVec_add, dotProduct_add]
theorem bf_smul_left (t : ℝ) (u v : Fin n → ℝ) : bf G (t • u) v = t * bf G u v := by
  simp [bf, smul_dotProduct]
theorem bf_smul_right (t : ℝ) (u v : Fin n → ℝ) : bf G u (t • v) = t * bf G u v := by
  simp [bf, mulVec_smul, dotProduct_smul]
theorem bf_neg_left (u v : Fin n → ℝ) : bf G (-u) v = - bf G u v := by
  simp [bf, neg_dotProduct]
theorem bf_neg_right (u v : Fin n → ℝ) : bf G u (-v) = - bf G u v := by
  simp [bf, mulVec_neg, dotProduct_neg]
theorem bf_sub_left (u w v : Fin n → ℝ) : bf G (u - w) v = bf G u v - bf G w v := by
  simp [bf, sub_dotProduct]
theorem bf_sub_right (u w v : Fin n → ℝ) : bf G v (u - w) = bf G v u - bf G v w := by
  simp [bf, mulVec_sub, dotProduct_sub]

theorem bf_symm (hS : Gᵀ = G) (u v : Fin n → ℝ) : bf G u v = bf G v u := by
  unfold bf
  rw [dotProduct_mulVec, ← mulVec_transpose, hS, dotProduct_comm]

/-- Expansion of `q(u + t v)`. -/
theorem qd_add_smul (hS : Gᵀ = G) (u v : Fin n → ℝ) (t : ℝ) :
    qd G (u + t • v) = qd G u + 2 * t * bf G u v + t ^ 2 * qd G v := by
  unfold qd
  rw [bf_add_left, bf_add_right, bf_add_right, bf_smul_left, bf_smul_left, bf_smul_right,
    bf_smul_right, bf_symm G hS v u]
  ring

theorem qd_add (hS : Gᵀ = G) (u v : Fin n → ℝ) :
    qd G (u + v) = qd G u + 2 * bf G u v + qd G v := by
  have := qd_add_smul G hS u v 1
  simpa using this

theorem qd_sub (hS : Gᵀ = G) (u v : Fin n → ℝ) :
    qd G (u - v) = qd G u - 2 * bf G u v + qd G v := by
  have := qd_add_smul G hS u v (-1)
  rw [neg_one_smul, ← sub_eq_add_neg] at this
  rw [this]; ring

theorem qd_smul (t : ℝ) (u : Fin n → ℝ) : qd G (t • u) = t ^ 2 * qd G u := by
  unfold qd; rw [bf_smul_left, bf_smul_right]; ring

theorem qd_neg (u : Fin n → ℝ) : qd G (-u) = qd G u := by
  unfold qd; rw [bf_neg_left, bf_neg_right, neg_neg]

/-- Cauchy–Schwarz for a positive semidefinite symmetric form. -/
theorem bf_sq_le (hS : Gᵀ = G) (hP : ∀ v, 0 ≤ qd G v) (u v : Fin n → ℝ) :
    bf G u v ^ 2 ≤ qd G u * qd G v := by
  have h := discrim_le_zero (a := qd G v) (b := 2 * bf G u v) (c := qd G u) fun t => by
    have := hP (u + t • v); rw [qd_add_smul G hS] at this; nlinarith
  unfold discrim at h; nlinarith

theorem qd_add_le (hS : Gᵀ = G) (hP : ∀ v, 0 ≤ qd G v) (u v : Fin n → ℝ) :
    qd G (u + v) ≤ 2 * qd G u + 2 * qd G v := by
  have h1 := qd_add G hS u v
  have h2 := qd_sub G hS u v
  have := hP (u - v)
  linarith

end

/-! The transversal form `P(w) = q(w) - ⟨ω, w⟩²`. -/

/-- `P(u, v) = ⟨u, v⟩ - ⟨ω, u⟩⟨ω, v⟩`. -/
def pb (G : Matrix (Fin n) (Fin n) ℝ) (ω u v : Fin n → ℝ) : ℝ :=
  bf G u v - bf G ω u * bf G ω v

def pq (G : Matrix (Fin n) (Fin n) ℝ) (ω u : Fin n → ℝ) : ℝ := pb G ω u u

section
variable (G : Matrix (Fin n) (Fin n) ℝ) (hS : Gᵀ = G) (hP : ∀ v, 0 ≤ qd G v)
  {ω : Fin n → ℝ} (hω : qd G ω = 1)
omit hS in
theorem pq_le_qd (u : Fin n → ℝ) : pq G ω u ≤ qd G u := by
  unfold pq pb qd; nlinarith [sq_nonneg (bf G ω u)]

include hS

theorem pq_add_smul (u v : Fin n → ℝ) (t : ℝ) :
    pq G ω (u + t • v) = pq G ω u + 2 * t * pb G ω u v + t ^ 2 * pq G ω v := by
  have h := qd_add_smul G hS u v t
  unfold qd at h; unfold pq pb
  rw [h, bf_add_right, bf_smul_right]; ring

theorem pq_add (u v : Fin n → ℝ) : pq G ω (u + v) = pq G ω u + 2 * pb G ω u v + pq G ω v := by
  have := pq_add_smul G hS (ω := ω) u v 1
  simpa using this

theorem pq_sub (u v : Fin n → ℝ) : pq G ω (u - v) = pq G ω u - 2 * pb G ω u v + pq G ω v := by
  have := pq_add_smul G hS (ω := ω) u v (-1)
  rw [neg_one_smul, ← sub_eq_add_neg] at this
  rw [this]; ring

include hP hω

theorem pq_nonneg (u : Fin n → ℝ) : 0 ≤ pq G ω u := by
  have := bf_sq_le G hS hP ω u
  unfold pq pb; unfold qd at this hω; rw [hω] at this; nlinarith

theorem pb_sq_le (u v : Fin n → ℝ) : pb G ω u v ^ 2 ≤ pq G ω u * pq G ω v := by
  have h := discrim_le_zero (a := pq G ω v) (b := 2 * pb G ω u v) (c := pq G ω u) fun t => by
    have := pq_nonneg G hS hP hω (u + t • v); rw [pq_add_smul G hS] at this; nlinarith
  unfold discrim at h; nlinarith

theorem pq_add_le (u v : Fin n → ℝ) : pq G ω (u + v) ≤ 2 * pq G ω u + 2 * pq G ω v := by
  have h1 := pq_add G hS (ω := ω) u v
  have h2 := pq_sub G hS (ω := ω) u v
  have := pq_nonneg G hS hP hω (u - v)
  linarith

omit hP in
theorem pq_add_omega (u : Fin n → ℝ) (t : ℝ) : pq G ω (u + t • ω) = pq G ω u := by
  rw [pq_add_smul G hS]
  have h1 : pb G ω u ω = 0 := by
    unfold pb; rw [bf_symm G hS u ω]; unfold qd at hω; rw [hω]; ring
  have h2 : pq G ω ω = 0 := by unfold pq pb; unfold qd at hω; rw [hω]; ring
  rw [h1, h2]; ring

/-- `P(v₁ - v₂) · 2 (P v₁ + P v₂) ≥ (P v₁ - P v₂)²`. -/
theorem pq_sub_lower (v₁ v₂ : Fin n → ℝ) :
    (pq G ω v₁ - pq G ω v₂) ^ 2 ≤ pq G ω (v₁ - v₂) * (2 * (pq G ω v₁ + pq G ω v₂)) := by
  rw [pq_sub G hS]
  have h := pb_sq_le G hS hP hω v₁ v₂
  have h1 := pq_nonneg G hS hP hω v₁
  have h2 := pq_nonneg G hS hP hω v₂
  nlinarith [sq_nonneg (pq G ω v₁ + pq G ω v₂ - 2 * pb G ω v₁ v₂)]

end

section
variable (G : Matrix (Fin n) (Fin n) ℝ)

theorem pq_smul (ω : Fin n → ℝ) (t : ℝ) (u : Fin n → ℝ) : pq G ω (t • u) = t ^ 2 * pq G ω u := by
  unfold pq pb; rw [bf_smul_left, bf_smul_right, bf_smul_right]; ring

theorem pq_neg (ω : Fin n → ℝ) (u : Fin n → ℝ) : pq G ω (-u) = pq G ω u := by
  have := pq_smul G ω (-1) u; simpa using this

end

/-! ## The exact positivity estimate (Lemma A) -/

def SA (A Γ : ℝ) : ℝ := 2 * A ^ 2 + 2 * Γ
def mA (A κ Γ : ℝ) : ℝ := κ / (2 * A ^ 2 * SA A Γ)
/-- The lower bound. -/
def muA (δ A κ Γ : ℝ) : ℝ := min (κ / (8 * SA A Γ ^ 2)) (mA A κ Γ ^ 2 * δ ^ 2 / 24)
/-- The admissible defect. -/
def thA (δ A κ Γ : ℝ) : ℝ :=
  min (min 1 (κ / 2)) (min (mA A κ Γ / 6) (min (1 / (2 * δ ^ 2)) (κ / (32 * SA A Γ ^ 2))))

theorem muA_pos {δ A κ Γ : ℝ} (hδ : 0 < δ) (hA : δ ≤ A) (hκ : 0 < κ) (hΓ : κ ≤ Γ) :
    0 < muA δ A κ Γ := by
  have hA0 : 0 < A := lt_of_lt_of_le hδ hA
  have hS : 0 < SA A Γ := by unfold SA; nlinarith
  have hm : 0 < mA A κ Γ := by unfold mA; positivity
  unfold muA; positivity

theorem thA_pos {δ A κ Γ : ℝ} (hδ : 0 < δ) (hA : δ ≤ A) (hκ : 0 < κ) (hΓ : κ ≤ Γ) :
    0 < thA δ A κ Γ := by
  have hA0 : 0 < A := lt_of_lt_of_le hδ hA
  have hS : 0 < SA A Γ := by unfold SA; nlinarith
  have hm : 0 < mA A κ Γ := by unfold mA; positivity
  unfold thA; positivity

set_option maxHeartbeats 1000000 in
/-- **Lemma A.** For `q(ω) = 1`, `f ∈ [δ, A]`, `q(γ) ∈ [κ, Γ]`, `⟨ω, γ⟩ ≥ -θ`, and vectors
`a₁ ≈ ω / f`, `a₂ ≈ -(f ω + γ) / s`, `v₁` almost `ω`-orthogonal of length almost `1/f`, `v₂` of
length at most about `1/√s` (`s = q(fω + γ)`), the transversal form satisfies
`P(a₁ + a₂) + P(v₁ - v₂) ≥ μ > 0`, provided the defect `θ` is below `thA`. -/
theorem lemA (G : Matrix (Fin n) (Fin n) ℝ) (hS : Gᵀ = G) (hP : ∀ v, 0 ≤ qd G v)
    {ω γ a₁ a₂ v₁ v₂ : Fin n → ℝ} (hω : qd G ω = 1) {f δ A κ Γ θ : ℝ}
    (hδ : 0 < δ) (hf : δ ≤ f) (hfA : f ≤ A) (hκ : 0 < κ) (hγκ : κ ≤ qd G γ) (hγΓ : qd G γ ≤ Γ)
    (hlm : -θ ≤ bf G ω γ) (hθ : 0 ≤ θ) (hθ0 : θ ≤ thA δ A κ Γ)
    (ha₁ : qd G (a₁ - f⁻¹ • ω) ≤ θ)
    (ha₂ : qd G (a₂ + (qd G (f • ω + γ))⁻¹ • (f • ω + γ)) ≤ θ)
    (hv₁ω : bf G ω v₁ ^ 2 ≤ θ) (hv₁l : 1 / f ^ 2 - θ ≤ qd G v₁) (hv₁u : qd G v₁ ≤ 1 / f ^ 2 + θ)
    (hv₂ : qd G v₂ ≤ (qd G (f • ω + γ))⁻¹ + θ) :
    muA δ A κ Γ ≤ pq G ω (a₁ + a₂) + pq G ω (v₁ - v₂) := by
  have hf0 : 0 < f := lt_of_lt_of_le hδ hf
  have hA0 : 0 < A := lt_of_lt_of_le hf0 hfA
  have hΓ : κ ≤ Γ := le_trans hγκ hγΓ
  have hSA : 0 < SA A Γ := by unfold SA; nlinarith
  have hmA : 0 < mA A κ Γ := by unfold mA; positivity
  have th1 : θ ≤ 1 := le_trans hθ0 (le_trans (min_le_left _ _) (min_le_left _ _))
  have th2 : θ ≤ κ / 2 := le_trans hθ0 (le_trans (min_le_left _ _) (min_le_right _ _))
  have th3 : θ ≤ mA A κ Γ / 6 := le_trans hθ0 (le_trans (min_le_right _ _) (min_le_left _ _))
  have th4 : θ ≤ 1 / (2 * δ ^ 2) := le_trans hθ0
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have th5 : θ ≤ κ / (32 * SA A Γ ^ 2) := le_trans hθ0
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  set s := qd G (f • ω + γ) with hs_def
  set lam := bf G ω γ with hlam
  set π := pq G ω γ with hπ
  have hπe : π = qd G γ - lam ^ 2 := by rw [hπ]; unfold pq pb qd; ring
  have hs : s = f ^ 2 + 2 * f * lam + qd G γ := by
    rw [hs_def, qd_add G hS, qd_smul, hω, bf_smul_left]; ring
  have hπ0 : 0 ≤ π := pq_nonneg G hS hP hω γ
  have hsq : s = (f + lam) ^ 2 + π := by rw [hs, hπe]; ring
  have hsS : s ≤ SA A Γ := by
    have := qd_add_le G hS hP (f • ω) γ
    rw [qd_smul, hω] at this
    have : f ^ 2 ≤ A ^ 2 := by nlinarith
    unfold SA; linarith
  have hP1 := pq_nonneg G hS hP hω (a₁ + a₂)
  have hP2 := pq_nonneg G hS hP hω (v₁ - v₂)
  have hmin1 : muA δ A κ Γ ≤ κ / (8 * SA A Γ ^ 2) := min_le_left _ _
  have hmin2 : muA δ A κ Γ ≤ mA A κ Γ ^ 2 * δ ^ 2 / 24 := min_le_right _ _
  by_cases hπκ : κ / 2 ≤ π
  · -- the normal component of `a₁ + a₂` is visible
    have hs0 : 0 < s := by nlinarith [sq_nonneg (f + lam)]
    set E := f⁻¹ • ω - s⁻¹ • (f • ω + γ)
    have hE : E = (-s⁻¹) • γ + (f⁻¹ - s⁻¹ * f) • ω := by
      simp only [E, smul_add, smul_smul, sub_smul, neg_smul]; abel
    have hPE : pq G ω E = π / s ^ 2 := by
      rw [hE, pq_add_omega G hS hω, pq_smul, ← hπ]; field_simp
    set D := (a₁ - f⁻¹ • ω) + (a₂ + s⁻¹ • (f • ω + γ))
    have hED : E = (a₁ + a₂) + -D := by simp only [E, D]; abel
    have hD : pq G ω (-D) ≤ 4 * θ := by
      rw [pq_neg]
      have := pq_le_qd G (ω := ω) D
      have := qd_add_le G hS hP (a₁ - f⁻¹ • ω) (a₂ + s⁻¹ • (f • ω + γ))
      linarith
    have h1 := pq_add_le G hS hP hω (a₁ + a₂) (-D)
    rw [← hED, hPE] at h1
    have h2 : κ / 2 / SA A Γ ^ 2 ≤ π / s ^ 2 := by
      have : s ^ 2 ≤ SA A Γ ^ 2 := by nlinarith
      calc κ / 2 / SA A Γ ^ 2 ≤ π / SA A Γ ^ 2 := by gcongr
        _ ≤ π / s ^ 2 := by gcongr
    have h3 : κ / 2 / SA A Γ ^ 2 = 4 * (κ / (8 * SA A Γ ^ 2)) := by field_simp; ring
    have h4 : 4 * θ ≤ κ / (8 * SA A Γ ^ 2) := by
      have : κ / (32 * SA A Γ ^ 2) = κ / (8 * SA A Γ ^ 2) / 4 := by field_simp; ring
      linarith
    linarith
  · -- the tangential lengths differ
    push Not at hπκ
    have hlam2 : κ / 2 < lam ^ 2 := by linarith
    have hlam0 : 0 < lam := by
      by_contra h; push Not at h
      have : lam ^ 2 ≤ θ ^ 2 := by nlinarith
      have : θ ^ 2 ≤ θ := by nlinarith
      linarith
    have hsf : lam ^ 2 ≤ s - f ^ 2 := by
      have e : s - f ^ 2 = 2 * f * lam + lam ^ 2 + π := by rw [hsq]; ring
      have := mul_pos hf0 hlam0
      linarith
    have hs0 : 0 < s := by have := sq_nonneg f; linarith
    have hf2 : 0 < f ^ 2 := by positivity
    have hkey : mA A κ Γ ≤ 1 / f ^ 2 - s⁻¹ := by
      have e : 1 / f ^ 2 - s⁻¹ = (s - f ^ 2) / (f ^ 2 * s) := by field_simp
      rw [e]; unfold mA
      have hfA2 : f ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ hf0.le hfA 2
      have : f ^ 2 * s ≤ A ^ 2 * SA A Γ := mul_le_mul hfA2 hsS hs0.le (pow_pos hA0 2).le
      have hAS : 0 < A ^ 2 * SA A Γ := mul_pos (pow_pos hA0 2) hSA
      calc κ / (2 * A ^ 2 * SA A Γ) = (κ / 2) / (A ^ 2 * SA A Γ) := by field_simp
        _ ≤ (s - f ^ 2) / (A ^ 2 * SA A Γ) := by
          apply div_le_div_of_nonneg_right _ hAS.le; linarith
        _ ≤ (s - f ^ 2) / (f ^ 2 * s) := by
          apply div_le_div_of_nonneg_left (by linarith) (mul_pos hf2 hs0) this
    have hsinv : s⁻¹ ≤ 1 / f ^ 2 := by
      rw [one_div]; exact inv_anti₀ hf2 (by linarith)
    obtain ⟨Aa, hAa⟩ : ∃ x, x = pq G ω v₁ := ⟨_, rfl⟩
    obtain ⟨Bb, hBb⟩ : ∃ x, x = pq G ω v₂ := ⟨_, rfl⟩
    have hA1 : 1 / f ^ 2 - 2 * θ ≤ Aa := by
      have e : Aa = qd G v₁ - bf G ω v₁ ^ 2 := by rw [hAa]; unfold pq pb qd; ring
      linarith
    have hA2 : Aa ≤ 1 / f ^ 2 + θ := hAa ▸ le_trans (pq_le_qd G v₁) hv₁u
    have hB1 : Bb ≤ s⁻¹ + θ := hBb ▸ le_trans (pq_le_qd G v₂) hv₂
    have hB0 : 0 ≤ Bb := hBb ▸ pq_nonneg G hS hP hω v₂
    have hdiff : mA A κ Γ / 2 ≤ Aa - Bb := by linarith
    have hfδ : 1 / f ^ 2 ≤ 1 / δ ^ 2 := by
      apply one_div_le_one_div_of_le (by positivity); nlinarith
    have hsum : Aa + Bb ≤ 3 / δ ^ 2 := by
      have : 2 * θ ≤ 1 / δ ^ 2 := by
        have : 1 / (2 * δ ^ 2) = 1 / δ ^ 2 / 2 := by field_simp
        linarith
      have : 3 / δ ^ 2 = 2 * (1 / δ ^ 2) + 1 / δ ^ 2 := by ring
      linarith
    have hlow := pq_sub_lower G hS hP hω v₁ v₂
    rw [← hAa, ← hBb] at hlow
    have hδ2 : 0 < δ ^ 2 := by positivity
    have hm2 : (mA A κ Γ / 2) ^ 2 ≤ (Aa - Bb) ^ 2 := by
      have : 0 ≤ mA A κ Γ / 2 := by positivity
      nlinarith
    have h6 : pq G ω (v₁ - v₂) * (2 * (Aa + Bb)) ≤ pq G ω (v₁ - v₂) * (6 / δ ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hP2
      have : 6 / δ ^ 2 = 2 * (3 / δ ^ 2) := by ring
      linarith
    have h7 : (mA A κ Γ / 2) ^ 2 ≤ pq G ω (v₁ - v₂) * (6 / δ ^ 2) := by linarith
    have h8 : mA A κ Γ ^ 2 * δ ^ 2 / 24 ≤ pq G ω (v₁ - v₂) := by
      have e : mA A κ Γ ^ 2 * δ ^ 2 / 24 = (mA A κ Γ / 2) ^ 2 / (6 / δ ^ 2) := by
        field_simp; ring
      rw [e, div_le_iff₀ (by positivity)]; exact h7
    linarith

end LocalCalderon.Thm21.Geom.C8.MT
