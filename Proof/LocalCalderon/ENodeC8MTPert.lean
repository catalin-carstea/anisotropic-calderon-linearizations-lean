module

public import Proof.LocalCalderon.ENodeC8MTAlg
import Mathlib

/-! # C8 levels `c > 0`: perturbation of one side of the mixed test

Sup-norm estimates, `posdef_lower`, and the one-sided estimates `side_a`, `side_v` comparing the
normalized gradient and the admissible tangent vectors for an actual metric `G` and covector
`r = G₀ X₀ + e` with the exact ones for `G₀` and `G₀ X₀`.  `MTB` is the body of `MixedTest` in
matrix form. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.C8.MT
open Matrix

variable {n : ℕ}

/-! ## Crude sup-norm estimates -/

theorem abs_le_norm (v : Fin n → ℝ) (i : Fin n) : |v i| ≤ ‖v‖ := by
  have := norm_le_pi_norm v i; rwa [Real.norm_eq_abs] at this

theorem abs_dot_le (u v : Fin n → ℝ) : |u ⬝ᵥ v| ≤ n * ‖u‖ * ‖v‖ := by
  unfold dotProduct
  calc |∑ i, u i * v i| ≤ ∑ i, |u i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, ‖u‖ * ‖v‖ := by
        apply Finset.sum_le_sum; intro i _
        rw [abs_mul]; exact mul_le_mul (abs_le_norm u i) (abs_le_norm v i) (abs_nonneg _)
          (norm_nonneg _)
    _ = n * ‖u‖ * ‖v‖ := by simp; ring

theorem norm_mulVec_le {M : Matrix (Fin n) (Fin n) ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hM : ∀ i j, |M i j| ≤ c) (v : Fin n → ℝ) : ‖M *ᵥ v‖ ≤ n * c * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs]
  show |∑ j, M i j * v j| ≤ _
  calc |∑ j, M i j * v j| ≤ ∑ j, |M i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin n, c * ‖v‖ := by
        apply Finset.sum_le_sum; intro j _
        rw [abs_mul]; exact mul_le_mul (hM i j) (abs_le_norm v j) (abs_nonneg _) hc
    _ = n * c * ‖v‖ := by simp; ring

theorem abs_bf_le {M : Matrix (Fin n) (Fin n) ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hM : ∀ i j, |M i j| ≤ c) (u v : Fin n → ℝ) : |bf M u v| ≤ n * (n * c) * ‖u‖ * ‖v‖ := by
  unfold bf
  calc |u ⬝ᵥ (M *ᵥ v)| ≤ n * ‖u‖ * ‖M *ᵥ v‖ := abs_dot_le _ _
    _ ≤ n * ‖u‖ * (n * c * ‖v‖) := by gcongr; exact norm_mulVec_le hc hM v
    _ = _ := by ring

theorem qd_le {M : Matrix (Fin n) (Fin n) ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hM : ∀ i j, |M i j| ≤ c) (u : Fin n → ℝ) : qd M u ≤ n * (n * c) * ‖u‖ ^ 2 := by
  have := abs_bf_le hc hM u u; unfold qd; rw [sq, ← mul_assoc]; exact le_trans (le_abs_self _) this

theorem bf_sub_matrix (G G₀ : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    bf G u v - bf G₀ u v = bf (G - G₀) u v := by
  simp [bf, sub_mulVec, dotProduct_sub]

/-- Positive definite forms dominate the squared sup norm. -/
theorem posdef_lower {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) :
    ∃ R > 0, ∀ v : Fin n → ℝ, ‖v‖ ^ 2 ≤ R * qd G v := by
  have hcont : Continuous (fun v : Fin n → ℝ => qd G v) := by
    unfold qd bf; fun_prop
  rcases (Metric.sphere (0 : Fin n → ℝ) 1).eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun v => ?_⟩
    by_cases hv : v = 0
    · subst hv; simp [qd, bf]
    · exfalso
      have : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
        simp [norm_smul, hv]
      rw [h] at this; exact this
  · obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : Fin n → ℝ) 1).exists_isMinOn h
      hcont.continuousOn
    have hu0 : u ≠ 0 := by
      intro h0; simp [h0] at hu
    have hc : 0 < qd G u := by
      have := hG.dotProduct_mulVec_pos hu0; simpa [qd, bf] using this
    refine ⟨(qd G u)⁻¹, inv_pos.mpr hc, fun v => ?_⟩
    by_cases hv : v = 0
    · subst hv; simp [qd, bf]
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hmem : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
        simp [norm_smul, hv]
      have h1 : qd G u ≤ qd G (‖v‖⁻¹ • v) := hmin hmem
      rw [qd_smul] at h1
      rw [inv_mul_eq_div, le_div_iff₀ hc]
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖v‖)
      have e : ‖v‖ ^ 2 * (‖v‖⁻¹ ^ 2 * qd G v) = qd G v := by field_simp
      rw [e] at h2; linarith

theorem transpose_eq_of_posDef {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) : Gᵀ = G := by
  have := hG.isHermitian.eq
  rwa [conjTranspose_eq_transpose_of_trivial] at this

theorem qd_nonneg_of_posDef {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (v : Fin n → ℝ) :
    0 ≤ qd G v := by
  have := hG.posSemidef.dotProduct_mulVec_nonneg v; simpa [qd, bf] using this

theorem inv_mulVec_mulVec {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (v : Fin n → ℝ) :
    G⁻¹ *ᵥ (G *ᵥ v) = v := by
  rw [mulVec_mulVec, nonsing_inv_mul _ hG.det_pos.ne'.isUnit, one_mulVec]

theorem mulVec_inv_mulVec {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (v : Fin n → ℝ) :
    G *ᵥ (G⁻¹ *ᵥ v) = v := by
  rw [mulVec_mulVec, mul_nonsing_inv _ hG.det_pos.ne'.isUnit, one_mulVec]

/-- `X ⬝ G v = (G X) ⬝ v` for symmetric `G`. -/
theorem bf_eq_dot {G : Matrix (Fin n) (Fin n) ℝ} (hS : Gᵀ = G) (X v : Fin n → ℝ) :
    bf G X v = (G *ᵥ X) ⬝ᵥ v := by
  unfold bf; rw [dotProduct_mulVec, ← mulVec_transpose, hS]

/-! ## One side of the mixed test, perturbatively

`X₀` is the exact normalized gradient direction, `r = G₀ X₀ + e` the actual gradient, `G` the
actual metric. -/

section Side
variable {G G₀ : Matrix (Fin n) (Fin n) ℝ} {R η B m : ℝ} {X₀ e : Fin n → ℝ}

def cBr (R B : ℝ) : ℝ := R ^ 2 * B + 1
def cCg (R B : ℝ) : ℝ := R * cBr R B + R ^ 2
def cCs (R B : ℝ) : ℝ := R * (cBr R B * cCg R B + B)
def cCa (R B m : ℝ) : ℝ := 2 * cCg R B / m + 2 * cCs R B * B / m ^ 2

theorem side_r (hR1 : 1 ≤ R) (hnR : (n : ℝ) ≤ R) (hG₀R : ∀ i j, |G₀ i j| ≤ R) (hB : ‖X₀‖ ≤ B)
    (hη1 : η ≤ 1) (he : ‖e‖ ≤ η) : ‖G₀ *ᵥ X₀ + e‖ ≤ cBr R B := by
  have hR0 : (0 : ℝ) ≤ R := by linarith
  have h1 := norm_mulVec_le hR0 hG₀R X₀
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) hB
  calc ‖G₀ *ᵥ X₀ + e‖ ≤ ‖G₀ *ᵥ X₀‖ + ‖e‖ := norm_add_le _ _
    _ ≤ n * R * ‖X₀‖ + η := add_le_add h1 he
    _ ≤ R * R * B + 1 := by
        gcongr
    _ = cBr R B := by unfold cBr; ring

theorem side_gr (hG₀ : G₀.PosDef) (hR1 : 1 ≤ R) (hnR : (n : ℝ) ≤ R)
    (hG₀R : ∀ i j, |G₀ i j| ≤ R) (hGiR : ∀ i j, |G₀⁻¹ i j| ≤ R) (hB : ‖X₀‖ ≤ B)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (he : ‖e‖ ≤ η) (hGi : ∀ i j, |G⁻¹ i j - G₀⁻¹ i j| ≤ η) :
    ‖G⁻¹ *ᵥ (G₀ *ᵥ X₀ + e) - X₀‖ ≤ η * cCg R B := by
  have hR0 : (0 : ℝ) ≤ R := by linarith
  have e1 : G⁻¹ *ᵥ (G₀ *ᵥ X₀ + e) - X₀ =
      (G⁻¹ - G₀⁻¹) *ᵥ (G₀ *ᵥ X₀ + e) + G₀⁻¹ *ᵥ e := by
    rw [sub_mulVec, mulVec_add G₀⁻¹, inv_mulVec_mulVec hG₀]; abel
  have hr := side_r hR1 hnR hG₀R hB hη1 he
  have h1 := norm_mulVec_le (M := G⁻¹ - G₀⁻¹) hη0 (fun i j => by simpa using hGi i j)
    (G₀ *ᵥ X₀ + e)
  have h2 := norm_mulVec_le hR0 hGiR e
  rw [e1]
  calc _ ≤ ‖(G⁻¹ - G₀⁻¹) *ᵥ (G₀ *ᵥ X₀ + e)‖ + ‖G₀⁻¹ *ᵥ e‖ := norm_add_le _ _
    _ ≤ n * η * ‖G₀ *ᵥ X₀ + e‖ + n * R * ‖e‖ := add_le_add h1 h2
    _ ≤ R * η * cBr R B + R * R * η := by
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        gcongr
    _ = η * cCg R B := by unfold cCg; ring

theorem side_sigma (hG₀ : G₀.PosDef) (hR1 : 1 ≤ R) (hnR : (n : ℝ) ≤ R)
    (hG₀R : ∀ i j, |G₀ i j| ≤ R) (hGiR : ∀ i j, |G₀⁻¹ i j| ≤ R) (hB : ‖X₀‖ ≤ B)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (he : ‖e‖ ≤ η) (hGi : ∀ i j, |G⁻¹ i j - G₀⁻¹ i j| ≤ η) :
    |(G₀ *ᵥ X₀ + e) ⬝ᵥ (G⁻¹ *ᵥ (G₀ *ᵥ X₀ + e)) - qd G₀ X₀| ≤ η * cCs R B := by
  have hR0 : (0 : ℝ) ≤ R := by linarith
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) hB
  have hg := side_gr hG₀ hR1 hnR hG₀R hGiR hB hη0 hη1 he hGi
  have hr := side_r hR1 hnR hG₀R hB hη1 he
  have hq : qd G₀ X₀ = (G₀ *ᵥ X₀) ⬝ᵥ X₀ := bf_eq_dot (transpose_eq_of_posDef hG₀) X₀ X₀
  set r := G₀ *ᵥ X₀ + e
  have e1 : r ⬝ᵥ (G⁻¹ *ᵥ r) - qd G₀ X₀ = r ⬝ᵥ (G⁻¹ *ᵥ r - X₀) + e ⬝ᵥ X₀ := by
    rw [hq, dotProduct_sub]; simp only [r, add_dotProduct]; ring
  rw [e1]
  have h1 := abs_dot_le r (G⁻¹ *ᵥ r - X₀)
  have h2 := abs_dot_le e X₀
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc _ ≤ |r ⬝ᵥ (G⁻¹ *ᵥ r - X₀)| + |e ⬝ᵥ X₀| := abs_add_le _ _
    _ ≤ n * ‖r‖ * ‖G⁻¹ *ᵥ r - X₀‖ + n * ‖e‖ * ‖X₀‖ := add_le_add h1 h2
    _ ≤ R * cBr R B * (η * cCg R B) + R * η * B := by
        have : 0 ≤ cBr R B := le_trans (norm_nonneg _) hr
        gcongr
    _ = η * cCs R B := by unfold cCs; ring

theorem side_a (hG₀ : G₀.PosDef) (hR1 : 1 ≤ R) (hnR : (n : ℝ) ≤ R)
    (hG₀R : ∀ i j, |G₀ i j| ≤ R) (hGiR : ∀ i j, |G₀⁻¹ i j| ≤ R) (hB : ‖X₀‖ ≤ B)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (he : ‖e‖ ≤ η) (hGi : ∀ i j, |G⁻¹ i j - G₀⁻¹ i j| ≤ η)
    (hm0 : 0 < m) (hm : m ≤ qd G₀ X₀) (hsm : η * cCs R B ≤ m / 2) :
    m / 2 ≤ (G₀ *ᵥ X₀ + e) ⬝ᵥ (G⁻¹ *ᵥ (G₀ *ᵥ X₀ + e)) ∧
    ‖((G₀ *ᵥ X₀ + e) ⬝ᵥ (G⁻¹ *ᵥ (G₀ *ᵥ X₀ + e)))⁻¹ • (G⁻¹ *ᵥ (G₀ *ᵥ X₀ + e)) -
      (qd G₀ X₀)⁻¹ • X₀‖ ≤ η * cCa R B m := by
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) hB
  have hs := side_sigma hG₀ hR1 hnR hG₀R hGiR hB hη0 hη1 he hGi
  have hg := side_gr hG₀ hR1 hnR hG₀R hGiR hB hη0 hη1 he hGi
  set r := G₀ *ᵥ X₀ + e
  set σ := r ⬝ᵥ (G⁻¹ *ᵥ r)
  set σ₀ := qd G₀ X₀
  have hσ : m / 2 ≤ σ := by
    have := (abs_le.mp hs).1; linarith
  refine ⟨hσ, ?_⟩
  have hσ0 : 0 < σ := by linarith
  have hσ₀ : 0 < σ₀ := by linarith
  have e1 : σ⁻¹ • (G⁻¹ *ᵥ r) - σ₀⁻¹ • X₀ = σ⁻¹ • (G⁻¹ *ᵥ r - X₀) + (σ⁻¹ - σ₀⁻¹) • X₀ := by
    rw [smul_sub, sub_smul]; abel
  rw [e1]
  have h1 : ‖σ⁻¹ • (G⁻¹ *ᵥ r - X₀)‖ ≤ 2 / m * (η * cCg R B) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hσ0)]
    have : σ⁻¹ ≤ 2 / m := by
      rw [inv_le_comm₀ hσ0 (by positivity)]; rw [inv_div]; exact hσ
    exact mul_le_mul this hg (norm_nonneg _) (by positivity)
  have h2 : ‖(σ⁻¹ - σ₀⁻¹) • X₀‖ ≤ (η * cCs R B) * (2 / m ^ 2) * B := by
    rw [norm_smul, Real.norm_eq_abs]
    have e2 : σ⁻¹ - σ₀⁻¹ = (σ₀ - σ) / (σ * σ₀) := by field_simp
    rw [e2, abs_div, abs_of_pos (mul_pos hσ0 hσ₀)]
    have h3 : m ^ 2 / 2 ≤ σ * σ₀ := by
      have := mul_le_mul hσ hm hm0.le hσ0.le; nlinarith
    have h4 : |σ₀ - σ| ≤ η * cCs R B := by rw [abs_sub_comm]; exact hs
    have h5 : |σ₀ - σ| / (σ * σ₀) ≤ (η * cCs R B) * (2 / m ^ 2) := by
      rw [div_le_iff₀ (mul_pos hσ0 hσ₀)]
      have : 0 ≤ η * cCs R B := le_trans (abs_nonneg _) hs
      calc |σ₀ - σ| ≤ η * cCs R B := h4
        _ = (η * cCs R B) * (2 / m ^ 2) * (m ^ 2 / 2) := by field_simp
        _ ≤ (η * cCs R B) * (2 / m ^ 2) * (σ * σ₀) := by gcongr
    have : 0 ≤ η * cCs R B := le_trans (abs_nonneg _) hs
    exact mul_le_mul h5 hB (norm_nonneg _) (by positivity)
  calc _ ≤ ‖σ⁻¹ • (G⁻¹ *ᵥ r - X₀)‖ + ‖(σ⁻¹ - σ₀⁻¹) • X₀‖ := norm_add_le _ _
    _ ≤ 2 / m * (η * cCg R B) + (η * cCs R B) * (2 / m ^ 2) * B := add_le_add h1 h2
    _ = η * cCa R B m := by unfold cCa; ring

theorem side_v (hG₀ : G₀.PosDef) (hR1 : 1 ≤ R) (hnR : (n : ℝ) ≤ R)
    (hG₀R : ∀ i j, |G₀ i j| ≤ R) (hGiR : ∀ i j, |G₀⁻¹ i j| ≤ R) (hB : ‖X₀‖ ≤ B)
    (hl : ∀ v : Fin n → ℝ, ‖v‖ ^ 2 ≤ R * qd G₀ v)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (he : ‖e‖ ≤ η) (hGi : ∀ i j, |G⁻¹ i j - G₀⁻¹ i j| ≤ η)
    (hGd : ∀ i j, |G i j - G₀ i j| ≤ η)
    (hm0 : 0 < m) (hm : m ≤ qd G₀ X₀) (hsm : η * cCs R B ≤ m / 2) (hRη : R ^ 3 * η ≤ 1 / 2)
    {v : Fin n → ℝ} (hv0 : (G₀ *ᵥ X₀ + e) ⬝ᵥ v = 0)
    (hv1 : qd G v = ((G₀ *ᵥ X₀ + e) ⬝ᵥ (G⁻¹ *ᵥ (G₀ *ᵥ X₀ + e)))⁻¹) :
    ‖v‖ ^ 2 ≤ 4 * R / m ∧ bf G₀ X₀ v ^ 2 ≤ (R * η) ^ 2 * (4 * R / m) ∧
    |qd G₀ v - (qd G₀ X₀)⁻¹| ≤ R ^ 2 * η * (4 * R / m) + 2 * (η * cCs R B) / m ^ 2 := by
  have hR0 : (0 : ℝ) ≤ R := by linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hs := side_sigma hG₀ hR1 hnR hG₀R hGiR hB hη0 hη1 he hGi
  obtain ⟨hσ, -⟩ := side_a hG₀ hR1 hnR hG₀R hGiR hB hη0 hη1 he hGi hm0 hm hsm
  set r := G₀ *ᵥ X₀ + e
  set σ := r ⬝ᵥ (G⁻¹ *ᵥ r)
  have hσ0 : 0 < σ := by linarith
  -- the two forms differ by `R² η ‖v‖²`
  have hdiff : |qd G v - qd G₀ v| ≤ R ^ 2 * η * ‖v‖ ^ 2 := by
    unfold qd; rw [bf_sub_matrix]
    have := abs_bf_le (M := G - G₀) hη0 (fun i j => by simpa using hGd i j) v v
    calc _ ≤ n * (n * η) * ‖v‖ * ‖v‖ := this
      _ ≤ R * (R * η) * ‖v‖ * ‖v‖ := by gcongr
      _ = R ^ 2 * η * ‖v‖ ^ 2 := by ring
  have hσi : σ⁻¹ ≤ 2 / m := by
    rw [inv_le_comm₀ hσ0 (by positivity)]; rw [inv_div]; exact hσ
  have hv2 : ‖v‖ ^ 2 ≤ 4 * R / m := by
    have h1 := hl v
    have h2 : qd G₀ v ≤ σ⁻¹ + R ^ 2 * η * ‖v‖ ^ 2 := by
      have := (abs_le.mp hdiff).1; rw [← hv1]; linarith
    have h3 : R * (R ^ 2 * η * ‖v‖ ^ 2) ≤ 1 / 2 * ‖v‖ ^ 2 := by
      have : R * (R ^ 2 * η * ‖v‖ ^ 2) = (R ^ 3 * η) * ‖v‖ ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hRη (sq_nonneg _)
    have h4 : R * σ⁻¹ ≤ R * (2 / m) := mul_le_mul_of_nonneg_left hσi hR0
    have h5 : 4 * R / m = 2 * (R * (2 / m)) := by ring
    nlinarith
  refine ⟨hv2, ?_, ?_⟩
  · have e1 : bf G₀ X₀ v = - (e ⬝ᵥ v) := by
      rw [bf_eq_dot (transpose_eq_of_posDef hG₀)]
      have : r ⬝ᵥ v = (G₀ *ᵥ X₀) ⬝ᵥ v + e ⬝ᵥ v := by simp only [r, add_dotProduct]
      linarith
    rw [e1, neg_sq]
    have h1 := abs_dot_le e v
    have h2 : |e ⬝ᵥ v| ≤ R * η * ‖v‖ := by
      calc _ ≤ n * ‖e‖ * ‖v‖ := h1
        _ ≤ R * η * ‖v‖ := by gcongr
    have h3 : (e ⬝ᵥ v) ^ 2 ≤ (R * η * ‖v‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    calc _ ≤ (R * η * ‖v‖) ^ 2 := h3
      _ = (R * η) ^ 2 * ‖v‖ ^ 2 := by ring
      _ ≤ (R * η) ^ 2 * (4 * R / m) := by gcongr
  · set σ₀ := qd G₀ X₀
    have hσ₀ : 0 < σ₀ := by linarith
    have h1 : |σ⁻¹ - σ₀⁻¹| ≤ 2 * (η * cCs R B) / m ^ 2 := by
      have e2 : σ⁻¹ - σ₀⁻¹ = (σ₀ - σ) / (σ * σ₀) := by field_simp
      rw [e2, abs_div, abs_of_pos (mul_pos hσ0 hσ₀), div_le_iff₀ (mul_pos hσ0 hσ₀)]
      have h3 : m ^ 2 / 2 ≤ σ * σ₀ := by
        have := mul_le_mul hσ hm hm0.le hσ0.le; nlinarith
      have h4 : |σ₀ - σ| ≤ η * cCs R B := by rw [abs_sub_comm]; exact hs
      have : 0 ≤ η * cCs R B := le_trans (abs_nonneg _) hs
      calc |σ₀ - σ| ≤ η * cCs R B := h4
        _ = 2 * (η * cCs R B) / m ^ 2 * (m ^ 2 / 2) := by field_simp
        _ ≤ 2 * (η * cCs R B) / m ^ 2 * (σ * σ₀) := by gcongr
    have h2 : |qd G v - qd G₀ v| ≤ R ^ 2 * η * (4 * R / m) :=
      le_trans hdiff (by gcongr)
    rw [hv1] at h2
    calc |qd G₀ v - σ₀⁻¹| = |(σ⁻¹ - σ₀⁻¹) - (σ⁻¹ - qd G₀ v)| := by ring_nf
      _ ≤ |σ⁻¹ - σ₀⁻¹| + |σ⁻¹ - qd G₀ v| := abs_sub _ _
      _ ≤ _ := by linarith

end Side

/-! ## The mixed-test body for matrices -/

/-- The normalized gradient `a = (|∇ρ|²)⁻¹ ∇ρ` for metric `G` and covector `r`. -/
def aV (G : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) : Fin n → ℝ :=
  (bf G (G⁻¹ *ᵥ r) (G⁻¹ *ᵥ r))⁻¹ • (G⁻¹ *ᵥ r)

/-- The body of `MixedTest` in matrix form. -/
def MTB (G₁ G₂ : Matrix (Fin n) (Fin n) ℝ) (rx ry : Fin n → ℝ)
    (Q : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) : Prop :=
  (∃ i, rx i ≠ 0) ∧ (∃ i, ry i ≠ 0) ∧ ∀ v₁ v₂ : Fin n → ℝ,
    bf G₁ v₁ (aV G₁ rx) = 0 → bf G₂ v₂ (aV G₂ ry) = 0 →
    bf G₁ v₁ v₁ = bf G₁ (aV G₁ rx) (aV G₁ rx) → bf G₂ v₂ v₂ = bf G₂ (aV G₂ ry) (aV G₂ ry) →
    0 < Q (aV G₁ rx) (-(aV G₂ ry)) + Q v₁ v₂

section AV
variable {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (r : Fin n → ℝ)
include hG

theorem bf_gr_gr : bf G (G⁻¹ *ᵥ r) (G⁻¹ *ᵥ r) = r ⬝ᵥ (G⁻¹ *ᵥ r) := by
  unfold bf; rw [mulVec_inv_mulVec hG, dotProduct_comm]

theorem aV_eq : aV G r = (r ⬝ᵥ (G⁻¹ *ᵥ r))⁻¹ • (G⁻¹ *ᵥ r) := by
  unfold aV; rw [bf_gr_gr hG]

theorem bf_aV (v : Fin n → ℝ) : bf G v (aV G r) = (r ⬝ᵥ (G⁻¹ *ᵥ r))⁻¹ * (r ⬝ᵥ v) := by
  rw [aV_eq hG]; unfold bf
  rw [mulVec_smul, mulVec_inv_mulVec hG, dotProduct_smul, smul_eq_mul, dotProduct_comm v r,
    dotProduct_comm r (G⁻¹ *ᵥ r)]

theorem qd_aV (hσ : r ⬝ᵥ (G⁻¹ *ᵥ r) ≠ 0) : bf G (aV G r) (aV G r) = (r ⬝ᵥ (G⁻¹ *ᵥ r))⁻¹ := by
  rw [bf_aV hG, aV_eq hG, dotProduct_smul, smul_eq_mul]
  field_simp

end AV
