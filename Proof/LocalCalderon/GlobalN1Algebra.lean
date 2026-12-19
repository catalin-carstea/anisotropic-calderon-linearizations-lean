module

public import Mathlib

/-! # N1 (boundary determination): the finite-dimensional algebra of the jet recovery

Matrix lemmas used by the recovery step of TeX 1832-1890.
* `GlobalN1.metric_eq_of_principal` : the identity `J₁ρ₁ = J₂ρ₂` for all `ξ` gives `h₁ = h₂`
  (boundary dimension `d ≥ 2`).
* `GlobalN1.jet_step_algebra` : the leading identity
  `¼(tr_h H - H(v_ξ,v_ξ)) + D(v_ξ) + Q = 0` for all `ξ ≠ 0` with `Re Q = 0` forces
  `H = 0`, `D = 0`, `Q = 0` (boundary dimension `d ≥ 2`).
-/

@[expose] public section
namespace LocalCalderon.GlobalN1
open Matrix

variable {d : ℕ}

/-- Symmetric matrices with equal quadratic forms are equal. -/
theorem eq_of_quadratic_eq {S T : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm) (hT : T.IsSymm)
    (h : ∀ ξ : Fin d → ℝ, ξ ⬝ᵥ (S *ᵥ ξ) = ξ ⬝ᵥ (T *ᵥ ξ)) : S = T := by
  have key : ∀ i j : Fin d, S i j = T i j := by
    intro i j
    have h1 := h (Pi.single i 1 + Pi.single j 1)
    have h2 := h (Pi.single i 1)
    have h3 := h (Pi.single j 1)
    have sij : S j i = S i j := by simpa using congrFun (congrFun hS i) j
    have tij : T j i = T i j := by simpa using congrFun (congrFun hT i) j
    simp [Matrix.mulVec_add, dotProduct_add, add_dotProduct] at h1 h2 h3
    linarith
  ext i j; exact key i j

theorem posDef_isSymm {h : Matrix (Fin d) (Fin d) ℝ} (hp : h.PosDef) : h.IsSymm := by
  have := hp.isHermitian
  simpa [Matrix.IsHermitian, Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using this

theorem det_smul_inv_eq_adjugate {h : Matrix (Fin d) (Fin d) ℝ} (hp : h.PosDef) :
    h.det • h⁻¹ = h.adjugate := by
  have hd : h.det ≠ 0 := hp.det_pos.ne'
  rw [Matrix.inv_def, Ring.inverse_eq_inv', smul_smul, mul_inv_cancel₀ hd, one_smul]

/-- Equality of the principal densities `J ρ` for all covectors determines the metric. -/
theorem metric_eq_of_principal (hd : 2 ≤ d) {h₁ h₂ : Matrix (Fin d) (Fin d) ℝ}
    (p₁ : h₁.PosDef) (p₂ : h₂.PosDef)
    (H : ∀ ξ : Fin d → ℝ, h₁.det * (ξ ⬝ᵥ (h₁⁻¹ *ᵥ ξ)) = h₂.det * (ξ ⬝ᵥ (h₂⁻¹ *ᵥ ξ))) :
    h₁ = h₂ := by
  have s₁ := posDef_isSymm p₁
  have s₂ := posDef_isSymm p₂
  have a₁ := det_smul_inv_eq_adjugate p₁
  have a₂ := det_smul_inv_eq_adjugate p₂
  have as₁ : h₁.adjugate.IsSymm := by
    unfold Matrix.IsSymm at *; rw [Matrix.adjugate_transpose, s₁]
  have as₂ : h₂.adjugate.IsSymm := by
    unfold Matrix.IsSymm at *; rw [Matrix.adjugate_transpose, s₂]
  have hadj : h₁.adjugate = h₂.adjugate := by
    apply eq_of_quadratic_eq as₁ as₂
    intro ξ
    rw [← a₁, ← a₂]
    simpa [Matrix.smul_mulVec, dotProduct_smul] using H ξ
  have hcard : Fintype.card (Fin d) ≠ 1 := by simp; omega
  have hdet : h₁.det = h₂.det := by
    have := congrArg Matrix.det hadj
    rw [Matrix.det_adjugate, Matrix.det_adjugate] at this
    simp only [Fintype.card_fin] at this
    exact (pow_left_inj₀ p₁.det_pos.le p₂.det_pos.le (by omega)).1 this
  have h3 := congrArg Matrix.adjugate hadj
  rw [Matrix.adjugate_adjugate _ hcard, Matrix.adjugate_adjugate _ hcard] at h3
  rw [hdet] at h3
  have hne : h₂.det ^ (Fintype.card (Fin d) - 2) ≠ 0 := (pow_pos p₂.det_pos _).ne'
  exact smul_right_injective _ hne h3

/-- If `ξᵀ K ξ = τ ξᵀ h⁻¹ ξ` for all `ξ`, with `K = h⁻¹ H h⁻¹` and `τ = tr (h⁻¹ H)`,
then `H = 0` (boundary dimension at least two). -/
theorem eq_zero_of_traceless_quadratic (hd : 2 ≤ d) {h H : Matrix (Fin d) (Fin d) ℝ}
    (hp : h.PosDef) (hH : H.IsSymm)
    (hq : ∀ ξ : Fin d → ℝ, ξ ⬝ᵥ ((h⁻¹ * H * h⁻¹) *ᵥ ξ) =
      (h⁻¹ * H).trace * (ξ ⬝ᵥ (h⁻¹ *ᵥ ξ))) : H = 0 := by
  have sh := posDef_isSymm hp
  have hinv : h⁻¹.IsSymm := by
    unfold Matrix.IsSymm at *; rw [Matrix.transpose_nonsing_inv, sh]
  have hK : (h⁻¹ * H * h⁻¹).IsSymm := by
    unfold Matrix.IsSymm at *
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hinv, hH]
    simp [Matrix.mul_assoc]
  have hdet : IsUnit h.det := (hp.det_pos.ne').isUnit
  have hu : IsUnit h := (Matrix.isUnit_iff_isUnit_det h).2 hdet
  have hT : ((h⁻¹ * H).trace • h⁻¹).IsSymm := by
    unfold Matrix.IsSymm at *; rw [Matrix.transpose_smul, hinv]
  have hKT : h⁻¹ * H * h⁻¹ = (h⁻¹ * H).trace • h⁻¹ := by
    apply eq_of_quadratic_eq hK hT
    intro ξ
    rw [hq ξ]; simp [Matrix.smul_mulVec, dotProduct_smul]
  set τ := (h⁻¹ * H).trace with hτ
  have hH' : H = τ • h := by
    have : h * (h⁻¹ * H * h⁻¹) * h = h * (τ • h⁻¹) * h := by rw [hKT]
    have e1 : h * (h⁻¹ * H * h⁻¹) * h = H := by
      calc h * (h⁻¹ * H * h⁻¹) * h = (h * h⁻¹) * H * (h⁻¹ * h) := by simp only [Matrix.mul_assoc]
        _ = H := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.nonsing_inv_mul _ hdet]; simp
    have e2 : h * (τ • h⁻¹) * h = τ • h := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet]
      simp [Matrix.mul_nonsing_inv _ hdet]
    rw [e1, e2] at this; exact this
  have htr : τ = τ * d := by
    have : τ = (h⁻¹ * (τ • h)).trace := by rw [← hH']
    rw [Matrix.mul_smul, Matrix.nonsing_inv_mul _ hdet] at this
    simpa [Matrix.trace_smul, Matrix.trace_one] using this
  have hτ0 : τ = 0 := by
    have hd' : (d : ℝ) ≥ 2 := by exact_mod_cast hd
    nlinarith [sq_nonneg τ]
  rw [hH', hτ0]; simp

/-- The leading identity of the jet recovery step. For all real tangential covectors `ξ ≠ 0`,
with `ρ² = ξᵀh⁻¹ξ`, `v = h⁻¹ξ/ρ`,
`¼(tr_h H - H(v,v)) + D(v) + Q = 0`.  If `Re Q = 0`, then `H = 0`, `D = 0` and `Q = 0`. -/
theorem jet_step_algebra (hd : 2 ≤ d) {h H : Matrix (Fin d) (Fin d) ℝ} (hp : h.PosDef)
    (hH : H.IsSymm) (D : Fin d → ℂ) (Q : ℂ) (hQ : Q.re = 0)
    (heq : ∀ ξ : Fin d → ℝ, ξ ≠ 0 →
      (1 / 4 : ℂ) * (((h⁻¹ * H).trace : ℝ) -
          ((ξ ⬝ᵥ ((h⁻¹ * H * h⁻¹) *ᵥ ξ) / (ξ ⬝ᵥ (h⁻¹ *ᵥ ξ)) : ℝ) : ℂ)) +
        (∑ i, D i * (((h⁻¹ *ᵥ ξ) i : ℝ) : ℂ)) / ((Real.sqrt (ξ ⬝ᵥ (h⁻¹ *ᵥ ξ)) : ℝ) : ℂ) + Q = 0) :
    H = 0 ∧ D = 0 ∧ Q = 0 := by
  have sh := posDef_isSymm hp
  have hinv : h⁻¹.IsSymm := by
    unfold Matrix.IsSymm at *; rw [Matrix.transpose_nonsing_inv, sh]
  have hdet : IsUnit h.det := (hp.det_pos.ne').isUnit
  have hpos : ∀ ξ : Fin d → ℝ, ξ ≠ 0 → 0 < ξ ⬝ᵥ (h⁻¹ *ᵥ ξ) := by
    intro ξ hξ
    exact (hp.inv).dotProduct_mulVec_pos hξ
  -- odd and even parts
  have hodd : ∀ ξ : Fin d → ℝ, ξ ≠ 0 →
      (∑ i, D i * (((h⁻¹ *ᵥ ξ) i : ℝ) : ℂ)) = 0 ∧
      (1 / 4 : ℂ) * (((h⁻¹ * H).trace : ℝ) -
          ((ξ ⬝ᵥ ((h⁻¹ * H * h⁻¹) *ᵥ ξ) / (ξ ⬝ᵥ (h⁻¹ *ᵥ ξ)) : ℝ) : ℂ)) + Q = 0 := by
    intro ξ hξ
    have h1 := heq ξ hξ
    have h2 := heq (-ξ) (neg_ne_zero.2 hξ)
    have hρ : ((Real.sqrt (ξ ⬝ᵥ (h⁻¹ *ᵥ ξ)) : ℝ) : ℂ) ≠ 0 := by
      have := Real.sqrt_pos.2 (hpos ξ hξ)
      exact_mod_cast this.ne'
    have e1 : (-ξ) ⬝ᵥ (h⁻¹ *ᵥ (-ξ)) = ξ ⬝ᵥ (h⁻¹ *ᵥ ξ) := by
      simp [Matrix.mulVec_neg]
    have e2 : (-ξ) ⬝ᵥ ((h⁻¹ * H * h⁻¹) *ᵥ (-ξ)) = ξ ⬝ᵥ ((h⁻¹ * H * h⁻¹) *ᵥ ξ) := by
      simp [Matrix.mulVec_neg]
    have e3 : (∑ i, D i * (((h⁻¹ *ᵥ (-ξ)) i : ℝ) : ℂ)) = -(∑ i, D i * (((h⁻¹ *ᵥ ξ) i : ℝ) : ℂ)) := by
      simp [Matrix.mulVec_neg, Finset.sum_neg_distrib]
    rw [e1, e2, e3, neg_div] at h2
    have hsum : (∑ i, D i * (((h⁻¹ *ᵥ ξ) i : ℝ) : ℂ)) = 0 := by
      have : (∑ i, D i * (((h⁻¹ *ᵥ ξ) i : ℝ) : ℂ)) / ((Real.sqrt (ξ ⬝ᵥ (h⁻¹ *ᵥ ξ)) : ℝ) : ℂ) = 0 := by
        linear_combination (1 / 2 : ℂ) * (h1 - h2)
      simpa [hρ] using this
    refine ⟨hsum, ?_⟩
    rw [hsum] at h1; simpa using h1
  -- D = 0
  have hD : D = 0 := by
    funext j
    have hcancel : ∀ v : Fin d → ℝ, h⁻¹ *ᵥ (h *ᵥ v) = v := by
      intro v
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    have hξ : (h *ᵥ (Pi.single j 1 : Fin d → ℝ)) ≠ 0 := by
      intro h0
      have := hcancel (Pi.single j 1)
      rw [h0, Matrix.mulVec_zero] at this
      have := congrFun this j
      simp at this
    have := (hodd _ hξ).1
    rw [hcancel] at this
    have e : ∀ i, D i * (((Pi.single j (1:ℝ) : Fin d → ℝ) i : ℝ) : ℂ) = if i = j then D j else 0 := by
      intro i; by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Pi.single_apply]
    simp only [e, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    simpa using this
  -- real part of the even identity
  have hreal : ∀ ξ : Fin d → ℝ, ξ ≠ 0 →
      ξ ⬝ᵥ ((h⁻¹ * H * h⁻¹) *ᵥ ξ) = (h⁻¹ * H).trace * (ξ ⬝ᵥ (h⁻¹ *ᵥ ξ)) := by
    intro ξ hξ
    have h2 := (hodd ξ hξ).2
    have h3 := congrArg Complex.re h2
    simp [hQ] at h3
    have hne := (hpos ξ hξ).ne'
    field_simp at h3 ⊢
    linarith
  have hH0 : H = 0 := by
    apply eq_zero_of_traceless_quadratic hd hp hH
    intro ξ
    by_cases hξ : ξ = 0
    · subst hξ; simp
    · exact hreal ξ hξ
  refine ⟨hH0, hD, ?_⟩
  have ξ0 : ∃ ξ : Fin d → ℝ, ξ ≠ 0 := ⟨fun _ => 1, by
    intro h0; have := congrFun h0 ⟨0, by omega⟩; simp at this⟩
  obtain ⟨ξ, hξ⟩ := ξ0
  have h2 := (hodd ξ hξ).2
  subst hH0
  simpa using h2

end LocalCalderon.GlobalN1
