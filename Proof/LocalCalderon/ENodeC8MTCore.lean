module

public import Proof.LocalCalderon.ENodeC8MTPert
import Mathlib

/-! # C8 levels `c > 0`: the perturbative mixed test

`lemC`: given `G₀` positive definite and `δ ≤ A`, `0 < κ ≤ Γ`, `K ≥ 0`, there are `η₀, d₀ > 0` such
that every configuration within `η ≤ η₀` of the exact level-set configuration at distance
`0 < d ≤ d₀` satisfies the matrix form `MTB` of the mixed test. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.C8.MT
open Matrix

variable {n : ℕ}

theorem entry_le_sum (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |M i j| ≤ ∑ k, ∑ l, |M k l| := by
  have h1 : |M i j| ≤ ∑ l, |M i l| :=
    Finset.single_le_sum (f := fun l => |M i l|) (fun l _ => abs_nonneg _) (Finset.mem_univ j)
  have h2 : ∑ l, |M i l| ≤ ∑ k, ∑ l, |M k l| :=
    Finset.single_le_sum (f := fun k => ∑ l, |M k l|)
      (fun k _ => Finset.sum_nonneg fun l _ => abs_nonneg _) (Finset.mem_univ i)
  linarith

theorem sum_abs_nonneg (M : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ ∑ k, ∑ l, |M k l| :=
  Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => abs_nonneg _

theorem norm_le_of_sq_le {x R : ℝ} (hx : 0 ≤ x) (hR : 1 ≤ R) (h : x ^ 2 ≤ R) : x ≤ R := by
  by_cases h1 : x ≤ 1
  · linarith
  · push Not at h1; nlinarith


def cθ (δ R B m : ℝ) : ℝ :=
  1 + R ^ 3 * cCa R B m ^ 2 + R ^ 2 * (4 * R / m) / δ ^ 2 + R ^ 2 * (4 * R / m) +
    2 * cCs R B / m ^ 2

def cBs (R B m : ℝ) : ℝ := 2 * (B / m + cCa R B m) ^ 2 + 8 * R / m

theorem cCs_nonneg {R B : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) : 0 ≤ cCs R B := by
  have h1 : 0 ≤ cBr R B := by unfold cBr; have := mul_nonneg (sq_nonneg R) hB; linarith
  have h2 : 0 ≤ cCg R B := by unfold cCg; have := mul_nonneg hR h1; nlinarith
  unfold cCs; exact mul_nonneg hR (add_nonneg (mul_nonneg h1 h2) hB)

theorem cCa_nonneg {R B m : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) (hm : 0 < m) : 0 ≤ cCa R B m := by
  have h1 : 0 ≤ cBr R B := by unfold cBr; have := mul_nonneg (sq_nonneg R) hB; linarith
  have h2 : 0 ≤ cCg R B := by unfold cCg; have := mul_nonneg hR h1; nlinarith
  have h3 := cCs_nonneg hR hB
  unfold cCa
  have : 0 ≤ 2 * cCg R B / m := by positivity
  have : 0 ≤ 2 * cCs R B * B / m ^ 2 := by positivity
  linarith

theorem cθ_ge {δ R B m : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) (hB : 0 ≤ B) (hm : 0 < m) :
    1 + R ^ 3 * cCa R B m ^ 2 ≤ cθ δ R B m ∧ R ^ 2 * (4 * R / m) / δ ^ 2 ≤ cθ δ R B m ∧
    R ^ 2 * (4 * R / m) + 2 * cCs R B / m ^ 2 ≤ cθ δ R B m := by
  have h1 : 0 ≤ R ^ 3 * cCa R B m ^ 2 := by have := cCa_nonneg hR hB hm; positivity
  have h2 : 0 ≤ R ^ 2 * (4 * R / m) / δ ^ 2 := by positivity
  have h3 : 0 ≤ R ^ 2 * (4 * R / m) := by positivity
  have h4 : 0 ≤ 2 * cCs R B / m ^ 2 := by have := cCs_nonneg hR hB; positivity
  unfold cθ; refine ⟨by linarith, by linarith, by linarith⟩

set_option maxHeartbeats 2000000 in
theorem lemC_main {G₀ G₁ G₂ : Matrix (Fin n) (Fin n) ℝ} (hG₀ : G₀.PosDef) (hG₁ : G₁.PosDef)
    (hG₂ : G₂.PosDef) {δ A κ Γ K R B m η d f : ℝ} {ω γ e₁ e₂ : Fin n → ℝ}
    {Q : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hδ : 0 < δ) (hκ : 0 < κ) (hK : 0 ≤ K)
    (hR1 : 1 ≤ R) (hnR : (n : ℝ) ≤ R) (hG₀R : ∀ i j, |G₀ i j| ≤ R)
    (hGiR : ∀ i j, |G₀⁻¹ i j| ≤ R) (hl : ∀ v : Fin n → ℝ, ‖v‖ ^ 2 ≤ R * qd G₀ v)
    (hB : B = 2 * R ^ 2) (hm : m = δ ^ 2 / 4) (hAR : A ≤ R) (hΓR : Γ ≤ R)
    (hω : qd G₀ ω = 1) (hγκ : κ ≤ qd G₀ γ) (hγΓ : qd G₀ γ ≤ Γ) (hf : δ ≤ f) (hfA : f ≤ A)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hηδ : η ≤ δ / 2) (hηCs : η * cCs R B ≤ m / 2)
    (hηR : R ^ 3 * η ≤ 1 / 2) (hηθ : η * cθ δ R B m ≤ thA δ A κ Γ)
    (hηB : η * cBs R B m ≤ δ * muA δ A κ Γ / 2) (hlm : -η ≤ bf G₀ ω γ)
    (h1d : ∀ i j, |G₁ i j - G₀ i j| ≤ η) (h1i : ∀ i j, |G₁⁻¹ i j - G₀⁻¹ i j| ≤ η)
    (h2d : ∀ i j, |G₂ i j - G₀ i j| ≤ η) (h2i : ∀ i j, |G₂⁻¹ i j - G₀⁻¹ i j| ≤ η)
    (he₁ : ‖e₁‖ ≤ η) (he₂ : ‖e₂‖ ≤ η) (hd : 0 < d) (hdK : d * K * cBs R B m ≤ δ * muA δ A κ Γ / 4)
    (hQ : ∀ u v, f / d * pq G₀ ω (u - v) - (K + η / d) * (‖u‖ ^ 2 + ‖v‖ ^ 2) ≤ Q u v) :
    MTB G₁ G₂ (G₀ *ᵥ (f • ω) + e₁) (G₀ *ᵥ (-(f • ω + γ)) + e₂) Q := by
  have hR0 : (0 : ℝ) ≤ R := by linarith
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hm0 : 0 < m := by rw [hm]; positivity
  have hf0 : 0 < f := lt_of_lt_of_le hδ hf
  have hS₀ : G₀ᵀ = G₀ := transpose_eq_of_posDef hG₀
  have hP₀ := qd_nonneg_of_posDef hG₀
  have hωn : ‖ω‖ ≤ R :=
    norm_le_of_sq_le (norm_nonneg _) hR1 (by have := hl ω; rw [hω] at this; linarith)
  have hγn : ‖γ‖ ≤ R := by
    have h1 := hl γ
    have h2 : ‖γ‖ ^ 2 ≤ R ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hR0 two_ne_zero).mp h2
  have hX1 : ‖f • ω‖ ≤ B := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hf0, hB]
    have : f * ‖ω‖ ≤ R * R := mul_le_mul (le_trans hfA hAR) hωn (norm_nonneg _) hR0
    nlinarith
  have hX2 : ‖-(f • ω + γ)‖ ≤ B := by
    rw [norm_neg]
    have h1 := norm_add_le (f • ω) γ
    have h2 : ‖f • ω‖ ≤ R * R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hf0]
      exact mul_le_mul (le_trans hfA hAR) hωn (norm_nonneg _) hR0
    rw [hB]; nlinarith
  have hq1 : qd G₀ (f • ω) = f ^ 2 := by rw [qd_smul, hω, mul_one]
  have hm1 : m ≤ qd G₀ (f • ω) := by
    rw [hq1, hm]; nlinarith
  set lam := bf G₀ ω γ with hlam
  have hs : qd G₀ (f • ω + γ) = (f + lam) ^ 2 + pq G₀ ω γ := by
    rw [qd_add G₀ hS₀, qd_smul, hω, bf_smul_left]; unfold pq pb; unfold qd; ring
  have hπ0 := pq_nonneg G₀ hS₀ hP₀ hω γ
  have hq2 : qd G₀ (-(f • ω + γ)) = qd G₀ (f • ω + γ) := qd_neg _ _
  have hm2 : m ≤ qd G₀ (-(f • ω + γ)) := by
    rw [hq2, hs, hm]
    have : δ / 2 ≤ f + lam := by linarith
    nlinarith
  set s := qd G₀ (f • ω + γ) with hs_def
  have hs0 : 0 < s := by rw [← hq2]; linarith
  -- the two sides
  obtain ⟨hσ₁, ha₁⟩ := side_a hG₀ hR1 hnR hG₀R hGiR hX1 hη0 hη1 he₁ h1i hm0 hm1 hηCs
  obtain ⟨hσ₂, ha₂⟩ := side_a hG₀ hR1 hnR hG₀R hGiR hX2 hη0 hη1 he₂ h2i hm0 hm2 hηCs
  set r₁ := G₀ *ᵥ (f • ω) + e₁
  set r₂ := G₀ *ᵥ (-(f • ω + γ)) + e₂
  set σ₁ := r₁ ⬝ᵥ (G₁⁻¹ *ᵥ r₁)
  set σ₂ := r₂ ⬝ᵥ (G₂⁻¹ *ᵥ r₂)
  have hσ₁0 : 0 < σ₁ := by linarith
  have hσ₂0 : 0 < σ₂ := by linarith
  have hnz : ∀ r : Fin n → ℝ, ∀ M : Matrix (Fin n) (Fin n) ℝ, 0 < r ⬝ᵥ (M *ᵥ r) → ∃ i, r i ≠ 0 := by
    intro r M h
    by_contra hc; push Not at hc
    have : r = 0 := funext hc
    rw [this] at h; simp at h
  refine ⟨hnz r₁ G₁⁻¹ hσ₁0, hnz r₂ G₂⁻¹ hσ₂0, fun v₁ v₂ hc1 hc2 hn1 hn2 => ?_⟩
  -- translate the constraints
  rw [bf_aV hG₁] at hc1; rw [bf_aV hG₂] at hc2
  have hv1o : r₁ ⬝ᵥ v₁ = 0 := by
    rcases mul_eq_zero.mp hc1 with h | h
    · exact absurd h (inv_ne_zero hσ₁0.ne')
    · exact h
  have hv2o : r₂ ⬝ᵥ v₂ = 0 := by
    rcases mul_eq_zero.mp hc2 with h | h
    · exact absurd h (inv_ne_zero hσ₂0.ne')
    · exact h
  rw [qd_aV hG₁ _ hσ₁0.ne'] at hn1; rw [qd_aV hG₂ _ hσ₂0.ne'] at hn2
  obtain ⟨hv1n, hv1ω, hv1q⟩ := side_v hG₀ hR1 hnR hG₀R hGiR hX1 hl hη0 hη1 he₁ h1i h1d hm0 hm1
    hηCs hηR hv1o hn1
  obtain ⟨hv2n, -, hv2q⟩ := side_v hG₀ hR1 hnR hG₀R hGiR hX2 hl hη0 hη1 he₂ h2i h2d hm0 hm2
    hηCs hηR hv2o hn2
  -- the defects for Lemma A
  obtain ⟨c1, c2, c3⟩ := cθ_ge hδ hR0 hB0 hm0
  set θ := η * cθ δ R B m
  have hηη : η ^ 2 ≤ η := by nlinarith
  have hqR : ∀ u : Fin n → ℝ, qd G₀ u ≤ R ^ 3 * ‖u‖ ^ 2 := fun u => by
    have := qd_le hR0 hG₀R u
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc qd G₀ u ≤ n * (n * R) * ‖u‖ ^ 2 := this
      _ ≤ R * (R * R) * ‖u‖ ^ 2 := by gcongr
      _ = R ^ 3 * ‖u‖ ^ 2 := by ring
  have hCa0 := cCa_nonneg hR0 hB0 hm0
  have hdef : ∀ u : Fin n → ℝ, ‖u‖ ≤ η * cCa R B m → qd G₀ u ≤ θ := fun u hu => by
    have h1 : ‖u‖ ^ 2 ≤ (η * cCa R B m) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
    have h2 : (η * cCa R B m) ^ 2 ≤ η * cCa R B m ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right hηη (sq_nonneg _)
    have h3 : R ^ 3 * (η * cCa R B m ^ 2) ≤ θ := by
      have : R ^ 3 * (η * cCa R B m ^ 2) = η * (R ^ 3 * cCa R B m ^ 2) := by ring
      rw [this]; simp only [θ]; apply mul_le_mul_of_nonneg_left _ hη0; linarith
    have := hqR u
    have : R ^ 3 * ‖u‖ ^ 2 ≤ R ^ 3 * (η * cCa R B m ^ 2) :=
      mul_le_mul_of_nonneg_left (le_trans h1 h2) (by positivity)
    linarith
  have hA1 : qd G₀ (aV G₁ r₁ - f⁻¹ • ω) ≤ θ := by
    apply hdef
    have e : (qd G₀ (f • ω))⁻¹ • (f • ω) = f⁻¹ • ω := by
      rw [hq1, smul_smul]; congr 1; field_simp
    rw [aV_eq hG₁, ← e]; exact ha₁
  have hA2 : qd G₀ (aV G₂ r₂ + s⁻¹ • (f • ω + γ)) ≤ θ := by
    apply hdef
    have e : aV G₂ r₂ + s⁻¹ • (f • ω + γ) =
        σ₂⁻¹ • (G₂⁻¹ *ᵥ r₂) - (qd G₀ (-(f • ω + γ)))⁻¹ • (-(f • ω + γ)) := by
      rw [aV_eq hG₂, hq2, smul_neg, sub_neg_eq_add]
    rw [e]; exact ha₂
  have hV1 : bf G₀ ω v₁ ^ 2 ≤ θ := by
    rw [bf_smul_left] at hv1ω
    have h1 : f ^ 2 * bf G₀ ω v₁ ^ 2 ≤ R ^ 2 * η * (4 * R / m) := by
      have : (R * η) ^ 2 * (4 * R / m) ≤ R ^ 2 * η * (4 * R / m) := by
        rw [mul_pow]; gcongr
      nlinarith
    have h2 : δ ^ 2 * bf G₀ ω v₁ ^ 2 ≤ f ^ 2 * bf G₀ ω v₁ ^ 2 := by
      gcongr
    have h3 : bf G₀ ω v₁ ^ 2 ≤ η * (R ^ 2 * (4 * R / m) / δ ^ 2) := by
      rw [show η * (R ^ 2 * (4 * R / m) / δ ^ 2) = R ^ 2 * η * (4 * R / m) / δ ^ 2 by ring,
        le_div_iff₀ (by positivity)]
      linarith
    calc _ ≤ η * (R ^ 2 * (4 * R / m) / δ ^ 2) := h3
      _ ≤ θ := mul_le_mul_of_nonneg_left c2 hη0
  have hqv : R ^ 2 * η * (4 * R / m) + 2 * (η * cCs R B) / m ^ 2 ≤ θ := by
    have : R ^ 2 * η * (4 * R / m) + 2 * (η * cCs R B) / m ^ 2 =
        η * (R ^ 2 * (4 * R / m) + 2 * cCs R B / m ^ 2) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left c3 hη0
  rw [hq1] at hv1q; rw [hq2] at hv2q
  have hV1l : 1 / f ^ 2 - θ ≤ qd G₀ v₁ := by
    have := (abs_le.mp hv1q).1; rw [one_div]; linarith
  have hV1u : qd G₀ v₁ ≤ 1 / f ^ 2 + θ := by
    have := (abs_le.mp hv1q).2; rw [one_div]; linarith
  have hV2 : qd G₀ v₂ ≤ s⁻¹ + θ := by
    have := (abs_le.mp hv2q).2; linarith
  have hc1 : 1 ≤ cθ δ R B m := by
    have : 0 ≤ R ^ 3 * cCa R B m ^ 2 := by positivity
    linarith
  have hηθ' : η ≤ θ := by
    calc η = η * 1 := (mul_one η).symm
      _ ≤ θ := mul_le_mul_of_nonneg_left hc1 hη0
  have hθ0 : 0 ≤ θ := le_trans hη0 hηθ'
  have hlmθ : -θ ≤ lam := by linarith
  have hμ := lemA G₀ hS₀ hP₀ hω hδ hf hfA hκ hγκ hγΓ hlmθ hθ0 hηθ hA1 hA2 hV1 hV1l hV1u hV2
  -- norms
  have hna : ∀ (X₀ a : Fin n → ℝ), ‖X₀‖ ≤ B → m ≤ qd G₀ X₀ →
      ‖a - (qd G₀ X₀)⁻¹ • X₀‖ ≤ η * cCa R B m → ‖a‖ ^ 2 ≤ (B / m + cCa R B m) ^ 2 := by
    intro X₀ a hX hmX ha
    have hq0 : 0 < qd G₀ X₀ := by linarith
    have hq0' : 0 ≤ qd G₀ X₀ := hq0.le
    have h1 : ‖(qd G₀ X₀)⁻¹ • X₀‖ ≤ B / m := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith)), inv_mul_eq_div]
      calc ‖X₀‖ / qd G₀ X₀ ≤ B / qd G₀ X₀ := by gcongr
        _ ≤ B / m := by gcongr
    have h2 : ‖a‖ ≤ B / m + cCa R B m := by
      have := norm_le_insert' a ((qd G₀ X₀)⁻¹ • X₀)
      have : η * cCa R B m ≤ cCa R B m := by nlinarith
      calc ‖a‖ = ‖(a - (qd G₀ X₀)⁻¹ • X₀) + (qd G₀ X₀)⁻¹ • X₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖a - (qd G₀ X₀)⁻¹ • X₀‖ + ‖(qd G₀ X₀)⁻¹ • X₀‖ := norm_add_le _ _
        _ ≤ B / m + cCa R B m := by linarith
    exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  have hna1 : ‖aV G₁ r₁‖ ^ 2 ≤ (B / m + cCa R B m) ^ 2 := by
    rw [aV_eq hG₁]; exact hna _ _ hX1 hm1 ha₁
  have hna2 : ‖-aV G₂ r₂‖ ^ 2 ≤ (B / m + cCa R B m) ^ 2 := by
    rw [norm_neg, aV_eq hG₂]; exact hna _ _ hX2 hm2 ha₂
  have hsum : ‖aV G₁ r₁‖ ^ 2 + ‖-aV G₂ r₂‖ ^ 2 + (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2) ≤ cBs R B m := by
    unfold cBs
    have : 8 * R / m = 4 * R / m + 4 * R / m := by ring
    linarith
  -- assemble
  have hQ1 := hQ (aV G₁ r₁) (-aV G₂ r₂)
  have hQ2 := hQ v₁ v₂
  rw [sub_neg_eq_add] at hQ1
  have hμ0 : 0 < muA δ A κ Γ := muA_pos hδ (le_trans hf hfA) hκ (le_trans hγκ hγΓ)
  have hPs := pq_nonneg G₀ hS₀ hP₀ hω
  have key : f / d * (pq G₀ ω (aV G₁ r₁ + aV G₂ r₂) + pq G₀ ω (v₁ - v₂)) -
      (K + η / d) * cBs R B m ≤ Q (aV G₁ r₁) (-aV G₂ r₂) + Q v₁ v₂ := by
    have hKd : 0 ≤ K + η / d := by positivity
    have := mul_le_mul_of_nonneg_left hsum hKd
    nlinarith
  have hfin : 0 < f / d * (pq G₀ ω (aV G₁ r₁ + aV G₂ r₂) + pq G₀ ω (v₁ - v₂)) -
      (K + η / d) * cBs R B m := by
    have h1 : δ / d * muA δ A κ Γ ≤
        f / d * (pq G₀ ω (aV G₁ r₁ + aV G₂ r₂) + pq G₀ ω (v₁ - v₂)) := by
      apply mul_le_mul (by gcongr) hμ hμ0.le (by positivity)
    have h2 : (K + η / d) * cBs R B m = (d * K * cBs R B m + η * cBs R B m) / d := by
      field_simp
    have h3 : δ / d * muA δ A κ Γ = δ * muA δ A κ Γ / d := by ring
    rw [h2] at *; rw [h3] at h1
    have h4 : (d * K * cBs R B m + η * cBs R B m) / d < δ * muA δ A κ Γ / d := by
      apply div_lt_div_of_pos_right _ hd
      have : 0 < δ * muA δ A κ Γ := mul_pos hδ hμ0
      linarith
    linarith
  linarith

set_option maxHeartbeats 4000000 in
/-- The perturbative mixed test (Lemma C).  Near a configuration with `q₀(ω) = 1`, `f ∈ [δ, A]`,
`q₀(γ) ∈ [κ, Γ]` and `⟨ω, γ⟩ ≥ -η`, the covectors `rx = G₀(fω) + e₁`, `ry = -G₀(fω + γ) + e₂`, metrics
`G₁, G₂` entrywise `η`-close to `G₀` (with inverses), and a form `Q` dominating
`(f/d) P(u - v) - (K + η/d)(‖u‖² + ‖v‖²)`, the mixed test holds once `η ≤ η₀` and `d ≤ d₀`. -/
theorem lemC {G₀ : Matrix (Fin n) (Fin n) ℝ} (hG₀ : G₀.PosDef) {δ A κ Γ K : ℝ} (hδ : 0 < δ)
    (hδA : δ ≤ A) (hκ : 0 < κ) (hκΓ : κ ≤ Γ) (hK : 0 ≤ K) :
    ∃ η₀ > 0, ∃ d₀ > 0, ∀ (G₁ G₂ : Matrix (Fin n) (Fin n) ℝ) (ω γ e₁ e₂ : Fin n → ℝ) (f d η : ℝ)
      (Q : (Fin n → ℝ) → (Fin n → ℝ) → ℝ),
      G₁.PosDef → G₂.PosDef → qd G₀ ω = 1 → κ ≤ qd G₀ γ → qd G₀ γ ≤ Γ → δ ≤ f → f ≤ A →
      0 ≤ η → η ≤ η₀ → -η ≤ bf G₀ ω γ →
      (∀ i j, |G₁ i j - G₀ i j| ≤ η) → (∀ i j, |G₁⁻¹ i j - G₀⁻¹ i j| ≤ η) →
      (∀ i j, |G₂ i j - G₀ i j| ≤ η) → (∀ i j, |G₂⁻¹ i j - G₀⁻¹ i j| ≤ η) →
      ‖e₁‖ ≤ η → ‖e₂‖ ≤ η → 0 < d → d ≤ d₀ →
      (∀ u v, f / d * pq G₀ ω (u - v) - (K + η / d) * (‖u‖ ^ 2 + ‖v‖ ^ 2) ≤ Q u v) →
      MTB G₁ G₂ (G₀ *ᵥ (f • ω) + e₁) (G₀ *ᵥ (-(f • ω + γ)) + e₂) Q := by
  obtain ⟨R₀, hR₀, hl₀⟩ := posdef_lower hG₀
  have hP₀ := qd_nonneg_of_posDef hG₀
  have hA0 : 0 < A := lt_of_lt_of_le hδ hδA
  have hΓ0 : 0 < Γ := lt_of_lt_of_le hκ hκΓ
  set R := 1 + (n : ℝ) + R₀ + (∑ k, ∑ l, |G₀ k l|) + (∑ k, ∑ l, |G₀⁻¹ k l|) + A + Γ with hR
  have hs1 := sum_abs_nonneg G₀
  have hs2 := sum_abs_nonneg G₀⁻¹
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  have hnR : (n : ℝ) ≤ R := by linarith
  have hG₀R : ∀ i j, |G₀ i j| ≤ R := fun i j => by have := entry_le_sum G₀ i j; linarith
  have hGiR : ∀ i j, |G₀⁻¹ i j| ≤ R := fun i j => by have := entry_le_sum G₀⁻¹ i j; linarith
  have hl : ∀ v : Fin n → ℝ, ‖v‖ ^ 2 ≤ R * qd G₀ v := fun v => by
    have := hl₀ v; have := hP₀ v
    have : R₀ * qd G₀ v ≤ R * qd G₀ v := mul_le_mul_of_nonneg_right (by linarith) (hP₀ v)
    linarith
  have hAR : A ≤ R := by linarith
  have hΓR : Γ ≤ R := by linarith
  set B := 2 * R ^ 2 with hB
  set m := δ ^ 2 / 4 with hm
  have hB0 : 0 ≤ B := by positivity
  have hm0 : 0 < m := by positivity
  have hCs := cCs_nonneg hR0.le hB0
  have hCa := cCa_nonneg hR0.le hB0 hm0
  obtain ⟨c1, -, -⟩ := cθ_ge hδ hR0.le hB0 hm0
  have hcθ : 0 < cθ δ R B m := by
    have : 0 ≤ R ^ 3 * cCa R B m ^ 2 := by positivity
    linarith
  have hBs : 0 < cBs R B m := by
    unfold cBs; have : 0 < 8 * R / m := by positivity
    have := sq_nonneg (B / m + cCa R B m); linarith
  have hμ := muA_pos hδ hδA hκ hκΓ
  have hth := thA_pos hδ hδA hκ hκΓ
  set η₀ := min (min 1 (δ / 2)) (min (m / (2 * (cCs R B + 1))) (min (1 / (2 * R ^ 3))
    (min (thA δ A κ Γ / cθ δ R B m) (δ * muA δ A κ Γ / (2 * cBs R B m))))) with hη₀
  have hη₀ : 0 < η₀ := by
    have : 0 < m / (2 * (cCs R B + 1)) := by positivity
    have : 0 < 1 / (2 * R ^ 3) := by positivity
    have : 0 < thA δ A κ Γ / cθ δ R B m := by positivity
    have : 0 < δ * muA δ A κ Γ / (2 * cBs R B m) := by positivity
    simp only [η₀, lt_min_iff]; refine ⟨⟨one_pos, by positivity⟩, ?_, ?_, ?_, ?_⟩ <;> assumption
  set d₀ := δ * muA δ A κ Γ / (4 * (K + 1) * cBs R B m) with hd₀
  have hd₀0 : 0 < d₀ := by positivity
  refine ⟨η₀, hη₀, d₀, hd₀0, ?_⟩
  intro G₁ G₂ ω γ e₁ e₂ f d η Q hG₁ hG₂ hω hγκ hγΓ hf hfA hη0 hηη₀ hlm h1d h1i h2d h2i he₁ he₂
    hd hdd₀ hQ
  have e1 : η ≤ 1 := le_trans hηη₀ (le_trans (min_le_left _ _) (min_le_left _ _))
  have e2 : η ≤ δ / 2 := le_trans hηη₀ (le_trans (min_le_left _ _) (min_le_right _ _))
  have e3 : η ≤ m / (2 * (cCs R B + 1)) :=
    le_trans hηη₀ (le_trans (min_le_right _ _) (min_le_left _ _))
  have e4 : η ≤ 1 / (2 * R ^ 3) := le_trans hηη₀
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have e5 : η ≤ thA δ A κ Γ / cθ δ R B m := le_trans hηη₀ (le_trans (min_le_right _ _)
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
  have e6 : η ≤ δ * muA δ A κ Γ / (2 * cBs R B m) := le_trans hηη₀ (le_trans (min_le_right _ _)
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
  have hηCs : η * cCs R B ≤ m / 2 := by
    have h := (le_div_iff₀ (by positivity)).mp e3
    nlinarith
  have hηR : R ^ 3 * η ≤ 1 / 2 := by
    have h := (le_div_iff₀ (by positivity)).mp e4
    linarith
  have hηθ : η * cθ δ R B m ≤ thA δ A κ Γ := (le_div_iff₀ hcθ).mp e5
  have hηB : η * cBs R B m ≤ δ * muA δ A κ Γ / 2 := by
    have h := (le_div_iff₀ (by positivity)).mp e6
    linarith
  have hdK : d * K * cBs R B m ≤ δ * muA δ A κ Γ / 4 := by
    have h1 : d * K * cBs R B m ≤ d₀ * K * cBs R B m := by gcongr
    have h2 : d₀ * K * cBs R B m = δ * muA δ A κ Γ / 4 * (K / (K + 1)) := by
      simp only [d₀]; field_simp
    have h3 : K / (K + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h4 : 0 < δ * muA δ A κ Γ / 4 := by positivity
    nlinarith
  exact lemC_main hG₀ hG₁ hG₂ hδ hκ hK hR1 hnR hG₀R hGiR hl hB hm hAR hΓR hω hγκ hγΓ hf hfA
    hη0 e1 e2 hηCs hηR hηθ hηB hlm h1d h1i h2d h2i he₁ he₂ hd hdK hQ

end LocalCalderon.Thm21.Geom.C8.MT
