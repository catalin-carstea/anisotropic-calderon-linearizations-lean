module

public import Proof.LocalCalderon.CollarF1IndexFrame
import Proof.LocalCalderon.CollarCurvCalc
import Proof.LocalCalderon.CollarD4IdxColl
import Proof.LocalCalderon.CollarD4Jets
import Mathlib

/-! Pointwise coercivity of the longitudinal and transverse index terms.
The transported vectors are used only at one point. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Energy

open LocalCalderon.Thm21
open scoped ContDiff BigOperators Matrix
variable {n : ℕ}

private theorem gIn_cauchy_sq {g : MetricField n} {x : E n}
    (hs : (g x).transpose = g x) (h : ∀ v, 0 ≤ gIn g x v v) (a b : E n) :
    (gIn g x a b) ^ 2 ≤ gIn g x a a * gIn g x b b := by
  let A := gIn g x a a
  let B := gIn g x a b
  let D := gIn g x b b
  change B ^ 2 ≤ A * D
  have hquad (t : ℝ) : 0 ≤ A + 2 * t * B + t ^ 2 * D := by
    have hh := h (a + t • b)
    simp only [D1.cc_gIn_add_left, D1.cc_gIn_add_right,
      D1.cc_gIn_smul_left, D1.cc_gIn_smul_right, D1.cc_gIn_symm g x hs b a] at hh
    change 0 ≤ A + t * B + t * (B + t * D) at hh
    nlinarith only [hh]
  have hD : 0 ≤ D := h b
  rcases hD.eq_or_lt with hz | hp
  · have hB : B = 0 := by
      by_contra hne
      have hh := hquad (-(A + 1) / (2 * B))
      have hprod : 2 * (-(A + 1) / (2 * B)) * B = -(A + 1) := by
        field_simp
      rw [hprod, ← hz, mul_zero, add_zero] at hh
      linarith
    simp [hB, ← hz]
  · have hh := hquad (-B / D)
    have h₁ : 2 * (-B / D) * B = - (2 * (B ^ 2 / D)) := by
      field_simp
    have h₂ : (-B / D) ^ 2 * D = B ^ 2 / D := by
      field_simp
    rw [h₁, h₂] at hh
    exact (div_le_iff₀ hp).mp (by linarith)

theorem perp_norm_eq {g : MetricField n} {x T a : E n}
    (hs : (g x).transpose = g x) (hT : gIn g x T T = 1) :
    gIn g x (perp g x T a) (perp g x T a) = gIn g x a a - (gIn g x a T) ^ 2 := by
  simp only [perp, D1.cc_gIn_sub_left, D1.cc_gIn_sub_right,
    D1.cc_gIn_smul_left, D1.cc_gIn_smul_right, D1.cc_gIn_symm g x hs T a, hT]
  ring

theorem perp_sub (g : MetricField n) (x T a b : E n) :
    perp g x T (a - b) = perp g x T a - perp g x T b := by
  simp only [perp, D1.cc_gIn_sub_left, sub_smul]
  abel

theorem norm_sub_le {g : MetricField n} {x a b : E n} (hs : (g x).transpose = g x)
    (h : ∀ v, 0 ≤ gIn g x v v) :
    gIn g x (a - b) (a - b) ≤ 2 * (gIn g x a a + gIn g x b b) := by
  have hh := h (a + b)
  simp only [D1.cc_gIn_add_left, D1.cc_gIn_add_right, D1.cc_gIn_sub_left, D1.cc_gIn_sub_right,
    D1.cc_gIn_symm g x hs b a] at hh ⊢
  linarith

theorem norm_difference_sq {g : MetricField n} {x a b : E n}
    (hs : (g x).transpose = g x) (h : ∀ v, 0 ≤ gIn g x v v) :
    (gIn g x a a - gIn g x b b) ^ 2 ≤
      2 * gIn g x (a - b) (a - b) * (gIn g x a a + gIn g x b b) := by
  have he : gIn g x (a - b) (a + b) = gIn g x a a - gIn g x b b := by
    simp only [D1.cc_gIn_sub_left, D1.cc_gIn_add_right, D1.cc_gIn_symm g x hs b a]
    ring
  have hh := gIn_cauchy_sq hs h (a - b) (a + b)
  rw [he] at hh
  have hsum : gIn g x (a + b) (a + b) ≤ 2 * (gIn g x a a + gIn g x b b) := by
    have hh' := h (a - b)
    simp only [D1.cc_gIn_add_left, D1.cc_gIn_add_right, D1.cc_gIn_sub_left, D1.cc_gIn_sub_right,
      D1.cc_gIn_symm g x hs b a] at hh' ⊢
    linarith
  calc
    _ ≤ _ := hh
    _ ≤ _ := by rw [mul_assoc, mul_left_comm (2 : ℝ)]; exact mul_le_mul_of_nonneg_left hsum (h _)

theorem index_frame_controls {g : MetricField n} {x T a b : E n}
    {c η₂ H : ℝ}
    (hs : (g x).transpose = g x) (hn : ∀ v, 0 ≤ gIn g x v v)
    (hT : gIn g x T T = 1) (hc : 0 < c) (hη₀ : 0 ≤ η₂) (hη₁ : η₂ ≤ 1)
    (hH : c * (gIn g x (perp g x T a - perp g x T b) (perp g x T a - perp g x T b) +
      η₂ * (gIn g x (perp g x T a) (perp g x T a) +
        gIn g x (perp g x T b) (perp g x T b))) ≤ H) :
    let S := (gIn g x a T - gIn g x b T) ^ 2 + H
    let P := gIn g x a a
    let Q := gIn g x b b
    0 ≤ H ∧
    η₂ * (P - (gIn g x a T) ^ 2) ≤ S / c ∧
    (P - Q) ^ 2 ≤ 2 * (S / min 1 c) * (P + Q) ∧
    η₂ * (P + Q) ≤ 3 * η₂ * P + 2 * (S / min 1 c) := by
  let s := gIn g x a T - gIn g x b T
  let S := s ^ 2 + H
  let P := gIn g x a a
  let Q := gIn g x b b
  let A := gIn g x (perp g x T a) (perp g x T a)
  let B := gIn g x (perp g x T b) (perp g x T b)
  let D := gIn g x (perp g x T a - perp g x T b) (perp g x T a - perp g x T b)
  let c' := min 1 c
  have hc' : 0 < c' := lt_min zero_lt_one hc
  have hD : 0 ≤ D := hn _
  have hA : 0 ≤ A := hn _
  have hB : 0 ≤ B := hn _
  change c * (D + η₂ * (A + B)) ≤ H at hH
  have hH₀ : 0 ≤ H := (mul_nonneg hc.le (add_nonneg hD (mul_nonneg hη₀ (add_nonneg hA hB)))).trans hH
  have hD₁ : c * D ≤ H :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hη₀ (add_nonneg hA hB))) hc.le).trans hH
  have hsD : gIn g x (a - b) (a - b) = D + s ^ 2 := by
    have he := perp_norm_eq (a := a - b) hs hT
    rw [perp_sub, D1.cc_gIn_sub_left g x a b T] at he
    change D = _ - s ^ 2 at he
    linarith only [he]
  have hDs : gIn g x (a - b) (a - b) ≤ S / c' := by
    apply (le_div_iff₀ hc').2
    rw [hsD, add_mul]
    have e₁ := (mul_le_mul_of_nonneg_left (min_le_right (1 : ℝ) c) hD).trans
      (show D * c ≤ H by rwa [mul_comm])
    have e₂ := mul_le_mul_of_nonneg_left (min_le_left (1 : ℝ) c) (sq_nonneg s)
    change D * c' ≤ H at e₁
    change s ^ 2 * c' ≤ s ^ 2 * 1 at e₂
    linarith only [e₁, e₂]
  have hP : 0 ≤ P := hn _
  have hQ : 0 ≤ Q := hn _
  have hQbound : Q ≤ 2 * (P + S / c') := by
    have h := norm_sub_le (a := a) (b := a - b) hs hn
    have hsub : a - (a - b) = b := by abel
    rw [hsub] at h
    exact h.trans (by linarith only [hDs])
  have hS : 0 ≤ S := add_nonneg (sq_nonneg s) hH₀
  change 0 ≤ H ∧ η₂ * (P - _) ≤ S / c ∧
    (P - Q) ^ 2 ≤ 2 * (S / c') * (P + Q) ∧ η₂ * (P + Q) ≤ 3 * η₂ * P + 2 * (S / c')
  refine ⟨hH₀, ?_, ?_, ?_⟩
  · rw [show P - (gIn g x a T) ^ 2 = A from (perp_norm_eq (a := a) hs hT).symm]
    apply (le_div_iff₀ hc).2
    have h₁ := mul_nonneg hc.le hD
    have h₂ := mul_nonneg (mul_nonneg hc.le hη₀) hB
    nlinarith only [hH, h₁, h₂, sq_nonneg s]
  · refine (norm_difference_sq hs hn).trans ?_
    have hh := mul_le_mul_of_nonneg_right hDs (add_nonneg hP hQ)
    nlinarith only [hh]
  · have h₁ := mul_le_mul_of_nonneg_left hQbound hη₀
    have h₂ := mul_le_mul_of_nonneg_right hη₁ (div_nonneg hS hc'.le)
    nlinarith only [h₁, h₂]

/-- Coercivity and control of the difference of squared endpoint gradients
by expressions in the original product coordinates. -/
theorem equal_metric_index_control (K : ℕ → ℝ) :
    ∃ c > (0 : ℝ), ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      ∀ C : Collar n, C.Bounded K → ∀ p ∈ C.Near m s,
      let h := C.h m s 0
      let ell := C.ell m s
      let Eₓ := WithLp.toLp 2 (dxGrad h ell p)
      let T := -WithLp.toLp 2 (dyGrad h ell p)
      let η₂ := ell p ^ 2 * C.r m s p.2 ^ 2 * C.β m s p.2
      η₂ ≤ 1 →
      ∀ U V, let P := gIn h p.1 U U
             let Q := gIn h p.2 V V
             let H := ell p * prodHess h h ell p U V
             let S := (gIn h p.1 U Eₓ - gIn h p.2 V T) ^ 2 + H
             0 ≤ H ∧ η₂ * (P - (gIn h p.1 U Eₓ) ^ 2) ≤ S / c ∧
             (P - Q) ^ 2 ≤ 2 * (S / min 1 c) * (P + Q) ∧
             η₂ * (P + Q) ≤ 3 * η₂ * P + 2 * (S / min 1 c) := by
  obtain ⟨c, hc, m₁, hF⟩ := index_parallel_frame (n := n) K
  refine ⟨c, hc, m₁ + 1, fun m hm s hs C hC p hp => ?_⟩
  dsimp only
  intro hη U V
  have hy : p.2 ∈ C.Ωc := by
    have hyY := hp.1
    rw [C.Y_def] at hyY
    exact hyY.1
  have hβ := D4Local.beta_pos_Y C (m := m) (by omega) hs hp.1
  have hη₀ : 0 ≤ C.ell m s p ^ 2 * C.r m s p.2 ^ 2 * C.β m s p.2 := by positivity
  obtain ⟨hT, H⟩ := hF m (by omega) s hs C hC p hp
  obtain ⟨a, ha, hat, hH⟩ := H U V
  have hf := index_frame_controls (Idx.h_symm C m hs.1 hy).self_of_nhds
    (Idx.h_nonneg C m hs.1 hy) hT hc hη₀ hη hH
  dsimp only at ha hat hf
  rw [ha, hat] at hf
  exact hf

end LocalCalderon.Thm21.Geom.Energy
