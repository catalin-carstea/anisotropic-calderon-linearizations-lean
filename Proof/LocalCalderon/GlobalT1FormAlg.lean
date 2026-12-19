module

public import Mathlib

/-! # B4, pure algebra: the divergence identity for the variation

Real finite-dimensional algebra behind
`√g (var + ⟨D(Xu), dv⟩ + ⟨D(Xv), du⟩) = ∂ₐ(√g ⟨du, dv⟩ Vᵃ)`. -/

@[expose] public section
noncomputable section
set_option linter.unusedVariables false
namespace LocalCalderon.Global.T1Form
open Finset

variable {n : ℕ}

section Collapse
variable (G Gi : Matrix (Fin n) (Fin n) ℝ)

theorem col_right (hGs : ∀ i j, G i j = G j i) (hGis : ∀ i j, Gi i j = Gi j i)
    (hGi : ∀ i j, ∑ k, Gi i k * G k j = if i = j then 1 else 0) (i j : Fin n) :
    ∑ k, G i k * Gi k j = if i = j then 1 else 0 := by
  rw [show (∑ k, G i k * Gi k j) = ∑ k, Gi j k * G k i from
    sum_congr rfl fun k _ => by rw [hGs i k, hGis k j]; ring, hGi j i]
  simp [eq_comm]

theorem sum_delta_left (f : Fin n → ℝ) (a : Fin n) : ∑ i, (if i = a then (1:ℝ) else 0) * f i = f a := by
  simp [ite_mul]

theorem sum_delta_right (f : Fin n → ℝ) (a : Fin n) : ∑ i, (if a = i then (1:ℝ) else 0) * f i = f a := by
  simp [ite_mul]

end Collapse

section DPart
variable (G Gi : Matrix (Fin n) (Fin n) ℝ) (hGs : ∀ i j, G i j = G j i)
  (hGis : ∀ i j, Gi i j = Gi j i) (hGi : ∀ i j, ∑ k, Gi i k * G k j = if i = j then 1 else 0)
include hGs hGis hGi

theorem sum_gram (i a : Fin n) : ∑ j, Gi i j * G a j = if i = a then 1 else 0 := by
  rw [← hGi i a]
  exact sum_congr rfl fun j _ => by rw [hGs a j]

theorem sum_gram' (i a : Fin n) : ∑ j, Gi j i * G a j = if i = a then 1 else 0 := by
  rw [← sum_gram G Gi hGs hGis hGi i a]
  exact sum_congr rfl fun j _ => by rw [hGis j i]

/-- `Σ_j Gi_ij (Σ_a G_aj D_ia) = Σ_a D_aa`. -/
theorem trD1 (D : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, Gi i j * ∑ a, G a j * D i a = ∑ a, D a a := by
  have h : ∀ i, ∑ j, Gi i j * ∑ a, G a j * D i a = D i i := fun i => by
    calc ∑ j, Gi i j * ∑ a, G a j * D i a
        = ∑ a, (∑ j, Gi i j * G a j) * D i a := by
          simp_rw [mul_sum, sum_mul]
          rw [sum_comm]
          exact sum_congr rfl fun a _ => sum_congr rfl fun j _ => by ring
      _ = D i i := by
          simp_rw [sum_gram G Gi hGs hGis hGi i, ite_mul, one_mul, zero_mul]
          simp
  exact sum_congr rfl fun i _ => h i

theorem trD2 (D : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, Gi i j * ∑ a, G i a * D j a = ∑ a, D a a := by
  have h : ∀ j, ∑ i, Gi i j * ∑ a, G i a * D j a = D j j := fun j => by
    calc ∑ i, Gi i j * ∑ a, G i a * D j a
        = ∑ a, (∑ i, Gi j i * G a i) * D j a := by
          simp_rw [mul_sum, sum_mul]
          rw [sum_comm]
          exact sum_congr rfl fun a _ => sum_congr rfl fun i _ => by
            rw [hGis i j, hGs a i]; ring
      _ = D j j := by
          simp_rw [sum_gram G Gi hGs hGis hGi j, ite_mul, one_mul, zero_mul]
          simp
  rw [sum_comm]
  exact sum_congr rfl fun j _ => h j

/-- Row sums of `Gi` against a vector. -/
theorem sum_gram_vec (v : Fin n → ℝ) (a : Fin n) :
    ∑ l, (∑ j, G a j * Gi j l) * v l = v a := by
  have := col_right G Gi hGs hGis hGi
  simp_rw [this]
  simp

theorem partD (D : Fin n → Fin n → ℝ) (u v z w : Fin n → ℝ)
    (hz : ∀ i, z i = ∑ k, Gi i k * u k) (hw : ∀ i, w i = ∑ k, Gi i k * v k) :
    (1 / 2 * ∑ i, ∑ j, Gi i j * ∑ a, (G a j * D i a + G i a * D j a)) *
        (∑ i, ∑ j, Gi i j * u i * v j) -
      ∑ i, ∑ j, z i * w j * ∑ a, (G a j * D i a + G i a * D j a) +
      ∑ i, ∑ j, Gi i j * (∑ a, D i a * u a) * v j +
      ∑ i, ∑ j, Gi i j * u i * ∑ a, D j a * v a =
    (∑ a, D a a) * ∑ i, ∑ j, Gi i j * u i * v j := by
  have hu : ∀ a, u a = ∑ j, G a j * z j := fun a => by
    simp_rw [hz, mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp_rw [← sum_mul]
    have := col_right G Gi hGs hGis hGi
    simp_rw [this]
    simp
  have hv : ∀ a, v a = ∑ j, G a j * w j := fun a => by
    simp_rw [hw, mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp_rw [← sum_mul]
    have := col_right G Gi hGs hGis hGi
    simp_rw [this]
    simp
  have hsplit : ∀ i j, (∑ a, (G a j * D i a + G i a * D j a)) =
      ∑ a, G a j * D i a + ∑ a, G i a * D j a := fun i j => sum_add_distrib
  simp_rw [hsplit, mul_add, sum_add_distrib]
  rw [trD1 G Gi hGs hGis hGi, trD2 G Gi hGs hGis hGi]
  have c1 : ∑ i, ∑ j, z i * w j * ∑ a, G a j * D i a = ∑ i, ∑ a, z i * D i a * v a := by
    refine sum_congr rfl fun i _ => ?_
    simp_rw [hv, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun j _ => by ring
  have c2 : ∑ i, ∑ j, z i * w j * ∑ a, G i a * D j a = ∑ j, ∑ a, u a * D j a * w j := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [hu a, sum_mul, sum_mul]
    exact sum_congr rfl fun i _ => by rw [hGs a i]; ring
  have c3 : ∑ i, ∑ j, Gi i j * (∑ a, D i a * u a) * v j =
      ∑ i, ∑ a, u a * D i a * w i := by
    refine sum_congr rfl fun i _ => ?_
    calc ∑ j, Gi i j * (∑ a, D i a * u a) * v j
        = (∑ a, D i a * u a) * ∑ j, Gi i j * v j := by
          rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
      _ = _ := by
          rw [← hw i, sum_mul]
          exact sum_congr rfl fun a _ => by ring
  have c4 : ∑ i, ∑ j, Gi i j * u i * ∑ a, D j a * v a =
      ∑ i, ∑ a, z i * D i a * v a := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    calc ∑ i, Gi i j * u i * ∑ a, D j a * v a
        = (∑ i, Gi j i * u i) * ∑ a, D j a * v a := by
          rw [sum_mul]; exact sum_congr rfl fun i _ => by rw [hGis i j]
      _ = _ := by
          rw [← hz j, mul_sum]
          exact sum_congr rfl fun a _ => by ring
  rw [c1, c2, c3, c4]
  ring

end DPart

section MatPart
open Matrix

theorem sum_form (M : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    ∑ i, ∑ j, M i j * u i * v j = u ⬝ᵥ (M *ᵥ v) := by
  simp only [dotProduct, mulVec, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem partV (Gi dGa : Matrix (Fin n) (Fin n) ℝ) (hGis : ∀ i j, Gi i j = Gi j i) (u v z w : Fin n → ℝ)
    (hz : ∀ i, z i = ∑ k, Gi i k * u k) (hw : ∀ i, w i = ∑ k, Gi i k * v k) :
    ∑ i, ∑ j, (∑ k, ∑ l, Gi i k * dGa k l * Gi l j) * u i * v j = ∑ k, ∑ l, z k * w l * dGa k l := by
  have e1 : ∀ i j, (∑ k, ∑ l, Gi i k * dGa k l * Gi l j) = (Gi * dGa * Gi) i j := by
    intro i j
    simp only [Matrix.mul_apply, sum_mul]
    rw [sum_comm]
  have e2 : z = Gi *ᵥ u := funext fun i => by rw [hz]; rfl
  have e3 : w = Gi *ᵥ v := funext fun i => by rw [hw]; rfl
  have hT : Giᵀ = Gi := by ext i j; exact (hGis j i)
  simp_rw [e1]
  rw [sum_form]
  have : ∀ k l, z k * w l * dGa k l = dGa k l * z k * w l := fun k l => by ring
  simp_rw [this]
  rw [sum_form, e2, e3]
  have sd : ∀ x y : Fin n → ℝ, (Gi *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Gi *ᵥ y) := by
    intro x y
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT]
  rw [sd, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

end MatPart

theorem sum3 (f : Fin n → Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, ∑ a, f i j a = ∑ a, ∑ i, ∑ j, f i j a := by
  calc ∑ i, ∑ j, ∑ a, f i j a = ∑ i, ∑ a, ∑ j, f i j a :=
        sum_congr rfl fun i _ => sum_comm
    _ = _ := sum_comm

section Assembly
variable (G Gi : Matrix (Fin n) (Fin n) ℝ) (hGs : ∀ i j, G i j = G j i)
  (hGis : ∀ i j, Gi i j = Gi j i) (hGi : ∀ i j, ∑ k, Gi i k * G k j = if i = j then 1 else 0)
include hGs hGis hGi

theorem alg_B4 (dG : Fin n → Matrix (Fin n) (Fin n) ℝ) (V : Fin n → ℝ)
    (D : Fin n → Fin n → ℝ) (u v z w : Fin n → ℝ) (Hu Hv : Fin n → Fin n → ℝ)
    (hHu : ∀ i a, Hu i a = Hu a i) (hHv : ∀ i a, Hv i a = Hv a i)
    (hz : ∀ i, z i = ∑ k, Gi i k * u k) (hw : ∀ i, w i = ∑ k, Gi i k * v k) (s : ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ)
    (hK : ∀ i j, K i j = ∑ a, (V a * dG a i j + G a j * D i a + G i a * D j a)) :
    s * ((1 / 2 * ∑ i, ∑ j, Gi i j * K i j) * (∑ i, ∑ j, Gi i j * u i * v j)
        - ∑ i, ∑ j, z i * w j * K i j
        + ∑ i, ∑ j, Gi i j * (∑ a, (D i a * u a + V a * Hu i a)) * v j
        + ∑ i, ∑ j, Gi i j * u i * ∑ a, (D j a * v a + V a * Hv j a)) =
      ∑ a, (((s / 2 * ∑ i, ∑ j, Gi i j * dG a i j) * (∑ i, ∑ j, Gi i j * u i * v j)
        + s * ∑ i, ∑ j, (-(∑ k, ∑ l, Gi i k * dG a k l * Gi l j)) * u i * v j
        + s * ∑ i, ∑ j, Gi i j * (Hu a i * v j + u i * Hv a j)) * V a
        + s * (∑ i, ∑ j, Gi i j * u i * v j) * D a a) := by
  set P := ∑ i, ∑ j, Gi i j * u i * v j with hP
  have hK' : ∀ i j, K i j = (∑ a, V a * dG a i j) +
      ∑ a, (G a j * D i a + G i a * D j a) := fun i j => by
    rw [hK, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => by ring
  have hGiK : ∑ i, ∑ j, Gi i j * K i j = (∑ i, ∑ j, Gi i j * ∑ a, V a * dG a i j) +
      ∑ i, ∑ j, Gi i j * ∑ a, (G a j * D i a + G i a * D j a) := by
    simp_rw [hK', mul_add, sum_add_distrib]
  have hzwK : ∑ i, ∑ j, z i * w j * K i j = (∑ i, ∑ j, z i * w j * ∑ a, V a * dG a i j) +
      ∑ i, ∑ j, z i * w j * ∑ a, (G a j * D i a + G i a * D j a) := by
    simp_rw [hK', mul_add, sum_add_distrib]
  have hXu : ∑ i, ∑ j, Gi i j * (∑ a, (D i a * u a + V a * Hu i a)) * v j =
      (∑ i, ∑ j, Gi i j * (∑ a, D i a * u a) * v j) +
        ∑ i, ∑ j, Gi i j * (∑ a, V a * Hu i a) * v j := by
    simp_rw [sum_add_distrib, mul_add, add_mul, sum_add_distrib]
  have hXv : ∑ i, ∑ j, Gi i j * u i * ∑ a, (D j a * v a + V a * Hv j a) =
      (∑ i, ∑ j, Gi i j * u i * ∑ a, D j a * v a) +
        ∑ i, ∑ j, Gi i j * u i * ∑ a, V a * Hv j a := by
    simp_rw [sum_add_distrib, mul_add, sum_add_distrib]
  have hDp := partD G Gi hGs hGis hGi D u v z w hz hw
  -- the `dG` part
  have hV1 : ∑ i, ∑ j, Gi i j * ∑ a, V a * dG a i j = ∑ a, V a * ∑ i, ∑ j, Gi i j * dG a i j := by
    simp_rw [mul_sum]
    rw [sum3]
    exact sum_congr rfl fun a _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hV2 : ∑ i, ∑ j, z i * w j * ∑ a, V a * dG a i j =
      ∑ a, V a * ∑ i, ∑ j, z i * w j * dG a i j := by
    simp_rw [mul_sum]
    rw [sum3]
    exact sum_congr rfl fun a _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hV3 : ∀ a, ∑ i, ∑ j, z i * w j * dG a i j =
      -(∑ i, ∑ j, (-(∑ k, ∑ l, Gi i k * dG a k l * Gi l j)) * u i * v j) := by
    intro a
    have := partV Gi (dG a) hGis u v z w hz hw
    simp only [neg_mul, sum_neg_distrib, neg_neg]
    rw [this]
  -- the Hessian part
  have hH1 : ∑ i, ∑ j, Gi i j * (∑ a, V a * Hu i a) * v j =
      ∑ a, V a * ∑ i, ∑ j, Gi i j * (Hu a i * v j) := by
    simp_rw [mul_sum, sum_mul]
    rw [sum3]
    exact sum_congr rfl fun a _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [hHu a i]; ring
  have hH2 : ∑ i, ∑ j, Gi i j * u i * ∑ a, V a * Hv j a =
      ∑ a, V a * ∑ i, ∑ j, Gi i j * (u i * Hv a j) := by
    simp_rw [mul_sum]
    rw [sum3]
    exact sum_congr rfl fun a _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [hHv a j]; ring
  have hsplitH : ∀ a, ∑ i, ∑ j, Gi i j * (Hu a i * v j + u i * Hv a j) =
      (∑ i, ∑ j, Gi i j * (Hu a i * v j)) + ∑ i, ∑ j, Gi i j * (u i * Hv a j) := fun a => by
    simp_rw [mul_add, sum_add_distrib]
  have hR : ∑ a, (((s / 2 * ∑ i, ∑ j, Gi i j * dG a i j) * P
        + s * ∑ i, ∑ j, (-(∑ k, ∑ l, Gi i k * dG a k l * Gi l j)) * u i * v j
        + s * ∑ i, ∑ j, Gi i j * (Hu a i * v j + u i * Hv a j)) * V a
        + s * P * D a a) =
      s * ((∑ a, (1 / 2 * (V a * ∑ i, ∑ j, Gi i j * dG a i j) * P))
        - (∑ a, V a * ∑ i, ∑ j, z i * w j * dG a i j)
        + (∑ a, D a a * P)
        + (∑ a, V a * ∑ i, ∑ j, Gi i j * (Hu a i * v j))
        + (∑ a, V a * ∑ i, ∑ j, Gi i j * (u i * Hv a j))) := by
    rw [show ∑ a, (((s / 2 * ∑ i, ∑ j, Gi i j * dG a i j) * P
        + s * ∑ i, ∑ j, (-(∑ k, ∑ l, Gi i k * dG a k l * Gi l j)) * u i * v j
        + s * ∑ i, ∑ j, Gi i j * (Hu a i * v j + u i * Hv a j)) * V a
        + s * P * D a a) =
      ∑ a, s * ((1 / 2 * (V a * ∑ i, ∑ j, Gi i j * dG a i j) * P)
        - (V a * ∑ i, ∑ j, z i * w j * dG a i j) + D a a * P
        + (V a * ∑ i, ∑ j, Gi i j * (Hu a i * v j))
        + (V a * ∑ i, ∑ j, Gi i j * (u i * Hv a j))) from
      sum_congr rfl fun a _ => by rw [hV3 a, hsplitH a]; ring]
    rw [← mul_sum]
    simp only [sum_add_distrib, sum_sub_distrib]
  have hA : (1 / 2 * ∑ a, V a * ∑ i, ∑ j, Gi i j * dG a i j) * P =
      ∑ a, (1 / 2 * (V a * ∑ i, ∑ j, Gi i j * dG a i j) * P) := by
    calc (1 / 2 * ∑ a, V a * ∑ i, ∑ j, Gi i j * dG a i j) * P
        = (∑ a, 1 / 2 * (V a * ∑ i, ∑ j, Gi i j * dG a i j)) * P := by rw [← mul_sum]
      _ = _ := sum_mul _ _ _
  have hSD : (∑ a, D a a) * P = ∑ a, D a a * P := sum_mul _ _ _
  rw [hR, hGiK, hzwK, hXu, hXv, hV1, hV2]
  linear_combination s * hDp + s * hH1 + s * hH2 + s * hA + s * hSD

end Assembly

end LocalCalderon.Global.T1Form
