module

public import Proof.LocalCalderon.PropGermC4Bridge
public import Proof.LocalCalderon.CollarCurvCalc
import Proof.LocalCalderon.PropGermStrict
import Mathlib

/-! Conformal cancellation in the strict mixed Hessian test. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open LocalCalderon.Thm21 LocalCalderon.Thm21.PG D1
open scoped BigOperators
variable {n : ℕ}

theorem gInner_conformal (g : MetricField n) (φ : E n → ℝ) (x : E n)
    (v w : Fin n → ℝ) :
    gInner (ccConf g φ) x v w = Real.exp (-2 * φ x) * gInner g x v w := by
  simp only [PG.gInner_eq, ccConf, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem normalized_gradient_conformal {g : MetricField n} {x : E n}
    (hG : (g x).PosDef) (φ : E n → ℝ) (r : Fin n → ℝ) :
    aF (ccConf g φ) x r = aF g x r := by
  have hgr : grF (ccConf g φ) x r = Real.exp (2 * φ x) • grF g x r := by
    rw [grF_eq, cc_conf_inv g φ x hG.det_pos.ne', Matrix.smul_mulVec, grF_eq]
  have hExp : Real.exp (-2 * φ x) * Real.exp (2 * φ x) = 1 := by
    rw [← Real.exp_add, show -2 * φ x + 2 * φ x = 0 by ring, Real.exp_zero]
  have hgi : gInner (ccConf g φ) x (grF (ccConf g φ) x r) (grF (ccConf g φ) x r) =
      Real.exp (2 * φ x) * gInner g x (grF g x r) (grF g x r) := by
    rw [hgr, gInner_conformal, PG.gInner_smul_left, PG.gInner_smul_right, ← mul_assoc, hExp, one_mul]
  rw [aF, aF, hgi, hgr, smul_smul]
  congr 1
  rw [mul_inv, mul_right_comm, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]

private theorem connection_change_pair {g : MetricField n} {x : E n} {φ : E n → ℝ}
    (hG : (g x).PosDef) (hg : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x)
    (hφ : DifferentiableAt ℝ φ x) (r : Fin n → ℝ) (i j : Fin n) :
    ∑ k, (christoffel (ccConf g φ) x k i j - christoffel g x k i j) * r k =
      -(d1 φ i x * r j) - d1 φ j x * r i +
        g x i j * (r ⬝ᵥ grF g x (fun l => d1 φ l x)) := by
  have hterm (k : Fin n) :
      (christoffel (ccConf g φ) x k i j - christoffel g x k i j) * r k =
        -((if k = j then d1 φ i x else 0) * r k) -
          (if k = i then d1 φ j x else 0) * r k +
          g x i j * (r k * grF g x (fun l => d1 φ l x) k) := by
    rw [cc_christoffel_conf hG.det_pos.ne' hG.isHermitian hg hφ]
    unfold grF
    ring
  have hd (j : Fin n) (s : ℝ) : (∑ k, (if k = j then s else 0) * r k) = s * r j := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  classical
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    hd, ← Finset.mul_sum, dotProduct]

def connectionChange (g : MetricField n) (φ : E n → ℝ) (x : E n)
    (r v : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, (∑ k, (christoffel (ccConf g φ) x k i j - christoffel g x k i j) * r k) *
    v i * v j

theorem connection_change_quad {g : MetricField n} {x : E n} {φ : E n → ℝ}
    (hG : (g x).PosDef) (hg : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x)
    (hφ : DifferentiableAt ℝ φ x) (r v : Fin n → ℝ) :
    connectionChange g φ x r v =
      -2 * ((fun i => d1 φ i x) ⬝ᵥ v) * (r ⬝ᵥ v) +
        gInner g x v v * (r ⬝ᵥ grF g x (fun l => d1 φ l x)) := by
  let q := fun i => d1 φ i x
  let L := r ⬝ᵥ grF g x q
  have hterm (i j : Fin n) :
      (∑ k, (christoffel (ccConf g φ) x k i j - christoffel g x k i j) * r k) * v i * v j =
        -(q i * v i * (r j * v j)) - r i * v i * (q j * v j) +
        (g x i j * v i * v j) * L := by
    rw [connection_change_pair hG hg hφ]
    change (-(q i * r j) - q j * r i + g x i j * L) * v i * v j = _
    ring
  change connectionChange g φ x r v = -2 * (q ⬝ᵥ v) * (r ⬝ᵥ v) + gInner g x v v * L
  unfold connectionChange
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, dotProduct, gInner]
  ring

theorem inverse_pair_symm {g : MetricField n} {x : E n}
    (hG : (g x).PosDef) (r q : Fin n → ℝ) :
    r ⬝ᵥ grF g x q = q ⬝ᵥ grF g x r := by
  simp only [dotProduct, grF, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have h := congrFun (congrFun hG.inv.isHermitian j) i
  simp only [Matrix.conjTranspose_apply, star_trivial] at h
  rw [h]
  ring

/-- The two connection changes cancel for a normalized normal direction
and a tangent direction of the same metric length. -/
theorem connection_change_cancel {g : MetricField n} {x : E n} {φ : E n → ℝ}
    (hG : (g x).PosDef) (hg : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x)
    (hφ : DifferentiableAt ℝ φ x) {r : Fin n → ℝ} (hr : ∃ i, r i ≠ 0)
    (v : Fin n → ℝ) (htan : gInner g x v (aF g x r) = 0)
    (hnorm : gInner g x v v = gInner g x (aF g x r) (aF g x r)) :
    connectionChange g φ x r (aF g x r) + connectionChange g φ x r v = 0 := by
  have hq := gInner_gr_pos hG hr
  have htan' : r ⬝ᵥ v = 0 := by
    rw [gInner_aF hG hr] at htan
    exact (mul_eq_zero.mp htan).resolve_left (inv_ne_zero hq.ne')
  have hd := dot_aF hG hr
  have hlen : gInner g x (aF g x r) (aF g x r) =
      (gInner g x (grF g x r) (grF g x r))⁻¹ := by
    rw [gInner_aF hG hr, hd, mul_one]
  have hdh : ((fun i => d1 φ i x) ⬝ᵥ aF g x r) =
      (gInner g x (grF g x r) (grF g x r))⁻¹ * (r ⬝ᵥ grF g x (fun i => d1 φ i x)) := by
    rw [aF, dotProduct_smul, smul_eq_mul, inverse_pair_symm hG]
  rw [connection_change_quad hG hg hφ, connection_change_quad hG hg hφ, htan', hd,
    hnorm, hlen, hdh]
  ring

theorem connection_change_neg (g : MetricField n) (φ : E n → ℝ) (x : E n) (r v : Fin n → ℝ) :
    connectionChange g φ x r (-v) = connectionChange g φ x r v := by
  simp only [connectionChange, Pi.neg_apply, mul_neg, neg_mul, neg_neg]

theorem QF_conformal (g₁ g₂ : MetricField n) (φ₁ φ₂ : E n → ℝ)
    (ρ : P n → ℝ) (p : P n) (u v : Fin n → ℝ) :
    QF (ccConf g₁ φ₁) (ccConf g₂ φ₂) ρ p u v =
      QF g₁ g₂ ρ p u v - connectionChange g₁ φ₁ p.1 (rx ρ p) u -
        connectionChange g₂ φ₂ p.2 (ry ρ p) v := by
  have hx (i j : Fin n) : hxx (ccConf g₁ φ₁) ρ p i j =
      hxx g₁ ρ p i j - ∑ k,
        (christoffel (ccConf g₁ φ₁) p.1 k i j - christoffel g₁ p.1 k i j) * rx ρ p k := by
    simp only [hxx, sub_mul, Finset.sum_sub_distrib]
    ring
  have hy (i j : Fin n) : hyy (ccConf g₂ φ₂) ρ p i j =
      hyy g₂ ρ p i j - ∑ k,
        (christoffel (ccConf g₂ φ₂) p.2 k i j - christoffel g₂ p.2 k i j) * ry ρ p k := by
    simp only [hyy, sub_mul, Finset.sum_sub_distrib]
    ring
  simp only [QF, hx, hy, sub_mul, Finset.sum_sub_distrib, connectionChange]
  ring

/-- Conformal rescaling of either factor leaves the mixed strictness test
unchanged. Normalized gradients are unchanged and the normal and tangent
connection corrections cancel in each factor. -/
theorem mixedTest_conformal_iff {g₁ g₂ : MetricField n} {φ₁ φ₂ : E n → ℝ}
    {p : P n} (hG₁ : (g₁ p.1).PosDef) (hG₂ : (g₂ p.2).PosDef)
    (hg₁ : ∀ i j, DifferentiableAt ℝ (fun y => g₁ y i j) p.1)
    (hg₂ : ∀ i j, DifferentiableAt ℝ (fun y => g₂ y i j) p.2)
    (hφ₁ : DifferentiableAt ℝ φ₁ p.1) (hφ₂ : DifferentiableAt ℝ φ₂ p.2)
    (ρ : P n → ℝ) :
    MixedTest (ccConf g₁ φ₁) (ccConf g₂ φ₂) ρ p ↔ MixedTest g₁ g₂ ρ p := by
  rw [mixedTest_iff, mixedTest_iff]
  simp only [normalized_gradient_conformal hG₁, normalized_gradient_conformal hG₂,
    gInner_conformal, mul_eq_zero, (Real.exp_pos _).ne', false_or,
    mul_right_inj' (Real.exp_pos _).ne']
  constructor <;> rintro ⟨hx, hy, h⟩ <;> refine ⟨hx, hy, fun u v htu htv hnu hnv => ?_⟩
  all_goals
    have hx := connection_change_cancel hG₁ hg₁ hφ₁ hx u htu hnu
    have hy := connection_change_cancel hG₂ hg₂ hφ₂ hy v htv hnv
    have he := h u v htu htv hnu hnv
    simp only [QF_conformal, connection_change_neg] at he ⊢
    linarith

end LocalCalderon.Thm21.Geom
