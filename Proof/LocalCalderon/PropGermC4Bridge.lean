module

public import Proof.LocalCalderon.Thm21Defs
public import Proof.LocalCalderon.PropGermC4Sep
import Mathlib

/-! C4 for `prop_germ`: from `MixedTest` at a point to strictly admissible block matrices `P₁, P₂`
and a penalty `K` with `H + K dρ⊗dρ - diag(P₁, P₂)` positive definite (TeX 2546–2581).
The linear algebra is `PropGermC4Sep` (adapted from the earlier project); this file only translates
the `MixedTest` data into matrices.  For `n = 1` the tangent spheres are empty and an explicit
choice works. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.PG
open Set MeasureTheory Filter Topology Matrix
open scoped ContDiff

variable {n : ℕ}

/-- `uᵀ P v`. -/
def qf (P : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) : ℝ := ∑ i, ∑ j, P i j * u i * v j

theorem qf_eq (P : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) : qf P u v = u ⬝ᵥ (P *ᵥ v) := by
  simp only [qf, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem gInner_eq (g : E n → Matrix (Fin n) (Fin n) ℝ) (x : E n) (v w : Fin n → ℝ) :
    gInner g x v w = v ⬝ᵥ (g x *ᵥ w) := by
  simp only [gInner, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-! The data of `MixedTest`, named. -/

def rx (ρ : P n → ℝ) (p : P n) (i : Fin n) : ℝ := fderiv ℝ ρ p (ex i)
def ry (ρ : P n → ℝ) (p : P n) (i : Fin n) : ℝ := fderiv ℝ ρ p (ey i)

def hxx (g₁ : E n → Matrix (Fin n) (Fin n) ℝ) (ρ : P n → ℝ) (p : P n) (i j : Fin n) : ℝ :=
  fderiv ℝ (fun q => fderiv ℝ ρ q (ex j)) p (ex i) - ∑ k, christoffel g₁ p.1 k i j * rx ρ p k
def hyy (g₂ : E n → Matrix (Fin n) (Fin n) ℝ) (ρ : P n → ℝ) (p : P n) (i j : Fin n) : ℝ :=
  fderiv ℝ (fun q => fderiv ℝ ρ q (ey j)) p (ey i) - ∑ k, christoffel g₂ p.2 k i j * ry ρ p k
def hxy (ρ : P n → ℝ) (p : P n) (i j : Fin n) : ℝ :=
  fderiv ℝ (fun q => fderiv ℝ ρ q (ey j)) p (ex i)

def QF (g₁ g₂ : E n → Matrix (Fin n) (Fin n) ℝ) (ρ : P n → ℝ) (p : P n) (u v : Fin n → ℝ) : ℝ :=
  (∑ i, ∑ j, hxx g₁ ρ p i j * u i * u j) + 2 * (∑ i, ∑ j, hxy ρ p i j * u i * v j) +
      ∑ i, ∑ j, hyy g₂ ρ p i j * v i * v j

def grF (g : E n → Matrix (Fin n) (Fin n) ℝ) (x : E n) (r : Fin n → ℝ) : Fin n → ℝ :=
  fun k => ∑ l, (g x)⁻¹ k l * r l

def aF (g : E n → Matrix (Fin n) (Fin n) ℝ) (x : E n) (r : Fin n → ℝ) : Fin n → ℝ :=
  (gInner g x (grF g x r) (grF g x r))⁻¹ • grF g x r

theorem mixedTest_iff {g₁ g₂ : E n → Matrix (Fin n) (Fin n) ℝ} {ρ : P n → ℝ} {p : P n} :
    MixedTest g₁ g₂ ρ p ↔ (∃ i, rx ρ p i ≠ 0) ∧ (∃ i, ry ρ p i ≠ 0) ∧
      ∀ v₁ v₂ : Fin n → ℝ, gInner g₁ p.1 v₁ (aF g₁ p.1 (rx ρ p)) = 0 →
        gInner g₂ p.2 v₂ (aF g₂ p.2 (ry ρ p)) = 0 →
        gInner g₁ p.1 v₁ v₁ = gInner g₁ p.1 (aF g₁ p.1 (rx ρ p)) (aF g₁ p.1 (rx ρ p)) →
        gInner g₂ p.2 v₂ v₂ = gInner g₂ p.2 (aF g₂ p.2 (ry ρ p)) (aF g₂ p.2 (ry ρ p)) →
        0 < QF g₁ g₂ ρ p (aF g₁ p.1 (rx ρ p)) (-(aF g₂ p.2 (ry ρ p))) + QF g₁ g₂ ρ p v₁ v₂ := Iff.rfl

/-! Linear algebra of the normalized gradient. -/

theorem grF_eq (g : E n → Matrix (Fin n) (Fin n) ℝ) (x : E n) (r : Fin n → ℝ) :
    grF g x r = (g x)⁻¹ *ᵥ r := rfl

theorem q_pos {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) {r : Fin n → ℝ} (hr : ∃ i, r i ≠ 0) :
    0 < r ⬝ᵥ (G⁻¹ *ᵥ r) := by
  have hr' : r ≠ 0 := by
    obtain ⟨i, hi⟩ := hr
    intro h; exact hi (by simp [h])
  have := hG.inv.dotProduct_mulVec_pos hr'
  simpa using this

theorem G_mulVec_gr {g : E n → Matrix (Fin n) (Fin n) ℝ} {x : E n} (hG : (g x).PosDef)
    (r : Fin n → ℝ) : g x *ᵥ grF g x r = r := by
  have hdet : IsUnit (g x).det := hG.det_pos.ne'.isUnit
  rw [grF_eq, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

theorem gInner_gr {g : E n → Matrix (Fin n) (Fin n) ℝ} {x : E n} (hG : (g x).PosDef)
    (r : Fin n → ℝ) : gInner g x (grF g x r) (grF g x r) = r ⬝ᵥ ((g x)⁻¹ *ᵥ r) := by
  rw [gInner_eq, G_mulVec_gr hG, grF_eq, dotProduct_comm]

theorem gInner_gr_pos {g : E n → Matrix (Fin n) (Fin n) ℝ} {x : E n} (hG : (g x).PosDef)
    {r : Fin n → ℝ} (hr : ∃ i, r i ≠ 0) : 0 < gInner g x (grF g x r) (grF g x r) := by
  rw [gInner_gr hG]; exact q_pos hG hr

theorem gInner_aF {g : E n → Matrix (Fin n) (Fin n) ℝ} {x : E n} (hG : (g x).PosDef)
    {r : Fin n → ℝ} (hr : ∃ i, r i ≠ 0) (v : Fin n → ℝ) :
    gInner g x v (aF g x r) = (gInner g x (grF g x r) (grF g x r))⁻¹ * (r ⬝ᵥ v) := by
  rw [aF, gInner_eq, Matrix.mulVec_smul, G_mulVec_gr hG, dotProduct_smul, dotProduct_comm,
    smul_eq_mul]

theorem dot_aF {g : E n → Matrix (Fin n) (Fin n) ℝ} {x : E n} (hG : (g x).PosDef)
    {r : Fin n → ℝ} (hr : ∃ i, r i ≠ 0) : r ⬝ᵥ (aF g x r) = 1 := by
  have hp := gInner_gr_pos hG hr
  have e : r ⬝ᵥ grF g x r = gInner g x (grF g x r) (grF g x r) := by
    rw [gInner_gr hG, grF_eq]
  rw [aF, dotProduct_smul, smul_eq_mul, e, inv_mul_cancel₀ hp.ne']

/-! Symmetry of the data. -/

theorem christoffel_symm {g : E n → Matrix (Fin n) (Fin n) ℝ} {x : E n}
    (hs : ∀ᶠ z in 𝓝 x, ∀ i j, g z i j = g z j i) (k i j : Fin n) :
    christoffel g x k i j = christoffel g x k j i := by
  unfold christoffel
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  have h : d1 (fun z => g z j i) l x = d1 (fun z => g z i j) l x := by
    unfold d1
    rw [Filter.EventuallyEq.fderiv_eq (hs.mono fun z hz => hz j i)]
  rw [h]; ring

theorem fderiv_slot_eq {ρ : P n → ℝ} (hρ : ContDiff ℝ ∞ ρ) (p v w : P n) :
    fderiv ℝ (fun q => fderiv ℝ ρ q w) p v = fderiv ℝ (fderiv ℝ ρ) p v w := by
  have h1 : Differentiable ℝ (fderiv ℝ ρ) :=
    (hρ.fderiv_right (m := 1) (by simp)).differentiable (by simp)
  have := fderiv_clm_apply (c := fderiv ℝ ρ) (u := fun _ : P n => w) (x := p) (h1 p)
    (differentiableAt_const w)
  rw [this]; simp

theorem fderiv_symm {ρ : P n → ℝ} (hρ : ContDiff ℝ ∞ ρ) (p v w : P n) :
    fderiv ℝ (fderiv ℝ ρ) p v w = fderiv ℝ (fderiv ℝ ρ) p w v :=
  (hρ.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w

theorem hxx_symm {g₁ : E n → Matrix (Fin n) (Fin n) ℝ} {ρ : P n → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    {p : P n} (hs₁ : ∀ᶠ x in 𝓝 p.1, ∀ i j, g₁ x i j = g₁ x j i) (i j : Fin n) :
    hxx g₁ ρ p i j = hxx g₁ ρ p j i := by
  have hc : ∀ k, christoffel g₁ p.1 k i j = christoffel g₁ p.1 k j i :=
    fun k => christoffel_symm hs₁ k i j
  unfold hxx
  rw [fderiv_slot_eq hρ, fderiv_slot_eq hρ, fderiv_symm hρ p (ex i) (ex j)]
  simp only [hc]

theorem hyy_symm {g₂ : E n → Matrix (Fin n) (Fin n) ℝ} {ρ : P n → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    {p : P n} (hs₂ : ∀ᶠ x in 𝓝 p.2, ∀ i j, g₂ x i j = g₂ x j i) (i j : Fin n) :
    hyy g₂ ρ p i j = hyy g₂ ρ p j i := by
  have hc : ∀ k, christoffel g₂ p.2 k i j = christoffel g₂ p.2 k j i :=
    fun k => christoffel_symm hs₂ k i j
  unfold hyy
  rw [fderiv_slot_eq hρ, fderiv_slot_eq hρ, fderiv_symm hρ p (ey i) (ey j)]
  simp only [hc]

theorem hxy_swap {ρ : P n → ℝ} (hρ : ContDiff ℝ ∞ ρ) (p : P n) (i j : Fin n) :
    hxy ρ p i j = fderiv ℝ (fderiv ℝ ρ) p (ey j) (ex i) := by
  unfold hxy; rw [fderiv_slot_eq hρ, fderiv_symm hρ p (ex i) (ey j)]

/-- The Hessian matrix on `Fin n ⊕ Fin n`. -/
def Hm (g₁ g₂ : E n → Matrix (Fin n) (Fin n) ℝ) (ρ : P n → ℝ) (p : P n) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (Matrix.of (hxx g₁ ρ p)) (Matrix.of (hxy ρ p)) (Matrix.of (hxy ρ p))ᵀ
    (Matrix.of (hyy g₂ ρ p))

theorem Hm_quad (g₁ g₂ : E n → Matrix (Fin n) (Fin n) ℝ) (ρ : P n → ℝ) (p : P n)
    (u v : Fin n → ℝ) : Sum.elim u v ⬝ᵥ (Hm g₁ g₂ ρ p *ᵥ Sum.elim u v) = QF g₁ g₂ ρ p u v := by
  simp only [Hm, QF, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.transpose_apply, Finset.mul_sum,
    Finset.sum_add_distrib, mul_add]
  have e1 : ∑ a₁, ∑ i, u a₁ * (hxx g₁ ρ p a₁ i * u i) = ∑ i, ∑ j, hxx g₁ ρ p i j * u i * u j :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ a₂, ∑ i, v a₂ * (hxy ρ p i a₂ * u i) = ∑ x, ∑ i, hxy ρ p x i * u x * v i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e3 : ∑ a₁, ∑ i, u a₁ * (hxy ρ p a₁ i * v i) = ∑ x, ∑ i, hxy ρ p x i * u x * v i :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e4 : ∑ a₂, ∑ i, v a₂ * (hyy g₂ ρ p a₂ i * v i) = ∑ i, ∑ j, hyy g₂ ρ p i j * v i * v j :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e5 : ∑ x, ∑ i, 2 * (hxy ρ p x i * u x * v i) = 2 * ∑ x, ∑ i, hxy ρ p x i * u x * v i := by
    simp [Finset.mul_sum]
  rw [e1, e2, e3, e4, e5]; ring

theorem Hm_herm {g₁ g₂ : E n → Matrix (Fin n) (Fin n) ℝ} {ρ : P n → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    {p : P n} (hs₁ : ∀ᶠ x in 𝓝 p.1, ∀ i j, g₁ x i j = g₁ x j i)
    (hs₂ : ∀ᶠ x in 𝓝 p.2, ∀ i j, g₂ x i j = g₂ x j i) : (Hm g₁ g₂ ρ p).IsHermitian := by
  unfold Matrix.IsHermitian Hm
  rw [Matrix.fromBlocks_conjTranspose]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  congr 1
  · ext i j; simp [Matrix.transpose_apply, hxx_symm hρ hs₁ i j]
  · ext i j; simp [Matrix.transpose_apply, hyy_symm hρ hs₂ i j]

theorem rank_dot (a b : Fin n ⊕ Fin n → ℝ) (c : Fin n ⊕ Fin n → ℝ) :
    Matrix.vecMulVec a b *ᵥ c = (b ⬝ᵥ c) • a := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem pen_quad (K : ℝ) (a b u v : Fin n → ℝ) :
    Sum.elim u v ⬝ᵥ ((K • Matrix.vecMulVec (Sum.elim a b) (Sum.elim a b)) *ᵥ Sum.elim u v) =
      K * ((a ⬝ᵥ u) + (b ⬝ᵥ v)) ^ 2 := by
  rw [Matrix.smul_mulVec, rank_dot, dotProduct_smul, dotProduct_smul, dotProduct_comm (Sum.elim u v)]
  have : Sum.elim a b ⬝ᵥ Sum.elim u v = (a ⬝ᵥ u) + (b ⬝ᵥ v) := by
    simp [dotProduct, Fintype.sum_sum_type]
  rw [this]; simp only [smul_eq_mul]; ring

theorem block_quad (P₁ P₂ : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    Sum.elim u v ⬝ᵥ ((Matrix.fromBlocks P₁ 0 0 P₂) *ᵥ Sum.elim u v) = qf P₁ u u + qf P₂ v v := by
  rw [Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, add_zero, zero_add]
  simp [dotProduct, Fintype.sum_sum_type, qf_eq]

/-- The conclusion of C4. -/
def C4Out (g₁ g₂ : E n → Matrix (Fin n) (Fin n) ℝ) (ρ : P n → ℝ) (p : P n)
    (P₁ P₂ : Matrix (Fin n) (Fin n) ℝ) (K : ℝ) : Prop :=
  0 < K ∧ (∀ i j, P₁ i j = P₁ j i) ∧ (∀ i j, P₂ i j = P₂ j i) ∧
    (∀ v : Fin n → ℝ, gInner g₁ p.1 v (aF g₁ p.1 (rx ρ p)) = 0 →
      gInner g₁ p.1 v v = gInner g₁ p.1 (aF g₁ p.1 (rx ρ p)) (aF g₁ p.1 (rx ρ p)) →
      0 < qf P₁ (aF g₁ p.1 (rx ρ p)) (aF g₁ p.1 (rx ρ p)) + qf P₁ v v) ∧
    (∀ v : Fin n → ℝ, gInner g₂ p.2 v (aF g₂ p.2 (ry ρ p)) = 0 →
      gInner g₂ p.2 v v = gInner g₂ p.2 (aF g₂ p.2 (ry ρ p)) (aF g₂ p.2 (ry ρ p)) →
      0 < qf P₂ (aF g₂ p.2 (ry ρ p)) (aF g₂ p.2 (ry ρ p)) + qf P₂ v v) ∧
    ∀ u v : Fin n → ℝ, (u ≠ 0 ∨ v ≠ 0) →
      0 < QF g₁ g₂ ρ p u v + K * ((rx ρ p ⬝ᵥ u) + (ry ρ p ⬝ᵥ v)) ^ 2 - qf P₁ u u - qf P₂ v v

theorem c4_two {g₁ g₂ : E n → Matrix (Fin n) (Fin n) ℝ} {ρ : P n → ℝ} {p : P n}
    (hρ : ContDiff ℝ ∞ ρ) (hG₁ : (g₁ p.1).PosDef) (hG₂ : (g₂ p.2).PosDef)
    (hs₁ : ∀ᶠ x in 𝓝 p.1, ∀ i j, g₁ x i j = g₁ x j i)
    (hs₂ : ∀ᶠ x in 𝓝 p.2, ∀ i j, g₂ x i j = g₂ x j i)
    (htest : MixedTest g₁ g₂ ρ p) (h2 : 2 ≤ n) :
    ∃ P₁ P₂ K, C4Out g₁ g₂ ρ p P₁ P₂ K := by
  classical
  obtain ⟨h1, h2', hmain⟩ := mixedTest_iff.1 htest
  haveI : NeZero n := ⟨by omega⟩
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 h2
  have hda₁ := dot_aF hG₁ h1
  have hda₂ := dot_aF hG₂ h2'
  have hsph₁ : ∀ v, v ∈ C4.metricTangentSphere (g₁ p.1) (rx ρ p) (aF g₁ p.1 (rx ρ p)) ↔
      (gInner g₁ p.1 v (aF g₁ p.1 (rx ρ p)) = 0 ∧
        gInner g₁ p.1 v v = gInner g₁ p.1 (aF g₁ p.1 (rx ρ p)) (aF g₁ p.1 (rx ρ p))) := by
    intro v
    have hp := gInner_gr_pos hG₁ h1
    have key : gInner g₁ p.1 v (aF g₁ p.1 (rx ρ p)) = 0 ↔ rx ρ p ⬝ᵥ v = 0 := by
      rw [gInner_aF hG₁ h1 v]; simp [hp.ne']
    have key2 : gInner g₁ p.1 v v = gInner g₁ p.1 (aF g₁ p.1 (rx ρ p)) (aF g₁ p.1 (rx ρ p)) ↔
        v ⬝ᵥ (g₁ p.1 *ᵥ v) = (aF g₁ p.1 (rx ρ p)) ⬝ᵥ (g₁ p.1 *ᵥ (aF g₁ p.1 (rx ρ p))) := by
      rw [gInner_eq, gInner_eq]
    simp only [C4.metricTangentSphere, Set.mem_setOf_eq]
    rw [key, key2, dotProduct_comm (rx ρ p) v]
  have hsph₂ : ∀ v, v ∈ C4.metricTangentSphere (g₂ p.2) (ry ρ p) (aF g₂ p.2 (ry ρ p)) ↔
      (gInner g₂ p.2 v (aF g₂ p.2 (ry ρ p)) = 0 ∧
        gInner g₂ p.2 v v = gInner g₂ p.2 (aF g₂ p.2 (ry ρ p)) (aF g₂ p.2 (ry ρ p))) := by
    intro v
    have hp := gInner_gr_pos hG₂ h2'
    have key : gInner g₂ p.2 v (aF g₂ p.2 (ry ρ p)) = 0 ↔ ry ρ p ⬝ᵥ v = 0 := by
      rw [gInner_aF hG₂ h2' v]; simp [hp.ne']
    have key2 : gInner g₂ p.2 v v = gInner g₂ p.2 (aF g₂ p.2 (ry ρ p)) (aF g₂ p.2 (ry ρ p)) ↔
        v ⬝ᵥ (g₂ p.2 *ᵥ v) = (aF g₂ p.2 (ry ρ p)) ⬝ᵥ (g₂ p.2 *ᵥ (aF g₂ p.2 (ry ρ p))) := by
      rw [gInner_eq, gInner_eq]
    simp only [C4.metricTangentSphere, Set.mem_setOf_eq]
    rw [key, key2, dotProduct_comm (ry ρ p) v]
  obtain ⟨P₁, P₂, K, hK, hP₁, hP₂, hKP⟩ :=
    C4.exists_strict_block_forms_of_tangentSphere_positive (g₁ p.1) (g₂ p.2) hG₁ hG₂
      (rx ρ p) (ry ρ p) (aF g₁ p.1 (rx ρ p)) (aF g₂ p.2 (ry ρ p)) hda₁ hda₂
      (Hm g₁ g₂ ρ p) (Hm_herm hρ hs₁ hs₂) (by
        intro v₁ hv₁ v₂ hv₂
        have := hmain v₁ v₂ ((hsph₁ v₁).1 hv₁).1 ((hsph₂ v₂).1 hv₂).1 ((hsph₁ v₁).1 hv₁).2
          ((hsph₂ v₂).1 hv₂).2
        rwa [Hm_quad, Hm_quad])
  refine ⟨P₁, P₂, K, hK, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    have hH : (P₁ : Matrix (Fin n) (Fin n) ℝ).IsHermitian := P₁.2
    simpa using (hH.apply i j).symm
  · intro i j
    have hH : (P₂ : Matrix (Fin n) (Fin n) ℝ).IsHermitian := P₂.2
    simpa using (hH.apply i j).symm
  · intro v hv₁ hv₂
    have := hP₁ v ((hsph₁ v).2 ⟨hv₁, hv₂⟩)
    simpa only [qf_eq] using this
  · intro v hv₁ hv₂
    have := hP₂ v ((hsph₂ v).2 ⟨hv₁, hv₂⟩)
    simpa only [qf_eq] using this
  · intro u v huv
    have hV : Sum.elim u v ≠ 0 := by
      intro h
      rcases huv with hu | hv
      · exact hu (funext fun i => by simpa using congrFun h (Sum.inl i))
      · exact hv (funext fun i => by simpa using congrFun h (Sum.inr i))
    have h := hKP.dotProduct_mulVec_pos hV
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add, Hm_quad,
      pen_quad, block_quad, star_trivial, Pi.star_def] at h
    linarith

theorem c4_one {g₁ g₂ : E 1 → Matrix (Fin 1) (Fin 1) ℝ} {ρ : P 1 → ℝ} {p : P 1}
    (hG₁ : (g₁ p.1).PosDef) (hG₂ : (g₂ p.2).PosDef) (htest : MixedTest g₁ g₂ ρ p) :
    ∃ P₁ P₂ K, C4Out g₁ g₂ ρ p P₁ P₂ K := by
  classical
  obtain ⟨h1, h2', hmain⟩ := mixedTest_iff.1 htest
  -- the tangent spheres are empty
  have hempty : ∀ {g : E 1 → Matrix (Fin 1) (Fin 1) ℝ} {x : E 1} (hG : (g x).PosDef)
      {r : Fin 1 → ℝ} (hr : ∃ i, r i ≠ 0) (v : Fin 1 → ℝ),
      gInner g x v (aF g x r) = 0 → gInner g x v v = gInner g x (aF g x r) (aF g x r) → False := by
    intro g x hG r hr v h0 h1'
    have hp := gInner_gr_pos hG hr
    rw [gInner_aF hG hr v] at h0
    have hrv : r ⬝ᵥ v = 0 := by simpa [hp.ne'] using h0
    obtain ⟨i, hi⟩ := hr
    have hi0 : i = 0 := Subsingleton.elim _ _
    subst hi0
    simp only [dotProduct, Fin.sum_univ_one] at hrv
    have hv00 : v 0 = 0 := (mul_eq_zero.1 hrv).resolve_left hi
    have hv0 : v = 0 := by
      funext j
      have : j = 0 := Subsingleton.elim _ _
      subst this; exact hv00
    have hda := dot_aF hG ⟨0, hi⟩
    have ha : aF g x r ≠ 0 := by
      intro h; rw [h] at hda; simp at hda
    have := hG.dotProduct_mulVec_pos ha
    rw [hv0, gInner_eq, gInner_eq] at h1'
    simp at h1'
    simp [h1'] at this
  set A := hxx g₁ ρ p 0 0
  set B := hxy ρ p 0 0
  set C := hyy g₂ ρ p 0 0
  set M : ℝ := |A| + |B| + |C| + 1 with hM
  refine ⟨(-M) • (1 : Matrix (Fin 1) (Fin 1) ℝ), (-M) • (1 : Matrix (Fin 1) (Fin 1) ℝ), 1,
    one_pos, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; simp [Matrix.one_apply, eq_comm]
  · intro i j; simp [Matrix.one_apply, eq_comm]
  · intro v h0 h0'; exact (hempty hG₁ h1 v h0 h0').elim
  · intro v h0 h0'; exact (hempty hG₂ h2' v h0 h0').elim
  · intro u v huv
    have hne : u 0 ≠ 0 ∨ v 0 ≠ 0 := by
      rcases huv with h | h
      · left; intro h0; apply h; funext j; have : j = 0 := Subsingleton.elim _ _
        subst this; exact h0
      · right; intro h0; apply h; funext j; have : j = 0 := Subsingleton.elim _ _
        subst this; exact h0
    have hpos : 0 < u 0 ^ 2 + v 0 ^ 2 := by
      rcases hne with h | h
      · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg (v 0)]
      · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg (u 0)]
    simp only [QF, qf, Fin.sum_univ_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
    have hA := abs_nonneg A
    have hB := abs_nonneg B
    have hC := abs_nonneg C
    have hmul : 0 ≤ (rx ρ p ⬝ᵥ u + ry ρ p ⬝ᵥ v) ^ 2 := sq_nonneg _
    have h1 : -|A| ≤ A := neg_abs_le A
    have h2 : -|C| ≤ C := neg_abs_le C
    have h3 : 0 ≤ |A| * (u 0) ^ 2 + (A) * (u 0) ^ 2 := by nlinarith [sq_nonneg (u 0), abs_nonneg A]
    have h4 : 0 ≤ |C| * (v 0) ^ 2 + C * (v 0) ^ 2 := by nlinarith [sq_nonneg (v 0), abs_nonneg C]
    have h5 : 2 * B * (u 0 * v 0) ≥ -|B| * (u 0 ^ 2 + v 0 ^ 2) := by
      rcases abs_cases B with ⟨hb, _⟩ | ⟨hb, _⟩
      · rw [hb]; nlinarith [sq_nonneg (u 0 + v 0), abs_nonneg B]
      · rw [hb]; nlinarith [sq_nonneg (u 0 - v 0)]
    nlinarith [sq_nonneg (u 0), sq_nonneg (v 0)]

/-- C4 (TeX 2546–2581): strict block forms from the mixed test. -/
theorem c4 {g₁ g₂ : E n → Matrix (Fin n) (Fin n) ℝ} {ρ : P n → ℝ} {p : P n}
    (hρ : ContDiff ℝ ∞ ρ) (hG₁ : (g₁ p.1).PosDef) (hG₂ : (g₂ p.2).PosDef)
    (hs₁ : ∀ᶠ x in 𝓝 p.1, ∀ i j, g₁ x i j = g₁ x j i)
    (hs₂ : ∀ᶠ x in 𝓝 p.2, ∀ i j, g₂ x i j = g₂ x j i)
    (htest : MixedTest g₁ g₂ ρ p) : ∃ P₁ P₂ K, C4Out g₁ g₂ ρ p P₁ P₂ K := by
  by_cases h : 2 ≤ n
  · exact c4_two hρ hG₁ hG₂ hs₁ hs₂ htest h
  · obtain ⟨⟨i, _⟩, _⟩ := mixedTest_iff.1 htest
    obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    · exact i.elim0
    · exact c4_one hG₁ hG₂ htest

end LocalCalderon.Thm21.PG
