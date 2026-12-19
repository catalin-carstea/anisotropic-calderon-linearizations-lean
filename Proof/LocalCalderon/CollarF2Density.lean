module

public import Proof.LocalCalderon.CollarDefs
import Proof.LocalCalderon.CollarCurvJet
import Proof.LocalCalderon.CollarD4Comp
import Mathlib.Tactic

public section

namespace LocalCalderon.Thm21.Geom.Trace

open Set Matrix
open LocalCalderon.Thm21
open scoped Matrix ContDiff

variable {n : ℕ}

/-- Lower bound on the inverse quadratic form from an upper bound on the
original metric. Apply positivity of the inverse to
`v - U⁻¹ A v`. -/
theorem inverse_quadratic_lower {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {U : ℝ} (hU : 0 < U)
    (hbound : ∀ v, v ⬝ᵥ A.mulVec v ≤ U * (v ⬝ᵥ v))
    (v : Fin n → ℝ) :
    U⁻¹ * (v ⬝ᵥ v) ≤ v ⬝ᵥ A⁻¹.mulVec v := by
  let w := A.mulVec v
  have hinv : A⁻¹.mulVec w = v := by
    rw [show w = A.mulVec v from rfl, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.2 hA.det_pos.ne'), Matrix.one_mulVec]
  have hsym : A.IsSymm := Matrix.isHermitian_iff_isSymm.1 hA.isHermitian
  have hx : w ⬝ᵥ A⁻¹.mulVec v = v ⬝ᵥ v := by
    rw [show w = A.mulVec v from rfl, ← Matrix.vecMul_transpose, hsym.eq,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.2 hA.det_pos.ne'), Matrix.one_mulVec]
  have hs := hA.inv.posSemidef.dotProduct_mulVec_nonneg (v - U⁻¹ • w)
  simp only [star_trivial] at hs
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hinv, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, dotProduct_sub, dotProduct_smul, hx] at hs
  have hu := mul_le_mul_of_nonneg_left (hbound v) (sq_nonneg U⁻¹)
  rw [← mul_assoc, show U⁻¹ ^ 2 * U = U⁻¹ by field_simp] at hu
  have hw : w ⬝ᵥ v = v ⬝ᵥ A.mulVec v := dotProduct_comm _ _
  rw [hw] at hs
  simp only [smul_eq_mul] at hs
  nlinarith only [hs, hu]

/-- Eigenvalue bounds on a real positive metric imply determinant bounds. -/
theorem metric_determinant_bounds {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {lo up : ℝ} (hlo : 0 ≤ lo)
    (hl : ∀ v, lo * (v ⬝ᵥ v) ≤ v ⬝ᵥ A.mulVec v)
    (hu : ∀ v, v ⬝ᵥ A.mulVec v ≤ up * (v ⬝ᵥ v)) :
    lo ^ n ≤ A.det ∧ A.det ≤ up ^ n := by
  have hb (i : Fin n) : lo ≤ hA.isHermitian.eigenvalues i ∧ hA.isHermitian.eigenvalues i ≤ up := by
    let v := (hA.isHermitian.eigenvectorBasis i).ofLp
    have hnorm : v ⬝ᵥ v = 1 := by
      have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin n => ℝ) (hA.isHermitian.eigenvectorBasis i)
      rw [OrthonormalBasis.norm_eq_one, one_pow] at h
      simpa [v, dotProduct, Real.norm_eq_abs, sq_abs, pow_two] using h.symm
    have he := hA.isHermitian.eigenvalues_eq i
    change hA.isHermitian.eigenvalues i = v ⬝ᵥ A.mulVec v at he
    have hl' := hl v
    have hu' := hu v
    rw [hnorm, mul_one, ← he] at hl' hu'
    exact ⟨hl', hu'⟩
  rw [hA.isHermitian.det_eq_prod_eigenvalues]
  change _ ≤ (∏ i, hA.isHermitian.eigenvalues i) ∧ (∏ i, hA.isHermitian.eigenvalues i) ≤ _
  have h₁ := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin n)))
    (f := fun _ => lo) (g := hA.isHermitian.eigenvalues) (fun _ _ => hlo) (fun i _ => (hb i).1)
  have h₂ := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin n)))
    (f := hA.isHermitian.eigenvalues) (g := fun _ => up)
    (fun i _ => hlo.trans (hb i).1) (fun i _ => (hb i).2)
  simpa using And.intro h₁ h₂


/-- Uniform upper and lower quadratic bounds for the original endpoint metric. -/
theorem original_metric_bounds (C : Collar n) {K : ℕ → ℝ} (hC : C.Bounded K)
    (j : Fin 2) {x : E n} (hx : x ∈ C.Ω) :
    ∀ v : Fin n → ℝ,
    (K 0)⁻¹ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (C.gm j x).mulVec v ∧
      v ⬝ᵥ (C.gm j x).mulVec v ≤ (1 + (n : ℝ) ^ 2 * K 0) * (v ⬝ᵥ v) := by
  intro v
  let w : E n := WithLp.toLp 2 v
  have hnrm : ‖w‖ ^ 2 = v ⬝ᵥ v := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [w, dotProduct, Real.norm_eq_abs, pow_two]
  have hmetric : v ⬝ᵥ (C.gm j x).mulVec v = gIn (C.gm j) x w w := by
    simp [D1.gInner_eq, gIn, w]
  refine ⟨?_, ?_⟩
  · rw [← hnrm, hmetric]
    exact hC.2.1 j x hx w
  · have hKv := D4Local.K0_pos C hC
    have hentry (i l : Fin n) : |C.gm j x i l| ≤ K 0 := by
      have h := hC.1 0 j i l x hx
      simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h
    have hbound (i l : Fin n) : C.gm j x i l * v l * v i ≤ K 0 * ‖w‖ ^ 2 := by
      calc
        _ ≤ |C.gm j x i l * v l * v i| := le_abs_self _
        _ = |C.gm j x i l| * |w l| * |w i| := by simp [w, abs_mul]
        _ ≤ K 0 * ‖w‖ * ‖w‖ := by
          gcongr
          · exact hentry i l
          · exact D1.cc_abs_apply_le w l
          · exact D1.cc_abs_apply_le w i
        _ = _ := by ring
    calc
      _ = ∑ i, ∑ l, C.gm j x i l * v l * v i := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
      _ ≤ ∑ _i : Fin n, ∑ _l : Fin n, K 0 * ‖w‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => hbound i l
      _ = (n : ℝ) ^ 2 * K 0 * ‖w‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      _ ≤ _ := by rw [← hnrm]; nlinarith [sq_nonneg ‖w‖]

/-- Pointwise bounds on the product volume density and inverse blocks. -/
theorem normalized_density_bounds (C : Collar n) {K : ℕ → ℝ} (hC : C.Bounded K)
    {p : P n} (hx : p.1 ∈ C.Ω) (hy : p.2 ∈ C.Ω) :
    let lo := ((K 0)⁻¹ ^ n)
    let up := (1 + (n : ℝ) ^ 2 * K 0) ^ n
    let ρ := Jg (C.gm 0) p.1 * Jg (C.gm 1) p.2
    lo ≤ ρ ∧ ρ ≤ up ∧
    (∀ i j, |((C.gm 0 p.1)⁻¹) i j| ≤ K 0) ∧
    (∀ i j, |((C.gm 1 p.2)⁻¹) i j| ≤ K 0) ∧
    (∀ v, (1 + (n : ℝ) ^ 2 * K 0)⁻¹ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (C.gm 0 p.1)⁻¹.mulVec v) ∧
    (∀ v, (1 + (n : ℝ) ^ 2 * K 0)⁻¹ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (C.gm 1 p.2)⁻¹.mulVec v) := by
  have hK := D4Local.K0_pos C hC
  have hJ (i : Fin 2) (x : E n) (hx : x ∈ C.Ω) :
      Real.sqrt ((K 0)⁻¹ ^ n) ≤ Jg (C.gm i) x ∧
        Jg (C.gm i) x ≤ Real.sqrt ((1 + (n : ℝ) ^ 2 * K 0) ^ n) := by
    obtain ⟨hlo, hup⟩ := metric_determinant_bounds (C.gm_posDef i x hx) (by positivity)
      (fun v => (original_metric_bounds C hC i hx v).1)
      (fun v => (original_metric_bounds C hC i hx v).2)
    exact ⟨Real.sqrt_le_sqrt hlo, Real.sqrt_le_sqrt hup⟩
  have hJ0 := hJ 0 p.1 hx
  have hJ1 := hJ 1 p.2 hy
  have hL := mul_le_mul hJ0.1 hJ1.1 (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hJ0.1)
  have hU := mul_le_mul hJ0.2 hJ1.2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [← pow_two, Real.sq_sqrt (by positivity)] at hL hU
  have hInv (i : Fin 2) (x : E n) (hx : x ∈ C.Ω) (a b : Fin n) :
      |((C.gm i x)⁻¹) a b| ≤ K 0 := by
    have h := D1.cc_inv_entry_bound (C.gm i x) (C.gm_posDef i x hx).det_pos.ne'
      (inv_pos.2 hK) (fun v => hC.2.1 i x hx v) a b
    simpa only [inv_inv] using h
  refine ⟨hL, hU, hInv 0 p.1 hx, hInv 1 p.2 hy, ?_, ?_⟩
  · exact inverse_quadratic_lower (C.gm_posDef 0 p.1 hx) (by positivity)
      (fun v => (original_metric_bounds C hC 0 hx v).2)
  · exact inverse_quadratic_lower (C.gm_posDef 1 p.2 hy) (by positivity)
      (fun v => (original_metric_bounds C hC 1 hy v).2)


/-- The normalized principal coefficients including the product of the two
original Riemannian volume densities. -/
@[expose] noncomputable def normalizedProductMatrix (C : Collar n) (p : P n) :
    Matrix (Fin (n + n)) (Fin (n + n)) ℝ :=
  (Jg (C.gm 0) p.1 * Jg (C.gm 1) p.2) •
    Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (C.gm 0 p.1)⁻¹ 0 0 (C.gm 1 p.2)⁻¹)

/-- Bounds on the real product coefficient matrix used by the test. -/
theorem normalizedProductMatrix_bounds (C : Collar n) {K : ℕ → ℝ} (hC : C.Bounded K)
    {p : P n} (hx : p.1 ∈ C.Ω) (hy : p.2 ∈ C.Ω) :
    let lo := (K 0)⁻¹ ^ n / (1 + (n : ℝ) ^ 2 * K 0)
    let up := (1 + (n : ℝ) ^ 2 * K 0) ^ n * K 0
    0 < lo ∧ 0 ≤ up ∧
    (∀ i j, |normalizedProductMatrix C p i j| ≤ up) ∧
    (∀ v : Fin (n + n) → ℝ, lo * (∑ i, v i ^ 2) ≤
      ∑ i, ∑ j, normalizedProductMatrix C p i j * v j * v i) := by
  have hK := D4Local.K0_pos C hC
  obtain ⟨hρmin, hρmax, h0, h1, hq0, hq1⟩ := normalized_density_bounds C hC hx hy
  let ρ := Jg (C.gm 0) p.1 * Jg (C.gm 1) p.2
  let U := 1 + (n : ℝ) ^ 2 * K 0
  let l := (K 0)⁻¹ ^ n
  have hl : 0 < l := by dsimp [l]; positivity
  have hu : 0 < U := by dsimp [U]; positivity
  have hρ : 0 < ρ := hl.trans_le hρmin
  change 0 < l / U ∧ 0 ≤ U ^ n * K 0 ∧
    (∀ i j, |normalizedProductMatrix C p i j| ≤ U ^ n * K 0) ∧
    (∀ v : Fin (n + n) → ℝ, l / U * (∑ i, v i ^ 2) ≤
      ∑ i, ∑ j, normalizedProductMatrix C p i j * v j * v i)
  have hentry {a b : ℝ} (hab : |a| ≤ b) : |ρ * a| ≤ U ^ n * b := by
    rw [abs_mul, abs_of_pos hρ]
    exact mul_le_mul hρmax hab (abs_nonneg _) (by positivity)
  refine ⟨by positivity, by positivity, ?_, ?_⟩
  · intro i j
    rw [normalizedProductMatrix, Matrix.smul_apply, Matrix.reindex_apply]
    rcases hi : finSumFinEquiv.symm i with i' | i' <;> rcases hj : finSumFinEquiv.symm j with j' | j'
    all_goals simp only [Matrix.submatrix_apply, hi, hj, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, smul_eq_mul]
    · exact hentry (h0 i' j')
    · simpa using mul_nonneg (pow_nonneg hu.le n) hK.le
    · simpa using mul_nonneg (pow_nonneg hu.le n) hK.le
    · exact hentry (h1 i' j')
  · intro v
    have heq : (∑ i, ∑ j, normalizedProductMatrix C p i j * v j * v i) =
        ρ * (((fun i => v (finSumFinEquiv (Sum.inl i))) ⬝ᵥ
          (C.gm 0 p.1)⁻¹.mulVec (fun i => v (finSumFinEquiv (Sum.inl i)))) +
          ((fun i => v (finSumFinEquiv (Sum.inr i))) ⬝ᵥ
          (C.gm 1 p.2)⁻¹.mulVec (fun i => v (finSumFinEquiv (Sum.inr i))))) := by
      rw [← finSumFinEquiv.sum_comp (fun i => ∑ j, normalizedProductMatrix C p i j * v j * v i)]
      simp_rw [← finSumFinEquiv.sum_comp (fun j => normalizedProductMatrix C p
        (finSumFinEquiv _) j * v j * v (finSumFinEquiv _))]
      simp only [normalizedProductMatrix, Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, smul_eq_mul,
        mul_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_add]
      congr 1
      all_goals exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    let v₀ : Fin n → ℝ := fun i => v (finSumFinEquiv (Sum.inl i))
    let v₁ : Fin n → ℝ := fun i => v (finSumFinEquiv (Sum.inr i))
    have hv (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ v := by
      simp only [dotProduct, ← pow_two]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hs : (∑ i, v i ^ 2) = v₀ ⬝ᵥ v₀ + v₁ ⬝ᵥ v₁ := by
      rw [← finSumFinEquiv.sum_comp (fun i => v i ^ 2), Fintype.sum_sum_type]
      simp [v₀, v₁, dotProduct, pow_two]
    rw [heq, hs]
    calc
      _ ≤ ρ * (U⁻¹ * (v₀ ⬝ᵥ v₀) + U⁻¹ * (v₁ ⬝ᵥ v₁)) := by
        rw [← mul_add, div_eq_mul_inv, mul_assoc]
        exact mul_le_mul_of_nonneg_right hρmin (mul_nonneg (by positivity) (add_nonneg (hv _) (hv _)))
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (hq0 v₀) (hq1 v₁)) hρ.le

end LocalCalderon.Thm21.Geom.Trace

#print axioms LocalCalderon.Thm21.Geom.Trace.inverse_quadratic_lower
#print axioms LocalCalderon.Thm21.Geom.Trace.metric_determinant_bounds

#print axioms LocalCalderon.Thm21.Geom.Trace.normalized_density_bounds

#print axioms LocalCalderon.Thm21.Geom.Trace.normalizedProductMatrix_bounds
