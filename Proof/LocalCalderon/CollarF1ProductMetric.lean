module

public import Proof.LocalCalderon.CollarF1CovDiv
public import Proof.LocalCalderon.ProductUCPEquiv
import Proof.LocalCalderon.CollarCurvCalc
import Proof.LocalCalderon.CollarD1Rays
import Mathlib

/-! Coordinate realization of the product metric through the measure-preserving
linear equivalence used for the product equation. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Energy

open LocalCalderon.Thm21
open scoped ContDiff BigOperators Matrix
variable {n : ℕ}

def blockMetric (g₁ g₂ : MetricField n) : MetricField (n + n) :=
  fun z => Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (g₁ ((PU.pe n).symm z).1) 0 0 (g₂ ((PU.pe n).symm z).2))

theorem blockMetric_at (g₁ g₂ : MetricField n) (p : P n) :
    blockMetric g₁ g₂ (PU.pe n p) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (g₁ p.1) 0 0 (g₂ p.2)) := by
  simp only [blockMetric, ContinuousLinearEquiv.symm_apply_apply]

theorem blockMetric_entries (g₁ g₂ : MetricField n) (p : P n) (i j : Fin n ⊕ Fin n) :
    blockMetric g₁ g₂ (PU.pe n p) (finSumFinEquiv i) (finSumFinEquiv j) =
      Matrix.fromBlocks (g₁ p.1) 0 0 (g₂ p.2) i j := by
  rw [blockMetric_at]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]

theorem blockMetric_det (g₁ g₂ : MetricField n) (p : P n) :
    (blockMetric g₁ g₂ (PU.pe n p)).det = (g₁ p.1).det * (g₂ p.2).det := by
  rw [blockMetric_at, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]

theorem blockMetric_density (g₁ g₂ : MetricField n) (p : P n) (h₁ : 0 ≤ (g₁ p.1).det) :
    Jg (blockMetric g₁ g₂) (PU.pe n p) = Jg g₁ p.1 * Jg g₂ p.2 := by
  simp only [Jg, blockMetric_det, Real.sqrt_mul h₁]

theorem blockMetric_transpose (g₁ g₂ : MetricField n) (p : P n)
    (h₁ : (g₁ p.1).transpose = g₁ p.1) (h₂ : (g₂ p.2).transpose = g₂ p.2) :
    (blockMetric g₁ g₂ (PU.pe n p)).transpose = blockMetric g₁ g₂ (PU.pe n p) := by
  ext i j
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨t, rfl⟩ := finSumFinEquiv.surjective j
  cases s <;> cases t <;> simp only [Matrix.transpose_apply, blockMetric_entries,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
  · exact congrFun (congrFun h₁ _) _
  · exact congrFun (congrFun h₂ _) _

theorem blockMetric_inv (g₁ g₂ : MetricField n) (p : P n)
    (h₁ : (g₁ p.1).det ≠ 0) (h₂ : (g₂ p.2).det ≠ 0) :
    (blockMetric g₁ g₂ (PU.pe n p))⁻¹ =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (g₁ p.1)⁻¹ 0 0 (g₂ p.2)⁻¹) := by
  rw [blockMetric_at, Matrix.inv_reindex]
  congr 1
  apply Matrix.inv_eq_right_inv
  rw [Matrix.fromBlocks_multiply]
  simp [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h₁),
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h₂), Matrix.fromBlocks_one]

theorem blockMetric_inv_entries (g₁ g₂ : MetricField n) (p : P n)
    (h₁ : (g₁ p.1).det ≠ 0) (h₂ : (g₂ p.2).det ≠ 0) (i j : Fin n ⊕ Fin n) :
    (blockMetric g₁ g₂ (PU.pe n p))⁻¹ (finSumFinEquiv i) (finSumFinEquiv j) =
      Matrix.fromBlocks (g₁ p.1)⁻¹ 0 0 (g₂ p.2)⁻¹ i j := by
  rw [blockMetric_inv g₁ g₂ p h₁ h₂]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]

theorem d1_comp_pe_symm_real {F : P n → ℝ} {p : P n} (h : DifferentiableAt ℝ F p)
    (s : Fin n ⊕ Fin n) :
    d1 (F ∘ (PU.pe n).symm) (finSumFinEquiv s) (PU.pe n p) =
      fderiv ℝ F p (PU.dirv s) := by
  have e : (PU.pe n).symm (PU.pe n p) = p := ContinuousLinearEquiv.symm_apply_apply _ _
  have h' : DifferentiableAt ℝ F ((PU.pe n).symm (PU.pe n p)) := by rwa [e]
  have hh := (h'.hasFDerivAt.comp (PU.pe n p) ((PU.pe n).symm.hasFDerivAt)).fderiv
  unfold d1
  rw [hh, e]
  simp [PU.pe_symm_axis]

theorem d1_blockMetric (g₁ g₂ : MetricField n) (p : P n)
    (h₁ : ∀ i j, DifferentiableAt ℝ (fun x => g₁ x i j) p.1)
    (h₂ : ∀ i j, DifferentiableAt ℝ (fun x => g₂ x i j) p.2) (a i j : Fin n ⊕ Fin n) :
    d1 (fun z => blockMetric g₁ g₂ z (finSumFinEquiv i) (finSumFinEquiv j))
        (finSumFinEquiv a) (PU.pe n p) =
      match a, i, j with
      | Sum.inl a, Sum.inl i, Sum.inl j => d1 (fun z => g₁ z i j) a p.1
      | Sum.inr a, Sum.inr i, Sum.inr j => d1 (fun z => g₂ z i j) a p.2
      | _, _, _ => 0 := by
  have hfun : (fun z => blockMetric g₁ g₂ z (finSumFinEquiv i) (finSumFinEquiv j)) =
      (fun p : P n => Matrix.fromBlocks (g₁ p.1) 0 0 (g₂ p.2) i j) ∘ (PU.pe n).symm := by
    funext z
    obtain ⟨q, rfl⟩ := (PU.pe n).surjective z
    rw [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply, blockMetric_entries]
  rw [hfun]
  cases i <;> cases j
  · rename_i i j
    have hd := (h₁ i j).hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
    simp only [Matrix.fromBlocks_apply₁₁]
    change HasFDerivAt (fun q : P n => g₁ q.1 i j) _ p at hd
    rw [d1_comp_pe_symm_real hd.differentiableAt, hd.fderiv]
    cases a <;> simp [PU.dirv, d1]
  · simp [Matrix.fromBlocks_apply₁₂, Function.comp_def, d1]
  · simp [Matrix.fromBlocks_apply₂₁, Function.comp_def, d1]
  · rename_i i j
    have hd := (h₂ i j).hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
    simp only [Matrix.fromBlocks_apply₂₂]
    change HasFDerivAt (fun q : P n => g₂ q.2 i j) _ p at hd
    rw [d1_comp_pe_symm_real hd.differentiableAt, hd.fderiv]
    cases a <;> simp [PU.dirv, d1]

theorem christoffel_blockMetric (g₁ g₂ : MetricField n) (p : P n)
    (h₁ : (g₁ p.1).det ≠ 0) (h₂ : (g₂ p.2).det ≠ 0)
    (hd₁ : ∀ i j, DifferentiableAt ℝ (fun x => g₁ x i j) p.1)
    (hd₂ : ∀ i j, DifferentiableAt ℝ (fun x => g₂ x i j) p.2) (a i j : Fin n ⊕ Fin n) :
    christoffel (blockMetric g₁ g₂) (PU.pe n p)
      (finSumFinEquiv a) (finSumFinEquiv i) (finSumFinEquiv j) =
      match a, i, j with
      | Sum.inl a, Sum.inl i, Sum.inl j => christoffel g₁ p.1 a i j
      | Sum.inr a, Sum.inr i, Sum.inr j => christoffel g₂ p.2 a i j
      | _, _, _ => 0 := by
  conv_lhs =>
    unfold christoffel
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  cases a <;> cases i <;> cases j <;>
    simp only [blockMetric_inv_entries g₁ g₂ p h₁ h₂,
      d1_blockMetric g₁ g₂ p hd₁ hd₂, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
      mul_zero, sub_self, add_zero, zero_add, Finset.sum_const_zero, christoffel]

theorem chr_blockMetric (g₁ g₂ : MetricField n) (p : P n)
    (h₁ : (g₁ p.1).det ≠ 0) (h₂ : (g₂ p.2).det ≠ 0)
    (hd₁ : ∀ i j, DifferentiableAt ℝ (fun x => g₁ x i j) p.1)
    (hd₂ : ∀ i j, DifferentiableAt ℝ (fun x => g₂ x i j) p.2) (U V : P n) :
    chr (blockMetric g₁ g₂) (PU.pe n p) (PU.pe n U) (PU.pe n V) =
      PU.pe n (chr g₁ p.1 U.1 V.1, chr g₂ p.2 U.2 V.2) := by
  ext a
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
  conv_lhs =>
    rw [D1.cc_chr_apply, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    arg 1
    enter [2, i]
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  conv_lhs =>
    arg 2
    enter [2, i]
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  cases a <;> simp only [christoffel_blockMetric g₁ g₂ p h₁ h₂ hd₁ hd₂,
    zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  · rw [show finSumFinEquiv (Sum.inl _) = Fin.castAdd n _ from rfl, PU.pe_castAdd, D1.cc_chr_apply]
    simp only [show ∀ i : Fin n, finSumFinEquiv (Sum.inl i) = Fin.castAdd n i from fun _ => rfl,
      PU.pe_castAdd]
  · rw [show finSumFinEquiv (Sum.inr _) = Fin.natAdd n _ from rfl, PU.pe_natAdd, D1.cc_chr_apply]
    simp only [show ∀ i : Fin n, finSumFinEquiv (Sum.inr i) = Fin.natAdd n i from fun _ => rfl,
      PU.pe_natAdd]

private theorem fderiv_comp_pe_symm_real {F : P n → ℝ} {p : P n}
    (h : DifferentiableAt ℝ F p) (U : P n) :
    fderiv ℝ (F ∘ (PU.pe n).symm) (PU.pe n p) (PU.pe n U) = fderiv ℝ F p U := by
  have e : (PU.pe n).symm (PU.pe n p) = p := ContinuousLinearEquiv.symm_apply_apply _ _
  have h' : DifferentiableAt ℝ F ((PU.pe n).symm (PU.pe n p)) := by rwa [e]
  have hh := (h'.hasFDerivAt.comp (PU.pe n p) ((PU.pe n).symm.hasFDerivAt)).fderiv
  rw [hh, e]
  simp

theorem covHess_blockMetric (g₁ g₂ : MetricField n) {F : P n → ℝ} {p : P n}
    (hF : ContDiffAt ℝ 2 F p) (h₁ : (g₁ p.1).det ≠ 0) (h₂ : (g₂ p.2).det ≠ 0)
    (hd₁ : ∀ i j, DifferentiableAt ℝ (fun x => g₁ x i j) p.1)
    (hd₂ : ∀ i j, DifferentiableAt ℝ (fun x => g₂ x i j) p.2) (U V : E n) :
    covHess (blockMetric g₁ g₂) (F ∘ (PU.pe n).symm) (PU.pe n p)
      (fun i => PU.pe n (U,V) i) (fun i => PU.pe n (U,V) i) =
      prodHess g₁ g₂ F p U V := by
  let w : P n := (U, V)
  let f : E (n + n) → ℝ := F ∘ (PU.pe n).symm
  have hd : ContDiffAt ℝ 2 f (PU.pe n p) := by
    have hf : ContDiffAt ℝ 2 F ((PU.pe n).symm (PU.pe n p)) := by
      rwa [ContinuousLinearEquiv.symm_apply_apply]
    exact hf.comp _ (PU.pe n).symm.contDiff.contDiffAt
  rw [Construct.covHess_eq_fderiv _ hd]
  unfold prodHess
  rw [chr_blockMetric g₁ g₂ p h₁ h₂ hd₁ hd₂,
    fderiv_comp_pe_symm_real (hF.differentiableAt (by norm_num))]
  have hder : DifferentiableAt ℝ (fun p => fderiv ℝ F p w) p :=
    ((hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero
  have hev :
      (fun z => fderiv ℝ f z (PU.pe n w)) =ᶠ[nhds (PU.pe n p)]
        (fun q => fderiv ℝ F q w) ∘ (PU.pe n).symm := by
    have hne : ∀ᶠ q in nhds p, ContDiffAt ℝ 2 F q := hF.eventually (by simp)
    have hsymm : ContinuousAt (PU.pe n).symm (PU.pe n p) :=
      (PU.pe n).symm.continuous.continuousAt
    filter_upwards [hsymm.eventually (by
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact hne)] with z hz
    obtain ⟨q, rfl⟩ := (PU.pe n).surjective z
    simp only [ContinuousLinearEquiv.symm_apply_apply] at hz
    simp only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
    exact fderiv_comp_pe_symm_real (hz.differentiableAt (by norm_num)) w
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) (PU.pe n p) :=
    (hd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hclm := (hf'.hasFDerivAt.clm_apply (hasFDerivAt_const (PU.pe n w) (PU.pe n p))).fderiv
  have hh :
      fderiv ℝ (fun z => fderiv ℝ f z (PU.pe n w)) (PU.pe n p) (PU.pe n w) =
        fderiv ℝ (fderiv ℝ f) (PU.pe n p) (PU.pe n w) (PU.pe n w) := by rw [hclm]; simp
  change fderiv ℝ (fderiv ℝ f) (PU.pe n p) (PU.pe n w) (PU.pe n w) - _ = _
  rw [← hh, hev.fderiv_eq, fderiv_comp_pe_symm_real hder]

end LocalCalderon.Thm21.Geom.Energy
