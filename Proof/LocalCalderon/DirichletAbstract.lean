module

public import TauCeti.Analysis.Fredholm.CompactPerturbation
public import TauCeti.Analysis.Fredholm.Adjoint
public import TauCeti.Analysis.InnerProductSpace.Coercive
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import Mathlib

/-! Abstract Gårding–Fredholm alternative on a complex Hilbert space.  If `A + Q` is coercive
for a compact `Q`, then `A` is Fredholm of index zero, `ker A` and `ker A†` are finite dimensional
of equal dimension and `range A = (ker A†)ᗮ`. -/

@[expose] public section
noncomputable section
namespace LocalCalderon
open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A coercive operator plus a compact operator is Fredholm of index zero. -/
theorem isFredholm_index_zero_of_garding (A Q : H →L[ℂ] H) (hQ : IsCompactOperator Q)
    {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ z, c * ‖z‖ ^ 2 ≤ RCLike.re ⟪(A + Q) z, z⟫_ℂ) :
    A.IsFredholm ∧ A.index = 0 := by
  have hinv : (A + Q).IsInvertible :=
    ContinuousLinearMap.isInvertible_of_coercive (A + Q) hc hcoer
  obtain ⟨e, he⟩ := hinv
  have hS : (A + Q).IsFredholm := by
    rw [← he]; exact e.isFredholm
  have hQ' : IsCompactOperator (-Q : H →L[ℂ] H) := by
    simpa only [FunLike.coe_neg] using hQ.neg
  have hrw : A = (A + Q) + (-Q) := by abel
  have hF : A.IsFredholm := by
    rw [hrw]; exact hS.add_of_isCompactOperator hQ'
  refine ⟨hF, ?_⟩
  rw [hrw, ContinuousLinearMap.index_add_of_isCompactOperator hS hQ', ← he]
  exact e.index_eq_zero

/-- The Fredholm alternative for a Gårding operator. -/
theorem fredholm_alternative_of_garding (A Q : H →L[ℂ] H) (hQ : IsCompactOperator Q)
    {c : ℝ} (hc : 0 < c)
    (hcoer : ∀ z, c * ‖z‖ ^ 2 ≤ RCLike.re ⟪(A + Q) z, z⟫_ℂ) :
    FiniteDimensional ℂ (LinearMap.ker (A : H →ₗ[ℂ] H)) ∧
    FiniteDimensional ℂ (LinearMap.ker ((ContinuousLinearMap.adjoint A) : H →ₗ[ℂ] H)) ∧
    Module.finrank ℂ (LinearMap.ker (A : H →ₗ[ℂ] H)) =
      Module.finrank ℂ (LinearMap.ker ((ContinuousLinearMap.adjoint A) : H →ₗ[ℂ] H)) ∧
    (∀ f : H, (∃ u, A u = f) ↔ ∀ w, ContinuousLinearMap.adjoint A w = 0 → ⟪w, f⟫_ℂ = 0) := by
  obtain ⟨hF, h0⟩ := isFredholm_index_zero_of_garding A Q hQ hc hcoer
  have hFad := hF.adjoint
  have hk1 : FiniteDimensional ℂ (LinearMap.ker (A : H →ₗ[ℂ] H)) := hF.finite_ker
  have hk2 : FiniteDimensional ℂ (LinearMap.ker ((ContinuousLinearMap.adjoint A) : H →ₗ[ℂ] H)) :=
    hFad.finite_ker
  refine ⟨hk1, hk2, ?_, ?_⟩
  · have h0' := h0
    rw [ContinuousLinearMap.index_eq_finrank_sub] at h0'
    have e := LinearEquiv.finrank_eq
      (ContinuousLinearMap.cokerEquivKerAdjoint A hF.isClosed_range).toLinearEquiv
    omega
  · intro f
    have hr := ContinuousLinearMap.range_eq_orthogonal_ker_adjoint_of_isClosed_range A
      hF.isClosed_range
    have : f ∈ LinearMap.range (A : H →ₗ[ℂ] H) ↔
        f ∈ (LinearMap.ker ((ContinuousLinearMap.adjoint A) : H →ₗ[ℂ] H))ᗮ := by rw [hr]
    simp only [LinearMap.mem_range, Submodule.mem_orthogonal, LinearMap.mem_ker] at this
    simpa using this

open InnerProductSpace in
/-- The bounded linear operator representing the sesquilinear form `(v, u) ↦ B u (σ v)`:
`⟪bilinOp σ B v, w⟫ = B w (σ v)`. -/
def bilinOp (σ : H ≃ₗᵢ⋆[ℂ] H) (B : H →L[ℂ] H →L[ℂ] ℂ) : H →L[ℂ] H :=
  continuousLinearMapOfBilin
    ((B.flip).comp (σ.toContinuousLinearEquiv : H →SL[starRingEnd ℂ] H))

theorem inner_bilinOp (σ : H ≃ₗᵢ⋆[ℂ] H) (B : H →L[ℂ] H →L[ℂ] ℂ) (v w : H) :
    ⟪bilinOp σ B v, w⟫_ℂ = B w (σ v) := by
  unfold bilinOp
  rw [InnerProductSpace.continuousLinearMapOfBilin_apply]
  rfl

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

section Bilinear
variable (σ : H ≃ₗᵢ⋆[ℂ] H) (B : H →L[ℂ] H →L[ℂ] ℂ)

theorem inner_adjoint_bilinOp (u w : H) :
    ⟪ContinuousLinearMap.adjoint (bilinOp σ B) u, w⟫_ℂ = starRingEnd ℂ (B u (σ w)) := by
  rw [ContinuousLinearMap.adjoint_inner_left, ← inner_conj_symm, inner_bilinOp]

theorem adjoint_bilinOp_eq_zero_iff (hσ : ∀ u, σ (σ u) = u) (u : H) :
    ContinuousLinearMap.adjoint (bilinOp σ B) u = 0 ↔ ∀ v, B u v = 0 := by
  constructor
  · intro h v
    have := inner_adjoint_bilinOp σ B u (σ v)
    rw [h, hσ, inner_zero_left] at this
    simpa using this.symm
  · intro h
    apply ext_inner_right ℂ
    intro w
    rw [inner_adjoint_bilinOp, h, inner_zero_left]
    simp

theorem bilinOp_eq_zero_iff (hσ : ∀ u, σ (σ u) = u) (x : H) :
    bilinOp σ B (σ x) = 0 ↔ ∀ u, B u x = 0 := by
  constructor
  · intro h u
    have := inner_bilinOp σ B (σ x) u
    rw [h, hσ, inner_zero_left] at this
    exact this.symm
  · intro h
    apply ext_inner_right ℂ
    intro u
    rw [inner_bilinOp, hσ, h, inner_zero_left]

end Bilinear

/-- **Abstract bilinear Fredholm alternative.** Let `σ` be a conjugation on the complex Hilbert
space `H`, `B` a bounded complex *bilinear* form with a Gårding inequality
`c‖z‖² ≤ Re B z (σ z) + C‖K z‖²` for a compact `K`.  Then the left and right kernels of `B` have a
common finite dimension `k`, with bases `z`, `w`, and `B u = ℓ` is solvable exactly when
`ℓ` kills the right kernel. -/
theorem bilinear_fredholm_alternative (σ : H ≃ₗᵢ⋆[ℂ] H) (hσ : ∀ u, σ (σ u) = u)
    (B : H →L[ℂ] H →L[ℂ] ℂ) (K : H →L[ℂ] G) (hK : IsCompactOperator K) {c C : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C)
    (hG : ∀ z, c * ‖z‖ ^ 2 ≤ (B z (σ z)).re + C * ‖K z‖ ^ 2) :
    ∃ (k : ℕ) (z w : Fin k → H),
      (∀ i v, B (z i) v = 0) ∧ LinearIndependent ℂ z ∧
      (∀ u, (∀ v, B u v = 0) → ∃ a : Fin k → ℂ, u = ∑ i, a i • z i) ∧
      (∀ i u, B u (w i) = 0) ∧ LinearIndependent ℂ w ∧
      (∀ x, (∀ u, B u x = 0) → ∃ a : Fin k → ℂ, x = ∑ i, a i • w i) ∧
      ∀ ℓ : H →L[ℂ] ℂ, (∃ u, ∀ v, B u v = ℓ v) ↔ ∀ i, ℓ (w i) = 0 := by
  set A' := bilinOp σ B with hA'
  set Q : H →L[ℂ] H := ((C : ℝ) : ℂ) • (ContinuousLinearMap.adjoint K ∘L K) with hQdef
  have hQc : IsCompactOperator Q :=
    (hK.clm_comp (ContinuousLinearMap.adjoint K)).smul _
  have hQapply : ∀ z, Q z = ((C : ℝ) : ℂ) • ContinuousLinearMap.adjoint K (K z) := fun z => rfl
  have hQinner : ∀ z, ⟪Q z, z⟫_ℂ = ((C * ‖K z‖ ^ 2 : ℝ) : ℂ) := by
    intro z
    rw [hQapply, inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
      inner_self_eq_norm_sq_to_K]
    simp
  have hQadj : ContinuousLinearMap.adjoint Q = Q := by
    ext z
    apply ext_inner_right ℂ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_left, hQapply, hQapply, inner_smul_right,
      inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_right]
    simp
  have hcoer : ∀ z, c * ‖z‖ ^ 2 ≤ RCLike.re ⟪(A' + Q) z, z⟫_ℂ := by
    intro z
    have h1 : ⟪(A' + Q) z, z⟫_ℂ = B z (σ z) + ((C * ‖K z‖ ^ 2 : ℝ) : ℂ) := by
      rw [show (A' + Q) z = A' z + Q z from rfl, inner_add_left, hA', inner_bilinOp, hQinner]
    rw [h1, RCLike.re_to_complex, Complex.add_re, Complex.ofReal_re]
    exact hG z
  have hcoer' : ∀ z, c * ‖z‖ ^ 2 ≤
      RCLike.re ⟪(ContinuousLinearMap.adjoint A' + Q) z, z⟫_ℂ := by
    intro z
    have : ContinuousLinearMap.adjoint A' + Q = ContinuousLinearMap.adjoint (A' + Q) := by
      rw [map_add, hQadj]
    rw [this, ContinuousLinearMap.adjoint_inner_left, inner_re_symm]
    exact hcoer z
  set T := ContinuousLinearMap.adjoint A' with hT
  obtain ⟨hk1, hk2, hdim, hsolv⟩ := fredholm_alternative_of_garding T Q hQc hc hcoer'
  rw [hT, ContinuousLinearMap.adjoint_adjoint] at hdim hsolv hk2
  -- kernels
  have hkerT : ∀ u, u ∈ LinearMap.ker (T : H →ₗ[ℂ] H) ↔ ∀ v, B u v = 0 := fun u => by
    rw [LinearMap.mem_ker]; exact adjoint_bilinOp_eq_zero_iff σ B hσ u
  have hkerA : ∀ x, x ∈ LinearMap.ker (A' : H →ₗ[ℂ] H) ↔ ∀ u, B u (σ x) = 0 := fun x => by
    rw [LinearMap.mem_ker]
    constructor
    · intro h u
      have := (bilinOp_eq_zero_iff σ B hσ (σ x)).1 (by rw [hσ]; exact h) u
      exact this
    · intro h
      have := (bilinOp_eq_zero_iff σ B hσ (σ x)).2 h
      rwa [hσ] at this
  have hdim' : Module.finrank ℂ (LinearMap.ker (A' : H →ₗ[ℂ] H)) =
      Module.finrank ℂ (LinearMap.ker (T : H →ₗ[ℂ] H)) := hdim.symm
  let k := Module.finrank ℂ (LinearMap.ker (T : H →ₗ[ℂ] H))
  let bT := Module.finBasis ℂ (LinearMap.ker (T : H →ₗ[ℂ] H))
  let bA := Module.finBasisOfFinrankEq ℂ (LinearMap.ker (A' : H →ₗ[ℂ] H)) hdim'
  refine ⟨k, fun i => (bT i : H), fun i => σ (bA i : H), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i v
    exact (hkerT _).1 (bT i).2 v
  · exact (bT.linearIndependent).map' (LinearMap.ker (T : H →ₗ[ℂ] H)).subtype
      (Submodule.ker_subtype _)
  · intro u hu
    have hu' : u ∈ LinearMap.ker (T : H →ₗ[ℂ] H) := (hkerT u).2 hu
    refine ⟨fun i => bT.repr ⟨u, hu'⟩ i, ?_⟩
    have := congrArg Subtype.val (bT.sum_repr ⟨u, hu'⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at this
    exact this.symm
  · intro i u
    have h := (hkerA (bA i : H)).1 (bA i).2 u
    exact h
  · rw [Fintype.linearIndependent_iff]
    intro a ha i
    have h1 : σ (∑ i, (starRingEnd ℂ) (a i) • (bA i : H)) = σ 0 := by
      simpa [map_sum, LinearIsometryEquiv.map_smulₛₗ] using ha
    have h2 : ∑ i, (starRingEnd ℂ) (a i) • (bA i : H) = 0 := σ.injective h1
    have h3 : ∑ i, (starRingEnd ℂ) (a i) • bA i = 0 := Subtype.ext (by simpa using h2)
    have := Fintype.linearIndependent_iff.1 bA.linearIndependent _ h3 i
    simpa using this
  · intro x hx
    have hmem : σ x ∈ LinearMap.ker (A' : H →ₗ[ℂ] H) :=
      (hkerA (σ x)).2 (fun u => by rw [hσ]; exact hx u)
    refine ⟨fun i => starRingEnd ℂ (bA.repr ⟨σ x, hmem⟩ i), ?_⟩
    have h := congrArg Subtype.val (bA.sum_repr ⟨σ x, hmem⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h
    calc x = σ (σ x) := (hσ x).symm
      _ = σ (∑ i, bA.repr ⟨σ x, hmem⟩ i • (bA i : H)) := by rw [h]
      _ = _ := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => map_smulₛₗ σ _ _
  · intro ℓ
    let ℓ' : H →L[ℂ] ℂ :=
      { toFun := fun w => starRingEnd ℂ (ℓ (σ w))
        map_add' := by intro x y; simp
        map_smul' := by
          intro c x
          show starRingEnd ℂ (ℓ (σ (c • x))) = c • starRingEnd ℂ (ℓ (σ x))
          rw [map_smulₛₗ σ, map_smul, smul_eq_mul, map_mul, Complex.conj_conj, smul_eq_mul]
        cont := Complex.continuous_conj.comp (ℓ.continuous.comp σ.continuous) }
    set f := (InnerProductSpace.toDual ℂ H).symm ℓ' with hf
    have hfw : ∀ w, ⟪f, w⟫_ℂ = starRingEnd ℂ (ℓ (σ w)) := fun w =>
      InnerProductSpace.toDual_symm_apply (y := ℓ') (x := w)
    have key : (∃ u, ∀ v, B u v = ℓ v) ↔ ∃ u, T u = f := by
      constructor
      · rintro ⟨u, hu⟩
        refine ⟨u, ext_inner_right ℂ fun w => ?_⟩
        rw [hT, inner_adjoint_bilinOp, hfw, hu]
      · rintro ⟨u, hu⟩
        refine ⟨u, fun v => ?_⟩
        have := inner_adjoint_bilinOp σ B u (σ v)
        rw [← hT, hu, hfw, hσ] at this
        exact ((starRingEnd ℂ).injective this).symm
    rw [key, hsolv f]
    have hinner : ∀ w, ⟪w, f⟫_ℂ = ℓ (σ w) := fun w => by
      rw [← inner_conj_symm, hfw, Complex.conj_conj]
    constructor
    · intro h i
      have := h (bA i : H) (LinearMap.mem_ker.1 (bA i).2)
      rwa [hinner] at this
    · intro h x hx
      rw [hinner]
      have hmem : x ∈ LinearMap.ker (A' : H →ₗ[ℂ] H) := LinearMap.mem_ker.2 hx
      have e := congrArg Subtype.val (bA.sum_repr ⟨x, hmem⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at e
      rw [← e, map_sum, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smulₛₗ σ, map_smul, h i, smul_zero]

end LocalCalderon
