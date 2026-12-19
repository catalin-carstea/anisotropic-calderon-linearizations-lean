module

public import Proof.LocalCalderon.GlobalT11FieldExtension
import Proof.LocalCalderon.CollarD1CoreHess
import Proof.LocalCalderon.GlobalPatchG3Gram
import Proof.LocalCalderon.GlobalPatchG3Test
import Proof.LocalCalderon.Thm21LeavesMag
import Proof.LocalCalderon.GlobalPatchG5Adm
import Proof.LocalCalderon.GlobalG6Forcing
import Proof.LocalCalderon.CollarF1Density
import Proof.LocalCalderon.GlobalT13LieChart
import Proof.LocalCalderon.GlobalT10Field
import Proof.LocalCalderon.GlobalPatchG5
import TauCeti.MeasureTheory.Function.Jacobian
public import Proof.LocalCalderon.GlobalT1FormChart
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.WeakDeriv.IntegrationByParts
import TauCeti.Analysis.Sobolev.Leibniz
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Global
open Matrix Set MeasureTheory Filter TopologicalSpace
open scoped Matrix Manifold ContDiff Topology
open LocalCalderon.Thm21

variable {n : ℕ}

/-- The variation of the inverse metric times the volume density, before
multiplication by the volume density. -/
def contactVariation (G K : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ((G⁻¹ * K).trace / 2) • G⁻¹ - G⁻¹ * K * G⁻¹

theorem contactVariation_transpose {G K : Matrix (Fin n) (Fin n) ℝ}
    (hG : Gᵀ = G) (hK : Kᵀ = K) :
    (contactVariation G K)ᵀ = contactVariation G K := by
  unfold contactVariation
  simp only [transpose_sub, transpose_smul, transpose_mul, transpose_nonsing_inv, hG, hK,
    Matrix.mul_assoc]

/-- Matrix of the inverse-metric variation in two bases. -/
theorem contactVariation_change_basis {F G K : Matrix (Fin n) (Fin n) ℝ}
    (hF : IsUnit F.det) (hK : Kᵀ = K) :
    F * contactVariation (Fᵀ * G * F) (Fᵀ * K * F) * Fᵀ = contactVariation G K := by
  let P := (Fᵀ * G * F)⁻¹
  have hP : F * P * Fᵀ = G⁻¹ := T1Form.frame_inv F G hF
  have hKs : (Fᵀ * K * F)ᵀ = Fᵀ * K * F := by
    rw [transpose_mul, transpose_mul, transpose_transpose, hK, Matrix.mul_assoc]
  have htr := T1Form.trace_change F G K hF hK
  rw [T1Form.sum_eq_trace, T1Form.sum_eq_trace, hKs, hK] at htr
  unfold contactVariation
  rw [htr, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hP]
  have hquad : F * (P * (Fᵀ * K * F) * P) * Fᵀ = (F * P * Fᵀ) * K * (F * P * Fᵀ) := by
    simp only [Matrix.mul_assoc]
  rw [hquad, hP]

theorem contactVariation_add (G K L : Matrix (Fin n) (Fin n) ℝ) :
    contactVariation G (K + L) = contactVariation G K + contactVariation G L := by
  simp only [contactVariation, Matrix.mul_add, Matrix.add_mul, trace_add, add_div, add_smul]
  abel

theorem contactVariation_smul (G K : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    contactVariation G (t • K) = t • contactVariation G K := by
  simp only [contactVariation, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul,
    smul_sub, smul_smul, mul_div_assoc]

theorem contactVariation_sum {ι : Type*} (s : Finset ι) (G : Matrix (Fin n) (Fin n) ℝ)
    (K : ι → Matrix (Fin n) (Fin n) ℝ) :
    contactVariation G (∑ a ∈ s, K a) = ∑ a ∈ s, contactVariation G (K a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [contactVariation]
  | insert a s ha ih => simp [Finset.sum_insert ha, contactVariation_add, ih]

/-- The derivative terms in the Lie variation of an inverse-metric density. -/
theorem contactVariation_metricJet {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : IsUnit G.det) (A : Matrix (Fin n) (Fin n) ℝ) :
    contactVariation G (Aᵀ * G + G * A) =
      A.trace • G⁻¹ - A * G⁻¹ - G⁻¹ * Aᵀ := by
  have hleft : G⁻¹ * (Aᵀ * G + G * A) = G⁻¹ * Aᵀ * G + A := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc G⁻¹ G A,
      Matrix.nonsing_inv_mul _ hG, one_mul]
  have htr : (G⁻¹ * Aᵀ * G).trace = A.trace := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hG, one_mul, trace_transpose]
  have htrace : (G⁻¹ * (Aᵀ * G + G * A)).trace / 2 = A.trace := by
    rw [hleft, trace_add, htr]
    ring
  unfold contactVariation
  rw [htrace, hleft, Matrix.add_mul, Matrix.mul_assoc (G⁻¹ * Aᵀ),
    Matrix.mul_nonsing_inv _ hG, mul_one]
  abel

set_option backward.isDefEq.respectTransparency false in
/-- A metric derivative enters the density derivative through the same linear matrix map. -/
theorem contactVariation_density_derivative {G : E n → Matrix (Fin n) (Fin n) ℝ} {x : E n}
    (hG : ∀ a b, DifferentiableAt ℝ (fun y => G y a b) x) (hdet : 0 < (G x).det)
    (a₀ i j : Fin n) :
    d1 (fun y => Dg G y i j) a₀ x =
      Jg G x * contactVariation (G x) (fun r s => d1 (fun y => G y r s) a₀ x) i j := by
  have hprod := Thm21.Geom.Energy.d1_mul_real (Thm21.Geom.Energy.differentiableAt_Jg hG hdet)
    (Thm21.Geom.D1.differentiableAt_inv_entry hG hdet.ne' i j) a₀
  change d1 (fun y => Dg G y i j) a₀ x = _
  rw [show (fun y => Dg G y i j) = fun y => Jg G y * (G y)⁻¹ i j from rfl, hprod,
    Thm21.Geom.Energy.d1_Jg hG hdet, Thm21.Geom.D1.d1_inv_entry hG hdet.ne']
  simp only [contactVariation, trace, Matrix.diag, Matrix.mul_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul]
  change (Jg G x / 2 * ∑ p, ∑ q, (G x)⁻¹ p q * d1 (fun y => G y q p) a₀ x) * (G x)⁻¹ i j +
      Jg G x * -(∑ p, ∑ q, (G x)⁻¹ i p * d1 (fun y => G y p q) a₀ x * (G x)⁻¹ q j) =
    Jg G x * ((∑ p, ∑ q, (G x)⁻¹ p q * d1 (fun y => G y q p) a₀ x) / 2 * (G x)⁻¹ i j -
      ∑ s, (∑ b, (G x)⁻¹ i b * d1 (fun y => G y b s) a₀ x) * (G x)⁻¹ s j)
  have hswap :
      (∑ s, (∑ b, (G x)⁻¹ i b * d1 (fun y => G y b s) a₀ x) * (G x)⁻¹ s j) =
      (∑ b, ∑ s, (G x)⁻¹ i b * d1 (fun y => G y b s) a₀ x * (G x)⁻¹ s j) := by
    simp_rw [Finset.sum_mul]
    exact Finset.sum_comm
  rw [hswap]
  ring

/-- Vanishing of the density variation forces vanishing of the residual tensor in
dimension at least three. -/
theorem contactVariation_eq_zero (hn : 3 ≤ n) {G K : Matrix (Fin n) (Fin n) ℝ}
    (hG : IsUnit G.det) (h : contactVariation G K = 0) :
    K = 0 := by
  let t := (G⁻¹ * K).trace / 2
  have he : t • G⁻¹ = G⁻¹ * K * G⁻¹ := sub_eq_zero.mp h
  have hK : t • G = K := by
    have H := congrArg (fun A => G * A * G) he
    change G * (t • G⁻¹) * G = G * (G⁻¹ * K * G⁻¹) * G at H
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_nonsing_inv _ hG, one_mul] at H
    rw [← Matrix.mul_assoc G (G⁻¹ * K) G⁻¹, ← Matrix.mul_assoc G G⁻¹ K,
      Matrix.mul_nonsing_inv _ hG, one_mul, Matrix.mul_assoc K,
      Matrix.nonsing_inv_mul _ hG, mul_one] at H
    exact H
  have ht : (G⁻¹ * K).trace = t * n := by
    rw [← hK, Matrix.mul_smul, Matrix.nonsing_inv_mul _ hG, trace_smul, trace_one, Fintype.card_fin]
    rfl
  have htwo : (G⁻¹ * K).trace = 2 * t := by dsimp [t]; ring
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have ht₀ : t = 0 := by
    rw [htwo] at ht
    have hmul : t * ((n : ℝ) - 2) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_right (by linarith)
  rw [← hK, ht₀, zero_smul]

/-- A smooth coefficient column with vanishing weak divergence has zero divergence
everywhere on the coordinate domain. -/
theorem contact_smooth_div_eq_zero {U : TopologicalSpace.Opens (E n)}
    {D : Fin n → E n → ℝ} (hD : ∀ i, ContDiffOn ℝ ∞ (D i) U)
    (hweak : ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∑ i, ∫ x, d1 φ i x * D i x) = 0)
    {x : E n} (hx : x ∈ U) :
    (∑ i, d1 (D i) i x) = 0 := by
  let T (x : E n) := ∑ i, d1 (D i) i x
  have hdc (i : Fin n) : ContinuousOn (d1 (D i) i) U :=
    (((hD i).fderiv_of_isOpen (m := 0) U.isOpen (by simp)).clm_apply contDiffOn_const).continuousOn
  have hT : ContinuousOn T U := continuousOn_finsetSum _ fun i _ => hdc i
  have hder (i : Fin n) : TauCeti.HasWeakLineDerivOn volume U (D i) (d1 (D i) i) (axis i) :=
    ((hD i).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).hasWeakFDerivOn_fderiv.hasWeakLineDerivOn (axis i)
  have haz := U.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hT.locallyIntegrableOn U.isOpen.measurableSet) fun φ hφ hc hs => by
    have hint (i : Fin n) := (hder i).integrable_smul hφ.continuous hc hs
    have he (i : Fin n) := (hder i).integral_fderiv_smul_eq_neg_integral_smul
      (hφ.of_le (by simp)) hc hs
    have ht : (∫ x, φ x • T x) = ∑ i, ∫ x, φ x • d1 (D i) i x := by
      simp only [T, Finset.smul_sum]
      exact integral_finsetSum _ fun i _ => hint i
    rw [ht]
    have hwt := hweak φ hφ hc hs
    simp only [d1, ← smul_eq_mul, he] at hwt
    exact neg_eq_zero.mp (by simpa only [d1, Finset.sum_neg_distrib] using hwt)
  have heq : T =ᵐ[volume.restrict (U : Set (E n))] 0 :=
    (ae_restrict_iff' U.isOpen.measurableSet).2 haz
  exact Measure.eqOn_open_of_ae_eq heq U.isOpen hT continuousOn_const hx

/-- The divergence of a weak divergence of an antisymmetric array vanishes.
The sum is finite, so the proof uses only one weak integration by parts. -/
theorem contact_doubleDiv_antisymm {U : TopologicalSpace.Opens (E n)}
    {F D : Fin n → Fin n → E n → ℝ}
    (hD : ∀ i j, TauCeti.HasWeakLineDerivOn volume U (F i j) (D i j) (axis j))
    (hF : ∀ i j, F i j = fun x => -F j i x)
    {φ : E n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ U) :
    (∑ i, ∑ j, ∫ x, d1 φ i x • D i j x) = 0 := by
  have hsm (i : Fin n) : ContDiff ℝ 1 (d1 φ i) :=
    (hφ.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const
  have hs (i : Fin n) : tsupport (d1 φ i) ⊆ tsupport φ := tsupport_fderiv_apply_subset ℝ (axis i)
  have he (i j : Fin n) : (∫ x, d1 φ i x • D i j x) =
      -(∫ x, d2 φ j i x • F i j x) := by
    have h := (hD i j).integral_fderiv_smul_eq_neg_integral_smul
      (hsm i) (hφc.of_isClosed_subset (isClosed_tsupport _) (hs i)) ((hs i).trans hφs)
    change (∫ x, d2 φ j i x • F i j x) = -(∫ x, d1 φ i x • D i j x) at h
    rw [h, neg_neg]
  let A (i j : Fin n) : ℝ := ∫ x, d2 φ j i x • F i j x
  have hskew (i j : Fin n) : A i j = -A j i := by
    rw [← integral_neg]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      rw [hF i j]
      change d2 φ j i x • (-F j i x) = -(d2 φ i j x • F j i x)
      rw [Geom.Construct.d2_symm_real (hφ.of_le (by simp)).contDiffAt (x := x) j i]
      exact smul_neg _ _
  have hsum : (∑ i, ∑ j, A i j) = 0 := by
    have htwice : (∑ i, ∑ j, A i j) = -(∑ i, ∑ j, A i j) := by
      rw [← Finset.sum_neg_distrib]
      simp_rw [← Finset.sum_neg_distrib, ← hskew]
      exact Finset.sum_comm
    linear_combination htwice / 2
  calc
    _ = -(∑ i, ∑ j, A i j) := by simp only [he, A, Finset.sum_neg_distrib]
    _ = 0 := by rw [hsum, neg_zero]

section Chart

variable [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

local notation "J" => 𝓡∂ n
local notation "Ie" => 𝓘(ℝ, E n)
local notation "Rr" => 𝓘(ℝ, ℝ)

/-- Bilinear variation in the preferred basis, in matrix form. -/
theorem variation_matrix (g : Metric n M) (k : Tensor n M)
    (hk : ∀ x v w, k x v w = k x w v) (u v : M → ℝ) (x : M) :
    let G := gram g x
    let K := T1Form.kmat k x
    let a := fun i => (show ℝ from mfderiv J Rr u x (basisAt x i))
    let b := fun i => (show ℝ from mfderiv J Rr v x (basisAt x i))
    variation g k u v x = dotProduct a (contactVariation G K *ᵥ b) := by
  dsimp only
  let G := gram g x
  let K := T1Form.kmat k x
  let a := fun i => (show ℝ from mfderiv J Rr u x (basisAt x i))
  let b := fun i => (show ℝ from mfderiv J Rr v x (basisAt x i))
  have hs : (G⁻¹)ᵀ = G⁻¹ := by rw [transpose_nonsing_inv, gram_symm]
  have hKs : Kᵀ = K := by ext i j; exact hk x _ _
  have hvar : variation g k u v x =
      ((∑ i, ∑ j, G⁻¹ i j * K i j) / 2) * (dotProduct a (G⁻¹ *ᵥ b)) -
        dotProduct (G⁻¹ *ᵥ a) (K *ᵥ (G⁻¹ *ᵥ b)) := by
    unfold variation
    rw [inner_grad_eq]
    have he : (∑ i, ∑ j, G⁻¹ i j * a i * b j) = dotProduct a (G⁻¹ *ᵥ b) := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [he]
    change _ - k x (grad g u x) (grad g v x) = _
    change _ - k x (∑ i, (G⁻¹ *ᵥ a) i • basisAt x i)
      (∑ i, (G⁻¹ *ᵥ b) i • basisAt x i) = _
    rw [T1Form.k_sum_basisAt]
    congr 1
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [K, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [hvar, T1Form.sum_eq_trace, hKs]
  change _ = dotProduct a (contactVariation G K *ᵥ b)
  simp only [contactVariation, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs, smul_eq_mul]
  simp only [transpose_mul, Matrix.mul_assoc, hs, hKs]

/-- Reading the tensor in the actual contact chart. -/
def contactTensorCoeff (k : Tensor n M) (c : CoordPatch n M) (y : E n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => k (c.φ y) (mfderiv Ie J c.φ y (axis i)) (mfderiv Ie J c.φ y (axis j))

set_option backward.isDefEq.respectTransparency false in
/-- The manifold variation read in the contact chart with its pulled-back metric. -/
theorem variation_contact_chart (g : Metric n M) (k : Tensor n M)
    (hk : ∀ x v w, k x v w = k x w v) (c : CoordPatch n M) (u v : M → ℝ)
    {y : E n} (hy : y ∈ c.U) :
    let d (f : M → ℝ) (i : Fin n) :=
      (show ℝ from mfderiv J Rr f (c.φ y) (mfderiv Ie J c.φ y (axis i)))
    variation g k u v (c.φ y) =
      dotProduct (d u) (contactVariation (pullMetric g c.φ y) (contactTensorCoeff k c y) *ᵥ d v) := by
  dsimp only
  let L : E n →L[ℝ] E n := mfderiv Ie J c.φ y
  let F := GP.jacMat L
  let G := gram g (c.φ y)
  let K := T1Form.kmat k (c.φ y)
  let G' := pullMetric g c.φ y
  let K' := contactTensorCoeff k c y
  let d (f : M → ℝ) (i : Fin n) :=
    (show ℝ from mfderiv J Rr f (c.φ y) (basisAt _ i))
  let d' (f : M → ℝ) (i : Fin n) :=
    (show ℝ from mfderiv J Rr f (c.φ y) (L (axis i)))
  have hF : IsUnit F.det := by
    rw [GP.det_jacMat, ← LinearMap.isUnit_iff_isUnit_det]
    have hL := GP.mfderiv_injective c hy
    exact (Module.End.isUnit_iff _).mpr
      ⟨hL, LinearMap.surjective_of_injective (f := L.toLinearMap) hL⟩
  have hframe (i : Fin n) : (L (axis i) : TangentSpace J (c.φ y)) =
      ∑ j, F j i • basisAt (c.φ y) j := eq_sum_basisAt (c.φ y) _
  have hdetG : G' = Fᵀ * G * F := by
    ext i j
    change g.inner (c.φ y) (L (axis i)) (L (axis j)) = _
    rw [hframe i, hframe j, inner_sum_basisAt]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hdetK : K' = Fᵀ * K * F := by
    ext i j
    change k (c.φ y) (L (axis i)) (L (axis j)) = _
    rw [hframe i, hframe j, T1Form.k_sum_basisAt]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hdiff (f : M → ℝ) : d' f = Fᵀ *ᵥ d f := by
    funext i
    change (show ℝ from mfderiv J Rr f (c.φ y) (L (axis i))) = _
    rw [hframe i]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, map_sum, map_smul, smul_eq_mul, d]
  have hK : Kᵀ = K := by ext i j; exact hk _ _ _
  change variation g k u v (c.φ y) = dotProduct (d' u) (contactVariation G' K' *ᵥ d' v)
  rw [hdiff, hdiff, Matrix.mulVec_transpose F (d u), ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hdetG, hdetK]
  rw [contactVariation_change_basis hF hK]
  exact variation_matrix g k hk u v _

set_option backward.isDefEq.respectTransparency false in
/-- A real compactly supported chart test and its pulled-back differential. -/
theorem exists_contact_test [T2Space M] (c : CoordPatch n M)
    {φ : E n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ c.U) :
    ∃ v : M → ℝ, ContMDiff J Rr ∞ v ∧ EqOn v 0 ((J).boundary M) ∧
      tsupport v ⊆ c.φ '' (c.U : Set (E n)) ∧
      ∀ y ∈ (c.U : Set (E n)), ∀ i,
        (show ℝ from mfderiv J Rr v (c.φ y) (mfderiv Ie J c.φ y (axis i))) = d1 φ i y := by
  let ψ (y : E n) : ℂ := (φ y : ℂ)
  have hψ : ContDiff ℝ ∞ ψ := Complex.ofRealCLM.contDiff.comp hφ
  have hψts : tsupport ψ = tsupport φ := by
    unfold tsupport
    congr 1
    ext y
    simp [ψ]
  have hψc : HasCompactSupport ψ := by simpa only [HasCompactSupport, hψts] using hc
  have hψs : tsupport ψ ⊆ c.U := hψts ▸ hs
  let v (p : M) := (GP.testFn c ψ p).re
  have hv : ContMDiff J Rr ∞ v := Complex.reCLM.contDiff.contMDiff.comp (GP.contMDiff_testFn c hψ hψc hψs)
  have hvs : tsupport v ⊆ c.φ '' (c.U : Set (E n)) := by
    refine (closure_mono (fun x hx => ?_) : tsupport v ⊆ tsupport (GP.testFn c ψ)).trans
      ((GP.tsupport_testFn c hψc hψs).trans (image_mono hψs))
    exact fun h => hx (by simp [v, h])
  refine ⟨v, hv, fun p hp => image_eq_zero_of_notMem_tsupport (fun h => disjoint_left.mp
    (J).disjoint_interior_boundary (c.image_interior (hvs h)) hp), hvs, ?_⟩
  intro y hy i
  have hφ' : MDifferentiableAt Ie J c.φ y :=
    ((c.smooth y hy).contMDiffAt (c.U.isOpen.mem_nhds hy)).mdifferentiableAt (by simp)
  have he : v ∘ c.φ =ᶠ[𝓝 y] φ := by
    filter_upwards [c.U.isOpen.mem_nhds hy] with z hz
    simp [v, GP.testFn_apply c ψ hz, ψ]
  have hd : mfderiv Ie Rr (v ∘ c.φ) y = fderiv ℝ φ y := by
    rw [he.mfderiv_eq]
    exact (hφ.differentiable (by simp) y).hasFDerivAt.hasMFDerivAt.mfderiv
  rw [mfderiv_comp y (hv.mdifferentiableAt (by simp)) hφ'] at hd
  exact DFunLike.congr_fun hd (axis i)

omit [IsManifold (𝓡∂ n) ∞ M] in
theorem contact_affine_differential (c : CoordPatch n M) {u : M → ℝ}
    (hu : ContMDiff J Rr ∞ u) (a : Fin n) (b : ℝ)
    (hcoord : ∀ z ∈ (c.U : Set (E n)), u (c.φ z) = z a + b)
    {y : E n} (hy : y ∈ c.U) (i : Fin n) :
    (show ℝ from mfderiv J Rr u (c.φ y) (mfderiv Ie J c.φ y (axis i))) = (axis i : E n) a := by
  let π := EuclideanSpace.proj (𝕜 := ℝ) a
  have hφ' : MDifferentiableAt Ie J c.φ y :=
    ((c.smooth y hy).contMDiffAt (c.U.isOpen.mem_nhds hy)).mdifferentiableAt (by simp)
  have he : u ∘ c.φ =ᶠ[𝓝 y] fun z => π z + b := by
    filter_upwards [c.U.isOpen.mem_nhds hy] with z hz
    exact hcoord z hz
  have hd : mfderiv Ie Rr (u ∘ c.φ) y = π := by
    rw [he.mfderiv_eq]
    exact (π.hasFDerivAt.add_const b).hasMFDerivAt.mfderiv
  rw [mfderiv_comp y (hu.mdifferentiableAt (by simp)) hφ'] at hd
  exact DFunLike.congr_fun hd (axis i)

set_option backward.isDefEq.respectTransparency false in
/-- An affine chart reading of a harmonic solution gives the vanishing divergence
of the corresponding density column. -/
theorem contact_harmonic_column [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ) (c : CoordPatch n M)
    {η u : M → ℝ} (hu : LaplaceSol g μ η u)
    (hη : ∀ y ∈ (c.U : Set (E n)), η (c.φ y) = 0)
    (a : Fin n) (b : ℝ) (hcoord : ∀ y ∈ (c.U : Set (E n)), u (c.φ y) = y a + b)
    {x : E n} (hx : x ∈ c.U) :
    (∑ i, d1 (fun y => Dg (pullMetric g c.φ) y i a) i x) = 0 := by
  let G := pullMetric g c.φ
  have hG : SmoothElliptic (c.U : Set (E n)) G :=
    ⟨GP.pullMetric_contDiffOn g c, fun _ hy => GP.pullMetric_posDef g c hy⟩
  apply contact_smooth_div_eq_zero (fun i => contDiffOn_Dg hG i a) _ hx
  intro φ hφ hc hs
  obtain ⟨v, hv, hvz, hvs, hdv⟩ := exists_contact_test c hφ hc hs
  have hweak := hu.2.2 v hv hvz
  have hz : ∫ p, η p * v p ∂μ = 0 := integral_eq_zero_of_ae (.of_forall fun p => by
    by_cases hp : p ∈ c.φ '' (c.U : Set (E n))
    · obtain ⟨y, hy, rfl⟩ := hp
      simp [hη y hy]
    · simp [image_eq_zero_of_notMem_tsupport (fun h => hp (hvs h))])
  rw [hz] at hweak
  let F (p : M) := g.inner p (grad g u p) (grad g v p)
  have hF : ∀ p ∉ c.φ '' (c.U : Set (E n)), F p = 0 := by
    intro p hp
    have hev : v =ᶠ[𝓝 p] (fun _ => (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.mp (fun h => hp (hvs h))
    have hd : mfderiv J Rr v p = 0 := by rw [hev.mfderiv_eq, mfderiv_const, ContinuousLinearMap.comp_zero]
    have hg0 : grad g v p = 0 := by
      unfold grad
      simp only [hd, zero_apply]
      simp only [mul_zero, Finset.sum_const_zero, zero_smul]
    simp only [F, hg0, map_zero]
  have hpull : (∫ y in (c.U : Set (E n)), Jg G y * F (c.φ y)) = 0 := by
    have heq := integral_patch n M hμ c (fun p => (F p : ℂ))
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => by simp [hF p hp])] at heq
    simp only [← Complex.ofReal_mul, integral_complex_ofReal] at heq
    rw [← Complex.ofReal_inj, ← heq]
    simpa [F] using congrArg Complex.ofReal hweak
  have hpoint (y : E n) (hy : y ∈ c.U) : Jg G y * F (c.φ y) =
      ∑ i, d1 φ i y * Dg G y i a := by
    let α : Form n M := fun p => Complex.ofRealCLM.comp (mfderiv J Rr u p)
    let β : Form n M := fun p => Complex.ofRealCLM.comp (mfderiv J Rr v p)
    have hcontract := congrArg Complex.re (GP.contraction_patch g c β α hy)
    have hdu (i : Fin n) := contact_affine_differential c hu.1 a b hcoord hy i
    change (∑ i, ∑ j, (((gram g (c.φ y))⁻¹ i j : ℝ) : ℂ) *
      ((show ℝ from mfderiv J Rr v (c.φ y) (basisAt _ i)) : ℂ) *
      ((show ℝ from mfderiv J Rr u (c.φ y) (basisAt _ j)) : ℂ)).re =
      (∑ i, ∑ j, (((G y)⁻¹ i j : ℝ) : ℂ) *
      ((show ℝ from mfderiv J Rr v (c.φ y) (mfderiv Ie J c.φ y (axis i))) : ℂ) *
      ((show ℝ from mfderiv J Rr u (c.φ y) (mfderiv Ie J c.φ y (axis j))) : ℂ)).re at hcontract
    have hreal : (∑ i : Fin n, ∑ j : Fin n, (gram g (c.φ y))⁻¹ i j *
        (show ℝ from mfderiv J Rr v (c.φ y) (basisAt _ i)) *
        (show ℝ from mfderiv J Rr u (c.φ y) (basisAt _ j))) =
        ∑ i, ∑ j, (G y)⁻¹ i j * d1 φ i y * (axis j : E n) a := by
      convert hcontract using 1
      · simp [Complex.re_sum, Complex.mul_re, Complex.mul_im]
      · simp only [hdv y hy, hdu]
        norm_cast
    rw [show F (c.φ y) = g.inner (c.φ y) (grad g v (c.φ y)) (grad g u (c.φ y)) from g.symm _ _ _,
      inner_grad_eq, hreal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single a]
    · simp [Dg, axis, G]; ring
    · intro j _ hj
      simp [axis, Ne.symm hj]
    · simp
  have hInt (i : Fin n) : Integrable (fun y => d1 φ i y * Dg G y i a) := by
    have hW : TauCeti.HasWeakLineDerivOn volume c.U (fun y => Dg G y i a)
        (d1 (fun y => Dg G y i a) i) (axis i) :=
      ((contDiffOn_Dg hG i a).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).hasWeakFDerivOn_fderiv.hasWeakLineDerivOn (axis i)
    simpa only [d1, smul_eq_mul] using hW.integrable_fderiv_smul (hφ.of_le (by simp)) hc hs
  rw [← integral_finsetSum _ (fun i _ => hInt i), ← setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact (setIntegral_congr_fun c.U.isOpen.measurableSet hpoint).symm.trans hpull
  · intro y hy
    have hd : fderiv ℝ φ y = 0 := fderiv_of_notMem_tsupport ℝ (fun h => hy (hs h))
    simp [d1, hd]

set_option backward.isDefEq.respectTransparency false in
/-- Tensor coefficients remain locally square integrable after transporting them
to the contact chart. -/
theorem contact_l2_tensor (g : Metric n M) (c : CoordPatch n M)
    {k : Tensor n M} (hk : SymmetricL2 k) (i j : Fin n) :
    LocalL2 (c.U : Set (E n))
      (fun y => k (c.φ y) (mfderiv Ie J c.φ y (axis i)) (mfderiv Ie J c.φ y (axis j))) := by
  apply contact_l2_of_chartPieces c
  intro p K hK hKc
  let e := extChartAt J p
  let F := e ∘ c.φ
  let A (i a : Fin n) (y : E n) := (fderiv ℝ F y (axis i)) a
  have hcont := GP.contDiffOn_chi c p
  have hcoef (i a : Fin n) : ContinuousOn (A i a) (GP.W c p) :=
    (EuclideanSpace.proj a).continuous.comp_continuousOn
      (((hcont.fderiv_of_isOpen (m := ∞) (GP.isOpen_W c p) (by simp)).clm_apply contDiffOn_const).continuousOn)
  have hread (a b : Fin n) : LocalL2 (GP.W c p) (tensorCoeff k p a b ∘ F) := by
    intro L hL hLc
    have htar : F '' L ⊆ e.target := by
      rintro _ ⟨y, hy, rfl⟩
      exact e.map_source (hL hy).2
    have hm := hk.2 p a b _ htar (hLc.image_of_continuousOn (hcont.continuousOn.mono hL))
    exact hm.comp_restrict_of_isCompact (GP.isOpen_W c p) (hcont.of_le (by simp))
      (fun y hy => GP.det_chi_ne g c p (hL hy)) hLc hL
  have hsum : LocalL2 (GP.W c p)
      (fun y => ∑ a, ∑ b, (A i a y * A j b y) • (tensorCoeff k p a b ∘ F) y) :=
    LocalL2.sum _ fun a _ => LocalL2.sum _ fun b _ =>
      LocalL2.smul_continuousOn ((hcoef i a).mul (hcoef j b)) (hread a b)
  refine (hsum _ hK hKc).ae_eq (ae_restrict_of_forall_mem hKc.measurableSet fun y hy => ?_)
  have hy' := hK hy
  change (∑ a, ∑ b, (A i a y * A j b y) • tensorCoeff k p a b (F y)) =
    k (c.φ y) (mfderiv Ie J c.φ y (axis i)) (mfderiv Ie J c.φ y (axis j))
  rw [GP.mfderiv_axis_eq c p hy'.1 hy'.2 i, GP.mfderiv_axis_eq c p hy'.1 hy'.2 j]
  change (∑ a, ∑ b, (A i a y * A j b y) • tensorCoeff k p a b (F y)) =
    k (c.φ y) (∑ a, A i a y • frame p (F y) a) (∑ b, A j b y • frame p (F y) b)
  simp only [map_sum, map_smul, sum_apply, smul_apply, Finset.smul_sum, smul_smul]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  unfold tensorCoeff
  change (A i a y * A j b y) •
    k (e.symm (e (c.φ y))) (frame p (F y) a) (frame p (F y) b) = _
  rw [e.left_inv hy'.2, mul_comm (A i a y)]

omit [NeZero n] in
theorem contact_bilinear_smooth {U : Set (E n)} {G : E n → Matrix (Fin n) (Fin n) ℝ}
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun y => G y i j) U) :
    ContDiffOn ℝ ∞ (fun y => Cap.chartBilinear (G y)) U := by
  unfold Cap.chartBilinear
  refine ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => ?_
  let C : E n →L[ℝ] E n →L[ℝ] ℝ :=
    (EuclideanSpace.proj a : E n →L[ℝ] ℝ).smulRight (EuclideanSpace.proj b)
  let L : ℝ →L[ℝ] (E n →L[ℝ] E n →L[ℝ] ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight C
  exact (ContinuousLinearMap.contDiff (F := E n →L[ℝ] E n →L[ℝ] ℝ) L).comp_contDiffOn (hG a b)

/-- The harmonic chart tensor and the preferred chart tensor evaluate the same
bilinear form after the coordinate differential. -/
theorem contact_tensor_transition (c : CoordPatch n M) (k : Tensor n M) (p : M)
    {y : E n} (hy : y ∈ GP.W c p) (u v : E n) :
    let F := extChartAt J p ∘ c.φ
    let A := fderiv ℝ F y
    Cap.chartBilinear (contactTensorCoeff k c y) u v =
      Cap.chartBilinear (tensorCoeff k p · · (F y)) (A u) (A v) := by
  dsimp only
  let e := extChartAt J p
  let F := e ∘ c.φ
  let A := fderiv ℝ F y
  let B : E n →L[ℝ] E n := mfderivWithin Ie J e.symm (range J) (F y)
  let L : E n →L[ℝ] E n := mfderiv Ie J c.φ y
  let K₁ : E n →L[ℝ] E n →L[ℝ] ℝ := k (c.φ y)
  let K₂ : E n →L[ℝ] E n →L[ℝ] ℝ := k (e.symm (F y))
  have h₁ (u v : E n) : Cap.chartBilinear (contactTensorCoeff k c y) u v =
      k (c.φ y) (L u) (L v) := by
    have he := Cap.chartBilinear_eq_of_axes (contactTensorCoeff k c y |> Cap.chartBilinear)
      (ContinuousLinearMap.bilinearComp K₁ L L) (by
        intro i j
        exact (Cap.chartBilinear_axis _ i j).trans (by rfl)) u v
    exact he
  have h₂ (u v : E n) : Cap.chartBilinear (tensorCoeff k p · · (F y)) u v =
      k (e.symm (F y)) (B u) (B v) := by
    have he := Cap.chartBilinear_eq_of_axes (Cap.chartBilinear (tensorCoeff k p · · (F y)))
      (ContinuousLinearMap.bilinearComp K₂ B B) (by
        intro i j
        exact (Cap.chartBilinear_axis _ i j).trans (by rfl)) u v
    exact he
  change _ = Cap.chartBilinear (tensorCoeff k p · · (F y)) (A u) (A v)
  rw [h₁, h₂]
  have hu : B (A u) = L u := contact_chart_frame c p hy u
  have hv : B (A v) = L v := contact_chart_frame c p hy v
  change K₁ (L u) (L v) = K₂ (B (A u)) (B (A v))
  rw [hu, hv]
  exact congrArg (fun z => (k z (L u) (L v) : ℝ)) (e.left_inv hy.2).symm

theorem contact_metric_transition (c : CoordPatch n M) (g : Metric n M) (p : M)
    {y : E n} (hy : y ∈ GP.W c p) (u v : E n) :
    let F := extChartAt J p ∘ c.φ
    let A := fderiv ℝ F y
    Cap.chartBilinear (pullMetric g c.φ y) u v =
      Cap.chartMetric g p (F y) (A u) (A v) :=
  contact_tensor_transition c g.inner p hy u v

/-- The weak Lie derivative in the harmonic chart, evaluated on the coordinate axes. -/
def contactLieCoeff (g : E n → Matrix (Fin n) (Fin n) ℝ)
    (V : Fin n → E n → ℝ) (D : Fin n → Fin n → E n → ℝ)
    (y : E n) (i j : Fin n) : ℝ :=
  ∑ a, (V a y * (fderiv ℝ (fun z => g z i j) y (axis a)) +
    g y a j * D i a y + g y i a * D j a y)

omit [NeZero n] in
set_option backward.isDefEq.respectTransparency false in
/-- The directional and deformation contributions to the density Lie derivative. -/
theorem density_contactLieCoeff {G : E n → Matrix (Fin n) (Fin n) ℝ} {y : E n}
    (hG : ∀ i j, DifferentiableAt ℝ (fun z => G z i j) y) (hdet : 0 < (G y).det)
    (V : Fin n → E n → ℝ) (D : Fin n → Fin n → E n → ℝ) (i a : Fin n) :
    Jg G y * contactVariation (G y) (contactLieCoeff G V D y) i a =
      ∑ j, (V j y * d1 (fun z => Dg G z i a) j y + Dg G y i a * D j j y -
        Dg G y j a * D j i y - Dg G y i j * D j a y) := by
  let A : Matrix (Fin n) (Fin n) ℝ := fun i j => D j i y
  let DG (j : Fin n) : Matrix (Fin n) (Fin n) ℝ := fun r s => d1 (fun z => G z r s) j y
  have hL : (contactLieCoeff G V D y : Matrix (Fin n) (Fin n) ℝ) =
      (∑ j, V j y • DG j) + (Aᵀ * G y + G y * A) := by
    ext i a
    simp only [contactLieCoeff, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, DG, A,
      Finset.sum_add_distrib, d1]
    have he : (∑ j, G y j a * D i j y) = ∑ j, D i j y * G y j a :=
      Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [he, add_assoc]
  rw [hL, contactVariation_add, contactVariation_metricJet (isUnit_iff_ne_zero.mpr hdet.ne'),
    contactVariation_sum]
  simp only [contactVariation_smul, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, trace, Matrix.diag,
    smul_eq_mul, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hm (j : Fin n) : Jg G y * (V j y * contactVariation (G y) (DG j) i a) =
      V j y * d1 (fun z => Dg G z i a) j y := by
    rw [contactVariation_density_derivative hG hdet j i a]
    ring
  simp only [Finset.mul_sum, Finset.sum_mul, hm]
  have ht : (∑ j, Jg G y * (A j j * (G y)⁻¹ i a)) = ∑ j, Dg G y i a * D j j y := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Dg, Matrix.smul_apply, smul_eq_mul, A]
    ring
  have hl : (∑ j, Jg G y * (A i j * (G y)⁻¹ j a)) = ∑ j, Dg G y j a * D j i y := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Dg, Matrix.smul_apply, smul_eq_mul, A]
    ring
  have hr : (∑ j, Jg G y * ((G y)⁻¹ i j * A a j)) = ∑ j, Dg G y i j * D j a y := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Dg, Matrix.smul_apply, smul_eq_mul, A]
    ring
  rw [ht, hl, hr]
  ring

omit [NeZero n] in
set_option backward.isDefEq.respectTransparency false in
/-- In harmonic coordinates, the weak column divergence of the density Lie
variation is minus the divergence of the scalar Laplace flux of the field component. -/
theorem contact_densityLie_pair {U : TopologicalSpace.Opens (E n)}
    {G : E n → Matrix (Fin n) (Fin n) ℝ} (hG : SmoothElliptic (U : Set (E n)) G)
    (hharm : ∀ a, ∀ y ∈ U, ∑ i, d1 (fun z => Dg G z i a) i y = 0)
    {V : Fin n → E n → ℝ} {D : Fin n → Fin n → E n → ℝ}
    (hV : ∀ i j, TauCeti.HasWeakLineDerivOn volume U (V j) (D i j) (axis i))
    (a : Fin n) {φ : E n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ U) :
    (∑ i, ∫ y, d1 φ i y * (Jg G y * contactVariation (G y) (contactLieCoeff G V D y) i a)) =
      -(∑ i, ∫ y, d1 φ i y * (∑ j, Dg G y i j * D j a y)) := by
  let F (i j : Fin n) (y : E n) := Dg G y i a * V j y - Dg G y j a * V i y
  let Q (i j : Fin n) (y : E n) :=
    (Dg G y i a * D j j y + d1 (fun z => Dg G z i a) j y * V j y) -
      (Dg G y j a * D j i y + d1 (fun z => Dg G z j a) j y * V i y)
  have hq (i j : Fin n) : TauCeti.HasWeakLineDerivOn volume U (F i j) (Q i j) (axis j) :=
    ((hV j j).contDiffOn_smul (contDiffOn_Dg hG i a)).sub
      ((hV j i).contDiffOn_smul (contDiffOn_Dg hG j a))
  have hF (i j : Fin n) : F i j = fun y => -F j i y := funext fun y => by unfold F; ring
  have hz := contact_doubleDiv_antisymm hq hF hφ hφc hφU
  have hpoint (i : Fin n) (y : E n) (hy : y ∈ U) :
      Jg G y * contactVariation (G y) (contactLieCoeff G V D y) i a =
        (∑ j, Q i j y) - ∑ j, Dg G y i j * D j a y := by
    have hdiff (i j : Fin n) :=
      ((hG.1 i j).contDiffAt (U.isOpen.mem_nhds hy)).differentiableAt (by simp)
    rw [density_contactLieCoeff hdiff (hG.2 y hy).det_pos]
    simp only [Q, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hharm a y hy, zero_mul]
    have he : (∑ j, V j y * d1 (fun z => Dg G z i a) j y) =
        ∑ j, d1 (fun z => Dg G z i a) j y * V j y :=
      Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [he]
    ring
  have hQi (i j : Fin n) : Integrable (fun y => d1 φ i y * Q i j y) := by
    simpa only [d1, smul_eq_mul] using
      (hq i j).integrable_smul (φ := d1 φ i)
        (((hφ.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).continuous)
        (hφc.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply_subset ℝ (axis i)))
        ((tsupport_fderiv_apply_subset ℝ (axis i)).trans hφU)
  have hflux (i j : Fin n) : Integrable (fun y => d1 φ i y * (Dg G y i j * D j a y)) := by
    have hW := (hV j a).contDiffOn_smul (contDiffOn_Dg hG i j)
    -- Use a weak derivative of the product and subtract the smooth-factor derivative.
    have htest : Continuous (d1 φ i) :=
      ((hφ.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).continuous
    have hcpt := hφc.of_isClosed_subset (isClosed_tsupport (d1 φ i)) (tsupport_fderiv_apply_subset ℝ (axis i))
    have hs := (tsupport_fderiv_apply_subset ℝ (axis i)).trans hφU
    have hmain := hW.integrable_smul htest hcpt hs
    have hder : ContDiffOn ℝ ∞ (fun y => fderiv ℝ (fun z => Dg G z i j) y (axis j)) U :=
      ((contDiffOn_Dg hG i j).fderiv_of_isOpen U.isOpen (by simp)).clm_apply contDiffOn_const
    have hlow := ((hV i a).contDiffOn_smul hder).integrable_fderiv_smul (hφ.of_le (by simp)) hφc hφU
    convert hmain.sub hlow using 1
    ext y
    simp only [smul_eq_mul, Pi.sub_apply, d1]
    ring
  have he (i : Fin n) :
      (∫ y, d1 φ i y * (Jg G y * contactVariation (G y) (contactLieCoeff G V D y) i a)) =
        (∑ j, ∫ y, d1 φ i y * Q i j y) -
          ∑ j, ∫ y, d1 φ i y * (Dg G y i j * D j a y) := by
    calc
      _ = ∫ y, (∑ j, d1 φ i y * Q i j y) - ∑ j, d1 φ i y * (Dg G y i j * D j a y) :=
        integral_congr_ae (.of_forall fun y => by
          by_cases hy : y ∈ U
          · rw [hpoint i y hy, mul_sub]; simp only [Finset.mul_sum]
          · have hz : d1 φ i y = 0 := by
              show fderiv ℝ φ y (axis i) = 0
              rw [fderiv_of_notMem_tsupport ℝ (fun h => hy (hφU h)), zero_apply]
            simp [hz])
      _ = _ := by
        rw [integral_sub (integrable_finsetSum _ (fun j _ => hQi i j))
          (integrable_finsetSum _ (fun j _ => hflux i j)),
          integral_finsetSum _ (fun j _ => hQi i j), integral_finsetSum _ (fun j _ => hflux i j)]
  simp only [he, Finset.sum_sub_distrib, ← integral_finsetSum _ (fun j _ => hflux _ j)]
  simp only [← Finset.mul_sum]
  simp only [smul_eq_mul] at hz
  rw [hz, zero_sub]

omit [NeZero n] [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M] in
theorem contactLieCoeff_symm {g : E n → Matrix (Fin n) (Fin n) ℝ}
    (V : Fin n → E n → ℝ) (D : Fin n → Fin n → E n → ℝ)
    {y : E n} (hg : ∀ᶠ z in nhds y, ∀ i j, g z i j = g z j i)
    (i j : Fin n) :
    contactLieCoeff g V D y i j = contactLieCoeff g V D y j i := by
  have heq : (fun z => g z i j) =ᶠ[𝓝 y] (fun z => g z j i) := hg.mono fun _ h => h i j
  have hder : fderiv ℝ (fun z => g z i j) y = fderiv ℝ (fun z => g z j i) y :=
    heq.fderiv_eq
  have hy : ∀ i j, g y i j = g y j i := mem_of_mem_nhds hg
  unfold contactLieCoeff
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hder, hy a j, hy i a]
  ring

/-- Matrix of the tensor remaining after subtraction of the weak Lie derivative. -/
def contactResidual (g : Metric n M) (k : Tensor n M) (c : CoordPatch n M)
    (w : Fin n → M → ℂ) (Dw : Fin n → Form n M) (y : E n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => contactTensorCoeff k c y i j -
    contactLieCoeff (pullMetric g c.φ) (fun a z => -(w a (c.φ z)).re)
      (fun i a z => -(Dw a (c.φ z) (mfderiv Ie J c.φ z (axis i))).re) y i j

/-- The residual coefficient matrix in the Euclidean weak mixed equation. -/
def contactResidualDensity (g : Metric n M) (k : Tensor n M) (c : CoordPatch n M)
    (w : Fin n → M → ℂ) (Dw : Fin n → Form n M) (y : E n) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun i j => ((Thm21.Jg (pullMetric g c.φ) y *
    contactVariation (pullMetric g c.φ y) (contactResidual g k c w Dw y) i j : ℝ) : ℂ)

/-- The coefficient matrix of the residual is locally square integrable. -/
theorem contactResidual_l2 (g : Metric n M) {k : Tensor n M} (hk : SymmetricL2 k)
    (c : CoordPatch n M) {w : Fin n → M → ℂ} {Dw : Fin n → Form n M}
    (hw : ∀ a, H1Zero (w a) (Dw a)) (i j : Fin n) :
    LocalL2 (c.U : Set (E n)) (fun y => contactResidual g k c w Dw y i j) := by
  unfold contactResidual contactLieCoeff
  apply (contact_l2_tensor g c hk i j).sub
  refine LocalL2.sum _ fun a _ => LocalL2.add (LocalL2.add ?_ ?_) ?_
  · have hgc := GP.pullMetric_contDiffOn g c i j
    have hd : ContinuousOn (fun y => fderiv ℝ (fun z => pullMetric g c.φ z i j) y (axis a)) (c.U : Set (E n)) :=
      ((hgc.fderiv_of_isOpen (m := 0) c.U.isOpen (by simp)).clm_apply contDiffOn_const).continuousOn
    simpa only [smul_eq_mul, mul_comm] using
      LocalL2.smul_continuousOn hd (contact_l2_components g c (hw a))
  · exact LocalL2.smul_continuousOn (GP.pullMetric_contDiffOn g c a j).continuousOn
      (contact_weakPartial g c hw i a).1
  · exact LocalL2.smul_continuousOn (GP.pullMetric_contDiffOn g c i a).continuousOn
      (contact_weakPartial g c hw j a).1

theorem contactRealDensity_l2 {U : Set (E n)} {G R : E n → Matrix (Fin n) (Fin n) ℝ}
    (hG : SmoothElliptic U G) (hR : ∀ i j, LocalL2 U (fun y => R y i j)) (i j : Fin n) :
    LocalL2 U (fun y => Jg G y * contactVariation (G y) (R y) i j) := by
  have hGc (a b : Fin n) := (GP.contDiffOn_inv_entry hG a b).continuousOn
  have hterm : LocalL2 U
      (fun y => (((G y)⁻¹ * R y).trace / 2) * (G y)⁻¹ i j -
        ((G y)⁻¹ * R y * (G y)⁻¹) i j) := by
    have hmul : ∀ a b, LocalL2 U (fun y => ((G y)⁻¹ * R y) a b) := by
      intro a b
      simp only [Matrix.mul_apply]
      exact LocalL2.sum _ fun t _ => LocalL2.smul_continuousOn (hGc a t) (hR t b)
    refine LocalL2.sub ?_ ?_
    · have htr : LocalL2 U (fun y => ((G y)⁻¹ * R y).trace) :=
        LocalL2.sum _ fun a _ => hmul a a
      have hcoef : ContinuousOn (fun y => (G y)⁻¹ i j / 2) U :=
        (hGc i j).div_const 2
      have hl := LocalL2.smul_continuousOn hcoef htr
      intro K hK hKc
      exact (hl K hK hKc).ae_eq (.of_forall fun y => by simp only [smul_eq_mul]; ring)
    · rw [show (fun y => ((G y)⁻¹ * R y * (G y)⁻¹) i j) =
          fun y => ∑ t, (G y)⁻¹ t j * ((G y)⁻¹ * R y) i t from
            funext fun y => by simp only [Matrix.mul_apply, mul_comm]]
      exact LocalL2.sum _ fun t _ => LocalL2.smul_continuousOn (hGc t j) (hmul i t)
  have hprod := LocalL2.smul_continuousOn (contDiffOn_Jg hG).continuousOn hterm
  exact hprod

theorem contactResidualDensity_l2 (g : Metric n M) {k : Tensor n M} (hk : SymmetricL2 k)
    (c : CoordPatch n M) {w : Fin n → M → ℂ} {Dw : Fin n → Form n M}
    (hw : ∀ a, H1Zero (w a) (Dw a)) (i j : Fin n) :
    L2Loc (c.U : Set (E n)) (fun y => contactResidualDensity g k c w Dw y i j) := by
  have hG : SmoothElliptic (c.U : Set (E n)) (pullMetric g c.φ) :=
    ⟨GP.pullMetric_contDiffOn g c, fun _ hy => GP.pullMetric_posDef g c hy⟩
  intro K hK hKc
  exact Complex.ofRealCLM.comp_memLp'
    (contactRealDensity_l2 hG (contactResidual_l2 g hk c hw) i j K hK hKc)

set_option backward.isDefEq.respectTransparency false in
/-- The real part of the weak Dirichlet equation for the field component,
in the same harmonic chart as the residual. -/
theorem contact_BSol_pair [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ) (c : CoordPatch n M)
    {k : Tensor n M} (hk : SymmetricL2 k) {u : M → ℝ} (hu : ContMDiff J Rr ∞ u)
    (a : Fin n) (b : ℝ) (hcoord : ∀ y ∈ (c.U : Set (E n)), u (c.φ y) = y a + b)
    {w : M → ℂ} {Dw : Form n M} (hw : BSol g μ k u w Dw)
    {φ : E n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ c.U) :
    (∑ i, ∫ y, d1 φ i y * (∑ j, Dg (pullMetric g c.φ) y i j *
      (Dw (c.φ y) (mfderiv Ie J c.φ y (axis j))).re)) =
      ∑ i, ∫ y, d1 φ i y * (Jg (pullMetric g c.φ) y *
        contactVariation (pullMetric g c.φ y) (contactTensorCoeff k c y) i a) := by
  let G := pullMetric g c.φ
  let W (j : Fin n) (y : E n) := Dw (c.φ y) (mfderiv Ie J c.φ y (axis j))
  let B (i : Fin n) (y : E n) := Jg G y * contactVariation (G y) (contactTensorCoeff k c y) i a
  have hG : SmoothElliptic (c.U : Set (E n)) G :=
    ⟨GP.pullMetric_contDiffOn g c, fun _ hy => GP.pullMetric_posDef g c hy⟩
  have hsym (y : E n) (hy : y ∈ c.U) (i j : Fin n) : Dg G y i j = Dg G y j i := by
    have hm : (G y)ᵀ = G y := by
      ext i j
      have he := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A i j) (hG.2 y hy).1
      simpa [conjTranspose_apply] using he
    have hi : ((G y)⁻¹)ᵀ = (G y)⁻¹ := by rw [transpose_nonsing_inv, hm]
    exact congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => Jg G y * A j i) hi
  have hd1 (i : Fin n) : ∀ y ∉ tsupport φ, d1 φ i y = 0 := fun y hy => by
    unfold d1
    rw [fderiv_of_notMem_tsupport ℝ hy, zero_apply]
  have hW (i j : Fin n) : Integrable (fun y => (d1 φ i y * Dg G y i j : ℂ) * W j y) := by
    have hcont : ContinuousOn (fun y => d1 φ i y * Dg G y i j) (c.U : Set (E n)) :=
      (((hφ.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous.continuousOn).mul
        (contDiffOn_Dg hG i j).continuousOn
    have hloc := LocalL2.smul_continuousOn hcont (contact_l2_derivatives g c hw.1 j)
    have hi := G6.integrable_of_memLp_compact hφc.isCompact (hloc _ hφU hφc.isCompact)
      (fun y hy => by simp only [hd1 i y hy, zero_mul, zero_smul])
    simpa only [Complex.real_smul, Complex.ofReal_mul] using hi
  obtain ⟨v, hv, hvz, hvs, hdv⟩ := exists_contact_test c hφ hφc hφU
  let Dv : Form n M := fun x => Complex.ofRealCLM.comp (mfderiv J Rr v x)
  have h0 (x : M) (hx : x ∉ c.φ '' (c.U : Set (E n))) : mfderiv J Rr v x = 0 := by
    have he : v =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hvs h))
    rw [he.mfderiv_eq, mfderiv_const, ContinuousLinearMap.comp_zero]
  have hlhs := integral_patch n M hμ c (fun x => dPair g Dw v x)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [dPair, h0 x hx])] at hlhs
  have hrhs := integral_patch n M hμ c (fun x => (variation g k u v x : ℂ))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    have hz : grad g v x = 0 := by
      unfold grad
      simp only [h0 x hx, zero_apply, mul_zero, Finset.sum_const_zero, zero_smul]
    simp [variation, hz])] at hrhs
  have hpair := hlhs.symm.trans ((hw.2 v hv hvz).trans hrhs)
  have hlpt (y : E n) (hy : y ∈ c.U) :
      (Jg G y : ℂ) * dPair g Dw v (c.φ y) =
        ∑ i, ∑ j, (d1 φ i y * Dg G y i j : ℂ) * W j y := by
    have hp := GP.contraction_patch g c Dw Dv hy
    change dPair g Dw v (c.φ y) = _ at hp
    conv_lhs =>
      rw [hp]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change (Jg G y : ℂ) * (((((G y)⁻¹ j i : ℝ) : ℂ) * W j y) *
      ((show ℝ from mfderiv J Rr v (c.φ y) (mfderiv Ie J c.φ y (axis i))) : ℂ)) = _
    have he : ((Jg G y : ℂ) * (((G y)⁻¹ j i : ℝ) : ℂ)) = (Dg G y i j : ℂ) := by
      rw [hsym y hy i j]
      exact (Complex.ofReal_mul _ _).symm
    calc
      _ = (Jg G y : ℂ) * (((((G y)⁻¹ j i : ℝ) : ℂ) * W j y) * ((d1 φ i y : ℝ) : ℂ)) :=
        congrArg (fun r : ℝ => (Jg G y : ℂ) * (((((G y)⁻¹ j i : ℝ) : ℂ) * W j y) * (r : ℂ)))
          (hdv y hy i)
      _ = ((Jg G y : ℂ) * (((G y)⁻¹ j i : ℝ) : ℂ)) * W j y * ((d1 φ i y : ℝ) : ℂ) := by ring
      _ = _ := by rw [he]; ring
  have hrpt (y : E n) (hy : y ∈ c.U) :
      (Jg G y : ℂ) * (variation g k u v (c.φ y) : ℂ) = ((∑ i, d1 φ i y * B i y : ℝ) : ℂ) := by
    rw [variation_contact_chart g k hk.1 c u v hy]
    simp only [contact_affine_differential c hu a b hcoord hy, hdv y hy]
    have e : (fun i => (axis i : E n) a) = Pi.single a (1 : ℝ) := by
      ext i
      simp [axis, Pi.single, Function.update_apply, eq_comm]
    rw [e, single_dotProduct]
    simp only [Matrix.mulVec, dotProduct, ← Complex.ofReal_mul, Finset.mul_sum, B]
    refine congrArg Complex.ofReal (Finset.sum_congr rfl fun i _ => ?_)
    have he := contactVariation_transpose (G := G y) (K := contactTensorCoeff k c y) (by
      ext i j
      have he := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A i j) (hG.2 y hy).1
      simpa [conjTranspose_apply] using he) (by ext i j; exact hk.1 _ _ _)
    have hs := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A a i) he
    change contactVariation (G y) (contactTensorCoeff k c y) i a =
      contactVariation (G y) (contactTensorCoeff k c y) a i at hs
    rw [hs]
    ring
  rw [setIntegral_congr_fun c.U.isOpen.measurableSet hlpt,
    setIntegral_congr_fun c.U.isOpen.measurableSet hrpt,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
      simp [fun i => hd1 i y (fun h => hy (hφU h))]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
      simp [fun i => hd1 i y (fun h => hy (hφU h))])] at hpair
  have hEq := congrArg Complex.re hpair
  have hInt : Integrable (fun y => ∑ i, ∑ j, (d1 φ i y * Dg G y i j : ℂ) * W j y) :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hW i j))
  have hEqr := (integral_re hInt).trans hEq
  rw [integral_complex_ofReal, Complex.ofReal_re] at hEqr
  change (∫ y, (∑ i, ∑ j, (d1 φ i y * Dg G y i j : ℂ) * W j y).re) =
    ∫ y, ∑ i, d1 φ i y * B i y at hEqr
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hEqr
  have hB (i : Fin n) : Integrable (fun y => d1 φ i y * B i y) := by
    have hC := contactRealDensity_l2 hG (contact_l2_tensor g c hk) i a
    have hcont := ((hφ.fderiv_right (m := 0) (by simp)).clm_apply
      (g := fun _ : E n => axis i) contDiff_const).continuous
    exact G6.integrable_of_memLp_compact hφc.isCompact
      (LocalL2.smul_continuousOn hcont.continuousOn hC _ hφU hφc.isCompact)
      (fun y hy => by rw [hd1 i y hy, zero_mul])
  have hWR (i j : Fin n) : Integrable (fun y => d1 φ i y * Dg G y i j * (W j y).re) := by
    simpa only [Complex.mul_re, Complex.mul_im, Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, mul_zero, add_zero, sub_zero] using
      (show Integrable (fun y => ((d1 φ i y * Dg G y i j : ℂ) * W j y).re) from (hW i j).re)
  change (∑ i, ∫ y, d1 φ i y * (∑ j, Dg G y i j * (W j y).re)) =
    ∑ i, ∫ y, d1 φ i y * B i y
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hWR i j)),
    ← integral_finsetSum _ (fun i _ => hB i)]
  simpa only [Complex.ofReal_mul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, mul_zero, add_zero, sub_zero] using hEqr

set_option backward.isDefEq.respectTransparency false in
/-- The weak tensor and metric Lie expressions agree on the overlap where the
extended field and the original field agree. -/
theorem contactResidual_ae_zero_of_lieOn [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ) (c : CoordPatch n M)
    {k : Tensor n M} {O : Set M} (hO : IsOpen O) (hOi : O ⊆ (J).interior M)
    {X : ∀ x : M, TangentSpace J x} (hX : LieOn g k X O)
    {w : Fin n → M → ℂ} {Dw : Fin n → Form n M}
    (hw : ∀ a, H1Zero (w a) (Dw a))
    (hagree : ∀ᵐ x ∂μ.restrict (O ∩ c.φ '' (c.U : Set (E n))), contactField c w x = X x)
    (i j : Fin n) :
    (fun y => contactResidual g k c w Dw y i j) =ᵐ[volume.restrict ((c.U : Set (E n)) ∩ c.φ ⁻¹' O)] 0 := by
  let S := (c.U : Set (E n)) ∩ c.φ ⁻¹' O
  have hSo : IsOpen S := c.smooth.continuousOn.isOpen_inter_preimage c.U.isOpen hO
  have hm : MeasurableSet (O ∩ c.φ '' (c.U : Set (E n))) :=
    hO.measurableSet.inter c.isOpen_image.measurableSet
  have hab : ∀ᵐ x ∂μ.restrict (c.φ '' (c.U : Set (E n))), x ∈ O → contactField c w x = X x := by
    rw [ae_restrict_iff' c.isOpen_image.measurableSet]
    filter_upwards [(ae_restrict_iff' hm).1 hagree] with x hx hxU hxO
    exact hx ⟨hxO, hxU⟩
  have htrans := (ae_patch n M hμ c (fun x => x ∈ O → contactField c w x = X x)).1 hab
  have hpiece (p : M) : ∀ᵐ y ∂volume.restrict (S ∩ GP.W c p), contactResidual g k c w Dw y i j = 0 := by
    let e := extChartAt J p
    let F := e ∘ c.φ
    let U : Opens (E n) := ⟨S ∩ GP.W c p, hSo.inter (GP.isOpen_W c p)⟩
    let V : Opens (E n) := ⟨e.target ∩ e.symm ⁻¹' O, isOpen_chart_field_domain p hO hOi⟩
    have hmap : MapsTo F U V := by
      intro y hy
      exact ⟨e.map_source hy.2.2, by
        change e.symm (e (c.φ y)) ∈ O
        rw [e.left_inv hy.2.2]
        exact hy.1.2⟩
    have hF := (GP.contDiffOn_chi c p).mono (show (U : Set (E n)) ⊆ GP.W c p from inter_subset_right)
    have hdet : ∀ y ∈ (U : Set (E n)), (fderiv ℝ F y).det ≠ 0 := fun y hy => GP.det_chi_ne g c p hy.2
    have hFInj : InjOn F U := by
      intro y hy z hz h
      have hx := e.injOn hy.2.2 hz.2.2 h
      exact ((c.left_inv y hy.1.1).symm.trans (congrArg c.ψ hx)).trans (c.left_inv z hz.1.1)
    let A := fderiv ℝ F
    let gU := fun y => Cap.chartBilinear (pullMetric g c.φ y)
    let gV := Cap.chartMetric g p
    have hgU : ContDiffOn ℝ ∞ gU U :=
      (contact_bilinear_smooth (GP.pullMetric_contDiffOn g c)).mono (fun y hy => hy.1.1)
    have hgV : ContDiffOn ℝ ∞ gV V := (Cap.chartMetric_contDiffOn g p).mono inter_subset_left
    have hgUV : ∀ y ∈ (U : Set (E n)), ∀ u v, gU y u v = gV (F y) (A y u) (A y v) :=
      fun y hy => contact_metric_transition c g p hy.2
    let Y (a : Fin n) (y : E n) := -(w a (c.φ y)).re
    let DY (i a : Fin n) (y : E n) := -(Dw a (c.φ y) (mfderiv Ie J c.φ y (axis i))).re
    have hDY : ∀ i a, TauCeti.HasWeakLineDerivOn volume U (Y a) (DY i a) (axis i) :=
      fun i a => (contact_weak_components g c hw i a).mono (fun y hy => hy.1.1)
    obtain ⟨DX, _, hDX, hEq⟩ := hX p
    have hVi : interior (V : Set (E n)) = (V : Set (E n)) := V.isOpen.interior_eq
    have hVo : (⟨interior (V : Set (E n)), isOpen_interior⟩ : Opens (E n)) = V :=
      SetLike.coe_injective hVi
    have hDX' (i a : Fin n) : TauCeti.HasWeakLineDerivOn volume V
        (components X p a) (DX i a) (axis i) := by
      have hd := (hDX i a).2
      change TauCeti.HasWeakLineDerivOn volume ⟨interior (V : Set (E n)), isOpen_interior⟩
        (components X p a) (DX i a) (axis i) at hd
      rwa [hVo] at hd
    have hY : ∀ᵐ y ∂volume.restrict (U : Set (E n)),
        A y (WithLp.toLp 2 (fun a => Y a y)) =
          WithLp.toLp 2 (fun a => components X p a (F y)) := by
      filter_upwards [ae_mono (Measure.restrict_mono (fun y (hy : y ∈ U) => hy.1.1) le_rfl) htrans,
        ae_restrict_mem U.isOpen.measurableSet] with y hy hyU
      exact contact_components_push c w X p hyU.2 (hy hyU.1.2)
    have hnat := weakChartLie_change_chart_ae hF hdet hmap hgU hgV hgUV hDY hDX' hY
    have hE' : ∀ᵐ z ∂volume.restrict (V : Set (E n)), ∀ i j,
        tensorCoeff k p i j z =
          ∑ a, (components X p a z * partialD a (fun t => coeff g p t i j) z +
            coeff g p z a j * DX i a z + coeff g p z i a * DX j a z) := by
      refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
      have h := hEq i j
      change ∀ᵐ z ∂volume.restrict (interior (V : Set (E n))), _ at h
      rwa [hVi] at h
    have hCmp := ae_restrict_comp_of_differentiableOn volume U.isOpen
      (hF.differentiableOn (by simp)) hFInj hdet hmap hE'
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet, hnat, hCmp] with y hy hny hEy
    have hyt : F y ∈ interior e.target :=
      GP.chi_mem_interior c p hy.2
    have hXV : ∀ u v, Cap.chartBilinear (tensorCoeff k p · · (F y)) u v =
        weakChartLie gV (F y) (WithLp.toLp 2 (fun a => components X p a (F y)))
          (Cap.vectorJet (fun i a => DX i a (F y))) u v := by
      refine Cap.chartBilinear_eq_of_axes _ _ (fun i j => ?_)
      rw [Cap.chartBilinear_axis]
      change _ = Cap.chartLieJet g p (F y) _ _ (axis i) (axis j)
      rw [Cap.chartLieJet_axis g p hyt]
      exact hEy i j
    have he := (Cap.chartBilinear_axis (contactTensorCoeff k c y) i j).symm.trans
      ((contact_tensor_transition c k p hy.2 (axis i) (axis j)).trans
        ((hXV (A y (axis i)) (A y (axis j))).trans (hny (axis i) (axis j)).symm))
    have hUyd := (hgU.contDiffAt (U.isOpen.mem_nhds hy)).differentiableAt (by simp)
    rw [weakChartLie_axis hUyd] at he
    have ha (i j : Fin n) (z : E n) : gU z (axis i) (axis j) = pullMetric g c.φ z i j :=
      Cap.chartBilinear_axis (pullMetric g c.φ z) i j
    simp_rw [ha] at he
    exact sub_eq_zero.mpr he
  apply EventuallyEq.trans ?_ (EventuallyEq.refl _ _)
  refine (ae_restrict_iff' hSo.measurableSet).2 ?_
  have hloc (y : E n) (hy : y ∈ S) : ∃ W, IsOpen W ∧ y ∈ W ∧
      ∀ᵐ z ∂volume, z ∈ W → contactResidual g k c w Dw z i j = 0 := by
    let p := c.φ y
    let W := S ∩ GP.W c p
    have ho := hSo.inter (GP.isOpen_W c p)
    refine ⟨W, ho, ⟨hy, hy.1, mem_extChartAt_source p⟩, ?_⟩
    exact (ae_restrict_iff' ho.measurableSet).1 (hpiece p)
  choose! W hWo hyW hWa using hloc
  obtain ⟨t, htS, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := S) (f := W)
    (fun y hy => mem_nhdsWithin_of_mem_nhds ((hWo y hy).mem_nhds (hyW y hy)))
  have hae : ∀ᵐ y ∂volume.restrict (⋃ p ∈ t, W p), contactResidual g k c w Dw y i j = 0 :=
    (ae_restrict_biUnion_iff W htc _).2 fun p hp => (ae_restrict_iff' (hWo p (htS hp)).measurableSet).2 (hWa p (htS hp))
  exact (ae_restrict_iff' hSo.measurableSet).1 (ae_restrict_of_ae_restrict_of_subset hcov hae)

set_option backward.isDefEq.respectTransparency false in
/-- The weak equations of the shared field extensions cancel the harmonic
columns of the residual. -/
theorem contactResidualDensity_div_real [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {k : Tensor n M} (hk : SymmetricL2 k) (c : CoordPatch n M)
    {u : Fin n → M → ℝ} {b : Fin n → ℝ}
    (hu : ∀ a, ContMDiff J Rr ∞ (u a))
    (hcoord : ∀ y ∈ (c.U : Set (E n)), ∀ a, u a (c.φ y) = y a + b a)
    (hharm : ∀ a, ∀ y ∈ c.U, ∑ i, d1 (fun z => Dg (pullMetric g c.φ) z i a) i y = 0)
    {w : Fin n → M → ℂ} {Dw : Fin n → Form n M}
    (hw : ∀ a, BSol g μ k (u a) (w a) (Dw a))
    (a : Fin n) {φ : E n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ c.U) :
    (∑ i, ∫ y, d1 φ i y * (contactResidualDensity g k c w Dw y i a).re) = 0 := by
  let G := pullMetric g c.φ
  let K := contactTensorCoeff k c
  let V (a : Fin n) (y : E n) := -(w a (c.φ y)).re
  let D (i a : Fin n) (y : E n) := -(Dw a (c.φ y) (mfderiv Ie J c.φ y (axis i))).re
  let B (i : Fin n) (y : E n) := Jg G y * contactVariation (G y) (K y) i a
  let A (i : Fin n) (y : E n) := Jg G y * contactVariation (G y) (contactLieCoeff G V D y) i a
  let R (i : Fin n) (y : E n) := (contactResidualDensity g k c w Dw y i a).re
  have hG : SmoothElliptic (c.U : Set (E n)) G :=
    ⟨GP.pullMetric_contDiffOn g c, fun _ hy => GP.pullMetric_posDef g c hy⟩
  have hPB := contact_BSol_pair hμ c hk (hu a) a (b a) (fun y hy => hcoord y hy a) (hw a) hφ hc hs
  have hPA := contact_densityLie_pair hG hharm (contact_weak_components g c (fun a => (hw a).1)) a hφ hc hs
  have hcancel : (∑ i, ∫ y, d1 φ i y * B i y) = ∑ i, ∫ y, d1 φ i y * A i y := by
    rw [hPA]
    simp only [mul_neg, integral_neg, Finset.sum_neg_distrib, neg_neg]
    exact hPB.symm
  have hR (i : Fin n) (y : E n) : R i y = B i y - A i y := by
    have hsum : contactResidual g k c w Dw y + Matrix.of (contactLieCoeff G V D y) = K y := by
      ext i j; simp [contactResidual, K, G, V, D]
    have h := congrArg (fun T : Matrix (Fin n) (Fin n) ℝ => Jg G y * contactVariation (G y) T i a) hsum
    rw [contactVariation_add, Matrix.add_apply, mul_add] at h
    change R i y + A i y = B i y at h
    linarith
  have hl2B (i : Fin n) : LocalL2 (c.U : Set (E n)) (B i) :=
    contactRealDensity_l2 hG (contact_l2_tensor g c hk) i a
  have hl2R (i : Fin n) : LocalL2 (c.U : Set (E n)) (R i) :=
    contactRealDensity_l2 hG (contactResidual_l2 g hk c (fun a => (hw a).1)) i a
  have hl2A (i : Fin n) : LocalL2 (c.U : Set (E n)) (A i) := by
    have he : A i = fun y => B i y - R i y := funext fun y => by linarith [hR i y]
    rw [he]
    exact (hl2B i).sub (hl2R i)
  have htest (i : Fin n) {f : E n → ℝ} (hf : LocalL2 (c.U : Set (E n)) f) :
      Integrable (fun y => d1 φ i y * f y) := by
    have hφc : Continuous (d1 φ i) :=
      ((hφ.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous
    refine G6.integrable_of_memLp_compact hc.isCompact
      (LocalL2.smul_continuousOn hφc.continuousOn hf _ hs hc.isCompact) fun y hy => ?_
    unfold d1
    rw [fderiv_of_notMem_tsupport ℝ hy, zero_apply, zero_mul]
  change (∑ i, ∫ y, d1 φ i y * R i y) = 0
  simp only [hR, mul_sub, integral_sub (htest _ (hl2B _)) (htest _ (hl2A _)),
    Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr hcancel

/-- A real coefficient column that annihilates real smooth tests also
annihilates complex smooth tests. -/
theorem contact_div_complex_of_real
    {U : Set (E n)} {C : Fin n → E n → ℂ}
    (hC : ∀ i y, C i y = ((C i y).re : ℂ))
    (hl2 : ∀ i, LocalL2 U (C i))
    (hreal : ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∑ i, ∫ y, d1 φ i y * (C i y).re) = 0)
    {φ : E n → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ U) :
    (∑ i, ∫ y, C i y * d1 φ i y) = 0 := by
  let f (y : E n) := (φ y).re
  let h (y : E n) := (φ y).im
  have hf : ContDiff ℝ ∞ f := Complex.reCLM.contDiff.comp hφ
  have hh : ContDiff ℝ ∞ h := Complex.imCLM.contDiff.comp hφ
  have hfs : tsupport f ⊆ tsupport φ := closure_mono fun y hy h => hy (by simp [f, h])
  have hhs : tsupport h ⊆ tsupport φ := closure_mono fun y hy hy0 => hy (by simp [h, hy0])
  have hfz := hreal f hf (hc.of_isClosed_subset (isClosed_tsupport f) hfs) (hfs.trans hs)
  have hhz := hreal h hh (hc.of_isClosed_subset (isClosed_tsupport h) hhs) (hhs.trans hs)
  have hdf (i : Fin n) (y : E n) : d1 f i y = (d1 φ i y).re := by
    exact DFunLike.congr_fun
      ((Complex.reCLM.hasFDerivAt.comp y (hφ.differentiable (by simp) y).hasFDerivAt).fderiv) (axis i)
  have hdh (i : Fin n) (y : E n) : d1 h i y = (d1 φ i y).im := by
    exact DFunLike.congr_fun
      ((Complex.imCLM.hasFDerivAt.comp y (hφ.differentiable (by simp) y).hasFDerivAt).fderiv) (axis i)
  have hi (i : Fin n) {t : E n → ℝ} (ht : ContDiff ℝ ∞ t) (hts : tsupport t ⊆ tsupport φ) :
      Integrable (fun y => (d1 t i y * (C i y).re : ℝ)) := by
    have hcont : Continuous (d1 t i) :=
      ((ht.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous
    refine G6.integrable_of_memLp_compact hc.isCompact
      (LocalL2.smul_continuousOn hcont.continuousOn
        (G6.localL2_clm (hl2 i) Complex.reCLM) _ hs hc.isCompact) fun y hy => ?_
    unfold d1
    rw [fderiv_of_notMem_tsupport ℝ (fun h => hy (hts h)), zero_apply, zero_mul]
  have he (i : Fin n) :
      (∫ y, C i y * d1 φ i y) = ((∫ y, d1 f i y * (C i y).re : ℝ) : ℂ) +
        Complex.I * ((∫ y, d1 h i y * (C i y).re : ℝ) : ℂ) := by
    have hP (y : E n) : C i y * d1 φ i y =
        ((d1 f i y * (C i y).re : ℝ) : ℂ) + Complex.I * ((d1 h i y * (C i y).re : ℝ) : ℂ) := by
      nth_rw 1 [hC i y]
      rw [hdf, hdh, Complex.ofReal_mul, Complex.ofReal_mul]
      have he := Complex.re_add_im (d1 φ i y)
      calc
        _ = ((C i y).re : ℂ) * ((d1 φ i y).re + (d1 φ i y).im * Complex.I) :=
          congrArg (fun z : ℂ => ((C i y).re : ℂ) * z) he.symm
        _ = _ := by ring
    simp_rw [hP]
    rw [integral_add (hi i hf hfs).ofReal ((hi i hh hhs).ofReal.const_mul _),
      integral_const_mul, integral_complex_ofReal, integral_complex_ofReal]
  simp only [he, Finset.sum_add_distrib, ← Complex.ofReal_sum, ← Finset.mul_sum, hfz, hhz,
    Complex.ofReal_zero, mul_zero, add_zero]

set_option backward.isDefEq.respectTransparency false in
/-- Vanishing of the residual in an open part of the harmonic chart gives the
intrinsic weak Lie equation for the extended field there. -/
theorem contact_lieOn_of_residual_zero [T2Space M] (g : Metric n M) (k : Tensor n M)
    (c : CoordPatch n M) {V₀ : Set (E n)} (hV₀ : IsOpen V₀) (hV₀U : V₀ ⊆ c.U)
    {w : Fin n → M → ℂ} {Dw : Fin n → Form n M} (hw : ∀ a, H1Zero (w a) (Dw a))
    (hR : ∀ i j, (fun y => contactResidual g k c w Dw y i j) =ᵐ[volume.restrict V₀] 0) :
    LieOn g k (contactField c w) (c.φ '' V₀) := by
  let N := c.φ '' V₀
  have hN : IsOpen N := by
    have heq : N = c.φ '' (c.U : Set (E n)) ∩ c.ψ ⁻¹' V₀ := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨⟨y, hV₀U hy, rfl⟩, by rwa [mem_preimage, c.left_inv y (hV₀U hy)]⟩
      · rintro ⟨⟨y, hy, rfl⟩, hyV⟩
        exact ⟨y, by rwa [mem_preimage, c.left_inv y hy] at hyV, rfl⟩
    rw [heq]
    exact c.inv_smooth.continuousOn.isOpen_inter_preimage c.isOpen_image hV₀
  have hNi : N ⊆ (J).interior M := (image_mono hV₀U).trans c.image_interior
  intro p
  let e := extChartAt J p
  let U : Opens (E n) := ⟨e.target ∩ e.symm ⁻¹' N, isOpen_chart_field_domain p hN hNi⟩
  let V : Opens (E n) := ⟨V₀ ∩ GP.W c p, hV₀.inter (GP.isOpen_W c p)⟩
  let H := c.ψ ∘ e.symm
  let F := e ∘ c.φ
  have hUV : MapsTo H U V := by
    intro z hz
    obtain ⟨y, hy, hye⟩ := hz.2
    have hcH : H z = y := by
      change c.ψ (e.symm z) = y
      rw [← hye, c.left_inv y (hV₀U hy)]
    rw [hcH]
    refine ⟨hy, hV₀U hy, ?_⟩
    change c.φ y ∈ e.source
    rw [hye]
    exact e.map_target hz.1
  have hUH (z : E n) (hz : z ∈ U) : c.φ (H z) = e.symm z := by
    obtain ⟨y, hy, hye⟩ := hz.2
    change c.φ (c.ψ (e.symm z)) = e.symm z
    rw [← hye, c.left_inv y (hV₀U hy)]
  have hFH (z : E n) (hz : z ∈ U) : F (H z) = z := by
    change e (c.φ (H z)) = z
    rw [hUH z hz, e.right_inv hz.1]
  have hHInj : InjOn H U := fun z hz z' hz' he =>
    (hFH z hz).symm.trans ((congrArg F he).trans (hFH z' hz'))
  have hF := (GP.contDiffOn_chi c p).mono (show (V : Set (E n)) ⊆ GP.W c p from inter_subset_right)
  have hH : ContDiffOn ℝ ∞ H U := by
    refine contMDiffOn_iff_contDiffOn.1 (c.inv_smooth.comp
      ((contMDiffOn_extChartAt_symm (I := J) (n := ∞) p).mono
        (show (U : Set (E n)) ⊆ e.target from inter_subset_left)) ?_)
    exact fun z hz => (image_mono hV₀U) hz.2
  have hJ (z : E n) (hz : z ∈ U) :
      (fderiv ℝ F (H z)).comp (fderiv ℝ H z) = ContinuousLinearMap.id ℝ (E n) := by
    have hgood : F ∘ H =ᶠ[𝓝 z] id := by
      filter_upwards [U.isOpen.mem_nhds hz] with y hy
      exact hFH y hy
    have hf := (hF.contDiffAt (V.isOpen.mem_nhds (hUV hz))).differentiableAt (by simp)
    have hh := (hH.contDiffAt (U.isOpen.mem_nhds hz)).differentiableAt (by simp)
    rw [← fderiv_comp z hf hh, hgood.fderiv_eq, fderiv_id]
  have hJv (z : E n) (hz : z ∈ U) (v : E n) : fderiv ℝ F (H z) (fderiv ℝ H z v) = v :=
    DFunLike.congr_fun (hJ z hz) v
  have hdet (z : E n) (hz : z ∈ U) : (fderiv ℝ H z).det ≠ 0 := by
    have hi : Function.Injective (fderiv ℝ H z) := fun u v he =>
      (hJv z hz u).symm.trans ((congrArg (fderiv ℝ F (H z)) he).trans (hJv z hz v))
    have hs := LinearMap.surjective_of_injective (f := (fderiv ℝ H z).toLinearMap) hi
    exact isUnit_iff_ne_zero.mp ((LinearMap.isUnit_iff_isUnit_det _).mp
      ((Module.End.isUnit_iff _).mpr ⟨hi, hs⟩))
  let gV := fun y => Cap.chartBilinear (pullMetric g c.φ y)
  let gU := Cap.chartMetric g p
  have hgV : ContDiffOn ℝ ∞ gV V :=
    (contact_bilinear_smooth (GP.pullMetric_contDiffOn g c)).mono (fun y hy => hy.2.1)
  have hgU : ContDiffOn ℝ ∞ gU U := (Cap.chartMetric_contDiffOn g p).mono inter_subset_left
  have hgUV (z : E n) (hz : z ∈ U) (u v : E n) :
      gU z u v = gV (H z) (fderiv ℝ H z u) (fderiv ℝ H z v) := by
    have he := contact_metric_transition c g p (hUV hz).2 (fderiv ℝ H z u) (fderiv ℝ H z v)
    change gV (H z) (fderiv ℝ H z u) (fderiv ℝ H z v) =
      gU (F (H z)) (fderiv ℝ F (H z) (fderiv ℝ H z u)) (fderiv ℝ F (H z) (fderiv ℝ H z v)) at he
    rw [hJv z hz, hJv z hz, hFH z hz] at he
    exact he.symm
  let Y (a : Fin n) (y : E n) := -(w a (c.φ y)).re
  let DY (i a : Fin n) (y : E n) := -(Dw a (c.φ y) (mfderiv Ie J c.φ y (axis i))).re
  let X := components (contactField c w) p
  have hVi : (⟨interior (V : Set (E n)), isOpen_interior⟩ : Opens (E n)) = V :=
    SetLike.coe_injective V.isOpen.interior_eq
  have hUo : (⟨interior (U : Set (E n)), isOpen_interior⟩ : Opens (E n)) = U :=
    SetLike.coe_injective U.isOpen.interior_eq
  have hY₀ (a : Fin n) : LocalL2 (V : Set (E n)) (Y a) :=
    fun K hK hKc => contact_l2_components g c (hw a) K (fun y hy => (hK hy).2.1) hKc
  have hDY (i a : Fin n) : WeakPartial (V : Set (E n)) i (Y a) (DY i a) := by
    refine ⟨fun K hK hKc => (contact_weakPartial g c hw i a).1 K (fun y hy => (hK hy).2.1) hKc, ?_⟩
    rw [hVi]
    exact (contact_weak_components g c hw i a).mono (fun y hy => hy.2.1)
  have hDY' (i a : Fin n) : TauCeti.HasWeakLineDerivOn volume V (Y a) (DY i a) (axis i) := by
    have hh := (hDY i a).2
    rwa [hVi] at hh
  let A (a b : Fin n) (z : E n) := (fderiv ℝ F (H z) (axis b)) a
  have hA (a b : Fin n) : ContDiffOn ℝ ∞ (A a b) U := by
    have ha : ContDiffOn ℝ ∞ (fun z => fderiv ℝ F z (axis b)) V :=
      (hF.fderiv_of_isOpen (m := ∞) V.isOpen (by simp)).clm_apply contDiffOn_const
    exact (EuclideanSpace.proj a).contDiff.comp_contDiffOn (ha.comp hH hUV)
  let W (a : Fin n) (z : E n) := ∑ b, A a b z * Y b (H z)
  obtain ⟨DW, hW, hDW⟩ := weak_chart_field_jet hH hdet hUV hY₀ hDY A hA
  have hpush (z : E n) (hz : z ∈ U) :
      fderiv ℝ F (H z) (WithLp.toLp 2 (fun a => Y a (H z))) =
        WithLp.toLp 2 (fun a => X a z) := by
    have he := contact_components_push c w (contactField c w) p (hUV hz).2 rfl
    change fderiv ℝ F (H z) (WithLp.toLp 2 (fun a => Y a (H z))) =
      WithLp.toLp 2 (fun a => X a (F (H z))) at he
    rwa [hFH z hz] at he
  have hpush' : ∀ᵐ z ∂volume.restrict (U : Set (E n)),
      fderiv ℝ H z (WithLp.toLp 2 (fun a => X a z)) = WithLp.toLp 2 (fun a => Y a (H z)) := by
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with z hz
    rw [← hpush z hz]
    have hi : Function.Injective (fderiv ℝ F (H z)) := by
      have hd := GP.det_chi_ne g c p (hUV hz).2
      exact (Module.End.isUnit_iff _).mp
        ((LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)) |>.1
    apply hi
    exact hJv z hz _
  have hWX (a : Fin n) : W a =ᵐ[volume.restrict (U : Set (E n))] X a := by
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with z hz
    have h := Cap.clm_exp ((EuclideanSpace.proj a : E n →L[ℝ] ℝ).comp (fderiv ℝ F (H z)))
      (WithLp.toLp 2 (fun b => Y b (H z)))
    change (fderiv ℝ F (H z) (WithLp.toLp 2 (fun b => Y b (H z)))) a =
      ∑ b, Y b (H z) * A a b z at h
    rw [hpush z hz] at h
    simpa only [W, mul_comm] using h.symm
  have hDX (i a : Fin n) : WeakPartial (U : Set (E n)) i (X a) (DW i a) := by
    refine ⟨(hDW i a).1, ?_⟩
    rw [hUo]
    have hh := (hDW i a).2
    rw [hUo] at hh
    exact hh.congr_ae (hWX a)
  have hDX' (i a : Fin n) : TauCeti.HasWeakLineDerivOn volume U (X a) (DW i a) (axis i) := by
    have hh := (hDX i a).2
    rwa [hUo] at hh
  have hnat := weakChartLie_change_chart_ae hH hdet hUV hgU hgV hgUV hDX' hDY' hpush'
  have hzeroV : ∀ᵐ y ∂volume.restrict (V : Set (E n)), ∀ i j, contactResidual g k c w Dw y i j = 0 :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => ae_restrict_of_ae_restrict_of_subset inter_subset_left (hR i j)
  have hzeroU := ae_restrict_comp_of_differentiableOn volume U.isOpen
    (hH.differentiableOn (by simp)) hHInj hdet hUV hzeroV
  refine ⟨DW, fun a K hK hKc => (hW a K hK hKc).ae_eq
    (ae_restrict_of_ae_restrict_of_subset hK (hWX a)), hDX, ?_⟩
  intro i j
  change ∀ᵐ y ∂volume.restrict (interior (U : Set (E n))), _
  rw [show interior (U : Set (E n)) = (U : Set (E n)) from U.isOpen.interior_eq]
  filter_upwards [ae_restrict_mem U.isOpen.measurableSet, hnat, hzeroU] with z hz hnz hzz
  have hzt : z ∈ interior e.target := by
    rw [← U.isOpen.interior_eq] at hz
    exact interior_mono inter_subset_left hz
  have hvd := (hgV.contDiffAt (V.isOpen.mem_nhds (hUV hz))).differentiableAt (by simp)
  have hXV : ∀ u v, Cap.chartBilinear (contactTensorCoeff k c (H z)) u v =
      weakChartLie gV (H z) (WithLp.toLp 2 (fun a => Y a (H z)))
        (Cap.vectorJet (fun i a => DY i a (H z))) u v := by
    refine Cap.chartBilinear_eq_of_axes _ _ (fun i j => ?_)
    rw [Cap.chartBilinear_axis, weakChartLie_axis hvd]
    have ha (i j : Fin n) (z : E n) : gV z (axis i) (axis j) = pullMetric g c.φ z i j :=
      Cap.chartBilinear_axis (pullMetric g c.φ z) i j
    simp_rw [ha]
    exact sub_eq_zero.mp (hzz i j)
  have ht := contact_tensor_transition c k p (hUV hz).2 (fderiv ℝ H z (axis i)) (fderiv ℝ H z (axis j))
  change _ = Cap.chartBilinear (tensorCoeff k p · · (F (H z)))
    (fderiv ℝ F (H z) (fderiv ℝ H z (axis i))) (fderiv ℝ F (H z) (fderiv ℝ H z (axis j))) at ht
  rw [hFH z hz, hJv z hz, hJv z hz, Cap.chartBilinear_axis] at ht
  have he := ht.symm.trans ((hXV _ _).trans (hnz (axis i) (axis j)).symm)
  change _ = Cap.chartLieJet g p z _ _ (axis i) (axis j) at he
  rw [Cap.chartLieJet_axis g p hzt] at he
  exact he

/-- The intrinsic local Lie tensor determined by the harmonic chart jet. -/
def contactLieTensor (g : Metric n M) (c : CoordPatch n M)
    (w : Fin n → M → ℂ) (Dw : Fin n → Form n M) : Tensor n M := fun x =>
  let A : E n →L[ℝ] E n := mfderiv J Ie c.ψ x
  let G := pullMetric g c.φ
  let V (a : Fin n) (y : E n) := -(w a (c.φ y)).re
  let D (i a : Fin n) (y : E n) := -(Dw a (c.φ y) (mfderiv Ie J c.φ y (axis i))).re
  show E n →L[ℝ] E n →L[ℝ] ℝ from
    ContinuousLinearMap.bilinearComp (Cap.chartBilinear (contactLieCoeff G V D (c.ψ x))) A A

theorem contactLieTensor_chart (g : Metric n M) (c : CoordPatch n M)
    (w : Fin n → M → ℂ) (Dw : Fin n → Form n M) {y : E n} (hy : y ∈ c.U) (i j : Fin n) :
    contactTensorCoeff (contactLieTensor g c w Dw) c y i j =
      contactLieCoeff (pullMetric g c.φ) (fun a z => -(w a (c.φ z)).re)
        (fun i a z => -(Dw a (c.φ z) (mfderiv Ie J c.φ z (axis i))).re) y i j := by
  have hψ : MDifferentiableAt J Ie c.ψ (c.φ y) :=
    ((c.inv_smooth (c.φ y) ⟨y, hy, rfl⟩).contMDiffAt
      (c.isOpen_image.mem_nhds ⟨y, hy, rfl⟩)).mdifferentiableAt (by simp)
  have hφ : MDifferentiableAt Ie J c.φ y :=
    ((c.smooth y hy).contMDiffAt (c.U.isOpen.mem_nhds hy)).mdifferentiableAt (by simp)
  have hcomp : mfderiv Ie Ie (c.ψ ∘ c.φ) y = ContinuousLinearMap.id ℝ _ := by
    have h : (c.ψ ∘ c.φ) =ᶠ[𝓝 y] id := by
      filter_upwards [c.U.isOpen.mem_nhds hy] with z hz using c.left_inv z hz
    rw [h.mfderiv_eq]; exact mfderiv_id
  rw [mfderiv_comp y hψ hφ] at hcomp
  have haxis (i : Fin n) :
      (mfderiv J Ie c.ψ (c.φ y) (mfderiv Ie J c.φ y (axis i)) : E n) = axis i :=
    DFunLike.congr_fun hcomp (axis i)
  unfold contactTensorCoeff contactLieTensor
  dsimp only
  change Cap.chartBilinear _ (mfderiv J Ie c.ψ (c.φ y) (mfderiv Ie J c.φ y (axis i)))
    (mfderiv J Ie c.ψ (c.φ y) (mfderiv Ie J c.φ y (axis j))) = _
  rw [haxis, haxis, c.left_inv y hy, Cap.chartBilinear_axis]

theorem contactLieTensor_symm (g : Metric n M) (c : CoordPatch n M)
    (w : Fin n → M → ℂ) (Dw : Fin n → Form n M) (x : M) (u v : TangentSpace J x) :
    contactLieTensor g c w Dw x u v = contactLieTensor g c w Dw x v u := by
  let B : E n →L[ℝ] E n := mfderiv J Ie c.ψ x
  let G := pullMetric g c.φ
  let V (a : Fin n) (y : E n) := -(w a (c.φ y)).re
  let D (i a : Fin n) (y : E n) := -(Dw a (c.φ y) (mfderiv Ie J c.φ y (axis i))).re
  change Cap.chartBilinear (contactLieCoeff G V D (c.ψ x)) (B u) (B v) =
    Cap.chartBilinear (contactLieCoeff G V D (c.ψ x)) (B v) (B u)
  rw [Cap.chartBilinear_apply, Cap.chartBilinear_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hg : ∀ᶠ z in 𝓝 (c.ψ x), ∀ i j, G z i j = G z j i :=
    .of_forall fun z i j => g.symm _ _ _
  rw [contactLieCoeff_symm V D hg j i]
  ring

theorem contactLieOn [T2Space M] (g : Metric n M) (c : CoordPatch n M)
    {w : Fin n → M → ℂ} {Dw : Fin n → Form n M} (hw : ∀ a, H1Zero (w a) (Dw a)) :
    LieOn g (contactLieTensor g c w Dw) (contactField c w) (c.φ '' (c.U : Set (E n))) := by
  refine contact_lieOn_of_residual_zero g _ c c.U.isOpen Subset.rfl hw (fun i j => ?_)
  filter_upwards [ae_restrict_mem c.U.isOpen.measurableSet] with y hy
  exact sub_eq_zero.mpr (contactLieTensor_chart g c w Dw hy i j)

theorem contactResidualDensity_symm (g : Metric n M) (k : Tensor n M) (c : CoordPatch n M)
    (hk : ∀ x v w, k x v w = k x w v)
    (w : Fin n → M → ℂ) (Dw : Fin n → Form n M) {y : E n} (hy : y ∈ c.U) :
    (contactResidualDensity g k c w Dw y)ᵀ = contactResidualDensity g k c w Dw y := by
  have hm (z : E n) (hz : z ∈ c.U) (i j : Fin n) :
      pullMetric g c.φ z i j = pullMetric g c.φ z j i :=
    by
      have h := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A j i)
        (GP.pullMetric_posDef g c hz).1
      simpa [conjTranspose_apply] using h
  have hy₀ : (pullMetric g c.φ y)ᵀ = pullMetric g c.φ y := by
    ext i j; exact hm y hy j i
  have hy₁ : (contactResidual g k c w Dw y)ᵀ = contactResidual g k c w Dw y := by
    ext i j
    simp only [Matrix.transpose_apply, contactResidual, contactTensorCoeff]
    rw [hk (c.φ y) (mfderiv Ie J c.φ y (axis j)), contactLieCoeff_symm _ _
      ((show ∀ᶠ z in 𝓝 y, z ∈ c.U from c.U.isOpen.mem_nhds hy).mono hm) j i]
  have h := contactVariation_transpose hy₀ hy₁
  ext i j
  exact congrArg (fun r : ℝ => (↑(Thm21.Jg (pullMetric g c.φ) y * r) : ℂ))
    (congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A i j) h)

theorem contactResidual_eq_zero_of_density (hn : 3 ≤ n) (g : Metric n M) (k : Tensor n M)
    (c : CoordPatch n M) (w : Fin n → M → ℂ) (Dw : Fin n → Form n M)
    {y : E n} (hy : y ∈ c.U) (hz : contactResidualDensity g k c w Dw y = 0) :
    contactResidual g k c w Dw y = 0 := by
  have hG := GP.pullMetric_posDef g c hy
  apply contactVariation_eq_zero hn (isUnit_iff_ne_zero.mpr hG.det_pos.ne')
  ext i j
  have hij := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => (A i j).re) hz
  change Thm21.Jg (pullMetric g c.φ) y *
    contactVariation (pullMetric g c.φ y) (contactResidual g k c w Dw y) i j = 0 at hij
  exact (mul_eq_zero.mp hij).resolve_left (Real.sqrt_pos.mpr hG.det_pos).ne'

end Chart
end LocalCalderon.Global
