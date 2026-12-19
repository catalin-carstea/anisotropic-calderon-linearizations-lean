module
public import Proof.LocalCalderon.CollarF2WeakAnnulus
public import Proof.LocalCalderon.CollarF2Pulse
import Proof.LocalCalderon.CollarF2CutoffWeight
import Proof.LocalCalderon.PropGermInterp
import Proof.LocalCalderon.ProductUCPAdm
import Mathlib

public section
namespace LocalCalderon.Thm21.Geom.Trace
open Set Filter MeasureTheory TopologicalSpace LocalCalderon.Thm21
open scoped Topology ContDiff ENNReal BigOperators
set_option maxSynthPendingDepth 4

theorem norm_firstJet_le_coordinate {N : ℕ} (G : E N → E N →L[ℝ] ℂ) (x : E N) :
    ‖G x‖ ≤ (N : ℝ) * jetGradientNorm G x := by
  apply (G x).opNorm_le_bound (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
  intro v
  have hV : v = ∑ i : Fin N, v i • axis i := by
    simpa only [OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.basisFun_repr, axis] using
      ((EuclideanSpace.basisFun (Fin N) ℝ).toBasis.sum_repr v).symm
  conv_lhs => rw [hV, map_sum]
  refine (norm_sum_le Finset.univ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin N, jetGradientNorm G x * ‖v‖ := by
      apply Finset.sum_le_sum
      intro i hi
      rw [map_smul, norm_smul]
      calc
        _ ≤ ‖v‖ * jetGradientNorm G x :=
          mul_le_mul (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i)
            (jetGradientNorm_ge G x i) (norm_nonneg _) (norm_nonneg _)
        _ = _ := mul_comm _ _
    _ = (N : ℝ) * jetGradientNorm G x * ‖v‖ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

theorem coordinate_le_norm_firstJet {N : ℕ} (G : E N → E N →L[ℝ] ℂ) (x : E N) :
    jetGradientNorm G x ≤ Real.sqrt N * ‖G x‖ := by
  refine (Real.sqrt_le_iff).2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  calc
      (∑ i : Fin N, ‖G x (axis i)‖ ^ 2) ≤ ∑ _i : Fin N, ‖G x‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        apply pow_le_pow_left₀ (norm_nonneg _)
        simpa [PG.norm_axis] using (G x).le_opNorm (axis i)
      _ = _ := by simp

theorem norm_product_jet_le {n : ℕ} (DH : P n → P n →L[ℝ] ℂ) (p : P n) :
    ‖DH p‖ ≤ ((n + n : ℕ) : ℝ) * ‖(PU.pe n).toContinuousLinearMap‖ *
      jetGradientNorm (fromProductD1 DH) (PU.pe n p) := by
  let x := PU.pe n p
  have he : (fromProductD1 DH x).comp (PU.pe n).toContinuousLinearMap = DH p := by
    apply ContinuousLinearMap.ext
    intro v
    change DH (PU.peInv (PU.pe n p)) ((PU.pe n).symm (PU.pe n v)) = DH p v
    rw [show PU.peInv (PU.pe n p) = p from (PU.pe n).symm_apply_apply p,
      ContinuousLinearEquiv.symm_apply_apply]
  rw [← he]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul_of_nonneg_right (norm_firstJet_le_coordinate _ _) (norm_nonneg _)).trans_eq
      (by ring))

/-- The exact pulse weight is the square root of the transition gradient
weight. Its two powers of z give the remaining mass and source weights. -/
theorem pulse_weight_squares (n : ℕ) {r : ℝ} (hr : 0 < r) (χ : ℝ) :
    let z := r ^ (1 / 18 : ℝ)
    let k : ℝ := n - 1 / 2
    let q := ((k - 2) / 18 - k) / 2
    (χ * r ^ q) ^ 2 = χ ^ 2 * (z / r) ^ k * z⁻¹ ^ 2 ∧
    (χ * r ^ q / z) ^ 2 = χ ^ 2 * (z / r) ^ k * z⁻¹ ^ 4 ∧
    (χ * r ^ q * z) ^ 2 = χ ^ 2 * (z / r) ^ k := by
  let z := r ^ (1 / 18 : ℝ)
  let k : ℝ := n - 1 / 2
  let q := ((k - 2) / 18 - k) / 2
  have hz : 0 < z := Real.rpow_pos_of_pos hr _
  have hW : (r ^ q) ^ 2 = (z / r) ^ k * z⁻¹ ^ 2 := by
    rw [← sqrt_transition_weight n hr, Real.sq_sqrt (by positivity)]
    have he : z ^ (-2 : ℝ) = z⁻¹ ^ 2 := by
      rw [Real.rpow_neg hz.le, Real.rpow_two, inv_pow]
    rw [he]
  refine ⟨by rw [mul_pow, hW]; ring, ?_, ?_⟩
  · change (χ * r ^ q / z) ^ 2 = χ ^ 2 * (z / r) ^ k * z⁻¹ ^ 4
    rw [div_eq_mul_inv, mul_pow, mul_pow, hW]
    ring
  · change (χ * r ^ q * z) ^ 2 = χ ^ 2 * (z / r) ^ k
    rw [mul_pow, mul_pow, hW]
    field_simp

end LocalCalderon.Thm21.Geom.Trace
#print axioms LocalCalderon.Thm21.Geom.Trace.norm_product_jet_le
#print axioms LocalCalderon.Thm21.Geom.Trace.pulse_weight_squares
