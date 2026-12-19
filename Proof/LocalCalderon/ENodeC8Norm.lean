module

public import Proof.LocalCalderon.ENodeC8RadialInterp
public import Proof.LocalCalderon.ENodeC8UniformPlan
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.C8
open Set Filter Topology _root_.Metric Matrix
open scoped ContDiff
open LocalCalderon.Thm21 MT
variable {n : ℕ}

theorem nrm_sq {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (x : E n) :
    nrm G x ^ 2 = radiusSq G x :=
  Real.sq_sqrt (qd_nonneg_of_posDef hG _)

theorem nrm_pos {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) {x : E n} (hx : x ≠ 0) :
    0 < nrm G x := by
  apply Real.sqrt_pos.mpr
  apply hG.dotProduct_mulVec_pos
  intro hz
  apply hx
  ext i
  exact congrFun hz i

theorem nrm_smul (G : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) (x : E n) :
    nrm G (r • x) = |r| * nrm G x := by
  change Real.sqrt (qd G (r • (fun i => x i))) = _
  rw [qd_smul, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]
  rfl

theorem nrm_neg (G : Matrix (Fin n) (Fin n) ℝ) (x : E n) :
    nrm G (-x) = nrm G x := by
  simpa using nrm_smul G (-1) x

theorem nrm_add_le {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (x y : E n) :
    nrm G (x + y) ≤ nrm G x + nrm G y := by
  let u : Fin n → ℝ := fun i => x i
  let v : Fin n → ℝ := fun i => y i
  have hS := transpose_eq_of_posDef hG
  have h1 := bf_sq_le G hS (qd_nonneg_of_posDef hG) u v
  change bf G u v ^ 2 ≤ radiusSq G x * radiusSq G y at h1
  have hnx : 0 ≤ nrm G x := Real.sqrt_nonneg _
  have hny : 0 ≤ nrm G y := Real.sqrt_nonneg _
  have hnx' : 0 ≤ nrm G (x+y) := Real.sqrt_nonneg _
  have hbf : bf G u v ≤ nrm G x * nrm G y := by
    rw [← nrm_sq hG x, ← nrm_sq hG y] at h1
    by_contra! h
    have hp : 0 < bf G u v - nrm G x * nrm G y := sub_pos.mpr h
    have hq : 0 < bf G u v + nrm G x * nrm G y :=
      add_pos_of_pos_of_nonneg ((mul_nonneg hnx hny).trans_lt h) (mul_nonneg hnx hny)
    nlinarith only [mul_pos hp hq,h1]
  have hsq : nrm G (x+y) ^ 2 ≤ (nrm G x + nrm G y) ^ 2 := by
    rw [nrm_sq hG]
    change qd G (u + v) ≤ _
    rw [qd_add G hS, show qd G u = radiusSq G x from rfl, show qd G v = radiusSq G y from rfl,
      ← nrm_sq hG, ← nrm_sq hG]
    nlinarith only [hbf]
  exact (pow_le_pow_iff_left₀ hnx' (add_nonneg hnx hny) two_ne_zero).mp hsq

theorem nrm_bounds {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) :
    ∃ k > 0, ∃ K > 0, ∀ x : E n, ‖x‖ ≤ k * nrm G x ∧ nrm G x ≤ K * ‖x‖ := by
  obtain ⟨R,hR,hl⟩ := posdef_lower hG
  let k := Real.sqrt ((n : ℝ) * R) + 1
  have hk : 0 < k := by dsimp [k]; positivity
  have hcont := continuous_nrm G
  have hzero : nrm G 0 = 0 := by simp [nrm, qd, bf]
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp
    (hcont.continuousAt.eventually (isOpen_Iio.mem_nhds (show nrm G 0 < 1 from hzero ▸ zero_lt_one)))
  refine ⟨k,hk,2/r,by positivity, fun x => ⟨?_,?_⟩⟩
  · have hx2 := (norm_sq_le_coord x).trans
      (mul_le_mul_of_nonneg_left (hl (fun i => x i)) (Nat.cast_nonneg n))
    change ‖x‖ ^ 2 ≤ (n : ℝ) * (R * radiusSq G x) at hx2
    rw [← nrm_sq hG, ← mul_assoc, ← Real.sq_sqrt (show 0 ≤ (n : ℝ) * R by positivity), ← mul_pow] at hx2
    have hx' : ‖x‖ ≤ Real.sqrt ((n : ℝ) * R) * nrm G x := (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) two_ne_zero).mp hx2
    exact hx'.trans (mul_le_mul_of_nonneg_right (by dsimp [k]; linarith) (Real.sqrt_nonneg _))
  · by_cases hx : x = 0
    · simp [hx, hzero]
    have hnorm : 0 < ‖x‖ := norm_pos_iff.2 hx
    let s := r / (2 * ‖x‖)
    have hs : 0 < s := by dsimp [s]; positivity
    have hsmall : s • x ∈ ball (0 : E n) r := by
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
      have hcalc : s * ‖x‖ = r/2 := by dsimp [s]; field_simp
      rw [hcalc]
      exact half_lt_self hr
    have hval := hball hsmall
    change nrm G (s • x) < 1 at hval
    rw [nrm_smul, abs_of_pos hs] at hval
    have hxle := (lt_div_iff₀ hs).2 (by simpa [mul_comm] using hval)
    have hcalc : 1 / s = 2 / r * ‖x‖ := by dsimp [s]; field_simp
    simpa only [hcalc] using hxle.le

theorem radialBall_eq_nrm {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (a : E n)
    {r : ℝ} (hr : 0 < r) : radialBall G a (r ^ 2) = {x | nrm G (x-a) < r} := by
  ext x
  change radiusSq G (x-a) < r ^ 2 ↔ nrm G (x-a) < r
  rw [← nrm_sq hG]
  exact pow_lt_pow_iff_left₀ (Real.sqrt_nonneg _) hr.le two_ne_zero

end LocalCalderon.Thm21.Geom.C8
