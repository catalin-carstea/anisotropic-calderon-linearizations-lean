module

public import Proof.LocalCalderon.CollarF1Rellich
public import Proof.LocalCalderon.CollarD4Expansions
import Proof.LocalCalderon.CollarD4XTrace
import Proof.LocalCalderon.PropGermC4Bridge
import Mathlib

/-! Pointwise coefficients of the radial Rellich and Hardy multipliers. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Energy
open LocalCalderon.Thm21 D4X PG
open scoped ContDiff
variable {n : ℕ}

theorem lap_sq_of_eikonal {g : MetricField n} {f : E n → ℝ} {x : E n}
    (hG : (g x).PosDef) (hf : ContDiffAt ℝ 2 f x)
    (he : gInner g x (gradVec g f x) (gradVec g f x) = 1) :
    lap g (fun z => f z ^ 2 / 2) x = f x * lap g f x + 1 := by
  let q := fun i => d1 f i x
  have hgrad : gradVec g f x = grF g x q := rfl
  have HQ : (∑ i, ∑ j, (g x)⁻¹ i j * q i * q j) = 1 := by
    rw [hgrad, PG.gInner_eq, G_mulVec_gr hG, dotProduct_comm, grF_eq, ← PG.qf_eq] at he
    exact he
  rw [lap_eq, lap_eq, hessMat_sq g hf]
  simp only [mul_add, Finset.sum_add_distrib]
  have h₁ : (∑ i, ∑ j, (g x)⁻¹ i j * (f x * hessMat g f x i j)) =
      f x * ∑ i, ∑ j, (g x)⁻¹ i j * hessMat g f x i j := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h₂ : (∑ i, ∑ j, (g x)⁻¹ i j * (d1 f i x * d1 f j x)) = 1 := by
    rw [← HQ]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by dsimp [q]; ring
  rw [h₁,h₂]

/-- Coefficient of the radial Lie derivative after expanding
`(ℓ^k - 1) ∇(ℓ²/2)`. Here `radialSq` is `|dℓ(p)|²`. -/
def radialBulk (k W normSq radialSq Hess Lap : ℝ) : ℝ :=
  2 * (W - 1) * Hess + 2 * k * W * radialSq - ((W - 1) * Lap + k * W) * normSq

theorem radialBulk_decomposition (d k W P B E T : ℝ) :
    radialBulk k W P (P - B) (P + E) (d + T) =
      ((k - d + 2) * W + d - 2) * P - 2 * k * W * B +
        (W - 1) * (2 * E - T * P) := by
  unfold radialBulk
  ring

/-- Uniform coercivity of the radial multiplier modulo the transverse
energy already controlled by the tangential multiplier. -/
theorem radialBulk_lower {W P B E T ε : ℝ} (hn : 2 ≤ n)
    (hW : 1 ≤ W) (hP : 0 ≤ P) (hε : 0 ≤ ε)
    (hsmall : ((n : ℝ) + 2) * ε ≤ 1 / 2)
    (hE : |E| ≤ ε * P) (hT : |T| ≤ (n : ℝ) * ε) :
    W * P - 2 * ((n : ℝ) - 1 / 2) * W * B ≤
      radialBulk ((n : ℝ) - 1 / 2) W P (P - B) (P + E) ((n : ℝ) + T) := by
  let d : ℝ := n
  have hd : 2 ≤ d := by dsimp [d]; exact_mod_cast hn
  have hE' := (abs_le.mp hE).1
  have hT' := mul_le_mul_of_nonneg_right (abs_le.mp hT).2 hP
  have hterm : -((d + 2) * ε * P) ≤ 2 * E - T * P := by
    nlinarith only [hE',hT']
  have herr : -(W * (P / 2)) ≤ (W - 1) * (2 * E - T * P) := by
    have hεP : (d + 2) * ε * P ≤ P / 2 := by
      have H := mul_le_mul_of_nonneg_right hsmall hP
      change (d + 2) * ε * P ≤ (1 / 2 : ℝ) * P at H
      linarith only [H]
    calc
      _ ≤ -((W - 1) * (P / 2)) := by
        have H := mul_le_mul_of_nonneg_right (sub_le_self W zero_le_one) (div_nonneg hP (by norm_num : (0 : ℝ) ≤ 2))
        linarith
      _ ≤ (W - 1) * (-((d + 2) * ε * P)) := by
        simpa only [mul_neg] using neg_le_neg (mul_le_mul_of_nonneg_left hεP (sub_nonneg.mpr hW))
      _ ≤ _ := mul_le_mul_of_nonneg_left hterm (sub_nonneg.mpr hW)
  rw [radialBulk_decomposition]
  change W * P - 2 * (d - 1 / 2) * W * B ≤
    ((d - 1 / 2 - d + 2) * W + d - 2) * P - 2 * (d - 1 / 2) * W * B + (W - 1) * (2 * E - T * P)
  nlinarith only [herr,mul_nonneg (sub_nonneg.mpr hd) hP]

/-- The Hardy divergence contains the radial Laplacian error at precisely
the scale of the first-order distance Hessian. -/
theorem hardy_div_lower {L W T : ℝ} (hn : 2 ≤ n) (hL : 0 < L) (hW : 0 ≤ W)
    (hT : |L * T - ((n : ℝ) - 1)| ≤ 1 / 2) :
    W / L ^ 2 ≤ W / L * T + ((n : ℝ) - 3 / 2) * (W / L ^ 2) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h' : 1 ≤ L * T + (n : ℝ) - 3 / 2 := by linarith only [hn', (abs_le.mp hT).1]
  have H := mul_le_mul_of_nonneg_left h' (div_nonneg hW (sq_nonneg L))
  convert H using 1
  · ring
  · field_simp [hL.ne']; ring

end LocalCalderon.Thm21.Geom.Energy
