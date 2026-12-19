module

public import Proof.LocalCalderon.ENodeC8Level
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.C8
open Set Filter Topology Metric Matrix
open scoped ContDiff
open LocalCalderon LocalCalderon.Thm21 MT
variable {n : ℕ}

set_option maxHeartbeats 800000 in
/-- Exact mixed strictness for a normalized chord and an affine interface
with constant metric. -/
theorem flat_mixed_test {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    {om : E n} (hom : qd G (fun i => om i) = 1) {β : E n →L[ℝ] ℝ}
    (hβ : β ≠ 0) (horder : 0 ≤ β om) {c : ℝ} (hc : 0 < c)
    {ρ : P n → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (he : ρ =ᶠ[𝓝 (om, 0)] (fun q => c * nrm G (q.1 - q.2) - (β q.2 + c))) :
    MixedTest (fun _ => G) (fun _ => G) ρ (om, 0) := by
  let w : Fin n → ℝ := fun i => om i
  let γ := G⁻¹ *ᵥ (fun i => β (axis i))
  have hS := transpose_eq_of_posDef hG
  have hGγ : G *ᵥ γ = fun i => β (axis i) := mulVec_inv_mulVec hG _
  have hγ : γ ≠ 0 := by
    intro hz
    apply hβ
    ext z
    have hβi : ∀ i, β (axis i) = 0 := by
      intro i
      have := congrFun hGγ i
      simpa [hz] using this.symm
    rw [clm_expand]
    simp [hβi]
  have hlm : 0 ≤ bf G w γ := by
    rw [bf, hGγ]
    rw [clm_expand β om] at horder
    exact horder
  have hqn : 0 < qd G γ := hG.dotProduct_mulVec_pos hγ
  have ha : 0 < qd G (fun i => (((om,0) : P n).1 - ((om,0) : P n).2) i) := by simp [hom]
  have hw : (fun i => (((om,0) : P n).1 - ((om,0) : P n).2) i) = w := by simp [w]
  have hroot : Real.sqrt (qd G (fun i => (((om,0) : P n).1 - ((om,0) : P n).2) i)) = 1 := by
    simp [hom]
  have hβc : ContDiff ℝ ∞ (fun y => β y + c) := β.contDiff.add contDiff_const
  have hβd : (fderiv ℝ (fun y => β y + c)) = fun _ => β :=
    funext fun y => (β.hasFDerivAt.add_const c).fderiv
  have hrx : PG.rx ρ (om,0) = G *ᵥ (c • w) + 0 := by
    rw [level_rx hS c hβc ha he, hroot, hw]
    simp
  have hry : PG.ry ρ (om,0) = G *ᵥ (-(c • w + γ)) + 0 := by
    rw [level_ry hS c hβc ha he hG, hroot, hw, hβd]
    simp [γ]
  have hQ (u v : Fin n → ℝ) :
      PG.QF (fun _ => G) (fun _ => G) ρ (om,0) u v = c * pq G w (u - v) := by
    rw [level_QF hS c hβc ha he hρ, hroot, hw, hβd]
    simp [christoffel, d1]
  obtain ⟨R₀, hR₀, hl⟩ := posdef_lower hG
  let R := 1 + R₀ + n + c + qd G γ + (∑ k, ∑ l, |G k l|) + (∑ k, ∑ l, |G⁻¹ k l|)
  have hG₀ := sum_abs_nonneg G
  have hGi := sum_abs_nonneg G⁻¹
  have hR : 1 ≤ R := by dsimp [R]; have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hnR : (n : ℝ) ≤ R := by dsimp [R]; have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hcR : c ≤ R := by dsimp [R]; have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hγR : qd G γ ≤ R := by dsimp [R]; have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hR₀R : R₀ ≤ R := by dsimp [R]; have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hGR (i j : Fin n) : |G i j| ≤ R := (entry_le_sum G i j).trans (by
    dsimp [R]; have := Nat.cast_nonneg (α := ℝ) n; linarith)
  have hGinv (i j : Fin n) : |G⁻¹ i j| ≤ R := (entry_le_sum G⁻¹ i j).trans (by
    dsimp [R]; have := Nat.cast_nonneg (α := ℝ) n; linarith)
  have hlow (z : Fin n → ℝ) : ‖z‖ ^ 2 ≤ R * qd G z :=
    (hl z).trans (mul_le_mul_of_nonneg_right hR₀R (qd_nonneg_of_posDef hG z))
  have hμ := muA_pos hc le_rfl hqn le_rfl
  have hθ := thA_pos hc le_rfl hqn le_rfl
  apply mixedTest_of_MTB
  rw [hrx, hry]
  apply lemC_main hG hG hG (δ := c) (A := c) (κ := qd G γ) (Γ := qd G γ)
    (K := 0) (R := R) (B := 2 * R ^ 2) (m := c ^ 2 / 4) (η := 0) (d := 1)
    hc hqn le_rfl hR hnR hGR hGinv hlow rfl rfl hcR hγR hom le_rfl le_rfl le_rfl le_rfl
  · exact le_rfl
  · norm_num
  · positivity
  · simpa using (show 0 ≤ c ^ 2 / 4 / 2 by positivity)
  · norm_num
  · simpa using hθ.le
  · simpa using (show 0 ≤ c * muA c c (qd G γ) (qd G γ) / 2 by positivity)
  · simpa using hlm
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · norm_num
  · simpa using (show 0 ≤ c * muA c c (qd G γ) (qd G γ) / 4 by positivity)
  · intro u v
    rw [hQ]
    ring_nf
    exact le_rfl

end LocalCalderon.Thm21.Geom.C8
