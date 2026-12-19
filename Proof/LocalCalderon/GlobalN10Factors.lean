module

public import Proof.LocalCalderon.GlobalDefs
import Proof.LocalCalderon.GaugeSufficiencyDeriv
import TauCeti.Geometry.Manifold.Boundary.Invariance
import Mathlib

/-! # N10: extend positivity of the density factors and split them into the two gauges -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.N10

open Set
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

local notation "J" => 𝓡∂ n
local notation "Rr" => 𝓘(ℝ, ℝ)
local notation "Cc" => 𝓘(ℝ, ℂ)

/-- A nonzero smooth product that is positive on the interior stays positive through the
boundary. Its square root and the quotient of the first factor by that root give the
conformal and magnetic gauges. -/
theorem exists_gauge_factors {a b : M → ℂ} (ha : ContMDiff J Cc ∞ a) (hb : ContMDiff J Cc ∞ b)
    (hn : ∀ x, a x ≠ 0 ∧ b x ≠ 0)
    (hp : ∀ x ∈ (J).interior M, 0 < (a x * b x).re ∧ (a x * b x).im = 0)
    {s : Set M} (ha₁ : EqOn a 1 s) (hb₁ : EqOn b 1 s) :
    ∃ (c : M → ℝ) (κ : M → ℂ), ContMDiff J Rr ∞ c ∧ ContMDiff J Cc ∞ κ ∧
      (∀ x, 0 < c x ∧ κ x ≠ 0) ∧ EqOn c 1 (closure s) ∧ EqOn κ 1 (closure s) ∧
      ∀ x, c x = Real.sqrt ((a x * b x).re) ∧
        a x = (c x : ℂ) * κ x ∧ b x = (c x : ℂ) / κ x := by
  let t : M → ℝ := fun x => (a x * b x).re
  let w : M → ℝ := fun x => (a x * b x).im
  have hProd : ContMDiff J Cc ∞ (fun x => a x * b x) := contMDiff_mul_C ha hb
  have ht : ContMDiff J Rr ∞ t := Complex.reCLM.contDiff.contMDiff.comp hProd
  have hw : ContMDiff J Rr ∞ w := Complex.imCLM.contDiff.contMDiff.comp hProd
  have hD := ((J).dense_interior_of_finiteDimensional (M := M)).closure_eq
  have hw₀ : EqOn w 0 ((J).interior M) := fun x hx => (hp x hx).2
  have hwAll (x : M) : w x = 0 :=
    (hw₀.closure hw.continuous continuous_const) (hD.symm ▸ mem_univ x)
  have htNN (x : M) : 0 ≤ t x :=
    closure_minimal (show (J).interior M ⊆ t ⁻¹' Ici 0 from fun y hy => (hp y hy).1.le)
      (isClosed_Ici.preimage ht.continuous) (hD.symm ▸ mem_univ x)
  have htP (x : M) : 0 < t x := by
    refine (htNN x).lt_of_ne ?_
    intro h
    have hz : a x * b x = 0 := Complex.ext h.symm (hwAll x)
    exact mul_ne_zero (hn x).1 (hn x).2 hz
  let c : M → ℝ := Real.sqrt ∘ t
  have hc : ContMDiff J Rr ∞ c :=
    fun x => (Real.contDiffAt_sqrt (htP x).ne').contMDiffAt.comp x (ht x)
  have hcP (x : M) : 0 < c x := Real.sqrt_pos.2 (htP x)
  have hcC (x : M) : (c x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hcP x).ne'
  let κ : M → ℂ := fun x => a x / (c x : ℂ)
  have hκ : ContMDiff J Cc ∞ κ :=
    contMDiff_mul_C ha (contMDiff_inv_C (contMDiff_ofReal_C hc) hcC)
  have hκN (x : M) : κ x ≠ 0 := div_ne_zero (hn x).1 (hcC x)
  have hc₁ : EqOn c 1 s := fun x hx => by
    change Real.sqrt (a x * b x).re = 1
    rw [ha₁ hx, hb₁ hx]
    simp
  have hκ₁ : EqOn κ 1 s := fun x hx => by
    change a x / (c x : ℂ) = 1
    rw [ha₁ hx, hc₁ hx]
    simp
  refine ⟨c, κ, hc, hκ, fun x => ⟨hcP x, hκN x⟩, hc₁.closure hc.continuous continuous_const,
    hκ₁.closure hκ.continuous continuous_const, fun x => ⟨rfl, ?_, ?_⟩⟩
  · change a x = (c x : ℂ) * (a x / (c x : ℂ))
    field_simp [hcC x]
  · have hAb : a x * b x = ((c x : ℂ) ^ 2) := by
      rw [← Complex.ofReal_pow, show c x ^ 2 = t x from Real.sq_sqrt (htNN x)]
      exact Complex.ext (by simp [t]) (by simpa [w] using hwAll x)
    change b x = (c x : ℂ) / (a x / (c x : ℂ))
    apply (eq_div_iff (hκN x)).2
    change b x * (a x / (c x : ℂ)) = (c x : ℂ)
    rw [← mul_div_assoc, mul_comm (b x), hAb]
    field_simp

end LocalCalderon.Global.N10
