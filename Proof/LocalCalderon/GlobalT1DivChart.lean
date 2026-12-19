module

public import Proof.LocalCalderon.TransportMult
public import Proof.LocalCalderon.WeakGreenHalf
public import Proof.LocalCalderon.WeakGreenLp
import Mathlib

/-! # T1, piece B5 (chart level): the weighted divergence of an `H¹` field integrates to zero
against a test function after one integration by parts.

Over a relatively open `T ⊆ range (𝓡∂ n)`: `V a ∈ L²_loc`, `D a` its weak `a`-derivative, `V 0`
with zero trace (`ByParts T 0`), `c` smooth on `T`. Then for each ambient test function `Ψ`
supported in `T`: `∫_T Σ_a (Ψ (c D_a + ∂_a c V_a) + ∂_aΨ (c V_a)) = 0`. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon.T1Div
open Set MeasureTheory Filter
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} [NeZero n]

/-- The chart-level weak derivative of the weighted component `c V a`. -/
abbrev wcomp (c : E n → ℝ) (V D : E n → ℝ) (a : Fin n) (y : E n) : ℝ :=
  c y * D y + fderivWithin ℝ c (range (𝓡∂ n)) y (axis a) * V y

theorem byParts_weighted {T : Set (E n)} (hT : RelOpen T) {c : E n → ℝ}
    (hc : ContDiffOn ℝ ∞ c T) {V D : E n → ℝ} (a : Fin n) (hV : LocalL2 T V)
    (hD : LocalL2 T D) (hw : WeakPartial T a V D)
    (h0 : a = 0 → ByParts T 0 V D) :
    ByParts T a (fun y => c y * V y) (wcomp c V D a) := by
  have hb : ByParts T a V D := by
    by_cases ha : a = 0
    · subst ha; exact h0 rfl
    · exact byParts_tangential hT ha hV hD hw.2
  have := byParts_mul_real hT hc hV hD hb
  simpa only [smul_eq_mul] using this

theorem localL2_wcomp {T : Set (E n)} (hT : RelOpen T) {c : E n → ℝ}
    (hc : ContDiffOn ℝ ∞ c T) {V D : E n → ℝ} (a : Fin n) (hV : LocalL2 T V)
    (hD : LocalL2 T D) : LocalL2 T (wcomp c V D a) := by
  have h1 := LocalL2.smul_continuousOn (c := c) hc.continuousOn hD
  have h2 := LocalL2.smul_continuousOn (c := fun y => fderivWithin ℝ c (range (𝓡∂ n)) y (axis a))
    (contDiffOn_dpart_real hT hc a).continuousOn hV
  simpa only [smul_eq_mul] using h1.add h2

/-- **Chart divergence identity.** -/
theorem chart_div_zero {T : Set (E n)} (hT : RelOpen T) {c : E n → ℝ}
    (hc : ContDiffOn ℝ ∞ c T) {V D : Fin n → E n → ℝ} (hV : ∀ a, LocalL2 T (V a))
    (hD : ∀ a, LocalL2 T (D a)) (hw : ∀ a, WeakPartial T a (V a) (D a))
    (h0 : ByParts T 0 (V 0) (D 0)) {Ψ : E n → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hΨc : HasCompactSupport Ψ) (hΨs : tsupport Ψ ∩ range (𝓡∂ n) ⊆ T) :
    (∀ a, IntegrableOn (fun y => Ψ y * wcomp c (V a) (D a) a y +
        partialD a Ψ y * (c y * V a y)) T) ∧
    ∫ y in T, ∑ a, (Ψ y * wcomp c (V a) (D a) a y + partialD a Ψ y * (c y * V a y)) = 0 := by
  have hcV : ∀ a, LocalL2 T (fun y => c y * V a y) := fun a => by
    simpa [smul_eq_mul] using LocalL2.smul_continuousOn (c := c) hc.continuousOn (hV a)
  have hby : ∀ a, ByParts T a (fun y => c y * V a y) (wcomp c (V a) (D a) a) := fun a =>
    byParts_weighted hT hc a (hV a) (hD a) (hw a) (fun h => h ▸ h0)
  have hint : ∀ a, IntegrableOn (fun y => Ψ y * wcomp c (V a) (D a) a y +
      partialD a Ψ y * (c y * V a y)) T := fun a => by
    simpa [smul_eq_mul] using integrableOn_testPair hT a (hcV a)
      (localL2_wcomp hT hc a (hV a) (hD a)) hΨ hΨc hΨs
  refine ⟨hint, ?_⟩
  rw [integral_finsetSum _ fun a _ => hint a]
  refine Finset.sum_eq_zero fun a _ => ?_
  simpa [smul_eq_mul] using integral_testPair_eq_zero hT (hcV a)
    (localL2_wcomp hT hc a (hV a) (hD a)) (hby a) hΨ hΨc hΨs

end LocalCalderon.T1Div
