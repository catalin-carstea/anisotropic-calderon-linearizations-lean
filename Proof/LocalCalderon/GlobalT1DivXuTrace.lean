module

public import Proof.LocalCalderon.GlobalT1DivXu
public import Proof.LocalCalderon.GlobalT1DivTrace
public import Proof.LocalCalderon.GlobalT1DivGlue
import Mathlib
import TauCeti.Analysis.Sobolev.Leibniz

/-! # T1, piece B3 (chart level): `Xu` has zero normal trace.

Over a relatively open `T ⊆ range (𝓡∂ n)` covered by two relatively open pieces `R₁, R₂`:
on `R₁` every component `V a` has zero trace (`ByParts R₁ 0 (V a) (D 0 a)`), while on `R₂`
every tangential partial derivative `∂ₐû` (`a ≠ 0`) vanishes on the face. `V 0` has zero trace on
all of `T`. Then `∑ₐ ∂ₐû Vᵃ` has the zero-trace identity `ByParts T 0 (xu û V) (dxu û V D 0)`. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon.T1Div
open Set MeasureTheory Filter
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} [NeZero n]

theorem localL2_mono {D D' : Set (E n)} {F : Type*} [NormedAddCommGroup F] {f : E n → F}
    (h : LocalL2 D f) (hD : D' ⊆ D) : LocalL2 D' f := fun K hK hKc => h K (hK.trans hD) hKc

theorem weakPartial_mono {D D' : Set (E n)} (hD : D' ⊆ D) (hD' : RelOpen D') {i : Fin n}
    {f g : E n → ℝ} (h : WeakPartial D i f g) : WeakPartial D' i f g := by
  refine ⟨localL2_mono h.1 hD, h.2.mono ?_⟩
  exact fun z hz => interior_mono hD hz

/-- **B3 (chart level).** -/
theorem xu_byParts_zero {T R₁ R₂ : Set (E n)} (hT : RelOpen T) (h₁ : RelOpen R₁)
    (h₂ : RelOpen R₂) (hs₁ : R₁ ⊆ T) (hs₂ : R₂ ⊆ T) (hcov : T ⊆ R₁ ∪ R₂) {û : E n → ℝ}
    (hû : ContDiffOn ℝ ∞ û T) {V : Fin n → E n → ℝ} {D : Fin n → Fin n → E n → ℝ}
    (hV : ∀ a, LocalL2 T (V a)) (hW : ∀ i a, WeakPartial T i (V a) (D i a))
    (hB0 : ByParts T 0 (V 0) (D 0 0)) (hB₁ : ∀ a, ByParts R₁ 0 (V a) (D 0 a))
    (hvan : ∀ y ∈ R₂, y 0 = 0 → ∀ a, a ≠ 0 → psi û a y = 0) :
    ByParts T 0 (xu û V) (dxu û V D 0) := by
  have hψ : ∀ a, ContDiffOn ℝ ∞ (psi û a) T := fun a => contDiffOn_dpart_real hT hû a
  have hψ2 : ∀ i a, ContDiffOn ℝ ∞ (psi2 û i a) T := fun i a => contDiffOn_dpart_real hT (hψ a) i
  have hD : ∀ a, LocalL2 T (D 0 a) := fun a => (hW 0 a).1
  have hLf : ∀ a, LocalL2 T (fun y => psi û a y * V a y) := fun a => by
    simpa only [smul_eq_mul] using
      LocalL2.smul_continuousOn (c := psi û a) (hψ a).continuousOn (hV a)
  have hLv : ∀ a, LocalL2 T (fun y => psi û a y * D 0 a y + psi2 û 0 a y * V a y) := fun a => by
    have h1 := LocalL2.smul_continuousOn (c := psi û a) (hψ a).continuousOn (hD a)
    have h2 := LocalL2.smul_continuousOn (c := psi2 û 0 a) (hψ2 0 a).continuousOn (hV a)
    simpa only [smul_eq_mul] using h1.add h2
  have hterm : ∀ a, ByParts T 0 (fun y => psi û a y * V a y)
      (fun y => psi û a y * D 0 a y + psi2 û 0 a y * V a y) := by
    intro a
    by_cases ha : a = 0
    · subst ha
      simpa only [smul_eq_mul] using byParts_mul_real hT (hψ 0) (hV 0) (hD 0) hB0
    · have hbR₁ : ByParts R₁ 0 (fun y => psi û a y * V a y)
          (fun y => psi û a y * D 0 a y + psi2 û 0 a y * V a y) := by
        simpa only [smul_eq_mul] using byParts_mul_real h₁ ((hψ a).mono hs₁)
          (localL2_mono (hV a) hs₁) (localL2_mono (hD a) hs₁) (hB₁ a)
      have hW2 := weakPartial_mono hs₂ h₂ (hW 0 a)
      have hmul := weakPartial_mul_real h₂ ((hψ a).mono hs₂) (localL2_mono (hV a) hs₂) hW2
      have hbR₂ : ByParts R₂ 0 (fun y => psi û a y * V a y)
          (fun y => psi û a y * D 0 a y + psi2 û 0 a y * V a y) := by
        refine byParts_zero_weighted h₂ (localL2_mono (hLf a) hs₂) hmul.1 hmul.2 (V a)
          (localL2_mono (hV a) hs₂) ?_
        intro K hKR hK
        obtain ⟨L, hL⟩ := exists_lip_of_vanish_face h₂ ((hψ a).mono hs₂)
          (fun y hy h0 => hvan y hy h0 a ha) hK hKR
        refine ⟨L, fun y hy => ?_⟩
        rw [norm_mul]
        calc ‖psi û a y‖ * ‖V a y‖ ≤ (L * y 0) * ‖V a y‖ :=
              mul_le_mul_of_nonneg_right (hL y hy) (norm_nonneg _)
          _ = L * y 0 * ‖V a y‖ := rfl
      exact byParts_glue hT h₁ h₂ hs₁ hs₂ hcov (localL2_mono (hLf a) hs₁)
        (localL2_mono (hLv a) hs₁) (localL2_mono (hLf a) hs₂) (localL2_mono (hLv a) hs₂)
        hbR₁ hbR₂
  have := byParts_finsetSum hT (i := 0) Finset.univ (fun a _ => hLf a) (fun a _ => hLv a)
    (fun a _ => hterm a)
  exact this

end LocalCalderon.T1Div
