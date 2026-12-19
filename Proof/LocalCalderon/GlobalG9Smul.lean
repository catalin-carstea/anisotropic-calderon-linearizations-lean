module

public import Proof.LocalCalderon.GlobalG9Seeley
import Mathlib
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.WeakDeriv.Local

/-! # G9, `H²` in components: multiplication by smooth functions and extension of domains -/

@[expose] public section
noncomputable section
namespace LocalCalderon.G9
open Set MeasureTheory Filter TopologicalSpace TauCeti
open scoped ContDiff Topology

variable {n : ℕ} [NeZero n] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `a ∈ H²(Ω)` with first and second weak derivatives in components. -/
def H2c (Ω : Opens (E n)) (a : E n → F) (D : Fin n → E n → F)
    (DD : Fin n → Fin n → E n → F) : Prop :=
  (∀ i, HasWeakLineDerivOn volume Ω a (D i) (axis i)) ∧
    ∀ i j, HasWeakLineDerivOn volume Ω (D i) (DD i j) (axis j)

theorem H2c.mono {Ω Ω' : Opens (E n)} {a : E n → F} {D : Fin n → E n → F}
    {DD : Fin n → Fin n → E n → F} (h : H2c Ω a D DD) (hΩ : Ω' ≤ Ω) : H2c Ω' a D DD :=
  ⟨fun i => (h.1 i).mono hΩ, fun i j => (h.2 i j).mono hΩ⟩

/-- Directional derivative of a smooth function along `axis i`. -/
def th1 (θ : E n → ℝ) (i : Fin n) (x : E n) : ℝ := fderiv ℝ θ x (axis i)

/-- Second directional derivative of a smooth function. -/
def th2 (θ : E n → ℝ) (i j : Fin n) (x : E n) : ℝ := fderiv ℝ (th1 θ i) x (axis j)

theorem contDiff_th1 {θ : E n → ℝ} (hθ : ContDiff ℝ ∞ θ) (i : Fin n) :
    ContDiff ℝ ∞ (th1 θ i) :=
  (hθ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem th1_eq_zero {θ : E n → ℝ} {i : Fin n} {x : E n} (hx : x ∉ tsupport θ) : th1 θ i x = 0 := by
  have : fderiv ℝ θ x = 0 := by
    by_contra h
    exact hx (support_fderiv_subset ℝ h)
  simp [th1, this]

theorem tsupport_th1_subset (θ : E n → ℝ) (i : Fin n) : tsupport (th1 θ i) ⊆ tsupport θ := by
  refine closure_minimal (fun x hx => ?_) isClosed_closure
  by_contra h
  exact hx (th1_eq_zero h)

theorem th2_eq_zero {θ : E n → ℝ} {i j : Fin n} {x : E n} (hx : x ∉ tsupport θ) :
    th2 θ i j x = 0 := by
  have hx' : x ∉ tsupport (th1 θ i) := fun h => hx (tsupport_th1_subset θ i h)
  have : fderiv ℝ (th1 θ i) x = 0 := by
    by_contra h
    exact hx' (support_fderiv_subset ℝ h)
  unfold th2
  rw [this]
  simp

theorem H2c.smul {Ω : Opens (E n)} {a : E n → F} {D : Fin n → E n → F}
    {DD : Fin n → Fin n → E n → F} (h : H2c Ω a D DD) {θ : E n → ℝ} (hθ : ContDiff ℝ ∞ θ) :
    H2c Ω (fun x => θ x • a x) (fun i x => θ x • D i x + th1 θ i x • a x)
      (fun i j x => (θ x • DD i j x + th1 θ j x • D i x) +
        (th1 θ i x • D j x + th2 θ i j x • a x)) := by
  refine ⟨fun i => h.1 i |>.contDiff_smul hθ, fun i j => ?_⟩
  have e1 := (h.2 i j).contDiff_smul hθ
  have e2 := (h.1 j).contDiff_smul (contDiff_th1 hθ i)
  exact e1.add e2

/-- Extending the domain of a weak derivative across a region where everything vanishes. -/
theorem hasWeakLineDerivOn_extend {Ω₁ Ω₂ : Opens (E n)} {a a' : E n → F} {v : E n}
    (h : HasWeakLineDerivOn volume Ω₁ a a' v)
    (hz : ∀ x ∈ Ω₂, x ∉ Ω₁ → ∃ N : Opens (E n), x ∈ N ∧ ∀ y ∈ N, a y = 0 ∧ a' y = 0) :
    HasWeakLineDerivOn volume Ω₂ a a' v := by
  have := h.completeSpace
  refine hasWeakLineDerivOn_iff_locally.2 fun x hx => ?_
  by_cases hx1 : x ∈ Ω₁
  · exact ⟨Ω₁, hx1, h⟩
  · obtain ⟨N, hxN, hN⟩ := hz x hx hx1
    refine ⟨N, hxN, ?_⟩
    have h0 : HasWeakLineDerivOn volume N (0 : E n → F) (0 : E n → F) v := hasWeakLineDerivOn_zero
    have e1 : (0 : E n → F) =ᵐ[volume.restrict N] a :=
      (ae_restrict_iff' N.isOpen.measurableSet).2 (Eventually.of_forall fun y hy => (hN y hy).1.symm)
    have e2 : (0 : E n → F) =ᵐ[volume.restrict N] a' :=
      (ae_restrict_iff' N.isOpen.measurableSet).2 (Eventually.of_forall fun y hy => (hN y hy).2.symm)
    exact (h0.congr_ae e1).congr_ae_deriv e2

theorem H2c.extend {Ω₁ Ω₂ : Opens (E n)} {a : E n → F} {D : Fin n → E n → F}
    {DD : Fin n → Fin n → E n → F} (h : H2c Ω₁ a D DD)
    (hz : ∀ x ∈ Ω₂, x ∉ Ω₁ → ∃ N : Opens (E n), x ∈ N ∧ ∀ y ∈ N,
      a y = 0 ∧ (∀ i, D i y = 0) ∧ ∀ i j, DD i j y = 0) : H2c Ω₂ a D DD := by
  refine ⟨fun i => hasWeakLineDerivOn_extend (h.1 i) fun x hx hx1 => ?_,
    fun i j => hasWeakLineDerivOn_extend (h.2 i j) fun x hx hx1 => ?_⟩
  · obtain ⟨N, hN, hy⟩ := hz x hx hx1
    exact ⟨N, hN, fun y hy' => ⟨(hy y hy').1, (hy y hy').2.1 i⟩⟩
  · obtain ⟨N, hN, hy⟩ := hz x hx hx1
    exact ⟨N, hN, fun y hy' => ⟨(hy y hy').2.1 i, (hy y hy').2.2 i j⟩⟩

end LocalCalderon.G9
