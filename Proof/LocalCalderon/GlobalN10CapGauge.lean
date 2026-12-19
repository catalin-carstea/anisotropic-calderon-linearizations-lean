module

public import Proof.LocalCalderon.GlobalN10BoundaryGauge
public import Proof.LocalCalderon.GlobalN10RemoveCap
import Proof.LocalCalderon.GlobalN10Factors
import Proof.LocalCalderon.GlobalPatchVolume
import Mathlib

/-! # N10: restrict the differential gauge across the cap embeddings -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.N10

open Filter Set MeasureTheory
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n : ℕ} [NeZero n] {M N : Type*}
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace N] [T2Space N] [CompactSpace N] [ChartedSpace (EuclideanHalfSpace n) N]
  [IsManifold (𝓡∂ n) ∞ N] [MeasurableSpace N] [BorelSpace N]

local notation "J" => 𝓡∂ n
local notation "T" => TangentSpace (𝓡∂ n)
local notation "Cc" => 𝓘(ℝ, ℂ)
local notation "Rr" => 𝓘(ℝ, ℝ)

theorem laplace_comp_cap {Γ : Set M} (C : Cap n Γ) {g g' : Metric n M}
    (hG : CapMetric C g g') {c : M → ℝ} (hc : ContMDiff J Rr ∞ c) (x : M) :
    laplace g (c ∘ C.emb) x = laplace g' c (C.emb x) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [laplace_eq_T6 g (hc.comp C.smooth), laplace_eq_T6 g' hc]
  exact T6.lap_comp g g' C.smooth hG hc x

theorem cap_derivative_square {Γ : Set M} {Δ : Set N} (C₁ : Cap n Γ) (C₂ : Cap n Δ)
    (Φ F : M ≃ₘ⟮J, J⟯ N) (hF : ∀ x, C₂.emb (F x) = Φ (C₁.emb x)) (x : M) (v : T x) :
    (mfderiv J J C₂.emb (F x) (mfderiv J J F x v) : E n) =
      (mfderiv J J Φ (C₁.emb x) (mfderiv J J C₁.emb x v) : E n) := by
  have hEq : C₂.emb ∘ F = Φ ∘ C₁.emb := funext hF
  have hL := mfderiv_comp x (C₂.smooth.mdifferentiableAt (by simp)) (F.mdifferentiable (by simp) x)
  have hR := mfderiv_comp x (Φ.mdifferentiable (by simp) _) (C₁.smooth.mdifferentiableAt (by simp))
  have h := congrArg (fun f : M → N => (show E n from mfderiv J J f x v)) hEq
  change (mfderiv J J (C₂.emb ∘ F) x v : E n) = (mfderiv J J (Φ ∘ C₁.emb) x v : E n) at h
  rw [hL, hR] at h
  exact h

theorem gaugeAt_remove_cap
    {g₀ : Metric n M} {g₀' : Metric n N} {Γ : Set M} {Δ : Set N} {ι : M → N}
    {A₀ : Form n M} {A₀' : Form n N} {q₀ : M → ℂ} {q₀' : N → ℂ}
    (S : PreEnlarged n g₀ g₀' Γ Δ ι A₀ A₀' q₀ q₀')
    (Φ F : M ≃ₘ⟮J, J⟯ N) (hF : ∀ x, S.c₂.emb (F x) = Φ (S.c₁.emb x))
    {c : M → ℝ} {κ : M → ℂ} (hc : ContMDiff J Rr ∞ c) (hκ : ContMDiff J Cc ∞ κ)
    (hG : ∀ x, GaugeAt S.g₁ S.g₂ S.A₁ S.A₂ S.q₁ S.q₂ Φ c κ x) :
    ∀ x, GaugeAt S.g₀ S.g₀' S.A₀ S.A₀' S.q₀ S.q₀' F (c ∘ S.c₁.emb) (κ ∘ S.c₁.emb) x := by
  intro x
  let D := mfderiv J J S.c₁.emb x
  have hd := cap_derivative_square S.c₁ S.c₂ Φ F hF x
  have hκc := mfderiv_comp x (hκ.mdifferentiableAt (x := S.c₁.emb x) (by simp))
    (S.c₁.smooth.mdifferentiableAt (by simp))
  have h := hG (S.c₁.emb x)
  refine ⟨?_, ?_, ?_⟩
  · intro v w
    change S.g₀'.inner (F x) (mfderiv J J F x v) (mfderiv J J F x w) = _
    rw [← S.ext₂.1 (F x), GP.inner_congr_point S.g₂ (hF x)]
    rw [hd v, hd w, h.1 (D v) (D w), S.ext₁.1 x v w]
    rfl
  · intro v
    change S.A₀' (F x) (mfderiv J J F x v) =
      S.A₀ x v - Complex.I * (κ (S.c₁.emb x))⁻¹ *
        (show ℂ from mfderiv J Cc (κ ∘ S.c₁.emb) x v)
    rw [← S.ext₂.2.1 (F x), form_congr_point S.A₂ (hF x), hd v, h.2.1 (D v),
      S.ext₁.2.1 x v, hκc]
    rfl
  · change S.q₀' (F x) = _
    rw [← S.ext₂.2.2 (F x), hF x, h.2.2, S.ext₁.2.2 x, laplace_comp_cap S.c₁ S.ext₁.1 hc]
    rfl

end LocalCalderon.Global.N10
