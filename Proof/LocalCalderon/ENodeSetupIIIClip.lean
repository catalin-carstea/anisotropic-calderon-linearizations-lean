module

public import Proof.LocalCalderon.ENodeDefs
import Proof.LocalCalderon.Thm21CrossFibre
import Proof.LocalCalderon.Thm21CrossOps
import Mathlib

@[expose] public section
noncomputable section

namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory TopologicalSpace Filter
open scoped ContDiff

variable {n : ℕ}

/-- Choose a pointwise bounded representative of the zeroth coefficient. -/
def boundZeroth (L : Op n) (K : ℝ) : Op n :=
  { L with c := fun x => if ‖L.c x‖ ≤ K then L.c x else 0 }

theorem boundZeroth_c_bound (L : Op n) {K : ℝ} (hK : 0 ≤ K) (x : E n) :
    ‖(boundZeroth L K).c x‖ ≤ K := by
  by_cases h : ‖L.c x‖ ≤ K
  · simpa [boundZeroth, h] using h
  · simpa [boundZeroth, h] using hK

theorem boundZeroth_admissible {L : Op n} {U : Opens (E n)} (hL : L.Admissible U)
    {K : ℝ} (hK : ∀ᵐ x ∂(volume.restrict U), ‖L.c x‖ ≤ K) :
    (boundZeroth L K).Admissible U := by
  obtain ⟨ha, hb, hc, κ, g, hκ, hκn, hg, hp⟩ := hL
  refine ⟨ha, hb, ?_, κ, g, hκ, hκn, hg, hp⟩
  intro Q hQ hQc
  apply (hc Q hQ hQc).ae_eq
  filter_upwards [ae_mono (Measure.restrict_mono hQ le_rfl) hK] with x hx
  simp [boundZeroth, hx]

/-- Replacing the zeroth coefficient by its bounded representative preserves both
factor test integrals on an open chart. -/
theorem boundZeroth_factor_tests {L₁ L₂ : Op n} {U : Opens (E n)} {K : ℝ}
    (hK₁ : ∀ᵐ x ∂(volume.restrict U), ‖L₁.c x‖ ≤ K)
    (hK₂ : ∀ᵐ x ∂(volume.restrict U), ‖L₂.c x‖ ≤ K)
    {H φ : P n → ℂ} (hφ : TestOn ((U : Set (E n)) ×ˢ U) φ) :
    (∫ p, H p * inX (boundZeroth L₁ K).appT φ p) =
      (∫ p, H p * inX L₁.appT φ p) ∧
    (∫ p, H p * inY (boundZeroth L₂ K).appT φ p) =
      (∫ p, H p * inY L₂.appT φ p) := by
  have h₁ : ∀ᵐ p ∂(volume.restrict ((U : Set (E n)) ×ˢ U)), ‖L₁.c p.1‖ ≤ K := by
    rw [Cross.volume_restrict_rect]
    exact Measure.quasiMeasurePreserving_fst.ae hK₁
  have h₂ : ∀ᵐ p ∂(volume.restrict ((U : Set (E n)) ×ˢ U)), ‖L₂.c p.2‖ ≤ K := by
    rw [Cross.volume_restrict_rect]
    exact Measure.quasiMeasurePreserving_snd.ae hK₂
  have hw := (ae_restrict_iff' (U.isOpen.prod U.isOpen).measurableSet).mp (h₁.and h₂)
  constructor
  · apply integral_congr_ae
    filter_upwards [hw] with p hp
    by_cases ht : p ∈ tsupport φ
    · simp only [inX, Op.appT, boundZeroth, ite_eq_left (hp (hφ.2.2 ht)).1]
    · rw [show inX (boundZeroth L₁ K).appT φ p = 0 from
        Cross.appT_local _ (Cross.ev_slice_x ht),
        show inX L₁.appT φ p = 0 from Cross.appT_local _ (Cross.ev_slice_x ht)]
  · apply integral_congr_ae
    filter_upwards [hw] with p hp
    by_cases ht : p ∈ tsupport φ
    · simp only [inY, Op.appT, boundZeroth, ite_eq_left (hp (hφ.2.2 ht)).2]
    · rw [show inY (boundZeroth L₂ K).appT φ p = 0 from
        Cross.appT_local _ (Cross.ev_slice_y ht),
        show inY L₂.appT φ p = 0 from Cross.appT_local _ (Cross.ev_slice_y ht)]

/-- The bounded representative meets the pointwise normalized-operator requirements. -/
theorem Collar.normOp_boundZeroth (C : Collar n) {j : Fin 2} {L : Op n} {K : ℝ}
    (hK : 0 ≤ K) (ha : ∀ x ∈ C.Ω, L.a x = cplx (C.gm j x)⁻¹)
    (hb : ∀ x ∈ C.Ω, ∀ i, ‖L.b x i‖ ≤ K) :
    C.NormOp j K (boundZeroth L K) :=
  fun x hx => ⟨ha x hx, hb x hx, boundZeroth_c_bound L hK x⟩

/-- A transition witness remains valid for the bounded representatives. The
operators retain their smooth principal and first-order coefficients. -/
theorem Collar.traceRest_boundZeroth (C : Collar n) {m : ℕ} {s σ CF Cprep : ℝ}
    {L₁ L₂ : Op n} {K : ℝ} {H F₀ : P n → ℂ}
    {DH : P n → P n →L[ℝ] ℂ} {D2H : P n → P n →L[ℝ] P n →L[ℝ] ℂ}
    {J : E n → ℂ}
    (hK₁ : ∀ᵐ x ∂(volume.restrict C.Ω), ‖L₁.c x‖ ≤ K)
    (hK₂ : ∀ᵐ x ∂(volume.restrict C.Ω), ‖L₂.c x‖ ≤ K)
    (ht : C.TraceRest m s σ CF Cprep L₁ L₂ H F₀ DH D2H J) :
    C.TraceRest m s σ CF Cprep (boundZeroth L₁ K) (boundZeroth L₂ K) H F₀ DH D2H J := by
  refine ⟨ht.1, ?_, ht.2.2⟩
  intro φ hφ
  have hsub : C.Tube m s ⊆ (C.Ω : Set (E n)) ×ˢ C.Ω := by
    intro p hp
    refine ⟨hp.2.1, ?_⟩
    have hY : p.2 ∈ C.Y := interior_subset hp.1
    exact C.Ωc_sub (C.Y_def ▸ hY).1
  obtain ⟨hX, hY⟩ := boundZeroth_factor_tests (H := H) hK₁ hK₂
    ⟨hφ.1, hφ.2.1, hφ.2.2.trans hsub⟩
  rw [hX, hY]
  exact ht.2.1 φ hφ

end LocalCalderon.Thm21.Geom
