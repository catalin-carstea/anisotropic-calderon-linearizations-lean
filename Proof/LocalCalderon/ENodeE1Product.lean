module

public import Proof.LocalCalderon.ENodeDefs
public import Proof.LocalCalderon.ProductUCP
public import Proof.LocalCalderon.InteriorH2
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.ENodeE1Product
open Set MeasureTheory TopologicalSpace LocalCalderon.Thm21.PU
open scoped ContDiff Topology

/-- The two principal parts can be normalized independently; the resulting product operator
is admissible, including for the formal transpose in the second variable. -/
theorem normalized_sum_admissible {n : ℕ} {L₁ L₂ : Op n} {U₁ U₂ : Opens (E n)}
    (h₁ : L₁.Admissible U₁) (h₂ : L₂.Admissible U₂)
    {Ω : Set (P n)} (hsub : Ω ⊆ (U₁ : Set (E n)) ×ˢ (U₂ : Set (E n))) :
    ∃ κ₁ κ₂ : E n → ℂ,
      ContDiffOn ℝ ∞ κ₁ U₁ ∧ (∀ x ∈ U₁, κ₁ x ≠ 0) ∧
      ContDiffOn ℝ ∞ κ₂ U₂ ∧ (∀ x ∈ U₂, κ₂ x ≠ 0) ∧
      (SumOp (Nrm κ₁ L₁) (Nrm κ₂ (Lt L₂))).Admissible ((pe n).symm ⁻¹' Ω) := by
  obtain ⟨κ₁, hκ₁, hκ₁0, ha₁, hb₁, hc₁, m₁, hm₁, hN₁⟩ := Nrm_data h₁
  obtain ⟨κ₂, hκ₂, hκ₂0, ha₂, hb₂, hc₂, m₂, hm₂, hN₂⟩ :=
    Nrm_data (Lt_admissible U₂.isOpen h₂)
  refine ⟨κ₁, κ₂, hκ₁, hκ₁0, hκ₂, hκ₂0, ?_⟩
  have hΩ₁ : ∀ w ∈ (pe n).symm ⁻¹' Ω, proj1 w ∈ (U₁ : Set (E n)) :=
    fun w hw => (hsub hw).1
  have hΩ₂ : ∀ w ∈ (pe n).symm ⁻¹' Ω, proj2 w ∈ (U₂ : Set (E n)) :=
    fun w hw => (hsub hw).2
  obtain ⟨hSa, hSb, hSc⟩ := SumOp_smooth (Nrm κ₁ L₁) (Nrm κ₂ (Lt L₂))
    hΩ₁ hΩ₂ ha₁ hb₁ hc₁ ha₂ hb₂ hc₂
  obtain ⟨m, hm, ham⟩ := SumOp_elliptic (Nrm κ₁ L₁) (Nrm κ₂ (Lt L₂)) m₁ m₂
    hΩ₁ hΩ₂ hm₁ hm₂ hN₁ hN₂
  exact ⟨hSa, hSb, hSc, fun _ => 1, m, contDiff_const.contDiffOn,
    fun _ _ => one_ne_zero, hm, fun w hw => by rw [ham w hw, one_smul]⟩

/-- Local square integrability transports from the product to the coordinate space. -/
theorem transport_l2 {n : ℕ} {Ω : Set (P n)} {F : P n → ℂ}
    (hF : L2LocOn Ω F) : L2Loc ((pe n).symm ⁻¹' Ω) (fun w => F ((pe n).symm w)) := by
  intro K hKΩ hKc
  have hK'c : IsCompact ((pe n).symm '' K) := hKc.image (pe n).symm.continuous
  have hK'Ω : (pe n).symm '' K ⊆ Ω := by
    rintro _ ⟨w, hw, rfl⟩
    exact hKΩ hw
  have h1 := hF _ hK'Ω hK'c
  have hembs : MeasurableEmbedding (pe n).symm := (pe n).symm.toHomeomorph.measurableEmbedding
  have hmp := pe_symm_measurePreserving.restrict_preimage_emb hembs ((pe n).symm '' K)
  rw [(pe n).symm.injective.preimage_image] at hmp
  exact h1.comp_measurePreserving hmp

/-- Once the normalized product equation has been established, the existing interior theorem
supplies a joint weak second derivative on the transported open set. -/
theorem regularity_of_product_equation {n : ℕ} {Ω : Set (P n)} (hΩ : IsOpen Ω)
    (S : Op (n + n)) (hS : S.Admissible ((pe n).symm ⁻¹' Ω))
    (F f : P n → ℂ) (hf : L2LocOn Ω f)
    (hweak : VeryWeakSol S ((pe n).symm ⁻¹' Ω)
      (fun w => F ((pe n).symm w)) (fun w => f ((pe n).symm w))) :
    ∃ Du D2u, H2Loc ⟨(pe n).symm ⁻¹' Ω, hΩ.preimage (pe n).symm.continuous⟩
      (fun w => F ((pe n).symm w)) Du D2u ∧
      ∀ᵐ w ∂(volume.restrict ((pe n).symm ⁻¹' Ω)),
        S.jet (fun w => F ((pe n).symm w)) Du D2u w = f ((pe n).symm w) := by
  exact interiorH2 (n + n) S ⟨_, hΩ.preimage (pe n).symm.continuous⟩ hS _ _
    (transport_l2 hf) hweak

/-- On a region away from the diagonal, `src_eq` turns the mixed equation into an
inhomogeneous weak equation with a locally square-integrable source. -/
theorem mixed_has_source {n : ℕ} (S : Geom.Setting n) {Ω : Set (P n)} {H : P n → ℂ}
    (hΩ : Ω ⊆ ((S.C.Ω : Set (E n)) ×ˢ (S.C.Ω : Set (E n))) ∩ offDiag)
    (hH : WeakMixed S.L₁ S.L₂ S.B Ω S.G H) :
    L2LocOn Ω H ∧ L2LocOn Ω S.src ∧
      ∀ φ, TestOn Ω φ →
        (∫ p, H p * inX S.L₁.appT φ p = 0) ∧
        (∫ p, H p * inY S.L₂.app φ p = ∫ p, S.src p * φ p) := by
  refine ⟨hH.1, ?_, ?_⟩
  · intro K hK hKc
    exact S.src_l2 K (hK.trans hΩ) hKc
  · intro φ hφ
    have ht : TestOn (((S.C.Ω : Set (E n)) ×ˢ (S.C.Ω : Set (E n))) ∩ offDiag) φ :=
      ⟨hφ.1, hφ.2.1, hφ.2.2.trans hΩ⟩
    exact ⟨(hH.2 φ hφ).1, (hH.2 φ hφ).2.trans (S.src_eq φ ht)⟩

end LocalCalderon.Thm21.ENodeE1Product
