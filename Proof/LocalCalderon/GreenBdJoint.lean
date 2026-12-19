module

public import Proof.LocalCalderon.Thm21Defs
public import Proof.LocalCalderon.ProductUCPEquiv
import Proof.LocalCalderon.ProductUCP
import Mathlib

-- Adapted from Proof/LocalCalderon/ProductUCP.lean (anisotropic-calderon-linearizations).

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB
open Set MeasureTheory Filter TopologicalSpace LocalCalderon.Thm21.PU
open scoped ContDiff Topology

variable {n : ℕ}

/-- The normalized block equation satisfied by a joint solution in Euclidean product coordinates. -/
theorem joint_to_normalized_block {L₁ L₂ : Op n} {U₁ U₂ : Opens (E n)} (h₁ : L₁.Admissible U₁)
    (h₂ : L₂.Admissible U₂) {Ω : Set (P n)} (hΩ : IsOpen Ω)
    (hsub : Ω ⊆ (U₁ : Set (E n)) ×ˢ (U₂ : Set (E n))) {F : P n → ℂ}
    (hF : WeakJoint L₁.appT L₂.app Ω F) :
    ∃ S : Op (n + n), S.Admissible ((pe n).symm ⁻¹' Ω) ∧
      VeryWeakSol S ((pe n).symm ⁻¹' Ω) (F ∘ (pe n).symm) 0 ∧
      (∃ m, SmoothElliptic ((pe n).symm ⁻¹' Ω) m ∧
        ∀ z ∈ (pe n).symm ⁻¹' Ω, S.a z = cplx (m z)) ∧
      S.Admissible ((pe n).symm ⁻¹' ((U₁ : Set (E n)) ×ˢ (U₂ : Set (E n)))) ∧
      (ContDiffOn ℝ ∞ L₁.c U₁ → ContDiffOn ℝ ∞ L₂.c U₂ →
        ContDiffOn ℝ ∞ S.c ((pe n).symm ⁻¹' ((U₁ : Set (E n)) ×ˢ (U₂ : Set (E n))))) := by
  have hU₁ : IsOpen (U₁ : Set (E n)) := U₁.isOpen
  have hU₂ : IsOpen (U₂ : Set (E n)) := U₂.isOpen
  obtain ⟨κ₁, hκ₁, hκ₁0, ha₁, hb₁, hc₁, m₁, hm₁, hN₁⟩ := Nrm_data h₁
  obtain ⟨κ₂, hκ₂, hκ₂0, ha₂, hb₂, hc₂, m₂, hm₂, hN₂⟩ := Nrm_data (Lt_admissible hU₂ h₂)
  set N₁ : Op n := Nrm κ₁ L₁ with hN₁def
  set N₂ : Op n := Nrm κ₂ (Lt L₂) with hN₂def
  -- the open set in `E (n+n)`
  set Ω' : Set (E (n + n)) := (pe n).symm ⁻¹' Ω with hΩ'def
  have hΩ'o : IsOpen Ω' := hΩ.preimage (pe n).symm.continuous
  have hΩ₁ : ∀ w ∈ Ω', proj1 w ∈ (U₁ : Set (E n)) := fun w hw => (hsub hw).1
  have hΩ₂ : ∀ w ∈ Ω', proj2 w ∈ (U₂ : Set (E n)) := fun w hw => (hsub hw).2
  obtain ⟨hSa, hSb, hSc⟩ := SumOp_smooth N₁ N₂ hΩ₁ hΩ₂ ha₁ hb₁ hc₁ ha₂ hb₂ hc₂
  obtain ⟨m, hm, ham⟩ := SumOp_elliptic N₁ N₂ m₁ m₂ hΩ₁ hΩ₂ hm₁ hm₂ hN₁ hN₂
  set S : Op (n + n) := SumOp N₁ N₂ with hSdef
  have hSadm : S.Admissible Ω' :=
    ⟨hSa, hSb, hSc, fun _ => 1, m, contDiff_const.contDiffOn, fun _ _ => one_ne_zero, hm,
      fun w hw => by rw [ham w hw, one_smul]⟩
  have hemb : MeasurableEmbedding (pe n) := (pe n).toHomeomorph.measurableEmbedding
  have hembs : MeasurableEmbedding (pe n).symm := (pe n).symm.toHomeomorph.measurableEmbedding
  -- transport of `F`
  set F' : E (n + n) → ℂ := fun w => F ((pe n).symm w) with hF'def
  have hL2 : L2Loc Ω' F' := by
    intro K hKΩ hKc
    have hK'c : IsCompact ((pe n).symm '' K) := hKc.image (pe n).symm.continuous
    have hK'Ω : (pe n).symm '' K ⊆ Ω := by
      rintro _ ⟨w, hw, rfl⟩; exact hKΩ hw
    have h1 := hF.1 _ hK'Ω hK'c
    have hmp := pe_symm_measurePreserving.restrict_preimage_emb hembs ((pe n).symm '' K)
    rw [(pe n).symm.injective.preimage_image] at hmp
    exact h1.comp_measurePreserving hmp
  have hf0 : L2Loc Ω' (fun _ : E (n + n) => (0 : ℂ)) := fun K _ _ => MemLp.zero
  have hvws : VeryWeakSol S Ω' F' (fun _ => 0) := by
    refine ⟨hL2, ?_⟩
    intro φ' hφ' hφ'c hφ's
    simp only [zero_mul, integral_zero]
    set φ : P n → ℂ := φ' ∘ (pe n) with hφdef
    have hφeq : φ' = φ ∘ (pe n).symm := by
      funext w; simp [hφdef]
    have hT : TestOn Ω φ := testTransport (Ω := Ω) hφ' hφ'c hφ's
    obtain ⟨hφ, hφc, hφs⟩ := hT
    have hs1 : ∀ p ∈ tsupport φ, p.1 ∈ (U₁ : Set (E n)) := fun p hp => (hsub (hφs hp)).1
    have hs2 : ∀ p ∈ tsupport φ, p.2 ∈ (U₂ : Set (E n)) := fun p hp => (hsub (hφs hp)).2
    -- pointwise identity
    have hpt : ∀ p, S.appT φ' (pe n p) = inX N₁.appT φ p + inY N₂.appT φ p := by
      intro p
      by_cases hp : p ∈ tsupport φ
      · rw [hφeq]
        exact sum_appT_main N₁ N₂ hU₁ hU₂ ha₁ hb₁ ha₂ hb₂ hφ (hs1 p hp) (hs2 p hp)
      · obtain ⟨z1, z2, z3⟩ := sum_appT_zero N₁ N₂ (notMem_tsupport_iff_eventuallyEq.mp hp)
        rw [hφeq, z1, z2, z3]; simp
    -- the two equations
    set ψ₁ : P n → ℂ := fun p => (κ₁ p.1)⁻¹ * φ p with hψ₁
    set ψ₂ : P n → ℂ := fun p => (κ₂ p.2)⁻¹ * φ p with hψ₂
    have hψ₁t : TestOn Ω ψ₁ := by
      have hO : IsOpen (Prod.fst ⁻¹' (U₁ : Set (E n)) : Set (P n)) := hU₁.preimage continuous_fst
      refine ⟨contDiff_inv_mul (κ := fun p : P n => κ₁ p.1) hO
        (hκ₁.comp contDiff_fst.contDiffOn (fun q hq => hq)) (fun q hq => hκ₁0 _ hq) hφ
        (fun p hp => hs1 p hp), hφc.mul_left, ?_⟩
      exact (tsupport_mul_subset_right).trans hφs
    have hψ₂t : TestOn Ω ψ₂ := by
      have hO : IsOpen (Prod.snd ⁻¹' (U₂ : Set (E n)) : Set (P n)) := hU₂.preimage continuous_snd
      refine ⟨contDiff_inv_mul (κ := fun p : P n => κ₂ p.2) hO
        (hκ₂.comp contDiff_snd.contDiffOn (fun q hq => hq)) (fun q hq => hκ₂0 _ hq) hφ
        (fun p hp => hs2 p hp), hφc.mul_left, ?_⟩
      exact (tsupport_mul_subset_right).trans hφs
    have eX : ∀ p, inX N₁.appT φ p = inX L₁.appT ψ₁ p := by
      intro p
      simp only [inX]
      rw [hN₁def, Nrm_appT]
    have eY : ∀ p, inY N₂.appT φ p = inY L₂.app ψ₂ p := by
      intro p
      obtain ⟨x, y⟩ := p
      simp only [inY]
      rw [hN₂def, Nrm_appT]
      have hv : ContDiff ℝ ∞ (fun y' : E n => φ (x, y')) :=
        hφ.comp (contDiff_const.prodMk contDiff_id)
      have hvs : tsupport (fun y' : E n => (φ (x, y'))) ⊆ (U₂ : Set (E n)) := fun y' hy' =>
        hs2 _ (tsupport_slice_snd_subset x hy')
      have := Op.appT_Lt L₂ hU₂ h₂.1 h₂.2.1
        (contDiff_inv_mul (κ := κ₂) hU₂ hκ₂ hκ₂0 hv hvs)
        (fun y' hy' => hvs ((tsupport_mul_subset_right) hy')) y
      exact this
    have iX := integrable_inX N₁ hU₁ ha₁ hb₁ hc₁ hF.1 hφ hφc hφs hs1
    have iY := integrable_inY N₂ hU₂ ha₂ hb₂ hc₂ hF.1 hφ hφc hφs hs2
    have e0 := (hF.2 ψ₁ hψ₁t).1
    have e1 := (hF.2 ψ₂ hψ₂t).2
    calc ∫ w, F' w * S.appT φ' w
        = ∫ p, F' (pe n p) * S.appT φ' (pe n p) :=
          (pe_measurePreserving.integral_comp hemb (fun w => F' w * S.appT φ' w)).symm
      _ = ∫ p, (F p * inX N₁.appT φ p + F p * inY N₂.appT φ p) := by
          refine integral_congr_ae (Eventually.of_forall fun p => ?_)
          simp only [hF'def, ContinuousLinearEquiv.symm_apply_apply, hpt p, mul_add]
      _ = (∫ p, F p * inX N₁.appT φ p) + ∫ p, F p * inY N₂.appT φ p := integral_add iX iY
      _ = 0 := by
          have a1 : ∫ p, F p * inX N₁.appT φ p = ∫ p, F p * inX L₁.appT ψ₁ p := by
            simp only [eX]
          have a2 : ∫ p, F p * inY N₂.appT φ p = ∫ p, F p * inY L₂.app ψ₂ p := by
            simp only [eY]
          rw [a1, a2, e0, e1, add_zero]
  let W := (pe n).symm ⁻¹' ((U₁ : Set (E n)) ×ˢ (U₂ : Set (E n)))
  have hw₁ : ∀ w ∈ W, proj1 w ∈ (U₁ : Set (E n)) := fun w hw => hw.1
  have hw₂ : ∀ w ∈ W, proj2 w ∈ (U₂ : Set (E n)) := fun w hw => hw.2
  obtain ⟨hwa, hwb, hwc⟩ := SumOp_smooth N₁ N₂ hw₁ hw₂ ha₁ hb₁ hc₁ ha₂ hb₂ hc₂
  obtain ⟨mW, hmW, hW⟩ := SumOp_elliptic N₁ N₂ m₁ m₂ hw₁ hw₂ hm₁ hm₂ hN₁ hN₂
  refine ⟨S, hSadm, hvws, ⟨m, hm, ham⟩, ⟨hwa, hwb, hwc, fun _ => 1, mW,
    contDiffOn_const, fun _ _ => one_ne_zero, hmW, fun w hw => by rw [hW w hw, one_smul]⟩, ?_⟩
  intro h₁c h₂c
  have hLt : ContDiffOn ℝ ∞ (Lt L₂).c U₂ := by
    unfold Lt
    exact (h₂c.sub (ContDiffOn.sum fun i _ =>
      ContDiffOn.sum fun k _ =>
        contDiffOn_d1 hU₂ (contDiffOn_d1 hU₂ (h₂.1 i k) k) i)).sub
      (ContDiffOn.sum fun i _ => contDiffOn_d1 hU₂ (h₂.2.1 i) i)
  have h₁N : ContDiffOn ℝ ∞ N₁.c U₁ := (hκ₁.inv hκ₁0).mul h₁c
  have h₂N : ContDiffOn ℝ ∞ N₂.c U₂ := (hκ₂.inv hκ₂0).mul hLt
  exact (h₁N.comp contDiff_proj1.contDiffOn hw₁).add (h₂N.comp contDiff_proj2.contDiffOn hw₂)

/-- The normalized block equation as an admissible very weak equation. -/
theorem joint_to_block {L₁ L₂ : Op n} {U₁ U₂ : Opens (E n)} (h₁ : L₁.Admissible U₁)
    (h₂ : L₂.Admissible U₂) {Ω : Set (P n)} (hΩ : IsOpen Ω)
    (hsub : Ω ⊆ (U₁ : Set (E n)) ×ˢ (U₂ : Set (E n))) {F : P n → ℂ}
    (hF : WeakJoint L₁.appT L₂.app Ω F) :
    ∃ S : Op (n + n), S.Admissible ((pe n).symm ⁻¹' Ω) ∧
      VeryWeakSol S ((pe n).symm ⁻¹' Ω) (F ∘ (pe n).symm) 0 := by
  obtain ⟨S, hS, hF', _, _, _⟩ := joint_to_normalized_block h₁ h₂ hΩ hsub hF
  exact ⟨S, hS, hF'⟩

end LocalCalderon.Thm21.GB
