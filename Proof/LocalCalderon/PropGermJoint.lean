module

public import Proof.LocalCalderon.Thm21Defs
public import Proof.LocalCalderon.Thm21CrossOps
import Mathlib

/-! Restriction and subtraction of weak joint solutions, and a local-to-global principle for
almost-everywhere vanishing (used in the uniqueness part of Proposition 2.2). -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.PG
open Set MeasureTheory Filter Topology TopologicalSpace
open scoped ContDiff

variable {n : ℕ}

theorem weakJoint_mono {T₁ T₂ : (E n → ℂ) → E n → ℂ} {X Y : Set (P n)} {F : P n → ℂ}
    (hW : WeakJoint T₁ T₂ Y F) (hXY : X ⊆ Y) : WeakJoint T₁ T₂ X F :=
  ⟨fun K hK hKc => hW.1 K (hK.trans hXY) hKc, fun φ hφ =>
    hW.2 φ ⟨hφ.1, hφ.2.1, hφ.2.2.trans hXY⟩⟩

theorem integrable_mul_bdd {X : Set (P n)} {F g : P n → ℂ} (hF : L2LocOn X F) {K : Set (P n)}
    (hK : IsCompact K) (hKX : K ⊆ X) (hg : AEStronglyMeasurable g volume)
    (hb : ∃ C : ℝ, ∀ᵐ p ∂(volume : Measure (P n)), ‖g p‖ ≤ C) (hz : ∀ p ∉ K, g p = 0) :
    Integrable (fun p => F p * g p) := by
  obtain ⟨C, hC⟩ := hb
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have hFi : Integrable F (volume.restrict K) := (hF K hKX hK).integrable one_le_two
  have h1 : IntegrableOn (fun p => g p * F p) K :=
    hFi.bdd_mul hg.restrict (ae_restrict_of_ae hC)
  refine (h1.integrable_of_forall_notMem_eq_zero fun p hp => by simp [hz p hp]).congr ?_
  exact Eventually.of_forall fun p => mul_comm _ _

theorem weakJoint_sub {T₁ T₂ : (E n → ℂ) → E n → ℂ} {A B : Set (E n)} (hT₁ : Cross.GoodX T₁ A)
    (hT₂ : Cross.GoodY T₂ B) {X : Set (P n)} (hXA : X ⊆ A ×ˢ B) {F G : P n → ℂ}
    (hF : WeakJoint T₁ T₂ X F) (hG : WeakJoint T₁ T₂ X G) : WeakJoint T₁ T₂ X (F - G) := by
  refine ⟨fun K hK hKc => (hF.1 K hK hKc).sub (hG.1 K hK hKc), fun φ hφ => ?_⟩
  obtain ⟨hF1, hF2⟩ := hF.2 φ hφ
  obtain ⟨hG1, hG2⟩ := hG.2 φ hφ
  have hK : IsCompact (tsupport φ) := hφ.2.1
  have hsA : tsupport φ ⊆ A ×ˢ univ := hφ.2.2.trans (hXA.trans (prod_mono le_rfl (subset_univ _)))
  have hsB : tsupport φ ⊆ univ ×ˢ B := hφ.2.2.trans (hXA.trans (prod_mono (subset_univ _) le_rfl))
  obtain ⟨a1, b1, z1⟩ := hT₁ φ hφ.1 hφ.2.1 hsA
  obtain ⟨a2, b2, z2⟩ := hT₂ φ hφ.1 hφ.2.1 hsB
  have iF1 := integrable_mul_bdd hF.1 hK hφ.2.2 a1 b1 z1
  have iG1 := integrable_mul_bdd hG.1 hK hφ.2.2 a1 b1 z1
  have iF2 := integrable_mul_bdd hF.1 hK hφ.2.2 a2 b2 z2
  have iG2 := integrable_mul_bdd hG.1 hK hφ.2.2 a2 b2 z2
  constructor
  · simp only [Pi.sub_apply, sub_mul]
    rw [integral_sub iF1 iG1, hF1, hG1, sub_zero]
  · simp only [Pi.sub_apply, sub_mul]
    rw [integral_sub iF2 iG2, hF2, hG2, sub_zero]

/-- Local-to-global: vanishing a.e. near every point of an open set. -/
theorem ae_zero_of_local {W : Set (P n)} {H : P n → ℂ}
    (h : ∀ q ∈ W, ∃ V : Set (P n), IsOpen V ∧ q ∈ V ∧ V ⊆ W ∧ H =ᵐ[volume.restrict V] 0) :
    H =ᵐ[volume.restrict W] 0 := by
  choose! V hVo hqV hVW hV0 using h
  obtain ⟨T, hTW, hTc, hTU⟩ := isOpen_biUnion_countable W V hVo
  have hW : W = ⋃ q ∈ T, V q := by
    rw [hTU]
    exact Subset.antisymm (fun q hq => mem_biUnion hq (hqV q hq))
      (iUnion₂_subset fun q hq => hVW q hq)
  rw [hW]
  exact (ae_restrict_biUnion_iff V hTc (fun p => H p = (0 : P n → ℂ) p)).2
    fun q hq => hV0 q (hTW hq)

end LocalCalderon.Thm21.PG
