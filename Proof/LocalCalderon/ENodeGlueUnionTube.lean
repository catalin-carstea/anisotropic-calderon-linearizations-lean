module
public import Proof.LocalCalderon.ENodeGlueTubeGeometry
public import Proof.LocalCalderon.ENodeGlueUnion
import Mathlib
import Proof.LocalCalderon.PropGermJoint

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Topology ENNReal
open LocalCalderon.Thm21
variable {n : ℕ}

namespace Setting
variable (S : Setting n)

private theorem enode_cross_sub :
    cross S.C.Ω S.C.W ⊆ (S.C.Ω : Set (E n)) ×ˢ (S.C.Ω : Set (E n)) :=
  fun _ h => h.1.elim (fun h => ⟨S.C.W_sub h.1, h.2⟩)
    (fun h => ⟨h.1, S.C.W_sub h.2⟩)

private theorem enode_cross_open : IsOpen (cross S.C.Ω S.C.W) :=
  ((S.C.W_open.prod S.C.Ω.isOpen).union (S.C.Ω.isOpen.prod S.C.W_open)).inter
    isClosed_diagonal.isOpen_compl

private theorem enode_weakMixed_mono {D U : Set (P n)} {H : P n → ℂ}
    (h : WeakMixed S.L₁ S.L₂ S.B U S.G H) (hD : D ⊆ U) :
    WeakMixed S.L₁ S.L₂ S.B D S.G H :=
  ⟨fun K hK hKc => h.1 K (hK.trans hD) hKc,
    fun φ hφ => h.2 φ ⟨hφ.1, hφ.2.1, hφ.2.2.trans hD⟩⟩

private theorem enode_weakMixed_difference {D : Set (P n)} {F H : P n → ℂ}
    (hD : D ⊆ (S.C.Ω : Set (E n)) ×ˢ (S.C.Ω : Set (E n)))
    (hF : WeakMixed S.L₁ S.L₂ S.B D S.G F)
    (hH : WeakMixed S.L₁ S.L₂ S.B D S.G H) :
    WeakJoint S.L₁.appT S.L₂.app D (F - H) := by
  refine ⟨fun K hK hKc => (hF.1 K hK hKc).sub (hH.1 K hK hKc), fun φ hφ => ?_⟩
  have hs := hφ.2.2.trans hD
  obtain ⟨m₁, b₁, z₁⟩ := Cross.goodX_appT S.adm₁ S.C.Ω.isOpen φ hφ.1 hφ.2.1
    (hs.trans (prod_mono subset_rfl (subset_univ _)))
  obtain ⟨m₂, b₂, z₂⟩ := Cross.goodY_app S.adm₂ S.C.Ω.isOpen φ hφ.1 hφ.2.1
    (hs.trans (prod_mono (subset_univ _) subset_rfl))
  have iF₁ := PG.integrable_mul_bdd hF.1 hφ.2.1 hφ.2.2 m₁ b₁ z₁
  have iH₁ := PG.integrable_mul_bdd hH.1 hφ.2.1 hφ.2.2 m₁ b₁ z₁
  have iF₂ := PG.integrable_mul_bdd hF.1 hφ.2.1 hφ.2.2 m₂ b₂ z₂
  have iH₂ := PG.integrable_mul_bdd hH.1 hφ.2.1 hφ.2.2 m₂ b₂ z₂
  constructor
  · simp only [Pi.sub_apply, sub_mul]
    rw [integral_sub iF₁ iH₁, (hF.2 φ hφ).1, (hH.2 φ hφ).1, sub_zero]
  · simp only [Pi.sub_apply, sub_mul]
    rw [integral_sub iF₂ iH₂, (hF.2 φ hφ).2, (hH.2 φ hφ).2, sub_self]

private theorem enode_agreement (hn : 2 ≤ n) (m : ℕ) {s : ℝ} (hs : 0 < s)
    (hY : IsConnected (interior S.C.Y)) {F H : P n → ℂ}
    (hF : WeakMixed S.L₁ S.L₂ S.B (cross S.C.Ω S.C.W ∪ S.C.Tube m s) S.G F)
    (hH : WeakMixed S.L₁ S.L₂ S.B (cross S.C.Ω S.C.W ∪ S.C.Tube m s) S.G H)
    (hCross : F =ᵐ[volume.restrict (cross S.C.Ω S.C.W)] H) :
    F =ᵐ[volume.restrict (cross S.C.Ω S.C.W ∪ S.C.Tube m s)] H := by
  let T := S.C.Tube m s
  let X := cross S.C.Ω S.C.W
  have hT := S.C.enode_tube_open m s
  have hsub : X ∪ T ⊆ (S.C.Ω : Set (E n)) ×ˢ (S.C.Ω : Set (E n)) :=
    union_subset S.enode_cross_sub (fun _ hp => ⟨hp.2.1, S.C.Y_sub_Ω (interior_subset hp.1)⟩)
  have hD := S.enode_weakMixed_difference hsub hF hH
  have hT0 : F - H =ᵐ[volume.restrict T] 0 := by
    apply PG.ae_zero_of_local
    intro p hp
    let J := connectedComponentIn T p
    have hJ : J ⊆ T := connectedComponentIn_subset _ _
    have hJo : IsOpen J := hT.connectedComponentIn
    have hV : IsOpen (J ∩ X) := hJo.inter S.enode_cross_open
    have hVz : F - H =ᵐ[volume.restrict (J ∩ X)] 0 :=
      (ae_restrict_of_ae_restrict_of_subset inter_subset_right hCross).mono
        fun p hp => sub_eq_zero.mpr hp
    refine ⟨J, hJo, mem_connectedComponentIn hp, hJ, ?_⟩
    exact productUCP S.adm₁ S.adm₂ hJo (isConnected_connectedComponentIn_iff.mpr hp)
      (hJ.trans (subset_union_right.trans hsub))
      (PG.weakJoint_mono hD (hJ.trans subset_union_right)) hV
      (S.C.enode_tube_component_contact hn m hs hY hp) inter_subset_left hVz
  have hEq : F =ᵐ[volume.restrict T] H := hT0.mono fun _ h => sub_eq_zero.mp h
  refine (ae_restrict_iff' (S.enode_cross_open.union hT).measurableSet).2 ?_
  filter_upwards [(ae_restrict_iff' S.enode_cross_open.measurableSet).1 hCross,
    (ae_restrict_iff' hT.measurableSet).1 hEq] with p hX hT hp
  exact hp.elim hX hT

private theorem enode_transfer_tests {D : Set (P n)} {F H : P n → ℂ}
    (hD : D ⊆ (S.C.Ω : Set (E n)) ×ˢ (S.C.Ω : Set (E n)))
    (hEq : F =ᵐ[volume.restrict D] H) {φ : P n → ℂ} (hφ : TestOn D φ) :
    ((∫ p, F p * inX S.L₁.appT φ p) = ∫ p, H p * inX S.L₁.appT φ p) ∧
    ((∫ p, F p * inY S.L₂.app φ p) = ∫ p, H p * inY S.L₂.app φ p) := by
  have hs := hφ.2.2.trans hD
  obtain ⟨-, -, z₁⟩ := Cross.goodX_appT S.adm₁ S.C.Ω.isOpen φ hφ.1 hφ.2.1
    (hs.trans (prod_mono subset_rfl (subset_univ _)))
  obtain ⟨-, -, z₂⟩ := Cross.goodY_app S.adm₂ S.C.Ω.isOpen φ hφ.1 hφ.2.1
    (hs.trans (prod_mono (subset_univ _) subset_rfl))
  have h := (ae_restrict_iff' (isClosed_tsupport φ).measurableSet).1
    (ae_restrict_of_ae_restrict_of_subset hφ.2.2 hEq)
  constructor
  · apply integral_congr_ae
    filter_upwards [h] with p hp
    by_cases h : p ∈ tsupport φ
    · simp [hp h]
    · simp [z₁ p h]
  · apply integral_congr_ae
    filter_upwards [h] with p hp
    by_cases h : p ∈ tsupport φ
    · simp [hp h]
    · simp [z₂ p h]

end Setting

theorem union_tube : UnionTubeStmt n := by
  classical
  intro hn S m hY hExt
  let sj (j : ℕ) : ℝ := 1 / (j + 1 : ℝ)
  have hsj (j : ℕ) : sj j ∈ Ioc (0 : ℝ) 1 := by
    refine ⟨by dsimp [sj]; positivity, (div_le_one (by positivity)).2 ?_⟩
    linarith [Nat.cast_nonneg (α := ℝ) j]
  choose U F hAt using fun j => S.extAt_of_extendsTo (hExt (sj j) (hsj j))
  let X := cross S.C.Ω S.C.W
  let T (j : ℕ) := S.C.Tube m (sj j)
  let D (j : ℕ) := X ∪ T j
  let N := ⋃ j, T j
  have hW (j : ℕ) : WeakMixed S.L₁ S.L₂ S.B (D j) S.G (F j) :=
    S.enode_weakMixed_mono (hAt j).2.2.2.1 (union_subset_union subset_rfl (hAt j).2.1)
  have hcrossEq (j : ℕ) : F j =ᵐ[volume.restrict X] S.H := (hAt j).2.2.2.2
  have hTmono : Monotone T := by
    intro j k hjk
    apply S.C.enode_tube_antitone m (hsj k).1
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hmono : Monotone D := fun _ _ hjk => union_subset_union subset_rfl (hTmono hjk)
  have hOpen (j : ℕ) : IsOpen (D j) := S.enode_cross_open.union (S.C.enode_tube_open m _)
  have hAgree (j k : ℕ) (hjk : j ≤ k) : F j =ᵐ[volume.restrict (D j)] F k :=
    S.enode_agreement hn m (hsj j).1 hY (hW j) (S.enode_weakMixed_mono (hW k) (hmono hjk))
      ((hcrossEq j).trans (hcrossEq k).symm)
  let H' (p : P n) := if h : ∃ j, p ∈ D j then F (Nat.find h) p else S.H p
  have hAgree' (j k : ℕ) : ∀ᵐ p ∂(volume.restrict (D j)), p ∈ D k → F k p = F j p := by
    by_cases hjk : j ≤ k
    · exact (hAgree j k hjk).mono fun _ h _ => h.symm
    · exact ae_restrict_of_ae ((ae_restrict_iff' (hOpen k).measurableSet).1
        (hAgree k j (le_of_not_ge hjk)))
  have hEq (j : ℕ) : H' =ᵐ[volume.restrict (D j)] F j := by
    filter_upwards [ae_restrict_mem (hOpen j).measurableSet,
      (ae_all_iff.2 (hAgree' j))] with p hp hag
    have h : ∃ k, p ∈ D k := ⟨j, hp⟩
    change (if h : ∃ k, p ∈ D k then F (Nat.find h) p else S.H p) = F j p
    rw [dite_eq_left h]
    exact hag _ (Nat.find_spec h)
  have hUnion : X ∪ N = ⋃ j, D j := by
    simp [N, D, union_iUnion]
  -- A compact test support lies in one stage of the increasing open cover.
  have hKstage {K : Set (P n)} (hK : IsCompact K) (hKs : K ⊆ X ∪ N) :
      ∃ j, K ⊆ D j :=
    hK.elim_directed_cover D hOpen (hUnion ▸ hKs) hmono.directed_le
  have hDsub (j : ℕ) : D j ⊆ (S.C.Ω : Set (E n)) ×ˢ (S.C.Ω : Set (E n)) :=
    union_subset S.enode_cross_sub
      (fun _ p => ⟨p.2.1, S.C.Y_sub_Ω (interior_subset p.1)⟩)
  refine ⟨N, H', isOpen_iUnion (fun j => S.C.enode_tube_open m _), ?_, ?_, ?_, ?_⟩
  · exact (S.C.enode_tube_countable m).le
  · exact iUnion_subset fun j => (hAt j).2.1.trans (hAt j).2.2.1
  · refine ⟨?_, ?_⟩
    · intro K hKs hK
      obtain ⟨j, hj⟩ := hKstage hK hKs
      have he : H' =ᵐ[volume.restrict K] F j :=
        ae_restrict_of_ae_restrict_of_subset hj (hEq j)
      exact ((hW j).1 K hj hK).ae_eq he.symm
    · intro φ hφ
      obtain ⟨j, hj⟩ := hKstage hφ.2.1 hφ.2.2
      have hφj : TestOn (D j) φ := ⟨hφ.1, hφ.2.1, hj⟩
      obtain ⟨e₁, e₂⟩ := S.enode_transfer_tests (hDsub j) (hEq j) hφj
      exact ⟨e₁.trans ((hW j).2 φ hφj).1, e₂.trans ((hW j).2 φ hφj).2⟩
  · have he : H' =ᵐ[volume.restrict X] F 0 :=
      ae_restrict_of_ae_restrict_of_subset (subset_union_left : X ⊆ D 0) (hEq 0)
    exact he.trans (hcrossEq 0)

end LocalCalderon.Thm21.Geom
