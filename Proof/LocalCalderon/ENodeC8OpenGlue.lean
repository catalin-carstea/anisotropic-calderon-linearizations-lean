module

public import Proof.LocalCalderon.ENodeC8Src
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.C8
open Set Filter Topology MeasureTheory TopologicalSpace
open LocalCalderon.Thm21 Src
variable {n : ℕ}

/-- Glue a family of solutions on an arbitrary open cover once agreement on
each pairwise intersection is proved. -/
theorem weakSrc_glue_cover {L₁ L₂ : Op n} {U : Opens (E n)}
    (h₁ : L₁.Admissible U) (h₂ : L₂.Admissible U) {src : P n → ℂ} (hs : L2LocOn (UU U) src)
    {ι : Type*} (D : ι → Set (P n)) (F : ι → P n → ℂ)
    (hD : ∀ i, IsOpen (D i)) (hDU : ∀ i, D i ⊆ UU U)
    (hF : ∀ i, WeakSrc L₁ L₂ src (D i) (F i))
    (he : ∀ i j, F i =ᵐ[volume.restrict (D i ∩ D j)] F j) :
    ∃ H : P n → ℂ, WeakSrc L₁ L₂ src (⋃ i, D i) H ∧ ∀ i, H =ᵐ[volume.restrict (D i)] F i := by
  classical
  obtain ⟨T, hT, hcover⟩ := TopologicalSpace.isOpen_iUnion_countable D hD
  let : Countable T := hT.to_subtype
  let H : P n → ℂ := fun p =>
    if h : ∃ i : T, p ∈ D i then F h.choose p else 0
  have hHi (i : ι) : H =ᵐ[volume.restrict (D i)] F i := by
    have hi (j : T) : ∀ᵐ p ∂volume.restrict (D i), p ∈ D j → F j p = F i p := by
      have hj := (he j i)
      rw [← Measure.restrict_restrict (hD j).measurableSet] at hj
      exact (ae_restrict_iff' (hD j).measurableSet).mp hj
    filter_upwards [ae_all_iff.mpr hi, ae_restrict_mem (hD i).measurableSet] with p hp hpi
    have hpall : p ∈ ⋃ j, D j := mem_iUnion.mpr ⟨i, hpi⟩
    rw [← hcover] at hpall
    obtain ⟨j, hj, hpj⟩ := mem_iUnion₂.mp hpall
    have h : ∃ j : T, p ∈ D j := ⟨⟨j,hj⟩, hpj⟩
    rw [show H p = F h.choose p from dite_eq_left h]
    exact hp _ h.choose_spec
  have hlocal (i : ι) : WeakSrc L₁ L₂ src (D i) H := weakSrc_congr (hF i) (hHi i).symm
  have hfinite (t : Finset ι) : WeakSrc L₁ L₂ src (⋃ i ∈ t, D i) H := by
    induction t using Finset.induction_on with
    | empty =>
      have h0 : WeakSrc L₁ L₂ src (∅ : Set (P n)) H := by
        refine ⟨?_, ?_⟩
        · intro K hK _
          rw [subset_empty_iff.mp hK, Measure.restrict_empty]
          simp
        · intro φ hφ
          have heq : φ = 0 := by
            ext p
            by_contra hn
            exact hφ.2.2 (subset_tsupport φ hn)
          simp [heq, inX, inY, Op.app, Op.appT, Op.jet, d1, d2]
      simpa using h0
    | insert i t hi ih =>
      rw [Finset.set_biUnion_insert]
      exact weakSrc_union2 h₁ h₂ hs (hD i) (isOpen_biUnion fun j _ => hD j)
        (hDU i) (iUnion₂_subset fun j _ => hDU j) (hlocal i) ih
  refine ⟨H, ⟨?_, ?_⟩, hHi⟩
  · intro K hK hKc
    obtain ⟨t, ht⟩ := hKc.elim_finite_subcover D hD hK
    exact (hfinite t).1 K ht hKc
  · intro φ hφ
    obtain ⟨t, ht⟩ := hφ.2.1.elim_finite_subcover D hD hφ.2.2
    exact (hfinite t).2 φ ⟨hφ.1, hφ.2.1, ht⟩


/-- Uniqueness on an open set whose components all reach an agreement region. -/
theorem weakSrc_unique_reachable {L₁ L₂ : Op n} {U : Opens (E n)}
    (h₁ : L₁.Admissible U) (h₂ : L₂.Admissible U) {src : P n → ℂ} {D S : Set (P n)}
    (hDU : D ⊆ UU U) (hSo : IsOpen S) {F G : P n → ℂ}
    (hF : WeakSrc L₁ L₂ src D F) (hG : WeakSrc L₁ L₂ src D G)
    (hag : F =ᵐ[volume.restrict S] G)
    (hreach : ∀ q ∈ D, ∃ V : Set (P n), IsOpen V ∧ IsConnected V ∧ q ∈ V ∧ V ⊆ D ∧
      (V ∩ S).Nonempty) : F =ᵐ[volume.restrict D] G := by
  choose V hVo hVc hqV hVD hVS using fun q : D => hreach q q.2
  obtain ⟨T,hT,hcover⟩ := TopologicalSpace.isOpen_iUnion_countable V hVo
  have hD : D = ⋃ i ∈ T, V i := by
    rw [hcover]
    ext q
    exact ⟨fun hq => mem_iUnion.mpr ⟨⟨q,hq⟩,hqV _⟩,
      fun hq => let ⟨i,hi⟩ := mem_iUnion.mp hq; hVD i hi⟩
  change ∀ᵐ p ∂volume.restrict D, F p = G p
  rw [hD, ae_restrict_biUnion_iff _ hT]
  intro i hi
  exact weakSrc_unique h₁ h₂ (hVo i) (hVc i) ((hVD i).trans hDU)
    (weakSrc_mono hF (hVD i)) (weakSrc_mono hG (hVD i))
    ((hVo i).inter hSo) (hVS i) inter_subset_left
    (ae_restrict_of_ae_restrict_of_subset inter_subset_right hag)

/-- Covers of crossing neighborhoods glue once each overlap can be connected
through the overlap to the already prescribed side. -/
theorem weakSrc_glue_seeded_cover {L₁ L₂ : Op n} {U : Opens (E n)}
    (h₁ : L₁.Admissible U) (h₂ : L₂.Admissible U) {src : P n → ℂ} (hs : L2LocOn (UU U) src)
    {S : Set (P n)} (hSo : IsOpen S) (hSU : S ⊆ UU U)
    {F : P n → ℂ} (hF : WeakSrc L₁ L₂ src S F)
    {ι : Type*} (D : ι → Set (P n)) (G : ι → P n → ℂ)
    (hD : ∀ i, IsOpen (D i)) (hDU : ∀ i, D i ⊆ UU U)
    (hG : ∀ i, WeakSrc L₁ L₂ src (D i) (G i))
    (hag : ∀ i, G i =ᵐ[volume.restrict (D i ∩ S)] F)
    (hReach : ∀ i j, ∀ p ∈ D i ∩ D j, ∃ V : Set (P n),
      IsOpen V ∧ IsConnected V ∧ p ∈ V ∧ V ⊆ D i ∩ D j ∧ (V ∩ S).Nonempty) :
    ∃ H : P n → ℂ, WeakSrc L₁ L₂ src (S ∪ ⋃ i, D i) H ∧
      H =ᵐ[volume.restrict S] F := by
  have hPair (i j : ι) : G i =ᵐ[volume.restrict (D i ∩ D j)] G j := by
    refine weakSrc_unique_reachable h₁ h₂ (inter_subset_left.trans (hDU i))
      (((hD i).inter (hD j)).inter hSo)
      (weakSrc_mono (hG i) inter_subset_left) (weakSrc_mono (hG j) inter_subset_right)
      ?_ ?_
    · have h1 : G i =ᵐ[volume.restrict (D i ∩ D j ∩ S)] F :=
        ae_restrict_of_ae_restrict_of_subset (inter_subset_inter_left _ inter_subset_left) (hag i)
      have h2 : G j =ᵐ[volume.restrict (D i ∩ D j ∩ S)] F :=
        ae_restrict_of_ae_restrict_of_subset (inter_subset_inter_left _ inter_subset_right) (hag j)
      exact h1.trans h2.symm
    · intro p hp
      obtain ⟨V,hVo,hVc,hpV,hVI,hn⟩ := hReach i j p hp
      refine ⟨V,hVo,hVc,hpV,hVI,?_⟩
      obtain ⟨q,hq⟩ := hn
      exact ⟨q,hq.1, hVI hq.1,hq.2⟩
  obtain ⟨H,hH,hHG⟩ := weakSrc_glue_cover h₁ h₂ hs D G hD hDU hG hPair
  have hOverlap : H =ᵐ[volume.restrict ((⋃ i, D i) ∩ S)] F := by
    obtain ⟨T,hT,hcover⟩ := TopologicalSpace.isOpen_iUnion_countable D hD
    have he : ((⋃ i, D i) ∩ S) = ⋃ i ∈ T, D i ∩ S := by
      rw [← hcover]
      simp only [iUnion_inter]
    change ∀ᵐ p ∂volume.restrict ((⋃ i, D i) ∩ S), H p = F p
    rw [he, ae_restrict_biUnion_iff _ hT]
    intro i hi
    have hlocal : H =ᵐ[volume.restrict (D i ∩ S)] G i :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hHG i)
    exact hlocal.trans (hag i)
  have hCov : (⋃ i, D i) ⊆ UU U := iUnion_subset hDU
  obtain ⟨H',hH',hEq,_⟩ := weakSrc_glue2 h₁ h₂ hs hSo (isOpen_iUnion hD) hSU hCov hF hH
    (by simpa only [inter_comm] using hOverlap.symm)
  exact ⟨H',hH',hEq⟩

end LocalCalderon.Thm21.Geom.C8
