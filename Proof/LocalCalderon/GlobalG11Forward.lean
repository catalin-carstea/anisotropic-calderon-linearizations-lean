module

public import Proof.LocalCalderon.GlobalG11Rows
import Mathlib
import Proof.LocalCalderon.GlobalG2
import Proof.LocalCalderon.GlobalPatchTopology

@[expose] public section
noncomputable section

namespace LocalCalderon.Global.G11
open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal Topology ContDiff Manifold
set_option linter.unusedSectionVars false

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

theorem glue_rows {g : Metric n M} {μ : Measure M} [IsFiniteMeasure μ] {A : Form n M}
    {q : M → ℂ} {W : Set M} (K : ℕ → Set M) (hKc : ∀ j, IsCompact (K j))
    (hW : ∀ᵐ x ∂μ, x ∈ W) (hcov : W ⊆ ⋃ j, interior (K j))
    (G : ℕ → M × M → ℂ) (hm : ∀ j, AEStronglyMeasurable (G j) ((μ.restrict (K j)).prod μ))
    (hG : ∀ j, RepresentsOn g μ A q (K j) (G j))
    (hsep : ∀ j, SeparatedOn μ (K j) (G j)) :
    ∃ H : M × M → ℂ, AEStronglyMeasurable H (μ.prod μ) ∧ RepresentsOn g μ A q univ H ∧
      SeparatedOn μ W H := by
  have hK (j : ℕ) : MeasurableSet (K j) := (hKc j).measurableSet
  classical
  let P : ℕ → Set M := fun j => K j \ ⋃ i ∈ Iio j, K i
  have hPm (j : ℕ) : MeasurableSet (P j) :=
    (hK j).diff (MeasurableSet.biUnion (to_countable (Iio j)) fun i _ => hK i)
  let H : M × M → ℂ := fun p => if h : ∃ j, p.1 ∈ K j then G (Nat.find h) p else 0
  have hEval {j : ℕ} {x : M} (hx : x ∈ P j) (y : M) : H (x, y) = G j (x, y) := by
    have hex : ∃ i, x ∈ K i := ⟨j, hx.1⟩
    have hfind : Nat.find hex = j := by
      apply le_antisymm (Nat.find_min' hex hx.1)
      by_contra! hlt
      exact hx.2 (mem_iUnion₂.2 ⟨_, hlt, Nat.find_spec hex⟩)
    simp [H, hex, hfind]
  have hcover : ∀ᵐ x ∂μ, ∃ j, x ∈ K j := hW.mono fun x hx =>
    let ⟨j, hj⟩ := mem_iUnion.1 (hcov hx)
    ⟨j, interior_subset hj⟩
  have hpart : ∀ᵐ x ∂μ, ∃ j, x ∈ P j := hcover.mono fun x hx =>
    ⟨Nat.find hx, Nat.find_spec hx, fun h =>
      let ⟨i, hi, he⟩ := mem_iUnion₂.1 h
      Nat.find_min hx hi he⟩
  have hmeas (j : ℕ) : AEStronglyMeasurable H ((μ.prod μ).restrict (P j ×ˢ univ)) := by
    rw [← Measure.restrict_prod_eq_prod_univ]
    have hg' := (hm j).mono_measure
      (Measure.prod_mono (Measure.restrict_mono (diff_subset : P j ⊆ K j) le_rfl) le_rfl)
    refine hg'.congr ?_
    rw [Measure.restrict_prod_eq_prod_univ]
    exact ae_restrict_of_forall_mem ((hPm j).prod MeasurableSet.univ) fun p hp => (hEval hp.1 p.2).symm
  have hfull : ∀ᵐ p ∂(μ.prod μ), p ∈ ⋃ j, P j ×ˢ (univ : Set M) :=
    (Measure.quasiMeasurePreserving_fst.ae hpart).mono fun p ⟨j, hj⟩ =>
      mem_iUnion.2 ⟨j, hj, mem_univ _⟩
  have hHm : AEStronglyMeasurable H (μ.prod μ) := by
    rw [← Measure.restrict_eq_self_of_ae_mem hfull, aestronglyMeasurable_iUnion_iff]
    exact hmeas
  have hHsep : SeparatedOn μ W H := by
    intro J hJW hJ T hT hJT
    obtain ⟨t, ht⟩ := hJ.elim_finite_subcover (fun j => interior (K j))
      (fun _ => isOpen_interior) (hJW.trans hcov)
    let N := t.sup id + 1
    have hloc (j : ℕ) : MemLp H 2 ((μ.prod μ).restrict ((J ∩ P j) ×ˢ T)) := by
      have hg := hsep j (J ∩ K j) inter_subset_right (hJ.inter_right (hKc j).isClosed)
        T hT (hJT.mono_left inter_subset_left)
      rw [Measure.prod_restrict] at hg
      have hsub : (J ∩ P j) ×ˢ T ⊆ (J ∩ K j) ×ˢ T :=
        prod_mono (inter_subset_inter_right _ diff_subset) Subset.rfl
      exact (hg.mono_measure (Measure.restrict_mono hsub le_rfl)).ae_eq
        (ae_restrict_of_forall_mem ((hJ.measurableSet.inter (hPm j)).prod hT.measurableSet)
          fun p hp => (hEval hp.1.2 p.2).symm)
    have hcover : J ×ˢ T ⊆ ⋃ j ∈ Finset.range N, (J ∩ P j) ×ˢ T := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      obtain ⟨k, hkt, hk⟩ := mem_iUnion₂.1 (ht hx)
      have hex : ∃ j, x ∈ K j := ⟨k, interior_subset hk⟩
      have hj : x ∈ P (Nat.find hex) := ⟨Nat.find_spec hex, fun hm =>
        let ⟨i, hi, he⟩ := mem_iUnion₂.1 hm
        Nat.find_min hex hi he⟩
      have hkn : Nat.find hex ∈ Finset.range N := by
        rw [Finset.mem_range]
        exact Nat.lt_succ_of_le ((Nat.find_min' hex (interior_subset hk)).trans (Finset.le_sup (f := id) hkt))
      exact mem_iUnion₂.2 ⟨_, hkn, ⟨⟨hx, hj⟩, hy⟩⟩
    rw [Measure.prod_restrict]
    exact (memLp_biUnion (fun j => (J ∩ P j) ×ˢ T) hloc (Finset.range N)).mono_measure
      (Measure.restrict_mono hcover le_rfl)
  refine ⟨H, hHm, ?_, hHsep⟩
  intro F hF u Du hu
  rw [Measure.restrict_univ]
  have ha : ∀ᵐ x ∂μ, ∀ j, x ∈ K j →
      Integrable (fun y => G j (x, y) * F y) μ ∧ u x = ∫ y, G j (x, y) * F y ∂μ :=
    ae_all_iff.2 fun j => (ae_restrict_iff' (hK j)).1 (hG j F hF u Du hu)
  filter_upwards [hpart, ha] with x hx hh
  obtain ⟨j, hj⟩ := hx
  have he : (fun y => H (x, y) * F y) = (fun y => G j (x, y) * F y) :=
    funext fun y => congrArg (· * F y) (hEval hj y)
  rw [he]
  exact hh j hj.1

theorem exists_forward_kernel (hn : 2 ≤ n) {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : MemLp q ⊤ μ)
    (hinj : DirichletInjective g μ A q) :
    ∃ G : M × M → ℂ, AEStronglyMeasurable G (μ.prod μ) ∧ RepresentsOn g μ A q univ G ∧
      SeparatedOn μ ((𝓡∂ n).interior M) G := by
  letI : IsFiniteMeasure μ := hμ.isFiniteMeasure
  letI : SecondCountableTopology (EuclideanHalfSpace n) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin n) // 0 ≤ x 0})
  letI : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace n) M
  let W := (𝓡∂ n).interior M
  have hW : W.Nonempty := ((𝓡∂ n).dense_interior_of_finiteDimensional (M := M)).nonempty
  choose! K hK hKn hKU G hGm hG hGsep using fun (x : M) (hx : x ∈ W) =>
    exists_rows_neighborhood hn hμ hA hq hinj hx
  obtain ⟨s, hsW, hsc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := W) (f := fun x => interior (K x))
    (fun x hx => mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 (hKn x hx))))
  have hsn : s.Nonempty := by
    obtain ⟨x, hx⟩ := hW
    obtain ⟨y, hy, _⟩ := mem_iUnion₂.1 (hcov hx)
    exact ⟨y, hy⟩
  obtain ⟨d, hd⟩ := hsc.exists_eq_range hsn
  have hdW (j : ℕ) : d j ∈ W := hsW (hd ▸ mem_range_self j)
  have hAE : ∀ᵐ x ∂μ, x ∈ W := by
    simp only [W, ← (𝓡∂ n).compl_boundary]
    exact (measure_eq_zero_iff_ae_notMem (μ := μ)).1 (G2.boundary_null hμ)
  refine glue_rows (W := W) (K ∘ d) (fun j => hK _ (hdW j)) hAE ?_
    (G ∘ d) (fun j => hGm _ (hdW j)) (fun j => hG _ (hdW j)) (fun j => hGsep _ (hdW j))
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov hx)
  rw [hd] at hy
  obtain ⟨j, rfl⟩ := hy
  exact mem_iUnion.2 ⟨j, hxy⟩

end LocalCalderon.Global.G11
