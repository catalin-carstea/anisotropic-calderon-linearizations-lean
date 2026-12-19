module

public import Proof.LocalCalderon.GlobalG11Forward
import Mathlib
import Proof.LocalCalderon.GlobalG10
import Proof.LocalCalderon.GlobalG2

@[expose] public section
noncomputable section

namespace LocalCalderon.Global.G11
open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal Topology ContDiff Manifold
set_option linter.unusedSectionVars false

theorem ae_eq_of_rectangles {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {F H : X × Y → ℂ} (hF : Integrable F (μ.prod ν)) (hH : Integrable H (μ.prod ν))
    (h : ∀ s t, MeasurableSet s → MeasurableSet t →
      ∫ z in s ×ˢ t, F z ∂(μ.prod ν) = ∫ z in s ×ˢ t, H z ∂(μ.prod ν)) :
    F =ᵐ[μ.prod ν] H := by
  have hu : ∫ z, F z ∂(μ.prod ν) = ∫ z, H z ∂(μ.prod ν) := by
    simpa only [univ_prod_univ, Measure.restrict_univ] using h univ univ MeasurableSet.univ MeasurableSet.univ
  have hall (s : Set (X × Y)) (hs : MeasurableSet s) :
      ∫ z in s, F z ∂(μ.prod ν) = ∫ z in s, H z ∂(μ.prod ν) := by
    induction s, hs using MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod with
    | empty => simp
    | basic s hs =>
      obtain ⟨s, hs, t, ht, rfl⟩ := hs
      exact h s t hs ht
    | compl s hs ih =>
      rw [setIntegral_compl hs hF, setIntegral_compl hs hH, hu, ih]
    | iUnion f hd hm ih =>
      rw [integral_iUnion hm hd hF.integrableOn, integral_iUnion hm hd hH.integrableOn]
      simp only [ih]
  exact hF.ae_eq_of_forall_setIntegral_eq F H hH (fun s hs _ => hall s hs)

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- Read a product integral through a representing kernel, using the characteristic source
of the second factor. -/
theorem represents_rectangle {g : Metric n M} {μ : Measure M} [IsFiniteMeasure μ]
    {A : Form n M} {q : M → ℂ} {G : M × M → ℂ} (hG : RepresentsOn g μ A q univ G)
    {S T : Set M} (hT : MeasurableSet T)
    (hi : Integrable G ((μ.restrict S).prod (μ.restrict T))) {u : M → ℂ} {Du : Form n M}
    (hu : WeakDirichlet g μ A q u Du (T.indicator 1)) :
    ∫ z, G z ∂((μ.restrict S).prod (μ.restrict T)) = ∫ x in S, u x ∂μ := by
  have hF : MemLp (T.indicator (1 : M → ℂ)) 2 μ :=
    (memLp_const _).indicator hT.nullMeasurableSet
  have hh := hG _ hF u Du hu
  rw [Measure.restrict_univ] at hh
  rw [integral_prod _ hi]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae hh] with x hx
  rw [hx.2, ← integral_indicator hT]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ T <;> simp [hy]

theorem transpose_agrees_rect {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : MemLp q ⊤ μ)
    (hinj : DirichletInjective g μ A q) {G H : M × M → ℂ}
    (hG : RepresentsOn g μ A q univ G) (hH : RepresentsOn g μ (-A) q univ H)
    {K T : Set M} (hK : MeasurableSet K) (hT : MeasurableSet T)
    (hGi : Integrable G ((μ.restrict K).prod (μ.restrict T)))
    (hHi : Integrable H ((μ.restrict T).prod (μ.restrict K))) :
    G =ᵐ[(μ.restrict K).prod (μ.restrict T)] H ∘ Prod.swap := by
  letI : IsFiniteMeasure μ := hμ.isFiniteMeasure
  have hIswap : Integrable (H ∘ Prod.swap) ((μ.restrict K).prod (μ.restrict T)) :=
    Measure.measurePreserving_swap.integrable_comp_of_integrable hHi
  apply ae_eq_of_rectangles hGi hIswap
  intro S U hS hU
  rw [← Measure.prod_restrict, Measure.restrict_restrict hS, Measure.restrict_restrict hU]
  let S' := S ∩ K
  let U' := U ∩ T
  change ∫ z, G z ∂((μ.restrict S').prod (μ.restrict U')) =
    ∫ z, (H ∘ Prod.swap) z ∂((μ.restrict S').prod (μ.restrict U'))
  have hSwap : ∫ z, (H ∘ Prod.swap) z ∂((μ.restrict S').prod (μ.restrict U')) =
      ∫ z, H z ∂((μ.restrict U').prod (μ.restrict S')) := integral_prod_swap H
  rw [hSwap]
  have hS' : MeasurableSet S' := hS.inter hK
  have hU' : MeasurableSet U' := hU.inter hT
  have hFS : MemLp (S'.indicator (1 : M → ℂ)) 2 μ := (memLp_const _).indicator hS'.nullMeasurableSet
  have hFU : MemLp (U'.indicator (1 : M → ℂ)) 2 μ := (memLp_const _).indicator hU'.nullMeasurableSet
  obtain ⟨_, hsol, hsolT⟩ := dirichlet_solvable (n := n) (M := M) hμ hA hq hinj
  obtain ⟨u, Du, hu⟩ := hsol _ hFU
  obtain ⟨v, Dv, hv⟩ := hsolT _ hFS
  have hνS : μ.restrict S' ≤ μ.restrict K := Measure.restrict_mono inter_subset_right le_rfl
  have hνU : μ.restrict U' ≤ μ.restrict T := Measure.restrict_mono inter_subset_right le_rfl
  rw [represents_rectangle hG hU' (hGi.mono_measure (Measure.prod_mono hνS hνU)) hu,
    represents_rectangle hH hS' (hHi.mono_measure (Measure.prod_mono hνU hνS)) hv]
  have eq := dirichlet_pair hμ hA hq hFU hFS hu hv
  rw [← integral_indicator hS', ← integral_indicator hU']
  refine (integral_congr_ae ?_).trans (eq.symm.trans (integral_congr_ae ?_))
  · exact Eventually.of_forall fun x => by by_cases hx : x ∈ S' <;> simp [hx]
  · exact Eventually.of_forall fun x => by by_cases hx : x ∈ U' <;> simp [hx]

theorem metricVolume_singleton {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ) (x : M) :
    μ {x} = 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
  exact (hμ.measure_zero_iff_chart x (Set.singleton_subset_iff.mpr (mem_extChartAt_source x))).2
    (by simp)

theorem metricVolume_prod_offDiag {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ) :
    ∀ᵐ z ∂μ.prod μ, z.1 ≠ z.2 := by
  letI : IsFiniteMeasure μ := hμ.isFiniteMeasure
  letI : SecondCountableTopology (EuclideanHalfSpace n) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin n) // 0 ≤ x 0})
  letI : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace n) M
  refine (Measure.ae_prod_iff_ae_ae isClosed_diagonal.isOpen_compl.measurableSet).2 ?_
  exact Eventually.of_forall fun x => (measure_eq_zero_iff_ae_notMem (μ := μ)).1
    (metricVolume_singleton hμ x) |>.mono fun y hy => Ne.symm hy

theorem transpose_agrees {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : MemLp q ⊤ μ)
    (hinj : DirichletInjective g μ A q) {G H : M × M → ℂ}
    (hG : RepresentsOn g μ A q univ G) (hH : RepresentsOn g μ (-A) q univ H)
    (hGs : SeparatedOn μ ((𝓡∂ n).interior M) G)
    (hHs : SeparatedOn μ ((𝓡∂ n).interior M) H) :
    G =ᵐ[μ.prod μ] H ∘ Prod.swap := by
  letI : IsFiniteMeasure μ := hμ.isFiniteMeasure
  letI : SecondCountableTopology (EuclideanHalfSpace n) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin n) // 0 ≤ x 0})
  letI : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace n) M
  let W := (𝓡∂ n).interior M
  let X := (W ×ˢ W) ∩ (diagonal M)ᶜ
  have hW : IsOpen W := (𝓡∂ n).isOpen_interior (M := M) (n := ∞) (by simp)
  have haW : ∀ᵐ x ∂μ, x ∈ W := by
    simp only [W, ← (𝓡∂ n).compl_boundary]
    exact (measure_eq_zero_iff_ae_notMem (μ := μ)).1 (G2.boundary_null hμ)
  have haX : ∀ᵐ p ∂μ.prod μ, p ∈ X := by
    filter_upwards [(Measure.ae_prod_mem_iff_ae_ae_mem (hW.measurableSet.prod hW.measurableSet)).2
        (haW.mono fun _ hx => haW.mono fun _ hy => ⟨hx, hy⟩),
      metricVolume_prod_offDiag hμ] with p hp hn'
    exact ⟨hp, hn'⟩
  have hRect : ∀ p ∈ X, ∃ K T : Set M, K ∈ 𝓝 p.1 ∧ T ∈ 𝓝 p.2 ∧
      IsCompact K ∧ IsCompact T ∧ K ⊆ W ∧ T ⊆ W ∧ Disjoint K T := by
    intro p hp
    obtain ⟨U, V, hUn, hVn, hDisj⟩ := t2_separation_nhds (show p.1 ≠ p.2 from hp.2)
    obtain ⟨K, hKn, hKU, hKc⟩ := local_compact_nhds (inter_mem hUn (hW.mem_nhds hp.1.1))
    obtain ⟨T, hTn, hTV, hTc⟩ := local_compact_nhds (inter_mem hVn (hW.mem_nhds hp.1.2))
    exact ⟨K, T, hKn, hTn, hKc, hTc, hKU.trans inter_subset_right, hTV.trans inter_subset_right,
      hDisj.mono (hKU.trans inter_subset_left) (hTV.trans inter_subset_left)⟩
  choose! K T hKn hTn hKc hTc hKW hTW hDT using hRect
  obtain ⟨s, hsX, hsc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := X) (f := fun p => K p ×ˢ T p)
    (fun p hp => mem_nhdsWithin_of_mem_nhds (prod_mem_nhds (hKn p hp) (hTn p hp)))
  have : Countable s := hsc.to_subtype
  have hc : X ⊆ ⋃ p : s, K p.1 ×ˢ T p.1 := by
    intro p hp
    obtain ⟨z, hz, hpz⟩ := mem_iUnion₂.1 (hcov hp)
    exact mem_iUnion.2 ⟨⟨z, hz⟩, hpz⟩
  have hlocal : G =ᵐ[(μ.prod μ).restrict X] H ∘ Prod.swap := by
    refine ae_restrict_of_ae_restrict_of_subset hc ?_
    rw [ae_restrict_iUnion_iff]
    intro p
    have hp := hsX p.2
    have hg := hGs (K p) (hKW p hp) (hKc p hp) (T p) (hTc p hp) (hDT p hp)
    have hh := hHs (T p) (hTW p hp) (hTc p hp) (K p) (hKc p hp) (hDT p hp).symm
    rw [← Measure.prod_restrict]
    exact transpose_agrees_rect hμ hA hq hinj hG hH (hKc p hp).measurableSet (hTc p hp).measurableSet
      (hg.integrable one_le_two) (hh.integrable one_le_two)
  rwa [Measure.restrict_eq_self_of_ae_mem haX] at hlocal

theorem transpose_representation {μ : Measure M} [SFinite μ] {v F : M → ℂ} {G H : M × M → ℂ}
    (hGH : G =ᵐ[μ.prod μ] H ∘ Prod.swap)
    (hH : v =ᵐ[μ] fun y => ∫ x, H (y, x) * F x ∂μ) :
    v =ᵐ[μ] fun y => ∫ x, G (x, y) * F x ∂μ := by
  have he : (G ∘ Prod.swap) =ᵐ[μ.prod μ] H :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp hGH
  filter_upwards [hH, Measure.ae_ae_of_ae_prod he] with y hy hxy
  rw [hy]
  exact integral_congr_ae (hxy.mono fun x hx => congrArg (· * F x) hx.symm)

end LocalCalderon.Global.G11
