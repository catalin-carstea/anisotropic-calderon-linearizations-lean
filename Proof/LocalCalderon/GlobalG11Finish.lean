module

public import Proof.LocalCalderon.GlobalG11Partial
import Proof.LocalCalderon.GlobalG11RowUniqueness
import Proof.LocalCalderon.GlobalG11Baire
import Proof.LocalCalderon.GlobalG10
import Mathlib
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero

@[expose] public section
noncomputable section

namespace LocalCalderon.Global.G11
open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal Topology ContDiff Manifold
set_option linter.unusedSectionVars false

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- Local boundedness of a weak Dirichlet solution where its source vanishes. This premise
includes neighborhoods centered on the boundary of the manifold. -/
def LocallyBoundedOffSource (g : Metric n M) (μ : Measure M) (A : Form n M) (q : M → ℂ) : Prop :=
  ∀ (S : Set M), IsCompact S → ∀ F : M → ℂ, MemLp F 2 μ →
    (∀ᵐ x ∂μ, x ∉ S → F x = 0) → ∀ u Du, WeakDirichlet g μ A q u Du F →
    ∀ x ∉ S, ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ ∃ B : ℝ, ∀ᵐ y ∂μ.restrict V, ‖u y‖ ≤ B

theorem throughout_separated {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : MemLp q ⊤ μ)
    (hinj : DirichletInjective g μ A q)
    (hbound : LocallyBoundedOffSource g μ A q) {G : M × M → ℂ}
    (hGm : AEStronglyMeasurable G (μ.prod μ)) (hG : RepresentsOn g μ A q univ G)
    {K S : Set M} (hK : IsCompact K) (hS : IsCompact S) (hKS : Disjoint K S) :
    MemLp G 2 ((μ.restrict K).prod (μ.restrict S)) := by
  classical
  letI : IsFiniteMeasure μ := hμ.isFiniteMeasure
  letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  letI : SecondCountableTopology (EuclideanHalfSpace n) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin n) // 0 ≤ x 0})
  letI : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace n) M
  obtain ⟨_, hsolv, _⟩ := dirichlet_solvable (n := n) (M := M) hμ hA hq hinj
  obtain ⟨R, hR⟩ := exists_dirichletInverse hμ hA hq hinj
  let X := TauCeti.extendByZeroRestrict (p := 2) (F := ℂ) ℂ μ hS.measurableSet.nullMeasurableSet
  let L := R.comp X.toContinuousLinearMap
  let P := LpToLpRestrictCLM M ℂ ℂ μ 2 K
  let T := P.comp L
  have hlocal (x : K) : ∃ V : Set M, IsOpen V ∧ (x : M) ∈ V ∧ ∃ B ≥ (0 : ℝ),
      ∀ f, ∀ᵐ y ∂μ.restrict V, ‖L f y‖ ≤ B * ‖f‖ := by
    let ι := {i : Set M // i ∈ countableBasis M ∧ (x : M) ∈ i}
    have hsι : {i : Set M | i ∈ countableBasis M ∧ (x : M) ∈ i}.Countable :=
      (countable_countableBasis M).mono (fun _ hi => hi.1)
    letI : Countable ι := hsι.to_subtype
    have hb : ∀ f, ∃ i : ι, ∃ B : ℝ, ∀ᵐ y ∂μ.restrict i.val, ‖L f y‖ ≤ B := by
      intro f
      let F := X f
      obtain ⟨u, Du, hu⟩ := hsolv F (Lp.memLp F)
      have hLF : (L f : M → ℂ) =ᵐ[μ] u := by
        change (R F : M → ℂ) =ᵐ[μ] u
        simpa only [Lp.toLp_coeFn] using hR F (Lp.memLp F) u Du hu
      have hF0 : ∀ᵐ y ∂μ, y ∉ S → F y = 0 := by
        filter_upwards [TauCeti.coeFn_extendByZeroRestrict ℂ hS.measurableSet.nullMeasurableSet f] with y hy hyn
        rw [hy, indicator_of_notMem hyn]
      obtain ⟨V, hV, hxV, C, hC⟩ := hbound S hS F (Lp.memLp F) hF0 u Du hu x
        (fun hxS => Set.disjoint_left.1 hKS x.2 hxS)
      obtain ⟨i, hi, hxi, hiV⟩ := ((isBasis_countableBasis M).mem_nhds_iff).mp (hV.mem_nhds hxV)
      refine ⟨⟨i, hi, hxi⟩, C, ?_⟩
      filter_upwards [ae_restrict_of_ae hLF, ae_restrict_of_ae_restrict_of_subset hiV hC] with y hy hCy
      rw [hy]
      exact hCy
    obtain ⟨i, B, hB, hBi⟩ := uniform_ae_bound_of_countable L (fun i : ι => i.val) hb
    exact ⟨i.val, isOpen_of_mem_countableBasis i.2.1, i.2.2, B, hB, hBi⟩
  choose V hVo hVx C hC hCL using hlocal
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun x hx => V ⟨x, hx⟩)
    (fun x hx => (hVo ⟨x, hx⟩).mem_nhds (hVx ⟨x, hx⟩))
  let B := ∑ x ∈ t, C x
  have hB : 0 ≤ B := Finset.sum_nonneg fun x _ => hC x
  have hTb : ∀ f, ∀ᵐ y ∂μ.restrict K, ‖T f y‖ ≤ B * ‖f‖ := by
    intro f
    have he : (T f : M → ℂ) =ᵐ[μ.restrict K] L f := LpToLpRestrictCLM_coeFn ℂ K (L f)
    have hc' : ∀ x : K, x ∈ t → ∀ᵐ y ∂μ, y ∈ V x → ‖L f y‖ ≤ B * ‖f‖ := by
      intro x hx
      refine (ae_restrict_iff' (hVo x).measurableSet).1 ((hCL x f).mono fun y hy => ?_)
      exact hy.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ => hC i) hx) (norm_nonneg _))
    have hc'' : ∀ᵐ y ∂μ, ∀ x : K, x ∈ t → y ∈ V x → ‖L f y‖ ≤ B * ‖f‖ := by
      have h : ∀ x : t, ∀ᵐ y ∂μ, y ∈ V x.1 → ‖L f y‖ ≤ B * ‖f‖ := fun x => hc' x.1 x.2
      exact (ae_all_iff.2 h).mono fun y hy x hx => hy ⟨x, hx⟩
    filter_upwards [he, ae_restrict_of_ae hc'', ae_restrict_mem hK.measurableSet] with y hy hcy hyK
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (ht hyK)
    rw [hy]
    exact hcy z hz hyz
  obtain ⟨H, hHm, hTH⟩ := exists_l2_kernel_of_ae_bound T hB hTb
  let ρ := μ.restrict K
  let σ := μ.restrict S
  have repr : ∀ (F : M → ℂ), MemLp F 2 σ → ∀ u Du,
      WeakDirichlet g μ A q u Du (S.indicator F) →
      ∀ᵐ x ∂ρ, u x = ∫ y in S, H (x, y) * F y ∂μ := by
    intro F hF u Du hu
    let f := hF.toLp F
    have hSF : MemLp (S.indicator F) 2 μ :=
      (memLp_indicator_iff_restrict hS.measurableSet.nullMeasurableSet).2 hF
    have hXF : X f = hSF.toLp (S.indicator F) := by
      apply Lp.ext
      filter_upwards [TauCeti.coeFn_extendByZeroRestrict ℂ hS.measurableSet.nullMeasurableSet f,
        (ae_restrict_iff' hS.measurableSet).1 hF.coeFn_toLp, hSF.coeFn_toLp] with x hx hxS hz
      rw [hx, hz]
      by_cases ht : x ∈ S
      · simpa [ht, f] using hxS ht
      · simp [ht]
    have hTl : (T f : M → ℂ) =ᵐ[ρ] u := by
      refine (LpToLpRestrictCLM_coeFn ℂ K (R (X f))).trans (ae_restrict_of_ae ?_)
      rw [hXF]
      exact hR _ hSF _ _ hu
    filter_upwards [hTl, hTH f] with x h1 h2
    rw [← h1, h2]
    exact integral_congr_ae (hF.coeFn_toLp.mono fun y hy => congrArg (H (x, y) * ·) hy)
  have hGm' := hGm.mono_measure (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self :
    ρ.prod σ ≤ μ.prod μ)
  have hGi : ∀ᵐ x ∂ρ, Integrable (fun y => G (x, y)) σ := by
    let F := S.indicator (1 : M → ℂ)
    have hF : MemLp F 2 μ := (memLp_const _).indicator hS.measurableSet.nullMeasurableSet
    obtain ⟨u, Du, hu⟩ := hsolv F hF
    have he : ∀ᵐ x ∂μ, Integrable (fun y => G (x, y) * F y) μ := by
      simpa only [Measure.restrict_univ] using (hG F hF u Du hu).mono fun _ hx => hx.1
    filter_upwards [ae_restrict_of_ae he] with x hx
    refine (hx.restrict (s := S)).congr ?_
    exact ae_restrict_of_forall_mem hS.measurableSet fun y hy => by simp [F, hy]
  have hHi : ∀ᵐ x ∂ρ, Integrable (fun y => H (x, y)) σ :=
    (hHm.integrable one_le_two).prod_right_ae
  have hGH : G =ᵐ[ρ.prod σ] H := by
    refine ae_eq_of_row_tests hGm' hHm.aestronglyMeasurable hGi hHi ?_
    intro s hs
    let F := s.indicator (1 : M → ℂ)
    have hF : MemLp F 2 σ := (memLp_const _).indicator hs.nullMeasurableSet
    have hS' : MemLp (S.indicator F) 2 μ := (memLp_indicator_iff_restrict hS.measurableSet.nullMeasurableSet).2 hF
    obtain ⟨u, Du, hu⟩ := hsolv _ hS'
    have h1 : ∀ᵐ x ∂μ, u x = ∫ y, G (x, y) * S.indicator F y ∂μ := by
      simpa only [Measure.restrict_univ] using (hG _ hS' u Du hu).mono fun _ hx => hx.2
    filter_upwards [ae_restrict_of_ae h1, repr F hF u Du hu] with x e1 e2
    have hG' : ∫ y, G (x, y) * S.indicator F y ∂μ = ∫ y in s, G (x, y) ∂σ := by
      rw [← integral_indicator hs, ← integral_indicator hS.measurableSet]
      exact integral_congr_ae (Eventually.of_forall fun y => by
        by_cases hys : y ∈ s <;> by_cases hyS : y ∈ S <;> simp [F, hys, hyS])
    have hH' : ∫ y in S, H (x, y) * F y ∂μ = ∫ y in s, H (x, y) ∂σ := by
      rw [← integral_indicator hs]
      exact integral_congr_ae (Eventually.of_forall fun y => by by_cases hy : y ∈ s <;> simp [F, hy])
    exact (e1.trans hG').symm.trans (e2.trans hH')
  exact hHm.ae_eq hGH.symm

omit [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M] in
theorem exists_isGreen_of_localBounded
    (h : ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [MeasurableSpace M] [BorelSpace M],
      ∀ {g : Metric n M} {μ : Measure M}, MetricVolume g μ →
      ∀ {A : Form n M}, SmoothForm A → ∀ {q : M → ℂ}, MemLp q ⊤ μ →
      DirichletInjective g μ A q → LocallyBoundedOffSource g μ A q) :
    exists_isGreenStmt n M := by
  intro _ _ _ _ _ _ hn g μ hμ A hA q hq hinj
  obtain ⟨G, hGm, hG, hGt, _, hGp⟩ := exists_Green_interior_separated hn hμ hA hq hinj
  refine ⟨G, fun F hF u Du hu => ?_, hGt, fun K S hK hS hKS =>
    throughout_separated hμ hA hq hinj (h hμ hA hq hinj) hGm hG hK hS hKS, hGp⟩
  change ∀ᵐ x ∂μ, u x = ∫ y, G (x, y) * F y ∂μ
  simpa only [Measure.restrict_univ] using (hG F hF u Du hu).mono fun _ hx => hx.2

end LocalCalderon.Global.G11
