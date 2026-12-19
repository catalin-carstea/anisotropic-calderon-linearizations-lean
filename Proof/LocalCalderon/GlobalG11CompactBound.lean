module

public import Proof.LocalCalderon.GlobalG11Green
import Proof.LocalCalderon.GlobalG10
import Proof.LocalCalderon.GlobalG11Baire
import TauCeti.MeasureTheory.Function.Lp.Indicator

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.G11
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- A uniform operator bound on a compact region separated from the source. -/
theorem inverse_compact_bound {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : MemLp q ⊤ μ)
    (hinj : DirichletInjective g μ A q) {R : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hR : ∀ F (hF : MemLp F 2 μ) u Du, WeakDirichlet g μ A q u Du F →
      (R (hF.toLp F) : M → ℂ) =ᵐ[μ] u)
    {K S : Set M} (hK : IsCompact K) (hS : IsCompact S) (hKS : Disjoint K S) :
    let X := TauCeti.extendByZeroRestrict (p := 2) (F := ℂ) ℂ μ hS.measurableSet.nullMeasurableSet
    ∃ B ≥ (0 : ℝ), ∀ f, ∀ᵐ y ∂μ.restrict K, ‖R (X f) y‖ ≤ B * ‖f‖ := by
  classical
  dsimp only
  letI : IsFiniteMeasure μ := hμ.isFiniteMeasure
  letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  letI : SecondCountableTopology (EuclideanHalfSpace n) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin n) // 0 ≤ x 0})
  letI : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace n) M
  obtain ⟨_, hsolv, _⟩ := dirichlet_solvable (n := n) (M := M) hμ hA hq hinj
  let X := TauCeti.extendByZeroRestrict (p := 2) (F := ℂ) ℂ μ hS.measurableSet.nullMeasurableSet
  let L := R.comp X.toContinuousLinearMap
  change ∃ B ≥ (0 : ℝ), ∀ f, ∀ᵐ y ∂μ.restrict K, ‖L f y‖ ≤ B * ‖f‖
  have hbound := locallyBounded hμ hA hq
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
  refine ⟨B, hB, fun f => ?_⟩
  have hc' : ∀ x : K, x ∈ t → ∀ᵐ y ∂μ, y ∈ V x → ‖L f y‖ ≤ B * ‖f‖ := by
    intro x hx
    refine (ae_restrict_iff' (hVo x).measurableSet).1 ((hCL x f).mono fun y hy => ?_)
    exact hy.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ => hC i) hx) (norm_nonneg _))
  have hc'' : ∀ᵐ y ∂μ, ∀ x : K, x ∈ t → y ∈ V x → ‖L f y‖ ≤ B * ‖f‖ := by
    have h : ∀ x : t, ∀ᵐ y ∂μ, y ∈ V x.1 → ‖L f y‖ ≤ B * ‖f‖ := fun x => hc' x.1 x.2
    exact (ae_all_iff.2 h).mono fun y hy x hx => hy ⟨x, hx⟩
  filter_upwards [ae_restrict_of_ae hc'', ae_restrict_mem hK.measurableSet] with y hcy hyK
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (ht hyK)
  exact hcy z hz hyz

end LocalCalderon.Global.G11
