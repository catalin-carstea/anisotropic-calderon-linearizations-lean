module

public import Proof.LocalCalderon.GlobalDefs
import Proof.LocalCalderon.GlobalN2CommonCoords
import Proof.LocalCalderon.GlobalN2FieldGlue
import Proof.LocalCalderon.GlobalCapPotential
import Proof.LocalCalderon.GlobalG2
import Proof.LocalCalderon.GlobalPatchBasic
import Proof.LocalCalderon.GlobalL1Interior
import Proof.LocalCalderon.GlobalN3CapSource
import Proof.LocalCalderon.GlobalG7Main
import Mathlib

/-! # N10: a trace with a prescribed value at one measured point and supported away from
specified other points. Attach a small cap at the chosen point and apply interior evaluation
at the embedded seam. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.N10

open Set Filter MeasureTheory Cap N2
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} [NeZero n]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

local notation "J" => 𝓡∂ n
local notation "Cc" => 𝓘(ℝ, ℂ)

private theorem exists_cap_at {Γ : Set M} (hΓ : Patch n Γ) {x : M} (hx : x ∈ Γ) :
    ∃ c : Cap n Γ, x ∈ c.Γstar := by
  have hId : PatchMap n Γ Γ id :=
    ⟨Set.bijOn_id Γ, contMDiffOn_id, id, fun _ _ => rfl, contMDiffOn_id⟩
  obtain ⟨D⟩ := exists_common_product_charts (Θ := id) (O := univ) hΓ hId hx isOpen_univ
    (subset_univ _) contMDiffOn_id (fun _ _ _ _ h => h) (by simpa using isOpen_univ (α := M))
    (Ψ := id) (by simpa using (contMDiffOn_id (I := J) (n := ∞) (s := (univ : Set M))))
    (fun _ _ => rfl) (fun _ _ => rfl)
  let z₀ := (D.D₁.coord x).1
  have hz := chart_height_at_boundary D.D₁ D.center_source (hΓ.2.1 hx)
  have he : (z₀, (0 : ℝ)) = D.D₁.coord x := Prod.ext rfl hz.symm
  have hA : (z₀, (0 : ℝ)) ∈ D.D₁.ambient := by
    rw [he]
    exact (D.D₁.target_eq ▸ D.D₁.coord.map_source D.center_source :
      D.D₁.coord x ∈ D.D₁.ambient ∩ _).1
  obtain ⟨P⟩ := exists_pairedCaps D.D₁ D.D₂ hA (D.ambient_eq ▸ hA) D.footprint₁ D.footprint₂
  refine ⟨P.left.cap, ?_⟩
  rw [P.left.patch_eq]
  exact ⟨(z₀, 0), ⟨Metric.mem_ball_self P.radius_pos, rfl⟩,
    he.symm ▸ D.D₁.coord.left_inv D.center_source⟩

/-- For smooth original data, a prescribed value at a point of the measured patch can be
realized by an admissible trace supported within that patch. -/
theorem exists_point_trace (hn : 2 ≤ n) {g : Metric n M} {μ : Measure M}
    (hμ : MetricVolume g μ) {A : Form n M} (hA : SmoothForm A)
    {q : M → ℂ} (hq : ContMDiff J Cc ∞ q) {Γ : Set M} (hΓ : Patch n Γ)
    {x : M} (hx : x ∈ Γ) (z : ℂ) :
    ∃ u Du h, SolutionWithTrace g μ Γ A q u Du h ∧ h x = z := by
  obtain ⟨c, hxc⟩ := exists_cap_at hΓ hx
  obtain ⟨g', hg⟩ := exists_capMetric_aux c g
  obtain ⟨A', hA', hAc⟩ := exists_capForm_aux c hA
  obtain ⟨p₀, hp₀, he₀, _⟩ := exists_capPotential_prescribed c hq (S := fun _ => 0)
    (U := ∅) (L := ∅) isOpen_empty isCompact_empty (subset_refl _)
    (smoothOn_zero (scalarPull n) ∅) (fun _ he => False.elim he)
  obtain ⟨μ', hμ'⟩ := exists_metricVolume n M g'
  letI := hμ'.isFiniteMeasure
  letI := hμ.isFiniteMeasure
  have hpLp : MemLp p₀ ⊤ μ' :=
    hp₀.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨η, hη, hηE, hi, _⟩ := CapPotential.exists_capPotential n M hn hμ' hA' hA'
    hpLp hpLp c.isOpen_E c.isConnected_E.nonempty c.E_interior
  let q' := fun y => p₀ y + (η y : ℂ)
  have hq' : ContMDiff J Cc ∞ q' := hp₀.add (Complex.ofRealCLM.contDiff.contMDiff.comp hη)
  have hqq (y : M) : q' (c.emb y) = q y := by
    have hzero : η (c.emb y) = 0 := image_eq_zero_of_notMem_tsupport fun he =>
      (Set.disjoint_left.mp (Cap.disjoint_range n M c)) (mem_range_self y) (hηE he)
    change p₀ (c.emb y) + (η (c.emb y) : ℂ) = q y
    rw [hzero, Complex.ofReal_zero, add_zero, he₀]
  have hxi : c.emb x ∈ (J).interior M := (c.seam (mem_image_of_mem _ hxc)).1
  obtain ⟨y, hy⟩ := c.isConnected_E.nonempty
  obtain ⟨K, hyK, hK, hKE⟩ := exists_mem_nhds_isClosed_subset (c.isOpen_E.mem_nhds hy)
  let E₀ := interior K
  have hE₀ : closure E₀ ⊆ c.E := (closure_minimal interior_subset hK).trans hKE
  have hne : E₀.Nonempty := ⟨y, mem_interior_iff_mem_nhds.2 hyK⟩
  classical
  obtain ⟨F, u, hF, hFE, hu, hwe, hjet⟩ := interior_jet_evaluation hn hμ' hA' hq' hi
    isOpen_interior hne (hE₀.trans c.E_interior) {c.emb x}
    (fun p hp => (Finset.mem_singleton.mp hp).symm ▸ hxi) (fun _ => z) (fun _ _ => 0)
  have huval := (hjet (c.emb x) (Finset.mem_singleton_self _)).1
  obtain ⟨v, hv, hvzero, hv_eq, _⟩ := smooth_of_weakDirichlet (n := n) (M := M) hμ' hA' hq' hF hwe
  have : μ'.IsOpenPosMeasure := ⟨fun V hV hVne => (hμ'.pos_of_isOpen hV hVne).ne'⟩
  have huv := (hu.continuous.ae_eq_iff_eq μ' hv.continuous).1 hv_eq
  have huzero : EqOn u 0 ((J).boundary M) := huv.symm ▸ hvzero
  refine ⟨u ∘ c.emb, _, u ∘ c.emb, N3.solutionWithTrace_of_cap_response c hμ hμ' hg hA hA' hAc
    (hq.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hq'.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hqq
    (hF.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun x hx => image_eq_zero_of_notMem_tsupport fun hh => hx (hE₀ (subset_closure (hFE hh))))
    hu huzero hwe, huval⟩

/-- A cap around one measured point can be chosen to avoid any closed set of other points. -/
theorem exists_point_trace_avoiding (hn : 2 ≤ n) {g : Metric n M} {μ : Measure M}
    (hμ : MetricVolume g μ) {A : Form n M} (hA : SmoothForm A)
    {q : M → ℂ} (hq : ContMDiff J Cc ∞ q) {Γ : Set M} (hΓ : Patch n Γ)
    {K : Set M} (hK : IsClosed K) {x : M} (hx : x ∈ Γ) (hxK : x ∉ K) (z : ℂ) :
    ∃ u Du h, SolutionWithTrace g μ Γ A q u Du h ∧ h x = z ∧
      EqOn h 0 (K ∩ (J).boundary M) := by
  let Γ₀ := Γ \ K
  have hΓ₀ : Patch n Γ₀ := ⟨⟨x, hx, hxK⟩, sdiff_subset.trans hΓ.2.1,
    hΓ.2.2.inter (hK.isOpen_compl.preimage continuous_subtypeVal)⟩
  obtain ⟨u, Du, h, hh, hv⟩ := exists_point_trace hn hμ hA hq hΓ₀ ⟨hx, hxK⟩ z
  refine ⟨u, Du, h, ⟨⟨hh.1.1, hh.1.2.trans (preimage_mono sdiff_subset)⟩, hh.2⟩, hv, ?_⟩
  intro y hy
  exact image_eq_zero_of_notMem_tsupport (f := fun p : (J).boundary M => h p)
    (show (⟨y, hy.2⟩ : (J).boundary M) ∉ tsupport (fun p : (J).boundary M => h p)
      from fun hm => (hh.1.2 hm).2 hy.1)

end LocalCalderon.Global.N10
