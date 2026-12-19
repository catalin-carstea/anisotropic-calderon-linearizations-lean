module

public import Proof.LocalCalderon.GlobalDefs
import Proof.LocalCalderon.GaugeInclusion
import Proof.LocalCalderon.Volume
import Mathlib

/-! # Conditional callers for the three contract roots (global layer, §7–§9)

* `productDensity_of_nodes` (E8) assembles Theorem 1.5 from Theorem 2.1 (iii) and the nodes
  `G1, G1', G2a, G2b, G10, G11, C0–C5, E1, E3–E7` of `GlobalDefs.lean`;
* `metricKernel_of_nodes` (T15) assembles Theorem 1.3 from Theorem 2.1 (ii) and the nodes
  `G1, G2a, G10a, G11, G12, C1, C2, T3, T4, T10–T14`;
* `nonlinear_of_nodes` (N11) assembles Theorem 1.1 from Theorem 2.1 (i), `dataInclusion_of_gauges'`
  (the `⇐` half) and the nodes `G11, N0–N4, N6, N7, N10`.

Each conclusion is, binder for binder, the frozen root statement
(`LocalCalderon.productDensity`, `metricKernel`, `nonlinear`); the node premises come first.
-/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.Assembly
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} [NeZero n]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

theorem secondCountable_manifold (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
    [CompactSpace M] [ChartedSpace (EuclideanHalfSpace n) M] : SecondCountableTopology M := by
  have : SecondCountableTopology (EuclideanHalfSpace n) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin n) // 0 ≤ x 0})
  exact ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace n) M

theorem locallyConnected_manifold (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] : LocallyConnectedSpace M := by
  have : LocallyConnectedSpace (EuclideanHalfSpace n) := inferInstance
  exact ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace n) M

theorem isOpen_compl_essSupp {M : Type*} [TopologicalSpace M] [MeasurableSpace M] (μ : Measure M) (f : M → ℂ) : IsOpen (essSupp μ f)ᶜ := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  simp only [essSupp, mem_compl_iff, mem_ofPred_eq, not_forall, not_not] at hx
  obtain ⟨V, hV, hf⟩ := hx
  obtain ⟨W, hWV, hWo, hxW⟩ := mem_nhds_iff.mp hV
  filter_upwards [hWo.mem_nhds hxW] with y hy
  simp only [essSupp, mem_compl_iff, mem_ofPred_eq, not_forall, not_not]
  exact ⟨W, hWo.mem_nhds hy, ae_restrict_of_ae_restrict_of_subset hWV hf⟩

theorem ae_zero_of_subset_compl_essSupp {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [SecondCountableTopology M] (μ : Measure M) (f : M → ℂ) {Z : Set M}
    (hZ : Z ⊆ (essSupp μ f)ᶜ) : f =ᵐ[μ.restrict Z] 0 := by
  have h : ∀ x ∈ Z, ∃ V ∈ 𝓝 x, f =ᵐ[μ.restrict V] 0 := by
    intro x hx
    have := hZ hx
    simp only [essSupp, mem_compl_iff, mem_ofPred_eq, not_forall, not_not] at this
    obtain ⟨V, hV, hf⟩ := this
    exact ⟨V, hV, hf⟩
  choose! V hV hVf using h
  obtain ⟨S, hSZ, hSc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := V) (s := Z) (fun x hx => mem_nhdsWithin_of_mem_nhds (hV x hx))
  have : f =ᵐ[μ.restrict (⋃ x ∈ S, V x)] 0 := by
    rw [Filter.EventuallyEq, ae_restrict_biUnion_iff _ hSc]
    intro x hx
    exact hVf x (hSZ hx)
  exact ae_restrict_of_ae_restrict_of_subset hcov this


local notation "J" => 𝓡∂ n
local notation "Cc" => 𝓘(ℝ, ℂ)
local notation "Rr" => 𝓘(ℝ, ℝ)

theorem memLp_of_continuous_compact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] {F : Type*} [NormedAddCommGroup F]
    {u : X → F} (hu : Continuous u) (p : ℝ≥0∞) : MemLp u p μ :=
  hu.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace u)

open LocalCalderon

theorem productDensity_of_nodes
    (hIII : Thm21.Thm21III n)
    (hG1 : pullMetric_smoothEllipticStmt n M) (hG1' : patch_regularityStmt n M)
    (hvol : exists_metricVolumeStmt n M) (hbd : boundary_nullStmt n M)
    (hG10 : dirichlet_solvableStmt n M) (hG11 : exists_isGreenStmt n M)
    (hC0 : Cap.disjoint_rangeStmt n M) (hC1 : exists_capStmt n M)
    (hC2 : exists_capMetricStmt n M) (hC3 : exists_capFormStmt n M)
    (hC4 : capVolumeStmt n M) (hC5 : memLp_capExtStmt n M)
    (hE1 : exists_capPotentialStmt n M) (hE3 : capPairStmt n M)
    (hE4 : K0_existsStmt n M) (hE5 : K0_vanishStmt n M)
    (hE6 : touching_contactStmt n M) (hE7 : thm21III_crossStmt n M)
    (hn : 2 ≤ n) (g : Metric n M) (μ : Measure M)
    (hμ : MetricVolume g μ) (Γ : Set M) (hΓ : Patch n Γ)
    (A₁ A₂ : Form n M) (h₁ : SmoothForm A₁) (h₂ : SmoothForm A₂)
    (q₁ q₂ : M → ℂ) (hq₁ : MemLp q₁ ⊤ μ) (hq₂ : MemLp q₂ ⊤ μ)
    (f : M → ℂ) (hf : MemLp f 2 μ)
    (h : ProductAnnihilator g μ Γ A₁ A₂ q₁ q₂ f) : f =ᵐ[μ] 0 := by
  classical
  obtain ⟨c⟩ := hC1 hΓ
  obtain ⟨g', hg'⟩ := hC2 c g
  obtain ⟨μ', hμ'⟩ := hvol g'
  obtain ⟨A₁', hA₁', hc₁⟩ := hC3 c h₁
  obtain ⟨A₂', hA₂', hc₂⟩ := hC3 c h₂
  have : IsFiniteMeasure μ := hμ.isFiniteMeasure
  have : IsFiniteMeasure μ' := hμ'.isFiniteMeasure
  have hq₁' := hC5 c hμ hμ' hg' hq₁
  have hq₂' := hC5 c hμ hμ' hg' hq₂
  have hf' := hC5 c hμ hμ' hg' hf
  have hfE : ∀ x ∈ c.E, capExt c f x = 0 := by
    intro x hx
    have hx' : ¬ ∃ a, c.emb a = x := fun ⟨a, ha⟩ =>
      disjoint_left.1 (hC0 c) ⟨a, ha⟩ hx
    exact Function.extend_apply' _ _ _ hx'
  obtain ⟨η, hη, hηE, hi₁, hi₂⟩ := hE1 hn hμ' hA₁' hA₂' hq₁' hq₂' c.isOpen_E
    c.isConnected_E.nonempty c.E_interior
  have hηm : MemLp (fun x => ((η x : ℝ) : ℂ)) ⊤ μ' :=
    memLp_of_continuous_compact μ' (Complex.continuous_ofReal.comp hη.continuous) _
  have hq₁'' : MemLp (fun x => capExt c q₁ x + (η x : ℂ)) ⊤ μ' := hq₁'.add hηm
  have hq₂'' : MemLp (fun x => capExt c q₂ x + (η x : ℂ)) ⊤ μ' := hq₂'.add hηm
  obtain ⟨G₁, hG₁⟩ := hG11 hn hμ' hA₁' hq₁'' hi₁
  -- the exterior component
  have : LocallyConnectedSpace M := locallyConnected_manifold n M
  have : SecondCountableTopology M := secondCountable_manifold n M
  obtain ⟨x₀, hx₀E⟩ := c.isConnected_E.nonempty
  have hx₀int : x₀ ∈ (J).interior M := c.E_interior hx₀E
  have hEess : ∀ x ∈ c.E, x ∉ essSupp μ' (capExt c f) := by
    intro x hx hx'
    refine hx' c.E (c.isOpen_E.mem_nhds hx) ?_
    exact (ae_restrict_of_forall_mem c.isOpen_E.measurableSet hfE)
  have hx₀ess := hEess x₀ hx₀E
  set Z : Set M := (J).interior M \ essSupp μ' (capExt c f) with hZdef
  have hZopen : IsOpen Z := by
    rw [hZdef, sdiff_eq]
    exact ((J).isOpen_interior (M := M) (n := ∞) (by simp)).inter (isOpen_compl_essSupp μ' _)
  have hx₀Z : x₀ ∈ Z := ⟨hx₀int, hx₀ess⟩
  set O : Set M := connectedComponentIn Z x₀ with hOdef
  have hOopen : IsOpen O := hZopen.connectedComponentIn
  have hOconn : IsConnected O :=
    ⟨⟨x₀, mem_connectedComponentIn hx₀Z⟩, isPreconnected_connectedComponentIn⟩
  have hOZ : O ⊆ Z := connectedComponentIn_subset _ _
  have hOi : O ⊆ (J).interior M := fun x hx => (hOZ hx).1
  have hEZ : c.E ⊆ Z := fun x hx => ⟨c.E_interior hx, hEess x hx⟩
  have hEO : c.E ⊆ O := c.isConnected_E.isPreconnected.subset_connectedComponentIn hx₀E hEZ
  have hfO : capExt c f =ᵐ[μ'.restrict O] 0 :=
    ae_zero_of_subset_compl_essSupp μ' _ (fun x hx => (hOZ hx).2)
  obtain ⟨K₀, hL2, hpair, hmixK, hjointK⟩ := hE4 hn hμ' hA₁' hA₂' hq₁'' hq₂'' hi₁ hi₂ hG₁ hf'
    hOopen hOi hfO
  have hS0 : ∀ α ζ : M → ℂ, ContMDiff J Cc ∞ α → tsupport α ⊆ c.E →
      ContMDiff J Cc ∞ ζ → tsupport ζ ⊆ c.E →
      ∫ z, K₀ z * (α z.1 * ζ z.2) ∂(μ'.prod μ') = 0 := by
    intro α ζ hα hαE hζ hζE
    have hα2 : MemLp α 2 μ' := memLp_of_continuous_compact μ' hα.continuous _
    have hζ2 : MemLp ζ 2 μ' := memLp_of_continuous_compact μ' hζ.continuous _
    obtain ⟨u, Du, hu⟩ := (hG10 hμ' hA₁' hq₁'' hi₁).2.2 α hα2
    obtain ⟨v, Dv, hv⟩ := (hG10 hμ' hA₂' hq₂'' hi₂).2.1 ζ hζ2
    have hK : ∃ K ⊆ O, IsCompact K ∧ ∀ x ∉ K, α x = 0 :=
      ⟨tsupport α, hαE.trans hEO, (isClosed_tsupport α).isCompact,
        fun x hx => image_eq_zero_of_notMem_tsupport hx⟩
    rw [hpair α ζ hα2 hK hζ2 u Du v Dv hu hv]
    exact hE3 hn hΓ c hμ hμ' hg' h₁ h₂ hA₁' hA₂' hc₁ hc₂ hq₁ hq₂ hf h hη hηE hα hαE hζ hζE hu hv
  have hK0 := hE5 hμ' hA₁' hA₂' hq₁'' hq₂'' hOopen hOconn hOi c.isOpen_E
    c.isConnected_E.nonempty hEO hL2 hjointK hS0
  have hOeq : O = (J).interior M := by
    by_contra hne
    obtain ⟨cp, I, hIU, hIW, hnull⟩ := hE6 hμ' ⟨hx₀int, hx₀ess⟩ hne
    obtain ⟨H, hmix', hvan, hfW⟩ := hE7 hμ' hfO cp I hIU hIW hK0 (hmixK cp)
    obtain ⟨hA1r, hq1r, hf1r⟩ := hG1' hμ' cp hA₁' hq₁'' hf'
    obtain ⟨hA2r, hq2r, -⟩ := hG1' hμ' cp hA₂' hq₂'' hf'
    refine hnull (hIII hn I (pullMetric g' cp.φ) (by rw [hIU]; exact hG1 g' cp)
      ![pullForm A₁' cp.φ, pullForm A₂' cp.φ] ?_
      ![(fun x => capExt c q₁ x + (η x : ℂ)) ∘ cp.φ, (fun x => capExt c q₂ x + (η x : ℂ)) ∘ cp.φ] ?_
      (capExt c f ∘ cp.φ) (by rw [hIU]; exact hf1r) hfW (patchKernel cp G₁) H ?_ hmix' hvan)
    · rw [hIU]
      intro j
      fin_cases j
      · exact hA1r
      · exact hA2r
    · rw [hIU]
      intro j
      fin_cases j
      · exact hq1r
      · exact hq2r
    · rw [hIU]
      exact hG₁.patch cp
  -- transfer from the enlarged manifold to `M`
  have hae : ∀ᵐ y ∂μ', y ∈ (J).interior M → capExt c f y = 0 := by
    have h0 := hfO
    rw [hOeq] at h0
    exact (ae_restrict_iff' (((J).isOpen_interior (M := M) (n := ∞) (by simp)).measurableSet)).1 h0
  have hae2 : ∀ᵐ y ∂(μ.map c.emb), y ∈ (J).interior M → capExt c f y = 0 := by
    rw [← hC4 c hμ hμ' hg']
    exact ae_restrict_of_ae hae
  have hembc : Continuous c.emb := c.smooth.continuous
  have hae3 : ∀ᵐ x ∂μ, c.emb x ∈ (J).interior M → capExt c f (c.emb x) = 0 :=
    ae_of_ae_map hembc.aemeasurable hae2
  have hbd0 : ∀ᵐ x ∂μ, x ∈ (J).interior M := by
    have := (measure_eq_zero_iff_ae_notMem (μ := μ) (s := (J).boundary M)).1 (hbd hμ)
    filter_upwards [this] with x hx
    rw [← ModelWithCorners.compl_interior] at hx
    exact not_not.1 hx
  filter_upwards [hae3, hbd0] with x hx hxi
  have hemb : c.emb x ∈ (J).interior M := by
    have : c.emb x ∈ c.emb '' (J).interior M := ⟨x, hxi, rfl⟩
    rw [c.range_interior] at this
    exact this.1
  have := hx hemb
  simp only [capExt] at this
  rwa [c.left_inv.injective.extend_apply] at this


omit [T2Space M] [CompactSpace M] [ConnectedSpace M] [IsManifold (𝓡∂ n) ∞ M] [MeasurableSpace M] [BorelSpace M] in
theorem smoothForm_zero : SmoothForm (0 : Form n M) := by
  intro p i
  have : (fun y => (0 : Form n M) ((extChartAt (𝓡∂ n) p).symm y) (frame p y i)) = fun _ => (0 : ℂ) := rfl
  rw [this]
  exact contDiffOn_const

/-- The metric caller can use a cap with an additional property needed only in the pullback. -/
theorem metricKernel_of_nodes_with_cap
    (P : ∀ {Γ : Set M}, Cap n Γ → Prop)
    (hII : Thm21.Thm21II n)
    (hG1 : pullMetric_smoothEllipticStmt n M)
    (hvol : exists_metricVolumeStmt n M)
    (hLap : dirichletInjective_laplaceStmt n M) (hG11 : exists_isGreenStmt n M)
    (hG12 : patchOp_zeroStmt n M)
    (hC1 : ∀ {Γ : Set M}, Patch n Γ → ∃ c : Cap n Γ, P c)
    (hC2 : exists_capMetricStmt n M)
    (hT3 : invisible_of_weakGaugeStmt n M) (hT4 : exists_capTensorStmt n M)
    (hT10 : maximal_fieldStmt n M) (hT11 : contact_harmonic_dataStmt n M)
    (hT12 : field_H1_tangentStmt n M)
    (hT13 : ∀ {Γ : Set M} (c : Cap n Γ), P c →
      ∀ {g g' : Metric n M}, CapMetric c g g' → ∀ {k k' : Tensor n M}, CapTensor c k k' →
      ∀ {X' : ∀ x : M, TangentSpace J x}, TangentLie g' k' X' → (∀ x ∈ c.E, X' x = 0) →
      ∃ X : ∀ x : M, TangentSpace J x, (∀ x, mfderiv J J c.emb x (X x) = X' (c.emb x)) ∧
        WeakGaugeBy g c.Γstar k X)
    (hT14 : field_vanish_patchStmt n M)
    (hn : 3 ≤ n) (g : Metric n M) (μ : Measure M)
    (hμ : MetricVolume g μ) (Γ : Set M) (hΓ : Patch n Γ)
    (k : Tensor n M) (hk : SymmetricL2 k) :
    Invisible g μ Γ k ↔ WeakGauge g Γ k := by
  classical
  refine ⟨fun hinv => ?_, fun h => hT3 hn hμ hΓ hk h⟩
  obtain ⟨c, hc⟩ := hC1 hΓ
  obtain ⟨g', hg'⟩ := hC2 c g
  obtain ⟨μ', hμ'⟩ := hvol g'
  obtain ⟨k', hck, hk'⟩ := hT4 c hk
  obtain ⟨O, X, hO, hOc, hEO, hOi, hX, hXE, hmax⟩ := hT10 hn hΓ c hμ hμ' hg' hk hck hinv
  have hOeq : O = (J).interior M := by
    by_contra hne
    obtain ⟨Gk, hGk⟩ := hG11 (by omega) hμ' smoothForm_zero MemLp.zero (hLap hμ' (hΓ.1.mono hΓ.2.1))
    obtain ⟨cp, I, C, H, hIU, hIW, hharm, hCs, hC2', hCW, hdiv, hmix, hvan, hext⟩ :=
      hT11 hn hΓ c hμ hμ' hg' hk hck hinv hGk hO hOc hOi hEO hX hXE hne
    have hGreen : Thm21.GreenKernel (Thm21.divOp (pullMetric g' cp.φ)) I.U
        (patchKernel cp Gk) := by
      rw [hIU, ← hG12 cp g']
      exact hGk.patch cp
    obtain ⟨V, hV, hCV⟩ := hII hn I (pullMetric g' cp.φ) (by rw [hIU]; exact hG1 g' cp)
      hharm C hCs hC2' hCW hdiv (patchKernel cp Gk) H hGreen hmix hvan
    obtain ⟨O', X', hO'o, hO'c, hOO', hO'i, hX', hX'E, hnot⟩ := hext ⟨V, hV, hCV⟩
    exact hnot (hmax O' X' hO'o hO'c (hEO.trans hOO') hO'i hX' hX'E)
  rw [hOeq] at hX
  have hTan := hT12 hn hΓ c hμ hμ' hg' hk hck hinv hX hXE
  obtain ⟨Xp, -, hXp⟩ := hT13 c hc hg' hck hTan hXE
  have hsub : c.Γstar ⊆ Γ := c.Γstar_sub.trans c.Γ₀_sub
  exact (weakGauge_iff g Γ k).2 ⟨Xp, hT14 hn hμ hΓ c.patch_Γstar hsub hk hinv hXp⟩


theorem metricKernel_of_nodes
    (hII : Thm21.Thm21II n)
    (hG1 : pullMetric_smoothEllipticStmt n M)
    (hvol : exists_metricVolumeStmt n M)
    (hLap : dirichletInjective_laplaceStmt n M) (hG11 : exists_isGreenStmt n M)
    (hG12 : patchOp_zeroStmt n M)
    (hC1 : exists_capStmt n M) (hC2 : exists_capMetricStmt n M)
    (hT3 : invisible_of_weakGaugeStmt n M) (hT4 : exists_capTensorStmt n M)
    (hT10 : maximal_fieldStmt n M) (hT11 : contact_harmonic_dataStmt n M)
    (hT12 : field_H1_tangentStmt n M) (hT13 : field_pullbackStmt n M)
    (hT14 : field_vanish_patchStmt n M)
    (hn : 3 ≤ n) (g : Metric n M) (μ : Measure M)
    (hμ : MetricVolume g μ) (Γ : Set M) (hΓ : Patch n Γ)
    (k : Tensor n M) (hk : SymmetricL2 k) :
    Invisible g μ Γ k ↔ WeakGauge g Γ k := by
  refine metricKernel_of_nodes_with_cap (fun {_} _ => True)
    hII hG1 hvol hLap hG11 hG12 ?_ hC2 hT3 hT4 hT10 hT11 hT12
    (fun c _ => hT13 c) hT14 hn g μ hμ Γ hΓ k hk
  intro Γ' hΓ'
  obtain ⟨c⟩ := hC1 hΓ'
  exact ⟨c, trivial⟩


section Nonlinear

variable {N : Type*} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanHalfSpace n) N] [IsManifold (𝓡∂ n) ∞ N]
  [MeasurableSpace N] [BorelSpace N]

theorem nonlinear_of_nodes
    (hI : Thm21.Thm21I n)
    (hGM : exists_isGreenStmt n M) (hGN : exists_isGreenStmt n N)
    (hN0 : dataInclusion_gauge_congrStmt n M N) (hN1 : boundary_determinationStmt n M N)
    (hN2 : exists_preEnlargedStmt n M N) (hN3 : capGreenAgreementStmt n M N)
    (hN4 : exists_maximalMatchStmt n M N) (hN6 : contact_balanced_dataStmt n M N)
    (hN7 : match_boundary_smoothStmt n M N) (hN10 : gauges_of_matchStmt n M N)
    (hn : 3 ≤ n)
    (g : Metric n M) (g' : Metric n N) (μ : Measure M) (ν : Measure N)
    (hμ : MetricVolume g μ) (hν : MetricVolume g' ν)
    (Γ : Set M) (Δ : Set N) (hΓ : Patch n Γ) (hΔ : Patch n Δ)
    (ι : M → N) (hι : PatchMap n Γ Δ ι)
    (A : Form n M) (A' : Form n N) (hA : SmoothForm A) (hA' : SmoothForm A')
    (q : M → ℂ) (q' : N → ℂ)
    (hq : ContMDiff J Cc ∞ q) (hq' : ContMDiff J Cc ∞ q') :
    DataInclusion g g' μ ν Γ Δ ι A A' q q' ↔ Gauges g g' Γ ι A A' q q' := by
  refine ⟨fun hD => ?_, dataInclusion_of_gauges' hn g g' μ ν hμ hν Γ Δ hΓ hΔ ι hι A A' hA hA'
    q q' hq hq'⟩
  obtain ⟨g₀, A₀, q₀, g₀', A₀', q₀', h₀, h₀', hA₀, hA₀', hq₀, hq₀', hjets⟩ :=
    hN1 hn g g' μ ν hμ hν Γ Δ hΓ hΔ ι hι A A' hA hA' q q' hq hq' hD
  obtain ⟨S, e1, e2, e3, e4, e5, e6⟩ :=
    hN2 hn hΓ hΔ hι h₀ h₀' ⟨hA₀, hA₀', hq₀, hq₀'⟩ hjets
  subst e1 e2 e3 e4 e5 e6
  have hDS : ∀ μ₀ ν₀, MetricVolume S.g₀ μ₀ → MetricVolume S.g₀' ν₀ →
      DataInclusion S.g₀ S.g₀' μ₀ ν₀ Γ Δ ι S.A₀ S.A₀' S.q₀ S.q₀' := fun μ₀ ν₀ hμ₀ hν₀ =>
    hN0 hn hμ hν hΓ hΔ hι hA hA₀ hA' hA₀' hq hq₀ hq' hq₀' h₀ h₀' hD hμ₀ hν₀
  have : IsFiniteMeasure S.μ₁ := S.vol₁.isFiniteMeasure
  have : IsFiniteMeasure S.μ₂ := S.vol₂.isFiniteMeasure
  obtain ⟨G₁, h₁⟩ := hGM (by omega) S.vol₁ S.smooth.1
    (memLp_of_continuous_compact _ S.smooth.2.2.1.continuous _) S.inj₁
  obtain ⟨G₂, h₂⟩ := hGN (by omega) S.vol₂ S.smooth.2.1
    (memLp_of_continuous_compact _ S.smooth.2.2.2.continuous _) S.inj₂
  have hcap := hN3 hn hΓ hΔ hι S hDS h₁ h₂
  obtain ⟨W, Φ, a, b, hm, hmax⟩ := hN4 hn S h₁ h₂ hcap
  have hWeq : W = (J).interior M := by
    by_contra hne
    obtain ⟨c, I, gg, om, bb, Uf, Vf, G, H, hIU, hIW, hgg, hom, hom1, hom0, hbb, hdivb, hWeqn,
      hUs, hVs, hUeq, hVeq, hUW, hVW, hRe, hU0, hV0, hG, hH, hvan, hbound, hext⟩ :=
      hN6 hn S h₁ h₂ hcap hm hne
    obtain ⟨V, hV, hVeq'⟩ := hI hn I gg hgg om hom hom1 hom0 bb hbb hdivb hWeqn Uf Vf hUs hVs
      hUeq hVeq hUW hVW hRe hU0 hV0 G H hG hH hvan hbound
    obtain ⟨W', Φ', a', b', hm', hnot⟩ := hext ⟨V, hV, hVeq'⟩
    exact hnot (hmax W' Φ' a' b' hm')
  rw [hWeq] at hm
  obtain ⟨Φ', a', b', e1', e2', e3', hs1, hs2, h0⟩ := hN7 hn S h₁ h₂ hcap hm
  exact hN10 hn g g' μ ν hμ hν Γ Δ hΓ hΔ ι hι A A' hA hA' q q' hq hq' hD S hm Φ' a' b'
    e1' e2' e3' ⟨hs1, hs2⟩ h0

end Nonlinear

end LocalCalderon.Global.Assembly
