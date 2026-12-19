module

public import Proof.LocalCalderon.GlobalDefs
public import Proof.LocalCalderon.GlobalT9FieldCoordinates
public import Proof.LocalCalderon.GlobalT8FieldIdentity
public import Proof.LocalCalderon.GlobalT7FieldKernel
import Proof.LocalCalderon.GlobalT1FormGlue
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Function.MemLpLoc
import TauCeti.MeasureTheory.Function.Gluing
import Mathlib

@[expose] public section

noncomputable section
namespace LocalCalderon.Global
open Set MeasureTheory
open scoped ContDiff Manifold Topology
variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
local notation "J" => 𝓡∂ n

omit [IsManifold (𝓡∂ n) ∞ M] in
theorem cap_notMem_range {Γ : Set M} (c : Cap n Γ) {x : M} (hx : x ∈ c.E) :
    x ∉ range c.emb := by
  rintro ⟨p, rfl⟩
  by_cases hi : p ∈ (J).interior M
  · have hp : c.emb p ∈ (J).interior M \ closure c.E := by
      rw [← c.range_interior]
      exact mem_image_of_mem _ hi
    exact hp.2 (subset_closure hx)
  · have hb : p ∈ (J).boundary M := by
      rw [← ModelWithCorners.compl_interior]
      exact hi
    rcases c.boundary_image (mem_image_of_mem _ hb) with hb' | hf
    · exact disjoint_left.mp (J).disjoint_interior_boundary (c.E_interior hx) hb'
    · rw [frontier, c.isOpen_E.interior_eq] at hf
      exact hf.2 hx

theorem lieOn_cap_zero {Γ : Set M} (c : Cap n Γ) {g' : Metric n M}
    {k k' : Tensor n M} (hck : CapTensor c k k') :
    LieOn g' k' (fun _ => 0) c.E := by
  intro p
  let e := extChartAt J p
  let U := e.target ∩ e.symm ⁻¹' c.E
  have hcomp (a : Fin n) : components (fun _ => 0) p a = 0 := by
    funext y
    unfold components
    dsimp only
    rw [map_zero]
    rfl
  refine ⟨fun _ _ _ => 0, fun a => ?_, fun i a => ?_, fun i j => ?_⟩
  · rw [hcomp]
    exact fun _ _ _ => MemLp.zero
  · rw [hcomp]
    exact ⟨fun _ _ _ => MemLp.zero, by
      rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
      exact ⟨inferInstance, locallyIntegrableOn_zero, locallyIntegrableOn_zero, by simp⟩⟩
  · filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with y hy
    have hk := hck.2 (e.symm y) (cap_notMem_range c (interior_subset (s := U) hy).2)
    unfold tensorCoeff
    change k' (e.symm y) _ _ = _
    rw [hk]
    simp [hcomp]

/-- Connected open interior domains with a weak gauge based at the cap. -/
def CapFieldDomain {Γ : Set M} (c : Cap n Γ) (g' : Metric n M)
    (k' : Tensor n M) (O : Set M) : Prop :=
  IsOpen O ∧ IsConnected O ∧ c.E ⊆ O ∧ O ⊆ (J).interior M ∧
    ∃ X, LieOn g' k' X O ∧ ∀ x ∈ c.E, X x = 0

/-- All candidate domains meet at every point of the nonempty cap. -/
theorem capFieldDomain_union_geometry {Γ : Set M} (c : Cap n Γ) {g' : Metric n M}
    {k k' : Tensor n M} (hck : CapTensor c k k') :
    let O := ⋃ U : {U : Set M // CapFieldDomain c g' k' U}, (U : Set M)
    IsOpen O ∧ IsConnected O ∧ c.E ⊆ O ∧ O ⊆ (J).interior M := by
  let S := {U : Set M // CapFieldDomain c g' k' U}
  let U₀ : S :=
    ⟨c.E, c.isOpen_E, c.isConnected_E, Subset.rfl, c.E_interior, fun _ => 0,
      lieOn_cap_zero c hck, fun _ _ => rfl⟩
  let : Nonempty S := ⟨U₀⟩
  refine ⟨isOpen_iUnion (fun U : S => U.2.1), ?_, ?_, ?_⟩
  · apply IsConnected.iUnion_of_reflTransGen (fun U : S => U.2.2.1)
    intro U V
    exact Relation.ReflTransGen.single
      (c.isConnected_E.nonempty.mono (subset_inter U.2.2.2.1 V.2.2.2.1))
  · intro x hx
    exact mem_iUnion.mpr ⟨U₀, hx⟩
  · intro x hx
    obtain ⟨U, hxU⟩ := mem_iUnion.mp hx
    exact U.2.2.2.2.1 hxU

/-- The analytic gluing step suffices to obtain the maximum from the union. -/
theorem maximal_cap_field_of_union {Γ : Set M} (c : Cap n Γ) {g' : Metric n M}
    {k k' : Tensor n M} (hck : CapTensor c k k')
    (hglue : ∃ X, LieOn g' k' X
      (⋃ U : {U : Set M // CapFieldDomain c g' k' U}, (U : Set M)) ∧
      ∀ x ∈ c.E, X x = 0) :
    ∃ (O : Set M) (X : ∀ x : M, TangentSpace J x), IsOpen O ∧ IsConnected O ∧
      c.E ⊆ O ∧ O ⊆ (J).interior M ∧ LieOn g' k' X O ∧
      (∀ x ∈ c.E, X x = 0) ∧
      ∀ (O' : Set M) (X' : ∀ x : M, TangentSpace J x), IsOpen O' → IsConnected O' →
        c.E ⊆ O' → O' ⊆ (J).interior M → LieOn g' k' X' O' →
        (∀ x ∈ c.E, X' x = 0) → O' ⊆ O := by
  let O := ⋃ U : {U : Set M // CapFieldDomain c g' k' U}, (U : Set M)
  obtain ⟨hopen, hconn, hcap, hint⟩ := capFieldDomain_union_geometry c (g' := g') hck
  obtain ⟨X, hX, hXE⟩ := hglue
  refine ⟨O, X, hopen, hconn, hcap, hint, hX, hXE, ?_⟩
  intro O' X' hopen' hconn' hcap' hint' hX' hXE' x hx
  exact mem_iUnion.mpr ⟨⟨O', hopen', hconn', hcap', hint', X', hX', hXE'⟩, hx⟩

/-- Restriction of a weak gauge to a smaller domain. -/
theorem lieOn_mono {g' : Metric n M} {k' : Tensor n M}
    {X : ∀ x : M, TangentSpace J x} {U V : Set M} (hX : LieOn g' k' X V)
    (hUV : U ⊆ V) : LieOn g' k' X U := by
  intro p
  let e := extChartAt J p
  let U' := e.target ∩ e.symm ⁻¹' U
  let V' := e.target ∩ e.symm ⁻¹' V
  have hsub : U' ⊆ V' := inter_subset_inter_right _ (preimage_mono hUV)
  obtain ⟨D, hD₁, hD₂, hD₃⟩ := hX p
  refine ⟨D, fun a K hK hc => hD₁ a K (hK.trans hsub) hc, ?_, ?_⟩
  · intro i a
    refine ⟨fun K hK hc => (hD₂ i a).1 K (hK.trans hsub) hc, ?_⟩
    exact (hD₂ i a).2.mono (interior_mono hsub)
  · intro i j
    exact (ae_mono (Measure.restrict_mono (interior_mono hsub) le_rfl)) (hD₃ i j)

section Agreement

variable [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
local notation "Rr" => 𝓘(ℝ, ℝ)

/-- T8 and T9 force agreement even on components of the overlap which miss the cap. -/
theorem ae_cap_fields_eq_of_field_identity
    (hT8 : field_identityStmt n M) (hT9 : harmonic_coordinatesStmt n M)
    (hn : 3 ≤ n) {Γ : Set M} (hΓ : Patch n Γ) (c : Cap n Γ)
    {g g' : Metric n M} {μ μ' : Measure M} (hμ : MetricVolume g μ)
    (hμ' : MetricVolume g' μ') (hg : CapMetric c g g') {k k' : Tensor n M}
    (hk : SymmetricL2 k) (hck : CapTensor c k k') (hinv : Invisible g μ Γ k)
    {U V : Set M} (hU : IsOpen U) (hUc : IsConnected U) (hUi : U ⊆ (J).interior M)
    (hEU : c.E ⊆ U) (hV : IsOpen V) (hVc : IsConnected V) (hVi : V ⊆ (J).interior M)
    (hEV : c.E ⊆ V) {X Y : ∀ x : M, TangentSpace J x}
    (hX : LieOn g' k' X U) (hY : LieOn g' k' Y V)
    (hXE : ∀ x ∈ c.E, X x = 0) (hYE : ∀ x ∈ c.E, Y x = 0) :
    ∀ᵐ x ∂μ'.restrict (U ∩ V), X x = Y x := by
  classical
  let : SecondCountableTopology (EuclideanHalfSpace n) := by
    change SecondCountableTopology {x : E n // 0 ≤ x 0}
    infer_instance
  let : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace n) M
  obtain ⟨q, hq⟩ := c.isConnected_E.nonempty
  obtain ⟨F, hFq, hF, hFE⟩ := exists_mem_nhds_isClosed_subset (c.isOpen_E.mem_nhds hq)
  let E₀ := interior F
  have hE₀ : IsOpen E₀ := isOpen_interior
  have hE₀E : closure E₀ ⊆ c.E := (closure_minimal interior_subset hF).trans hFE
  have hq₀ : q ∈ E₀ := mem_interior_iff_mem_nhds.2 hFq
  have hb : ((J).boundary M).Nonempty := hΓ.1.mono hΓ.2.1
  have hlocal : ∀ x ∈ U ∩ V, ∃ W : Set M, IsOpen W ∧ x ∈ W ∧
      ∀ᵐ y ∂μ'.restrict (U ∩ V), y ∈ W → X y = Y y := by
    intro x hx
    by_cases hxE : x ∈ c.E
    · exact ⟨c.E, c.isOpen_E, hxE, Filter.Eventually.of_forall
        (fun y hy => (hXE y hy).trans (hYE y hy).symm)⟩
    obtain ⟨η, u, cp, hp, _, hdata, hcoord⟩ :=
      hT9 hn hμ' hb hE₀ ⟨q, hq₀⟩ (hE₀E.trans c.E_interior)
        (p := x) ⟨hUi hx.1, fun h => hxE (hE₀E h)⟩
    choose w Dw hw using fun i => exists_cap_BSol c hμ' hk hck (hdata i).2.2.1
    have hobsX (i) := hT8 hn hΓ c hμ hμ' hg hk hck hinv hU hUc hUi hEU hX hXE
      hE₀ hE₀E (hdata i).1 (hdata i).2.1 (hdata i).2.2 (hw i)
    have hobsY (i) := hT8 hn hΓ c hμ hμ' hg hk hck hinv hV hVc hVi hEV hY hYE
      hE₀ hE₀E (hdata i).1 (hdata i).2.1 (hdata i).2.2 (hw i)
    refine ⟨_, cp.isOpen_image, ⟨0, cp.zero_mem, hp⟩, ?_⟩
    exact ae_field_eq_of_coordPatch cp u (fun i => u i x) (fun i => (hdata i).2.2.1)
      hcoord (fun i => ae_mono (Measure.restrict_mono inter_subset_left le_rfl) (hobsX i))
      (fun i => ae_mono (Measure.restrict_mono inter_subset_right le_rfl) (hobsY i))
  filter_upwards [ae_field_eq_of_open_cover (s := U ∩ V) (HereditarilyLindelofSpace.isLindelof _) hlocal,
    ae_restrict_mem (hU.inter hV).measurableSet] with x h hx
  exact h hx

end Agreement

section Glue

variable [MeasurableSpace M] [BorelSpace M]

/-- Transport almost-everywhere agreement on a domain into any preferred chart. -/
theorem ae_components_eq_of_metricVolume {g : Metric n M} {μ : Measure M}
    (hμ : MetricVolume g μ) (p : M) {U : Set M} (hU : IsOpen U)
    (hUi : U ⊆ (J).interior M)
    {X Y : ∀ x : M, TangentSpace J x} (hXY : ∀ᵐ x ∂μ.restrict U, X x = Y x)
    (a : Fin n) :
    components X p a =ᵐ[volume.restrict ((extChartAt J p).target ∩
      (extChartAt J p).symm ⁻¹' U)] components Y p a := by
  let e := extChartAt J p
  let W := e.target ∩ e.symm ⁻¹' U
  have hWa : MeasurableSet W := (isOpen_chart_field_domain p hU hUi).measurableSet
  have h₀ := (ae_restrict_iff' hU.measurableSet).1 hXY
  have h₁ := (hμ.ae_iff_chart p (fun x => x ∈ U → X x = Y x)).1 (ae_restrict_of_ae h₀)
  have h₂ : ∀ᵐ y ∂volume.restrict W, e.symm y ∈ U → X (e.symm y) = Y (e.symm y) :=
    ae_mono (Measure.restrict_mono (s := W) inter_subset_left le_rfl) h₁
  filter_upwards [h₂, ae_restrict_mem hWa] with y hy hyW
  have h := hy hyW.2
  unfold components
  change (show E n from mfderiv J 𝓘(ℝ, E n) e (e.symm y) (X (e.symm y))) a =
    (show E n from mfderiv J 𝓘(ℝ, E n) e (e.symm y) (Y (e.symm y))) a
  rw [h]

/-- Compatible local Lie equations glue on a countable interior cover. -/
theorem lieOn_iUnion_of_ae {ι : Type*} [Countable ι]
    {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ) {k : Tensor n M}
    {U : ι → Set M} (hU : ∀ i, IsOpen (U i)) (hUi : ∀ i, U i ⊆ (J).interior M)
    {X : ∀ x : M, TangentSpace J x} {Y : ι → ∀ x : M, TangentSpace J x}
    (hY : ∀ i, LieOn g k (Y i) (U i))
    (hXY : ∀ i, ∀ᵐ x ∂μ.restrict (U i), X x = Y i x) :
    LieOn g k X (⋃ i, U i) := by
  intro p
  let e := extChartAt J p
  let W (i : ι) : TopologicalSpace.Opens (E n) :=
    ⟨e.target ∩ e.symm ⁻¹' U i, isOpen_chart_field_domain p (hU i) (hUi i)⟩
  have hW : (↑(⨆ i, W i) : Set (E n)) = e.target ∩ e.symm ⁻¹' (⋃ i, U i) := by
    rw [TopologicalSpace.Opens.coe_iSup]
    ext y
    simp only [W, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
    change (∃ i, y ∈ e.target ∧ e.symm y ∈ U i) ↔ _
    exact exists_and_left
  have hWI (i : ι) : interior (W i : Set (E n)) = (W i : Set (E n)) :=
    (W i).isOpen.interior_eq
  have hcomp (i : ι) (a : Fin n) :
      components X p a =ᵐ[volume.restrict (W i)] components (Y i) p a :=
    ae_components_eq_of_metricVolume hμ p (hU i) (hUi i) (hXY i) a
  choose D hV hD hEq using fun i => hY i p
  have hlocal (i : ι) (j a : Fin n) :
      TauCeti.HasWeakLineDerivOn volume (W i) (components X p a) (D i j a) (axis j) := by
    have h := (hD i j a).2.congr_ae (by
      change components (Y i) p a =ᵐ[volume.restrict (interior (W i : Set (E n)))]
        components X p a
      rw [hWI]
      exact (hcomp i a).symm)
    have he : (⟨interior (W i : Set (E n)), isOpen_interior⟩ : TopologicalSpace.Opens (E n)) =
        W i := SetLike.coe_injective (hWI i)
    change TauCeti.HasWeakLineDerivOn volume ⟨interior (W i : Set (E n)),
      isOpen_interior⟩ (components X p a) (D i j a) (axis j) at h
    rwa [he] at h
  choose L hL hLae using fun j a =>
    TauCeti.exists_hasWeakLineDerivOn_iSup W (fun i => D i j a) (fun i => hlocal i j a)
  have hLp {f : E n → ℝ} (hf : ∀ i, LocalL2 (n := n) (W i : Set (E n)) f) : LocalL2 (↑(⨆ i, W i)) f :=
    TauCeti.memLpLoc_iff.mp ((TauCeti.memLpLoc_iSup_iff W).2 (fun i =>
      TauCeti.memLpLoc_iff.mpr (hf i)))
  have hcongr {i : ι} {f f' : E n → ℝ} (hf : LocalL2 (W i) f)
      (hff : f =ᵐ[volume.restrict (W i)] f') : LocalL2 (W i) f' :=
    TauCeti.memLpLoc_iff.mp ((TauCeti.memLpLoc_iff.mpr hf).congr_ae hff)
  change ∃ D : Fin n → Fin n → E n → ℝ,
    (∀ a, LocalL2 (e.target ∩ e.symm ⁻¹' (⋃ i, U i)) (components X p a)) ∧
    (∀ i a, WeakPartial (e.target ∩ e.symm ⁻¹' (⋃ i, U i)) i (components X p a) (D i a)) ∧ _
  rw [← hW]
  refine ⟨L, fun a => hLp (fun i => hcongr (hV i a) (hcomp i a).symm),
    fun j a => ⟨hLp (fun i => hcongr (hD i j a).1 (hLae j a i).symm), ?_⟩, ?_⟩
  · have he : (⟨interior (↑(⨆ i, W i) : Set (E n)), isOpen_interior⟩ :
        TopologicalSpace.Opens (E n)) = ⨆ i, W i :=
      SetLike.coe_injective (⨆ i, W i).isOpen.interior_eq
    rw [he]
    exact hL j a
  · intro j k'
    have hEq' (i : ι) : ∀ᵐ y ∂volume.restrict (W i),
        tensorCoeff k p j k' y = ∑ a,
          (components X p a y * partialD a (fun z => coeff g p z j k') y +
           coeff g p y a k' * L j a y + coeff g p y j a * L k' a y) := by
      have hEi := hEq i j k'
      change ∀ᵐ y ∂volume.restrict (interior (W i : Set (E n))), _ at hEi
      rw [hWI] at hEi
      filter_upwards [hEi, ae_all_iff.2 (hcomp i), ae_all_iff.2 (fun a => hLae j a i),
        ae_all_iff.2 (fun a => hLae k' a i)] with y hy hv hj hk
      simpa only [hv, hj, hk] using hy
    have hEq'' (i : ι) := (ae_restrict_iff' (W i).isOpen.measurableSet).1 (hEq' i)
    rw [(⨆ i, W i).isOpen.interior_eq, TopologicalSpace.Opens.coe_iSup]
    filter_upwards [ae_restrict_mem (isOpen_iUnion (fun i => (W i).isOpen)).measurableSet,
      ae_restrict_of_ae (ae_all_iff.2 hEq'')] with y hy h
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    exact h i hi

end Glue

/-- Glue the fields from a countable subcover of the full union, preserving their
pointwise zero values on the cap. -/
theorem cap_field_union_of_agreement [T2Space M] [CompactSpace M] [MeasurableSpace M]
    [BorelSpace M] {Γ : Set M} (c : Cap n Γ) {g' : Metric n M} {μ' : Measure M}
    (hμ' : MetricVolume g' μ') {k k' : Tensor n M} (hck : CapTensor c k k')
    (hagree : ∀ {U V : Set M}, CapFieldDomain c g' k' U → CapFieldDomain c g' k' V →
      ∀ {X Y}, LieOn g' k' X U → LieOn g' k' Y V →
      (∀ x ∈ c.E, X x = 0) → (∀ x ∈ c.E, Y x = 0) →
      ∀ᵐ x ∂μ'.restrict (U ∩ V), X x = Y x) :
    ∃ X, LieOn g' k' X (⋃ U : {U : Set M // CapFieldDomain c g' k' U}, (U : Set M)) ∧
      ∀ x ∈ c.E, X x = 0 := by
  classical
  let : SecondCountableTopology (EuclideanHalfSpace n) := by
    change SecondCountableTopology {x : E n // 0 ≤ x 0}
    infer_instance
  let : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace n) M
  let S := {U : Set M // CapFieldDomain c g' k' U}
  let : Nonempty S := ⟨⟨c.E, c.isOpen_E, c.isConnected_E, Subset.rfl, c.E_interior,
    fun _ => 0, lieOn_cap_zero c hck, fun _ _ => rfl⟩⟩
  let O := ⋃ U : S, (U : Set M)
  obtain ⟨f, hf⟩ := (HereditarilyLindelofSpace.isLindelof O).indexed_countable_subcover
    (fun U : S => (U : Set M)) (fun U => U.2.1) Subset.rfl
  let U (i : ℕ) := (f i : Set M)
  have hUO : (⋃ i, U i) = O :=
    (iUnion_subset fun i => subset_iUnion (fun V : S => (V : Set M)) (f i)).antisymm hf
  choose X hX hXE using fun i : ℕ => (f i).2.2.2.2.2
  obtain ⟨Y, hY⟩ := TauCeti.exists_forall_ae_eq_restrict_of_ae_eq_restrict_inter
    (μ := μ') (fun i : ℕ => (f i).2.1.measurableSet)
    (a := X) (fun i j => hagree (f i).2 (f j).2 (hX i) (hX j) (hXE i) (hXE j))
  let Y₀ (x : M) : TangentSpace J x := if x ∈ c.E then 0 else Y x
  have hY₀ (i : ℕ) : ∀ᵐ x ∂μ'.restrict (U i), Y₀ x = X i x := by
    filter_upwards [hY i] with x hx
    by_cases he : x ∈ c.E
    · exact (ite_eq_left he).trans (hXE i x he).symm
    · exact (ite_eq_right he).trans hx
  refine ⟨Y₀, ?_, fun x hx => ite_eq_left hx⟩
  change LieOn g' k' Y₀ O
  rw [← hUO]
  exact lieOn_iUnion_of_ae hμ' (fun i => (f i).2.1)
    (fun i => (f i).2.2.2.2.1) hX hY₀

omit [IsManifold J ∞ M] in
/-- The field identity and source coordinates give the maximal connected
domain for the weak gauge. -/
theorem maximal_field_of_field_identity
    (hT8 : field_identityStmt n M) (hT9 : harmonic_coordinatesStmt n M) :
    maximal_fieldStmt n M := by
  intro _ _ _ _ _ _ hn Γ hΓ c g g' μ μ' hμ hμ' hg k k' hk hck hinv
  apply maximal_cap_field_of_union c hck
  apply cap_field_union_of_agreement c hμ' hck
  intro U V hU hV X Y hX hY hXE hYE
  exact ae_cap_fields_eq_of_field_identity hT8 hT9 hn hΓ c hμ hμ' hg hk hck hinv
    hU.1 hU.2.1 hU.2.2.2.1 hU.2.2.1
    hV.1 hV.2.1 hV.2.2.2.1 hV.2.2.1 hX hY hXE hYE

omit [IsManifold J ∞ M] in
theorem maximal_field_of_KX_vanish (hT7 : KX_vanishStmt n M)
    (hT9 : harmonic_coordinatesStmt n M) : maximal_fieldStmt n M :=
  maximal_field_of_field_identity (field_identity_of_KX_vanish hT7) hT9

omit [IsManifold J ∞ M] in
theorem maximal_field_of_interiorJetEvaluation (hL1 : InteriorJetEvaluation n M) :
    maximal_fieldStmt n M :=
  maximal_field_of_field_identity field_identity_from_cap
    (harmonic_coordinates_of_interiorJetEvaluation hL1)

omit [IsManifold J ∞ M] in
/-- The largest connected Lie domain containing the cap. -/
theorem maximal_field : maximal_fieldStmt n M :=
  maximal_field_of_interiorJetEvaluation interior_jet_evaluation

end LocalCalderon.Global

#print axioms LocalCalderon.Global.lieOn_cap_zero
#print axioms LocalCalderon.Global.capFieldDomain_union_geometry
#print axioms LocalCalderon.Global.maximal_cap_field_of_union
#print axioms LocalCalderon.Global.lieOn_mono
#print axioms LocalCalderon.Global.ae_cap_fields_eq_of_field_identity
#print axioms LocalCalderon.Global.lieOn_iUnion_of_ae
#print axioms LocalCalderon.Global.cap_field_union_of_agreement
#print axioms LocalCalderon.Global.maximal_field_of_field_identity
#print axioms LocalCalderon.Global.maximal_field_of_KX_vanish
#print axioms LocalCalderon.Global.maximal_field_of_interiorJetEvaluation
#print axioms LocalCalderon.Global.maximal_field
