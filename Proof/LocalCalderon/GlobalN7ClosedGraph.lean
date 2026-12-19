module
public import Proof.LocalCalderon.GlobalN4Separation

@[expose] public section
noncomputable section
namespace LocalCalderon.Global

open Set Function
open scoped Topology
open Filter

variable {M N T : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- The graph over the original match domain. -/
def n7Graph (W : Set M) (Φ : M → N) : Set (M × N) :=
  (fun x => (x, Φ x)) '' W

/-- Proportionality of response evaluations survives passage to the closed graph. -/
theorem n7_closedGraph_scaled {W : Set M} {Φ : M → N} {a : M → ℂ}
    {r : T → M → ℂ} {s : T → N → ℂ}
    (hr : ∀ f, Continuous (r f)) (hs : ∀ f, Continuous (s f))
    (hr₀ : ∀ x, ∃ f, r f x ≠ 0) (hs₀ : ∀ y, ∃ f, s f y ≠ 0)
    (he : ∀ x ∈ W, ∀ f, r f x = a x * s f (Φ x))
    {z : M × N} (hz : z ∈ closure (n7Graph W Φ)) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ f, r f z.1 = c * s f z.2 := by
  have hdet (f g : T) : r f z.1 * s g z.2 = r g z.1 * s f z.2 := by
    have hC : IsClosed {p : M × N | r f p.1 * s g p.2 = r g p.1 * s f p.2} :=
      isClosed_eq (((hr f).comp continuous_fst).mul ((hs g).comp continuous_snd))
        (((hr g).comp continuous_fst).mul ((hs f).comp continuous_snd))
    exact (hC.closure_subset_iff.mpr (by
      rintro _ ⟨x, hx, rfl⟩
      change r f x * s g (Φ x) = r g x * s f (Φ x)
      rw [he x hx f, he x hx g]
      ring)) hz
  obtain ⟨g, hg⟩ := hs₀ z.2
  let c := r g z.1 / s g z.2
  have hc (f : T) : r f z.1 = c * s f z.2 := by
    dsimp [c]
    rw [div_mul_eq_mul_div, eq_div_iff hg]
    exact hdet f g
  obtain ⟨f, hf⟩ := hr₀ z.1
  exact ⟨c, fun h => hf (by rw [hc f, h, zero_mul]), hc⟩

theorem n7_closedGraph_injective {W : Set M} {Φ : M → N} {a : M → ℂ}
    {r : T → M → ℂ} {s : T → N → ℂ}
    (hr : ∀ f, Continuous (r f)) (hs : ∀ f, Continuous (s f))
    (hrSep : N4Separates univ r) (hsSep : N4Separates univ s)
    (he : ∀ x ∈ W, ∀ f, r f x = a x * s f (Φ x)) :
    InjOn Prod.fst (closure (n7Graph W Φ)) ∧ InjOn Prod.snd (closure (n7Graph W Φ)) := by
  have h (z : M × N) (hz : z ∈ closure (n7Graph W Φ)) :=
    n7_closedGraph_scaled hr hs (fun x => hrSep.1 x (mem_univ _))
      (fun y => hsSep.1 y (mem_univ _)) he hz
  constructor
  · intro p hp q hq hxy
    obtain ⟨a, ha, hpa⟩ := h p hp
    obtain ⟨b, hb, hqb⟩ := h q hq
    have hy := (hsSep.eq_of_scaled (mem_univ p.2) (mem_univ q.2) ha
      (fun f => (hpa f).symm.trans ((congrArg (r f) hxy).trans (hqb f)))).1
    exact Prod.ext hxy hy
  · intro p hp q hq hxy
    obtain ⟨a, ha, hpa⟩ := h p hp
    obtain ⟨b, hb, hqb⟩ := h q hq
    have hx := (hrSep.eq_of_scaled (mem_univ p.1) (mem_univ q.1) hb (b := a)
      (fun f => by rw [hpa f, hqb f, hxy]; ring)).1
    exact Prod.ext hx hxy

variable [CompactSpace M] [CompactSpace N] [T2Space M] [T2Space N]

/-- A closed graph with injective projections and dense projection images
determines a homeomorphism of the compact spaces. -/
theorem n7_homeomorph_of_closedGraph {W : Set M} {Φ : M → N}
    (hW : Dense W) (hΦ : Dense (Φ '' W))
    (hF : InjOn Prod.fst (closure (n7Graph W Φ)))
    (hS : InjOn Prod.snd (closure (n7Graph W Φ))) :
    ∃ e : M ≃ₜ N, EqOn e Φ W ∧ ∀ x, (x, e x) ∈ closure (n7Graph W Φ) := by
  classical
  let G := closure (n7Graph W Φ)
  have hG : IsCompact G := isClosed_closure.isCompact
  have hFsurj : Surjective (fun z : G => z.1.1) := by
    have hClosed : IsClosed (Prod.fst '' G) := (hG.image continuous_fst).isClosed
    have hCov : W ⊆ Prod.fst '' G :=
      fun x hx => ⟨(x, Φ x), subset_closure (mem_image_of_mem _ hx), rfl⟩
    intro x
    have hx := (hClosed.closure_subset_iff.mpr hCov) (hW x)
    obtain ⟨z, hz, rfl⟩ := hx
    exact ⟨⟨z, hz⟩, rfl⟩
  have hSsurj : Surjective (fun z : G => z.1.2) := by
    have hClosed : IsClosed (Prod.snd '' G) := (hG.image continuous_snd).isClosed
    have hCov : Φ '' W ⊆ Prod.snd '' G := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨(x, Φ x), subset_closure (mem_image_of_mem _ hx), rfl⟩
    intro y
    have hy := (hClosed.closure_subset_iff.mpr hCov) (hΦ y)
    obtain ⟨z, hz, rfl⟩ := hy
    exact ⟨⟨z, hz⟩, rfl⟩
  let : CompactSpace G := isCompact_iff_compactSpace.mp hG
  let e₁ := (continuous_fst.comp continuous_subtypeVal).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun z : G => z.1.1)
      ⟨fun z w h => Subtype.ext (hF z.2 w.2 h), hFsurj⟩)
  let e₂ := (continuous_snd.comp continuous_subtypeVal).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun z : G => z.1.2)
      ⟨fun z w h => Subtype.ext (hS z.2 w.2 h), hSsurj⟩)
  let e := e₁.symm.trans e₂
  have he (x : M) : (x, e x) ∈ G := by
    have hx := e₁.apply_symm_apply x
    change (e₁.symm x).1.1 = x at hx
    change (x, (e₁.symm x).1.2) ∈ G
    have hpair : (e₁.symm x).1 = (x, (e₁.symm x).1.2) := Prod.ext hx rfl
    exact hpair ▸ (e₁.symm x).2
  exact ⟨e, fun x hx => congrArg Prod.snd
    (hF (he x) (subset_closure (mem_image_of_mem (fun t => (t, Φ t)) hx)) rfl), he⟩


omit [T2Space M] in
theorem n7_closedGraph_snd_image {W : Set M} {Φ : M → N} :
    Prod.snd '' closure (n7Graph W Φ) = closure (Φ '' W) := by
  have hImage : Prod.snd '' n7Graph W Φ = Φ '' W := image_image Prod.snd _ _
  apply subset_antisymm
  · rw [← hImage]
    rintro _ ⟨p, hp, rfl⟩
    exact map_mem_closure continuous_snd hp (fun x hx => mem_image_of_mem _ hx)
  · have hClosed : IsClosed (Prod.snd '' closure (n7Graph W Φ)) :=
      (isClosed_closure.isCompact.image continuous_snd).isClosed
    exact hClosed.closure_subset_iff.mpr (hImage ▸ image_mono subset_closure)

omit [T2Space M] in
/-- If graph limits preserve interior type, the target interior is exhausted. -/
theorem n7_match_image_eq_of_type {W : Set M} {V : Set N} {Φ : M → N}
    (hW : W.Nonempty) (hV : IsConnected V)
    (hO : IsOpen (Φ '' W)) (hWV : Φ '' W ⊆ V)
    (htype : ∀ z ∈ closure (n7Graph W Φ), z.2 ∈ V → z.1 ∈ W)
    (hinj : InjOn Prod.fst (closure (n7Graph W Φ))) :
    Φ '' W = V := by
  apply hWV.antisymm
  apply hV.isPreconnected.subset_of_closure_inter_subset hO
    ((hW.image Φ).mono (subset_inter hWV Subset.rfl))
  rintro q ⟨hq, hqV⟩
  have hq' : q ∈ Prod.snd '' closure (n7Graph W Φ) := (n7_closedGraph_snd_image (W := W) (Φ := Φ)).symm ▸ hq
  obtain ⟨⟨p, q⟩, hpq, rfl⟩ := hq'
  have hp := htype (p, q) hpq hqV
  have hpΦ : (p, Φ p) ∈ closure (n7Graph W Φ) := subset_closure (mem_image_of_mem _ hp)
  exact ⟨p, hp, congrArg Prod.snd (hinj hpΦ hpq rfl)⟩


omit [CompactSpace M] [CompactSpace N] [T2Space M] [T2Space N] in
/-- A continuous equality along the graph near one limiting pair also holds
at that pair. -/
theorem n7_eq_at_closedGraph {W : Set M} {Φ : M → N} {K : Type*}
    [TopologicalSpace K] [T2Space K] {F : M → K} {G : N → K}
    {z : M × N} (hz : z ∈ closure (n7Graph W Φ))
    (hF : ContinuousAt F z.1) (hG : ContinuousAt G z.2)
    (he : ∀ᶠ w in 𝓝[ n7Graph W Φ ] z, F w.1 = G w.2) : F z.1 = G z.2 := by
  have : NeBot (𝓝[n7Graph W Φ] z) := mem_closure_iff_nhdsWithin_neBot.mp hz
  have hFt := (hF.comp continuous_fst.continuousAt).continuousWithinAt
      (s := n7Graph W Φ)
  have hGt := (hG.comp continuous_snd.continuousAt).continuousWithinAt
      (s := n7Graph W Φ)
  exact tendsto_nhds_unique hFt (hGt.congr' (he.mono (fun _ h => h.symm)))

omit [CompactSpace M] [CompactSpace N] [T2Space M] [T2Space N] in
/-- An equality on the graph in an open product neighborhood holds on the closure
of the graph inside that neighborhood. -/
theorem n7_eq_on_closedGraph_of_neighborhood {W : Set M} {Φ : M → N} {K : Type*}
    [TopologicalSpace K] [T2Space K] {F : M → K} {G : N → K} {U : Set M} {V : Set N}
    (hU : IsOpen U) (hV : IsOpen V) (hF : ContinuousOn F U) (hG : ContinuousOn G V)
    (he : ∀ x ∈ W, x ∈ U → Φ x ∈ V → F x = G (Φ x))
    {z : M × N} (hz : z ∈ closure (n7Graph W Φ)) (hzU : z.1 ∈ U) (hzV : z.2 ∈ V) :
    F z.1 = G z.2 := by
  apply n7_eq_at_closedGraph hz (hF.continuousAt (hU.mem_nhds hzU))
    (hG.continuousAt (hV.mem_nhds hzV))
  have hUV : U ×ˢ V ∈ 𝓝 z := (hU.prod hV).mem_nhds ⟨hzU, hzV⟩
  filter_upwards [nhdsWithin_le_nhds hUV, self_mem_nhdsWithin] with w hw hGraph
  obtain ⟨x, hx, rfl⟩ := hGraph
  exact he x hx hw.1 hw.2

end LocalCalderon.Global
