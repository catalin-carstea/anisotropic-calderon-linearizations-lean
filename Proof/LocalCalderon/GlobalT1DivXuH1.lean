module

public import Proof.LocalCalderon.GlobalT1DivXuTrace
public import Proof.LocalCalderon.GlobalT1DivTools
public import Proof.LocalCalderon.H10Smooth
import Mathlib
import TauCeti.Analysis.Sobolev.Leibniz

/-! # T1, pieces B2 and B3 over a preferred chart: `Xu ∈ H¹₀` in the chart.

`xu_h1Zero_chart`: for a smooth real `u` whose boundary trace is supported in the patch `Γ`, and
chart data of a tangent field `X` as in `WeakGaugeBy`, the chart expression
`∑ₐ ∂ₐ(u∘e.symm) Vᵃ` of `X u` is `L²_loc`, has the weak derivatives `dxu`, and has zero normal
trace (the three clauses of `H1Zero` at the chart `p`, for the complexification). -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon.T1Div
open Set MeasureTheory Filter
open scoped ContDiff Manifold Topology ENNReal

section Lift

variable {n : ℕ} [NeZero n]

theorem localL2_ofReal {T : Set (E n)} {f : E n → ℝ} (h : LocalL2 T f) :
    LocalL2 T (fun y => ((f y : ℝ) : ℂ)) := fun K hK hKc => (h K hK hKc).ofReal

theorem weakPartial_ofReal {T : Set (E n)} {i : Fin n} {f g : E n → ℝ} (h : WeakPartial T i f g) :
    WeakPartial T i (fun y => ((f y : ℝ) : ℂ)) (fun y => ((g y : ℝ) : ℂ)) :=
  ⟨localL2_ofReal h.1, h.2.clm_comp Complex.ofRealCLM⟩

theorem byParts_ofReal {T : Set (E n)} {i : Fin n} {f g : E n → ℝ} (h : ByParts T i f g) :
    ByParts T i (fun y => ((f y : ℝ) : ℂ)) (fun y => ((g y : ℝ) : ℂ)) := by
  intro φ hφ hc hs
  have e1 : ∀ (h : E n → ℝ) (y : E n), partialD i φ y • ((h y : ℝ) : ℂ) =
      ((partialD i φ y • h y : ℝ) : ℂ) := fun h y => by simp [Complex.real_smul]
  have e2 : ∀ (h : E n → ℝ) (y : E n), φ y • ((h y : ℝ) : ℂ) = ((φ y • h y : ℝ) : ℂ) :=
    fun h y => by simp [Complex.real_smul]
  simp only [e1, e2]
  rw [integral_complex_ofReal, integral_complex_ofReal, h φ hφ hc hs]
  simp

end Lift

section Geometry

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]

local notation "J" => 𝓡∂ (m + 1)

theorem relOpen_target (p : M) : RelOpen (extChartAt J p).target :=
  extChartAt_target_eq_inter (m := m) (M := M) p

theorem mem_interior_iff_pos {T : Set (E (m + 1))} (hT : RelOpen T) {y : E (m + 1)} :
    y ∈ interior T ↔ y ∈ T ∧ 0 < y 0 := by
  obtain ⟨O, hO, rfl⟩ := hT
  rw [interior_inter_range hO]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, mem_range_iff.mpr (le_of_lt h2)⟩, h2⟩
  · rintro ⟨⟨h1, _⟩, h2⟩
    exact ⟨h1, h2⟩

theorem relOpen_inter_preimage {T : Set (E (m + 1))} (hT : RelOpen T) {f : E (m + 1) → M}
    (hf : ContinuousOn f T) {W : Set M} (hW : IsOpen W) {X : Set (E (m + 1))} (hX : IsOpen X) :
    RelOpen (T ∩ (f ⁻¹' W ∪ X)) := by
  obtain ⟨O, hO, rfl⟩ := hT
  obtain ⟨u, hu, hue⟩ := continuousOn_iff'.1 hf W hW
  refine ⟨O ∩ (u ∪ X), hO.inter (hu.union hX), ?_⟩
  ext y
  constructor
  · rintro ⟨⟨h1, h2⟩, h3 | h3⟩
    · have : y ∈ u ∩ (O ∩ range J) := by rw [← hue]; exact ⟨h3, h1, h2⟩
      exact ⟨⟨h1, Or.inl this.1⟩, h2⟩
    · exact ⟨⟨h1, Or.inr h3⟩, h2⟩
  · rintro ⟨⟨h1, h3 | h3⟩, h2⟩
    · have : y ∈ f ⁻¹' W ∩ (O ∩ range J) := by rw [hue]; exact ⟨h3, h1, h2⟩
      exact ⟨⟨h1, h2⟩, Or.inl this.1⟩
    · exact ⟨⟨h1, h2⟩, Or.inr h3⟩

/-- Tangential derivatives of `u ∘ e.symm` vanish at face points whose boundary point is outside
the support of the trace of `u`. -/
theorem fderivWithin_zero_of_notMem_tsupport (p : M) {u : M → ℝ}
    (hu : ContMDiff J 𝓘(ℝ, ℝ) ∞ u) {y : E (m + 1)} (hy : y ∈ (extChartAt J p).target)
    (hy0 : y 0 = 0)
    (hnot : (⟨(extChartAt J p).symm y, symm_mem_boundary p hy hy0⟩ : (J).boundary M) ∉
      tsupport (fun x : (J).boundary M => u x)) {a : Fin (m + 1)} (ha : a ≠ 0) :
    fderivWithin ℝ (u ∘ (extChartAt J p).symm) (range J) y (axis a) = 0 := by
  set e := extChartAt J p with he
  have hT := relOpen_target (m := m) (M := M) p
  have hû := contDiffOn_real_comp_symm hu p
  obtain ⟨W0, hW0, hW0e⟩ := isOpen_induced_iff.1 (isClosed_tsupport (fun x : (J).boundary M => u x)).isOpen_compl
  have hxW : e.symm y ∈ W0 := by
    have : (⟨e.symm y, symm_mem_boundary p hy hy0⟩ : (J).boundary M) ∈ (Subtype.val ⁻¹' W0 : Set _) := by
      rw [hW0e]; exact hnot
    exact this
  have hax0 : ∀ t : ℝ, (y + t • (axis a : E (m + 1))) 0 = 0 := fun t => by
    simp [hy0, axis, Pi.single_apply, Ne.symm ha]
  have hline : Continuous (fun t : ℝ => y + t • (axis a : E (m + 1))) :=
    continuous_const.add (continuous_id.smul continuous_const)
  obtain ⟨O, hO, hOT⟩ := id hT
  have hyO : y ∈ O := by have := hy; rw [hOT] at this; exact this.1
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), y + t • (axis a : E (m + 1)) ∈ e.target := by
    have : ∀ᶠ t in 𝓝 (0 : ℝ), y + t • (axis a : E (m + 1)) ∈ O :=
      hline.continuousAt.preimage_mem_nhds (by simpa using hO.mem_nhds hyO)
    filter_upwards [this] with t ht
    rw [hOT]; exact ⟨ht, mem_range_iff.mpr (by rw [hax0 t])⟩
  have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), e.symm (y + t • (axis a : E (m + 1))) ∈ W0 := by
    have hc : ContinuousWithinAt e.symm e.target y :=
      (continuousOn_extChartAt_symm (I := J) p).continuousWithinAt hy
    have hn : e.symm ⁻¹' W0 ∈ 𝓝[e.target] y := hc.preimage_mem_nhdsWithin (hW0.mem_nhds hxW)
    have ht : Filter.Tendsto (fun t : ℝ => y + t • (axis a : E (m + 1))) (𝓝 0) (𝓝[e.target] y) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, h1⟩
      have := hline.tendsto 0
      simpa using this
    exact ht.eventually hn
  have h3 : ∀ᶠ t in 𝓝 (0 : ℝ), (u ∘ e.symm) (y + t • (axis a : E (m + 1))) = 0 := by
    filter_upwards [h1, h2] with t ht1 ht2
    have hb := symm_mem_boundary p ht1 (hax0 t)
    have : (⟨e.symm (y + t • (axis a : E (m + 1))), hb⟩ : (J).boundary M) ∉
        tsupport (fun x : (J).boundary M => u x) := by
      have h' : (⟨e.symm (y + t • (axis a : E (m + 1))), hb⟩ : (J).boundary M) ∈
          (Subtype.val ⁻¹' W0 : Set _) := ht2
      rw [hW0e] at h'; exact h'
    exact image_eq_zero_of_notMem_tsupport (f := fun x : (J).boundary M => u x) this
  have hd := (differentiableWithinAt_range hT hû hy).hasFDerivWithinAt
  have hl := hasDerivAt_line y (axis a : E (m + 1))
  have hmaps : MapsTo (fun t : ℝ => y + t • (axis a : E (m + 1))) univ (range J) :=
    fun t _ => mem_range_iff.mpr (by rw [hax0 t])
  have hd' : HasFDerivWithinAt (u ∘ e.symm) (fderivWithin ℝ (u ∘ e.symm) (range J) y)
      (range J) ((fun t : ℝ => y + t • (axis a : E (m + 1))) 0) := by
    simpa only [zero_smul, add_zero] using hd
  have hcomp := hd'.comp_hasDerivWithinAt (0 : ℝ) hl.hasDerivWithinAt hmaps
  have hz : HasDerivAt (fun t : ℝ => (u ∘ e.symm) (y + t • (axis a : E (m + 1)))) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h3
  exact (hcomp.hasDerivAt Filter.univ_mem).unique hz

/-- The two relatively open pieces of the chart target used for the zero trace of `Xu`. -/
theorem exists_pieces [T2Space M] (p : M) {Γ : Set M} (hΓ : Patch (m + 1) Γ) {u : M → ℝ}
    (hu : ContMDiff J 𝓘(ℝ, ℝ) ∞ u) (hus : Supported (n := m + 1) Γ u) :
    ∃ R₁ R₂ : Set (E (m + 1)), RelOpen R₁ ∧ RelOpen R₂ ∧
      R₁ = interior (extChartAt J p).target ∪
        ((extChartAt J p).target ∩ (extChartAt J p).symm ⁻¹' Γ) ∧
      R₂ ⊆ (extChartAt J p).target ∧
      (extChartAt J p).target ⊆ R₁ ∪ R₂ ∧
      ∀ y ∈ R₂, y 0 = 0 → ∀ a : Fin (m + 1), a ≠ 0 →
        fderivWithin ℝ (u ∘ (extChartAt J p).symm) (range J) y (axis a) = 0 := by
  set e := extChartAt J p with he
  have hT := relOpen_target (m := m) (M := M) p
  have hc : ContinuousOn e.symm e.target := continuousOn_extChartAt_symm (I := J) p
  obtain ⟨W, hW, hWΓ⟩ := isOpen_induced_iff.1 hΓ.2.2
  have hbd : IsClosed {a : M | a ∈ (J).boundary M} := (J).isClosed_boundary (n := ∞) (by simp)
  set S0 := tsupport (fun x : (J).boundary M => u x) with hS0
  have hK0 : IsClosed ((Subtype.val : (J).boundary M → M) '' S0) :=
    (Topology.IsClosedEmbedding.subtypeVal hbd).isClosedMap _ (isClosed_tsupport _)
  refine ⟨e.target ∩ (e.symm ⁻¹' W ∪ {y | 0 < y 0}),
    e.target ∩ (e.symm ⁻¹' ((Subtype.val : (J).boundary M → M) '' S0)ᶜ ∪ ∅),
    relOpen_inter_preimage hT hc hW isOpen_pos,
    relOpen_inter_preimage hT hc hK0.isOpen_compl isOpen_empty, ?_, inter_subset_left, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨hyT, hyW | hy0⟩
      · by_cases hpos : 0 < y 0
        · exact Or.inl ((mem_interior_iff_pos hT).2 ⟨hyT, hpos⟩)
        · have hy0 : y 0 = 0 := le_antisymm (not_lt.1 hpos) (mem_range_iff.1 (hT.subset_range hyT))
          have hb := symm_mem_boundary p hyT hy0
          have : (⟨e.symm y, hb⟩ : (J).boundary M) ∈ (Subtype.val ⁻¹' W : Set _) := hyW
          rw [hWΓ] at this
          exact Or.inr ⟨hyT, this⟩
      · exact Or.inl ((mem_interior_iff_pos hT).2 ⟨hyT, hy0⟩)
    · rintro (hy | ⟨hyT, hyΓ⟩)
      · have := (mem_interior_iff_pos hT).1 hy
        exact ⟨this.1, Or.inr this.2⟩
      · by_cases hpos : 0 < y 0
        · exact ⟨hyT, Or.inr hpos⟩
        · have hy0 : y 0 = 0 := le_antisymm (not_lt.1 hpos) (mem_range_iff.1 (hT.subset_range hyT))
          have hb := symm_mem_boundary p hyT hy0
          have : (⟨e.symm y, hb⟩ : (J).boundary M) ∈ (Subtype.val ⁻¹' Γ : Set _) := hyΓ
          rw [← hWΓ] at this
          exact ⟨hyT, Or.inl this⟩
  · intro y hyT
    by_cases hpos : 0 < y 0
    · exact Or.inl ⟨hyT, Or.inr hpos⟩
    · have hy0 : y 0 = 0 := le_antisymm (not_lt.1 hpos) (mem_range_iff.1 (hT.subset_range hyT))
      have hb := symm_mem_boundary p hyT hy0
      by_cases hΓy : e.symm y ∈ Γ
      · have : (⟨e.symm y, hb⟩ : (J).boundary M) ∈ (Subtype.val ⁻¹' Γ : Set _) := hΓy
        rw [← hWΓ] at this
        exact Or.inl ⟨hyT, Or.inl this⟩
      · refine Or.inr ⟨hyT, Or.inl ?_⟩
        rintro ⟨s, hs, hsx⟩
        exact hΓy (hsx ▸ hus hs)
  · rintro y ⟨hyT, hy | hy⟩ hy0 a ha
    · refine fderivWithin_zero_of_notMem_tsupport p hu hyT hy0 ?_ ha
      intro hmem
      exact hy ⟨_, hmem, rfl⟩
    · exact absurd hy (notMem_empty y)

/-- The chart expression of `X u` is `∑ₐ ∂ₐ(u∘e.symm) Vᵃ`. -/
theorem xu_eq_dr (p : M) {y : E (m + 1)} (hy : y ∈ (extChartAt J p).target) (u : M → ℝ)
    (X : ∀ x : M, TangentSpace J x) :
    xu (u ∘ (extChartAt J p).symm) (components X p) y =
      dr m u ((extChartAt J p).symm y) (X ((extChartAt J p).symm y)) :=
  sum_partial_mul_comp p hy u X

/-- **B2 + B3 over a preferred chart.** The chart expression `xu` of `X u`, complexified, satisfies
the three clauses of `H1Zero` at the chart `p`, with chart derivatives `dxu`. -/
theorem xu_h1Zero_chart [T2Space M] (p : M) {Γ : Set M} (hΓ : Patch (m + 1) Γ) {u : M → ℝ}
    (hu : ContMDiff J 𝓘(ℝ, ℝ) ∞ u) (hus : Supported (n := m + 1) Γ u)
    {X : ∀ x : M, TangentSpace J x} {D : Fin (m + 1) → Fin (m + 1) → E (m + 1) → ℝ}
    (hV : ∀ a, LocalL2 (extChartAt J p).target (components X p a))
    (hW : ∀ i a, WeakPartial (extChartAt J p).target i (components X p a) (D i a))
    (hB0 : ByParts (extChartAt J p).target 0 (components X p 0) (D 0 0))
    (hBΓ : ∀ a, ByParts (interior (extChartAt J p).target ∪
        ((extChartAt J p).target ∩ (extChartAt J p).symm ⁻¹' Γ)) 0 (components X p a) (D 0 a)) :
    LocalL2 (extChartAt J p).target
        (fun y => ((xu (u ∘ (extChartAt J p).symm) (components X p) y : ℝ) : ℂ)) ∧
      (∀ i, WeakPartial (extChartAt J p).target i
        (fun y => ((xu (u ∘ (extChartAt J p).symm) (components X p) y : ℝ) : ℂ))
        (fun y => ((dxu (u ∘ (extChartAt J p).symm) (components X p) D i y : ℝ) : ℂ))) ∧
      ByParts (extChartAt J p).target 0
        (fun y => ((xu (u ∘ (extChartAt J p).symm) (components X p) y : ℝ) : ℂ))
        (fun y => ((dxu (u ∘ (extChartAt J p).symm) (components X p) D 0 y : ℝ) : ℂ)) := by
  have hT := relOpen_target (m := m) (M := M) p
  have hû := contDiffOn_real_comp_symm hu p
  obtain ⟨R₁, R₂, h₁, h₂, hR₁, hs₂, hcov, hvan⟩ := exists_pieces p hΓ hu hus
  have hs₁ : R₁ ⊆ (extChartAt J p).target := by
    rw [hR₁]; exact union_subset interior_subset inter_subset_left
  obtain ⟨hL, hWd⟩ := xu_weakPartial hT hû hV hW
  refine ⟨localL2_ofReal hL, fun i => weakPartial_ofReal (hWd i), byParts_ofReal ?_⟩
  refine xu_byParts_zero hT h₁ h₂ hs₁ hs₂ hcov hû hV hW hB0 (fun a => ?_) hvan
  rw [hR₁]; exact hBΓ a

end Geometry

end LocalCalderon.T1Div
