module

public import Proof.LocalCalderon.GlobalG11Readout
import Proof.LocalCalderon.GlobalG10

@[expose] public section
noncomputable section

namespace LocalCalderon.Global.G11
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal
set_option linter.unusedSectionVars false

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- Pull back a source restricted to a compact patch block. The Jacobian makes this the
Euclidean source of the density-weighted equation. -/
def patchSource (g : Metric n M) (c : CoordPatch n M) (K : Set (E n)) (F : M → ℂ) : E n → ℂ :=
  K.indicator (fun y => (Thm21.Jg (pullMetric g c.φ) y : ℂ) * F (c.φ y))

theorem patchSource_memLp {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    (c : CoordPatch n M) {K : Set (E n)} (hK : IsCompact K) (hKU : K ⊆ (c.U : Set (E n)))
    {F : M → ℂ} (hF : MemLp F 2 μ) :
    MemLp (patchSource g c K F) 2 volume ∧ HasCompactSupport (patchSource g c K F) ∧
      tsupport (patchSource g c K F) ⊆ (c.U : Set (E n)) := by
  let ρ := (GP.patchMeasure g c).restrict K
  have he : ρ.map c.φ = μ.restrict (c.φ '' K) := patchMeasure_restrict_map hμ c hK hKU
  have hφ : AEMeasurable c.φ ρ := (GP.aemeasurable_phi g c).mono_measure Measure.restrict_le_self
  have hF' : MemLp F 2 (ρ.map c.φ) := by rw [he]; exact hF.restrict _
  obtain ⟨a, ha, hle⟩ := restrict_le_smul_patchMeasure g c hK hKU
  have hfc := ((hF'.comp_of_map hφ).smul_measure ha).mono_measure hle
  have hJ : ContinuousOn (fun y => (Thm21.Jg (pullMetric g c.φ) y : ℂ)) K :=
    Complex.continuous_ofReal.comp_continuousOn ((GP.jg_continuousOn g c).mono hKU)
  obtain ⟨B, hB⟩ := (hK.image_of_continuousOn hJ.norm).bddAbove
  have hJp : MemLp (fun y => (Thm21.Jg (pullMetric g c.φ) y : ℂ)) ⊤ (volume.restrict K) :=
    memLp_top_of_bound (hJ.aestronglyMeasurable hK.measurableSet) B
      (ae_restrict_of_forall_mem hK.measurableSet fun y hy => hB ⟨y, hy, rfl⟩)
  have hprod : MemLp (fun y => (Thm21.Jg (pullMetric g c.φ) y : ℂ) * F (c.φ y))
      2 (volume.restrict K) := hJp.mul hfc
  exact ⟨(memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).2 hprod,
    HasCompactSupport.intro hK fun y hy => indicator_of_notMem hy _,
    (closure_minimal support_indicator_subset hK.isClosed).trans hKU⟩

theorem Fsrc_patchSource (g : Metric n M) (c : CoordPatch n M)
    {K : Set (E n)} (hKU : K ⊆ (c.U : Set (E n))) (F : M → ℂ) :
    Fsrc g c (patchSource g c K F) = (c.φ '' K).indicator F := by
  funext x
  by_cases hxU : x ∈ c.φ '' (c.U : Set (E n))
  · obtain ⟨y, hy, rfl⟩ := hxU
    rw [Fsrc_apply g c _ hy]
    have hxK : c.φ y ∈ c.φ '' K ↔ y ∈ K := by
      constructor
      · rintro ⟨z, hz, he⟩
        have eq : y = z := by rw [← c.left_inv y hy, ← c.left_inv z (hKU hz), he]
        simpa [eq] using hz
      · exact fun h => mem_image_of_mem _ h
    by_cases hyK : y ∈ K
    · rw [patchSource, indicator_of_mem hyK, indicator_of_mem (hxK.mpr hyK)]
      exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (GP.jg_pos g c hy).ne')
    · simp [patchSource, hyK, mt hxK.mp hyK]
  · rw [Fsrc_of_notMem g c _ hxU, indicator_of_notMem (fun h => hxU (image_mono hKU h))]

theorem patchKernel_block_apply {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    (c : CoordPatch n M) {K : Set (E n)} (hK : IsCompact K) (hKU : K ⊆ (c.U : Set (E n)))
    (G : Thm21.P n → ℂ) (F : M → ℂ) (x : E n) :
    Thm21.kernelOp (c.U : Set (E n)) G (patchSource g c K F) x =
      ∫ y in c.φ '' K, G (x, c.ψ y) * F y ∂μ := by
  let H : M × M → ℂ := fun p => G (x, c.ψ p.2)
  have hEq : ∀ y ∈ (c.U : Set (E n)), patchKernel c H (x, y) = G (x, y) :=
    fun y hy => by simp [patchKernel, H, c.left_inv y hy]
  have eq : Thm21.kernelOp (c.U : Set (E n)) G (patchSource g c K F) x =
      Thm21.kernelOp (c.U : Set (E n)) (patchKernel c H) (patchSource g c K F) x :=
    setIntegral_congr_fun c.U.isOpen.measurableSet fun y hy => by rw [hEq y hy]
  rw [eq, patchKernel_kernelOp g hμ, Fsrc_patchSource g c hKU]
  have hm : MeasurableSet (c.φ '' K) :=
    (hK.image_of_continuousOn (c.smooth.continuousOn.mono hKU)).measurableSet
  rw [← integral_indicator hm]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  by_cases hy : y ∈ c.φ '' K <;> simp [H, hy]


theorem exists_near_block {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : MemLp q ⊤ μ) (hn : 2 ≤ n)
    (hinj : DirichletInjective g μ A q) (c : CoordPatch n M) :
    ∃ G : Thm21.P n → ℂ, Thm21.GreenKernel (patchOp c g A q) c.U G ∧
      ∀ (K : Set (E n)), IsCompact K → K ⊆ (c.U : Set (E n)) →
      ∀ (F : M → ℂ), MemLp F 2 μ → ∀ u Du,
      WeakDirichlet g μ A q u Du ((c.φ '' K).indicator F) →
      ∀ᵐ x ∂μ.restrict (c.φ '' (c.U : Set (E n))),
        u x = ∫ y in c.φ '' K, G (c.ψ x, c.ψ y) * F y ∂μ := by
  obtain ⟨_, hsolv, _⟩ := dirichlet_solvable (n := n) (M := M) hμ hA hq hinj
  obtain ⟨G, hG, hRep⟩ := patch_green_exists_current hn hμ hA hq hinj hsolv c
  refine ⟨G, hG, fun K hK hKU F hF u Du hu => ?_⟩
  obtain ⟨hf, hc, hfs⟩ := patchSource_memLp hμ c hK hKU hF
  rw [← Fsrc_patchSource g c hKU] at hu
  have he := hRep _ hf hc hfs u Du hu
  refine (ae_patch n M hμ c _).2 ?_
  filter_upwards [he, ae_restrict_mem c.U.isOpen.measurableSet] with x hx hxU
  simpa only [c.left_inv x hxU, patchKernel_block_apply hμ c hK hKU] using hx.symm

end LocalCalderon.Global.G11
