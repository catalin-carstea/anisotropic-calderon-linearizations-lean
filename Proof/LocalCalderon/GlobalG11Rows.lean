module

public import Proof.LocalCalderon.GlobalG11Blocks
import Mathlib
import Proof.LocalCalderon.GlobalPatchG5Patch
import Proof.LocalCalderon.GlobalG10
import Proof.LocalCalderon.GlobalG2
import Proof.LocalCalderon.GlobalPatchG5Patch

@[expose] public section
noncomputable section

namespace LocalCalderon.Global.G11
open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal Topology ContDiff Manifold
set_option linter.unusedSectionVars false

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- A kernel represents all sources when the output is restricted to the given block. -/
def RepresentsOn (g : Metric n M) (μ : Measure M) (A : Form n M) (q : M → ℂ)
    (K : Set M) (G : M × M → ℂ) : Prop :=
  ∀ (F : M → ℂ), MemLp F 2 μ → ∀ u Du, WeakDirichlet g μ A q u Du F →
    ∀ᵐ x ∂μ.restrict K, Integrable (fun y => G (x, y) * F y) μ ∧
      u x = ∫ y, G (x, y) * F y ∂μ

/-- Square integrability on separated rectangles with compact first projection in the
specified output block. The second projection may meet the boundary. -/
def SeparatedOn (μ : Measure M) (K : Set M) (G : M × M → ℂ) : Prop :=
  ∀ J ⊆ K, IsCompact J → ∀ T : Set M, IsCompact T → Disjoint J T →
    MemLp G 2 ((μ.restrict J).prod (μ.restrict T))

theorem exists_rows_on_block (hn : 2 ≤ n) {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : MemLp q ⊤ μ)
    (hinj : DirichletInjective g μ A q)
    (c d : CoordPatch n M) {K T : Set (E n)} (hK : IsCompact K) (hT : IsCompact T)
    (hKU : K ⊆ (d.U : Set (E n))) (hTU : T ⊆ (c.U : Set (E n)))
    (hdt : d.φ '' (d.U : Set (E n)) ⊆ c.φ '' T) :
    ∃ G : M × M → ℂ, AEStronglyMeasurable G ((μ.restrict (d.φ '' K)).prod μ) ∧
      RepresentsOn g μ A q (d.φ '' K) G ∧ SeparatedOn μ (d.φ '' K) G := by
  classical
  letI : IsFiniteMeasure μ := hμ.isFiniteMeasure
  letI : SecondCountableTopology (EuclideanHalfSpace n) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin n) // 0 ≤ x 0})
  letI : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace n) M
  let out := d.φ '' K
  let src := c.φ '' T
  have hout : IsCompact out := hK.image_of_continuousOn (d.smooth.continuousOn.mono hKU)
  have hsrc : IsCompact src := hT.image_of_continuousOn (c.smooth.continuousOn.mono hTU)
  have houtsrc : out ⊆ src := (image_mono hKU).trans hdt
  obtain ⟨G₀, hG₀m, hG₀c, _, hG₀⟩ := exists_near_measurable_block hn hμ hA hq hinj c hT hTU
  obtain ⟨G₁, hG₁m, hG₁⟩ := exists_far_block hn hμ hA hq hinj d hK hKU
    hsrc.measurableSet.compl (Set.disjoint_left.2 fun x hx hxd => hx (hdt hxd))
  let near : M × M → ℂ := fun p => G₀ (c.ψ p.1, c.ψ p.2)
  let G : M × M → ℂ := fun p => if p.2 ∈ src then near p else G₁ p
  let ν := (μ.restrict out).prod μ
  have near_ae : G =ᵐ[ν.restrict (univ ×ˢ src)] near :=
    ae_restrict_of_forall_mem (MeasurableSet.univ.prod hsrc.measurableSet)
      fun p hp => ite_eq_left hp.2
  have far_ae : G =ᵐ[ν.restrict (univ ×ˢ srcᶜ)] G₁ :=
    ae_restrict_of_forall_mem (MeasurableSet.univ.prod hsrc.measurableSet.compl)
      fun p hp => ite_eq_right hp.2
  have hNear : AEStronglyMeasurable G (ν.restrict (univ ×ˢ src)) := by
    change AEStronglyMeasurable G (((μ.restrict out).prod μ).restrict (univ ×ˢ src))
    rw [← Measure.prod_restrict, Measure.restrict_univ]
    have hψo : AEMeasurable c.ψ (μ.restrict out) :=
      (c.inv_smooth.continuousOn.mono ((houtsrc).trans (image_mono hTU))).aemeasurable hout.measurableSet
    have hψs : AEMeasurable c.ψ (μ.restrict src) :=
      (c.inv_smooth.continuousOn.mono (image_mono hTU)).aemeasurable hsrc.measurableSet
    have hm : AEMeasurable (fun p : M × M => (c.ψ p.1, c.ψ p.2)) ((μ.restrict out).prod (μ.restrict src)) :=
      hψo.comp_fst.prodMk hψs.comp_snd
    have ee : G =ᵐ[(μ.restrict out).prod (μ.restrict src)] near := by
      have ep : (μ.restrict out).prod (μ.restrict src) = ν.restrict (univ ×ˢ src) := by
        simpa only [Measure.restrict_univ] using (Measure.prod_restrict (μ := μ.restrict out) (ν := μ) univ src)
      exact ep.symm ▸ near_ae
    exact (hG₀m.comp_aemeasurable hm).aestronglyMeasurable.congr ee.symm
  have hFar : AEStronglyMeasurable G (ν.restrict (univ ×ˢ srcᶜ)) := by
    have he : ν.restrict (univ ×ˢ srcᶜ) = (μ.restrict out).prod (μ.restrict srcᶜ) := by
      exact (by
        simpa only [Measure.restrict_univ] using
          (Measure.prod_restrict (μ := μ.restrict out) (ν := μ) univ srcᶜ).symm)
    rw [← he] at hG₁m
    exact hG₁m.aestronglyMeasurable.congr far_ae.symm
  have hGm : AEStronglyMeasurable G ν := by
    have he : (univ ×ˢ src : Set (M × M)) ∪ (univ ×ˢ srcᶜ) = univ := by
      ext x
      simp [em (x.2 ∈ src)]
    rw [← Measure.restrict_univ (μ := ν), ← he, aestronglyMeasurable_union_iff]
    exact ⟨hNear, hFar⟩
  have hSeparated : SeparatedOn μ out G := by
    intro J hJout hJ B hB hJB
    have hm : MeasurableSet J := hJ.measurableSet
    let Pos := J ×ˢ (B ∩ src)
    let Neg := J ×ˢ (B ∩ srcᶜ)
    have hPos : IsCompact Pos := hJ.prod (hB.inter_right hsrc.isClosed)
    have hPosU : Pos ⊆ (c.φ '' (c.U : Set (E n))) ×ˢ (c.φ '' (c.U : Set (E n))) :=
      prod_mono (hJout.trans (houtsrc.trans (image_mono hTU))) (inter_subset_right.trans (image_mono hTU))
    have hψ : ContinuousOn (fun p : M × M => (c.ψ p.1, c.ψ p.2)) Pos :=
      (c.inv_smooth.continuousOn.comp continuous_fst.continuousOn (fun x hx => (hPosU hx).1)).prodMk
        (c.inv_smooth.continuousOn.comp continuous_snd.continuousOn (fun x hx => (hPosU hx).2))
    have hinv : ∀ x ∈ c.φ '' (c.U : Set (E n)), c.φ (c.ψ x) = x ∧ c.ψ x ∈ (c.U : Set (E n)) := by
      rintro x ⟨y, hy, rfl⟩
      rw [c.left_inv y hy]
      exact ⟨rfl, hy⟩
    have hnear : ContinuousOn near Pos := by
      refine hG₀c.comp hψ fun p hp => ?_
      obtain ⟨e1, h1⟩ := hinv p.1 (hPosU hp).1
      obtain ⟨e2, h2⟩ := hinv p.2 (hPosU hp).2
      refine ⟨⟨h1, h2⟩, fun eq => ?_⟩
      have he : p.1 = p.2 := e1.symm.trans ((congrArg c.φ (show c.ψ p.1 = c.ψ p.2 from eq)).trans e2)
      exact Set.disjoint_left.mp hJB hp.1 (he.symm ▸ hp.2.1)
    have hGC : ContinuousOn G Pos := hnear.congr
      fun p hp => by simp [G, show p.2 ∈ src from hp.2.2]
    have hpos : MemLp G 2 ((μ.prod μ).restrict Pos) := by
      obtain ⟨C, hC⟩ := (hPos.image_of_continuousOn hGC.norm).bddAbove
      exact (memLp_top_of_bound (hGC.aestronglyMeasurable hPos.measurableSet) C
        (ae_restrict_of_forall_mem hPos.measurableSet fun p hp => hC ⟨p, hp, rfl⟩)).mono_exponent le_top
    have hneg : MemLp G 2 ((μ.prod μ).restrict Neg) := by
      have hg := hG₁m.mono_measure (Measure.prod_mono (Measure.restrict_mono hJout le_rfl)
        (Measure.restrict_mono (inter_subset_right : B ∩ srcᶜ ⊆ srcᶜ) le_rfl))
      rw [Measure.prod_restrict] at hg
      exact hg.ae_eq (ae_restrict_of_forall_mem (hm.prod (hB.measurableSet.inter hsrc.measurableSet.compl))
        fun p hp => by simp [G, show p.2 ∉ src from hp.2.2])
    have he : J ×ˢ B = Pos ∪ Neg := by
      ext p
      by_cases h : p.2 ∈ src <;> simp [Pos, Neg, h]
    rw [Measure.prod_restrict, he]
    exact (hpos.add_measure hneg).mono_measure (Measure.restrict_union_le _ _)
  refine ⟨G, hGm, ?_, hSeparated⟩
  intro F hF u Du hu
  obtain ⟨_, hsolv, _⟩ := dirichlet_solvable (n := n) (M := M) hμ hA hq hinj
  obtain ⟨_, hLin⟩ := sol_main hμ hA hq hinj hsolv
  let F₀ := src.indicator F
  let F₁ := srcᶜ.indicator F
  have hF₀ : MemLp F₀ 2 μ := hF.indicator hsrc.measurableSet.nullMeasurableSet
  have hF₁ : MemLp F₁ 2 μ := hF.indicator hsrc.measurableSet.compl.nullMeasurableSet
  obtain ⟨u₀, Du₀, hu₀⟩ := hsolv F₀ hF₀
  obtain ⟨u₁, Du₁, hu₁⟩ := hsolv F₁ hF₁
  have hsum := hLin F₀ F₁ F hF₀ hF₁ hF 1 1
    (Eventually.of_forall fun x => by by_cases hx : x ∈ src <;> simp [F₀, F₁, hx])
    _ _ _ _ _ _ hu₀ hu₁ hu
  have h0 := ae_restrict_of_ae_restrict_of_subset houtsrc (hG₀ F hF u₀ Du₀ hu₀)
  have h1 := hG₁ F (hF.restrict _) u₁ Du₁ hu₁
  have h1I : ∀ᵐ x ∂μ.restrict out, Integrable (fun y => G₁ (x, y) * F y) (μ.restrict srcᶜ) := by
    have hi := (memLp_two_iff_integrable_sq_norm hG₁m.aestronglyMeasurable).1 hG₁m
    filter_upwards [hi.prod_right_ae, hG₁m.aestronglyMeasurable.prodMk_left] with x hIx hm
    exact ((memLp_two_iff_integrable_sq_norm hm).2 hIx).integrable_mul (hF.restrict _)
  filter_upwards [h0, h1, h1I, ae_restrict_of_ae hsum] with x hx₀ hx₁ hx₁I hx
  have e0 : (fun y => G₀ (c.ψ x, c.ψ y) * F y) =ᵐ[μ.restrict src] (fun y => G (x, y) * F y) :=
    ae_restrict_of_forall_mem hsrc.measurableSet fun y hy => by simp [G, near, hy]
  have e1 : (fun y => G₁ (x, y) * F y) =ᵐ[μ.restrict srcᶜ] (fun y => G (x, y) * F y) :=
    ae_restrict_of_forall_mem hsrc.measurableSet.compl fun y hy => by simp [G, show y ∉ src from hy]
  have hi : Integrable (fun y => G (x, y) * F y) μ := by
    rw [← integrableOn_univ, ← Set.union_compl_self src, integrableOn_union]
    exact ⟨hx₀.1.congr e0, hx₁I.congr e1⟩
  refine ⟨hi, ?_⟩
  rw [← integral_add_compl hsrc.measurableSet hi]
  have eq0 : u₀ x = ∫ y in src, G (x, y) * F y ∂μ :=
    hx₀.2.trans (integral_congr_ae e0)
  have eq1 : u₁ x = ∫ y in srcᶜ, G (x, y) * F y ∂μ :=
    hx₁.trans (integral_congr_ae e1)
  simpa only [one_mul, eq0, eq1] using hx

def smallerPatch (c : CoordPatch n M) (V : Opens (E n)) (hV : V ≤ c.U)
    (h0 : (0 : E n) ∈ V) : CoordPatch n M where
  U := V
  zero_mem := h0
  φ := c.φ
  ψ := c.ψ
  smooth := c.smooth.mono hV
  inv_smooth := c.inv_smooth.mono (image_mono hV)
  left_inv := fun y hy => c.left_inv y (hV hy)
  isOpen_image := by
    have eq : c.φ '' (V : Set (E n)) = c.φ '' (c.U : Set (E n)) ∩ c.ψ ⁻¹' (V : Set (E n)) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨⟨y, hV hy, rfl⟩, by change c.ψ (c.φ y) ∈ V; rwa [c.left_inv y (hV hy)]⟩
      · rintro ⟨⟨y, hy, rfl⟩, hx⟩
        exact ⟨y, by change c.ψ (c.φ y) ∈ V at hx; rwa [c.left_inv y hy] at hx, rfl⟩
    rw [eq]
    exact c.inv_smooth.continuousOn.isOpen_inter_preimage c.isOpen_image V.isOpen
  image_interior := (image_mono hV).trans c.image_interior

theorem exists_rows_neighborhood (hn : 2 ≤ n) {g : Metric n M} {μ : Measure M}
    (hμ : MetricVolume g μ) {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : MemLp q ⊤ μ)
    (hinj : DirichletInjective g μ A q) {x : M} (hx : x ∈ (𝓡∂ n).interior M) :
    ∃ K : Set M, IsCompact K ∧ K ∈ 𝓝 x ∧ K ⊆ (𝓡∂ n).interior M ∧
      ∃ G, AEStronglyMeasurable G ((μ.restrict K).prod μ) ∧ RepresentsOn g μ A q K G ∧ SeparatedOn μ K G := by
  obtain ⟨c, hc₀, _, _⟩ := GP.exists_patch hx isOpen_univ (mem_univ x)
  obtain ⟨r, hr, hrU⟩ := _root_.Metric.nhds_basis_closedBall.mem_iff.mp
    (c.U.isOpen.mem_nhds c.zero_mem)
  let V : Opens (E n) := ⟨_root_.Metric.ball 0 r, _root_.Metric.isOpen_ball⟩
  let d := smallerPatch c V (_root_.Metric.ball_subset_closedBall.trans hrU) (_root_.Metric.mem_ball_self hr)
  let K := _root_.Metric.closedBall (0 : E n) (r / 2)
  let T := _root_.Metric.closedBall (0 : E n) r
  have hKV : K ⊆ (V : Set (E n)) := _root_.Metric.closedBall_subset_ball (by linarith)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hT : IsCompact T := isCompact_closedBall _ _
  have hKφ : d.φ '' K ∈ 𝓝 x := by
    let W : Opens (E n) := ⟨_root_.Metric.ball 0 (r / 2), _root_.Metric.isOpen_ball⟩
    let d' := smallerPatch d W (_root_.Metric.ball_subset_closedBall.trans hKV)
      (_root_.Metric.mem_ball_self (by linarith))
    have hh : x ∈ d'.φ '' (d'.U : Set (E n)) := ⟨0, d'.zero_mem, hc₀⟩
    exact Filter.mem_of_superset (d'.isOpen_image.mem_nhds hh) (image_mono _root_.Metric.ball_subset_closedBall)
  refine ⟨d.φ '' K, hK.image_of_continuousOn (d.smooth.continuousOn.mono hKV), hKφ,
    (image_mono hKV).trans d.image_interior, ?_⟩
  exact exists_rows_on_block hn hμ hA hq hinj c d hK hT hKV hrU
    (image_mono _root_.Metric.ball_subset_closedBall)

end LocalCalderon.Global.G11
