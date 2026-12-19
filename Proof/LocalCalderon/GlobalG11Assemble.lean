module

public import Proof.LocalCalderon.GlobalG11Readout
import Proof.LocalCalderon.GlobalG11Inverse
import Proof.LocalCalderon.GlobalG10
import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Adjoint

@[expose] public section
noncomputable section

namespace LocalCalderon.Global.G11
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal NNReal InnerProductSpace
set_option linter.unusedSectionVars false

/-- A scalar kernel with bounded absolute row and column integrals. -/
structure SchurKernel {X : Type*} [MeasurableSpace X] (μ : Measure X) (G : X × X → ℂ) : Prop where
  measurable : AEStronglyMeasurable G (μ.prod μ)
  row : ∃ a : ℝ≥0, ∀ᵐ x ∂μ, ∫⁻ y, ‖G (x, y)‖ₑ ∂μ ≤ a
  column : ∃ b : ℝ≥0, ∀ᵐ y ∂μ, ∫⁻ x, ‖G (x, y)‖ₑ ∂μ ≤ b

theorem SchurKernel.transpose {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {G : X × X → ℂ} (h : SchurKernel μ G) : SchurKernel μ (G ∘ Prod.swap) :=
  ⟨h.measurable.prod_swap, h.column, h.row⟩

theorem SchurKernel.integrable_mul_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SFinite μ] {G : X × X → ℂ} (h : SchurKernel μ G)
    {F H : X → ℂ} (hF : MemLp F 2 μ) (hH : MemLp H 2 μ) :
    Integrable (fun p : X × X => G p * F p.2 * H p.1) (μ.prod μ) := by
  let K : X → X → ℂ →L[ℂ] ℂ := fun x y => G (x, y) • ContinuousLinearMap.id ℂ ℂ
  have hK : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ) :=
    ((continuous_id.smul continuous_const).comp_aestronglyMeasurable h.measurable)
  have hnorm : ∀ x y, ‖K x y‖ₑ = ‖G (x, y)‖ₑ := by
    intros
    simp [K, eNorm_eq_nnNorm, nnNorm_smul, ContinuousLinearMap.nnNorm_id]
  obtain ⟨a, ha⟩ := h.row
  obtain ⟨b, hb⟩ := h.column
  have hI := TauCeti.integrable_inner_apply_kernel hK
    (by simpa only [hnorm] using ha) (by simpa only [hnorm] using hb) hF hH.star
  have hf : (fun p : X × X => G p * F p.2 * H p.1) =
      (fun p : X × X => star (inner ℂ (K p.1 p.2 (F p.2)) (star (H p.1)))) := by
    funext p
    simp [K, RCLike.inner_apply, mul_comm, mul_left_comm]
  rw [hf]
  exact hI.mono (continuous_star.comp_aestronglyMeasurable hI.aestronglyMeasurable)
    (Eventually.of_forall fun p => by simp)

theorem SchurKernel.memLp_apply {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SFinite μ] {G : X × X → ℂ} (h : SchurKernel μ G)
    {F : X → ℂ} (hF : MemLp F 2 μ) :
    MemLp (fun x => ∫ y, G (x, y) * F y ∂μ) 2 μ := by
  let K : X → X → ℂ →L[ℂ] ℂ := fun x y => G (x, y) • ContinuousLinearMap.id ℂ ℂ
  have hK : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ) :=
    ((continuous_id.smul continuous_const).comp_aestronglyMeasurable h.measurable)
  have hnorm : ∀ x y, ‖K x y‖ₑ = ‖G (x, y)‖ₑ := by
    intros
    simp [K, eNorm_eq_nnNorm, nnNorm_smul, ContinuousLinearMap.nnNorm_id]
  obtain ⟨a, ha⟩ := h.row
  obtain ⟨b, hb⟩ := h.column
  exact TauCeti.memLp_integral_apply hK hF one_le_two
    (by simpa only [hnorm] using ha) (by simpa only [hnorm] using hb)

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

theorem transpose_of_forward_schur {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : MemLp q ⊤ μ)
    (hinj : DirichletInjective g μ A q) {G : M × M → ℂ} (hG : SchurKernel μ G)
    (hfwd : ∀ F : M → ℂ, MemLp F 2 μ → ∀ u Du, WeakDirichlet g μ A q u Du F →
      u =ᵐ[μ] fun x => ∫ y, G (x, y) * F y ∂μ)
    {H v : M → ℂ} {Dv : Form n M} (hH : MemLp H 2 μ) (hv : WeakDirichlet g μ (-A) q v Dv H) :
    v =ᵐ[μ] fun y => ∫ x, G (x, y) * H x ∂μ := by
  letI : IsFiniteMeasure μ := hμ.isFiniteMeasure
  let w : M → ℂ := fun y => ∫ x, G (x, y) * H x ∂μ
  have hw : MemLp w 2 μ := hG.transpose.memLp_apply hH
  obtain ⟨_, hsolv, _⟩ := dirichlet_solvable (n := n) (M := M) hμ hA hq hinj
  have pair : ∀ F : M → ℂ, MemLp F 2 μ → ∫ y, F y * v y ∂μ = ∫ y, F y * w y ∂μ := by
    intro F hF
    obtain ⟨u, Du, hu⟩ := hsolv F hF
    rw [dirichlet_pair hμ hA hq hF hH hu hv]
    have hI := hG.integrable_mul_mul hF hH
    have hS := integral_integral_swap (f := fun x y => G (x, y) * F y * H x) hI
    calc
      ∫ x, H x * u x ∂μ = ∫ x, H x * (∫ y, G (x, y) * F y ∂μ) ∂μ :=
        integral_congr_ae ((hfwd F hF u Du hu).mono fun x hx => congrArg (H x * ·) hx)
      _ = ∫ x, ∫ y, G (x, y) * F y * H x ∂μ ∂μ := by
        apply integral_congr_ae
        refine Eventually.of_forall fun x => ?_
        change H x * (∫ y, G (x, y) * F y ∂μ) = _
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun y => by ring)
      _ = ∫ y, ∫ x, G (x, y) * F y * H x ∂μ ∂μ := hS
      _ = ∫ y, F y * w y ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [w]
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  let F := fun y => star (v y - w y)
  have hv2 := h1Zero_memLp hμ hv.1
  have hF : MemLp F 2 μ := (hv2.sub hw).star
  have h1 := pair F hF
  have hi1 : Integrable (fun y => F y * v y) μ := hF.integrable_mul hv2
  have hi2 : Integrable (fun y => F y * w y) μ := hF.integrable_mul hw
  have h0 : ∫ y, F y * (v y - w y) ∂μ = 0 := by
    simp_rw [mul_sub]
    rw [integral_sub hi1 hi2, h1, sub_self]
  have he : ∫ y, ‖v y - w y‖ ^ 2 ∂μ = 0 := by
    have hreal : RCLike.re (∫ y, F y * (v y - w y) ∂μ) = RCLike.re (0 : ℂ) := congrArg Complex.re h0
    rw [← integral_re] at hreal
    · have heq : ∀ y, RCLike.re (F y * (v y - w y)) = ‖v y - w y‖ ^ 2 := by
        intro y
        change ((starRingEnd ℂ) (v y - w y) * (v y - w y)).re = _
        rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      simpa only [heq, RCLike.zero_re] using hreal
    · exact (hi1.sub hi2).congr (Eventually.of_forall fun y => (mul_sub _ _ _).symm)
  have hn : 0 ≤ᵐ[μ] fun y => ‖v y - w y‖ ^ 2 := Eventually.of_forall fun y => sq_nonneg _
  have hI := (memLp_two_iff_integrable_sq_norm (hv2.sub hw).aestronglyMeasurable).1 (hv2.sub hw)
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hI).1 he
  filter_upwards [hz] with y hy
  exact sub_eq_zero.mp (norm_eq_zero.mp (by change ‖v y - w y‖ ^ 2 = 0 at hy; nlinarith))

theorem isGreen_of_forward_schur {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : MemLp q ⊤ μ) (hn : 2 ≤ n)
    (hinj : DirichletInjective g μ A q) {G : M × M → ℂ} (hG : SchurKernel μ G)
    (hfwd : ∀ F : M → ℂ, MemLp F 2 μ → ∀ u Du, WeakDirichlet g μ A q u Du F →
      u =ᵐ[μ] fun x => ∫ y, G (x, y) * F y ∂μ)
    (hsep : ∀ K T : Set M, IsCompact K → IsCompact T → Disjoint K T →
      MemLp G 2 ((μ.restrict K).prod (μ.restrict T))) : IsGreen g μ A q G :=
  ⟨hfwd, fun _ hH _ _ hv => transpose_of_forward_schur hμ hA hq hinj hG hfwd hH hv,
    hsep, patchKernel_of_forward hμ hA hq hn hinj hfwd (fun K _ hK T => hsep K T hK)⟩

end LocalCalderon.Global.G11
