module

public import Proof.LocalCalderon.GlobalT5
public import Proof.LocalCalderon.DirichletMain
import Proof.LocalCalderon.GlobalT1SplitAux
import Proof.LocalCalderon.WeakGreenLp
import Proof.LocalCalderon.GlobalCapTensorMain
import Proof.LocalCalderon.GlobalT9FieldCoordinates
import Proof.LocalCalderon.GlobalT1DivXuH1
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Global
open Set MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
open FinAtlas

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
local notation "J" => 𝓡∂ (m + 1)

omit [CompactSpace M] [ConnectedSpace M] in
theorem greenPair_laplace_real (g : Metric (m + 1) M) (μ : Measure M)
    (w : M → ℂ) (Dw : Form (m + 1) M) {v : M → ℝ}
    (hv : ContMDiff J 𝓘(ℝ, ℝ) ∞ v) :
    greenPair g μ (0 : Form (m + 1) M) (0 : M → ℂ) w Dw (fun x => (v x : ℂ)) =
      ∫ x, dPair g Dw v x ∂μ := by
  unfold greenPair dPair
  simp [T1.mfderiv_ofReal hv]

/-- Laplace solvability for continuous linear functionals on the full Dirichlet
energy space, using the existing bilinear Fredholm theorem. -/
theorem laplace_solve_jet_functional (a : FinAtlas (m + 1) M)
    {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    (hb : ((J).boundary M).Nonempty) [IsFiniteMeasure μ]
    (ℓ : a.H μ →L[ℂ] ℂ) :
    ∃ w Dw, H1Zero w Dw ∧ ∀ v : testSub m M,
      greenPair g μ 0 0 w Dw v = ℓ ⟨a.ι μ v, a.ι_mem_H μ v⟩ := by
  obtain ⟨Λ, hc⟩ := a.exists_coeffs g (μ := μ) T5.smoothForm_zero (MemLp.zero : MemLp (0 : M → ℂ) ⊤ μ)
  have hG : ∀ x i j, |a.Gm g x i j| ≤ Λ := fun x i j => (hc.hΛ x i j).2.1
  obtain ⟨r, _, z, _, _, _, hz, _, _, hsolv⟩ :=
    bilinear_fredholm_alternative (a.σ μ) (a.σ_σ μ) hc.BH (KH a μ)
      (a.isCompactOperator_KH hμ (manifoldRellich g hμ) hG)
      hc.cG_pos hc.CG_nonneg (fun z => hc.garding (z : Lp (Jet (m + 1)) 2 μ))
  have hzero (i : Fin r) : z i = 0 := by
    let z' : Lp (Jet (m + 1)) 2 μ := (z i).1
    have h1 : H1Zero (uOf z') (a.DuOf z') := a.h1Zero_of_mem_H hμ hG (z i).2
    have hw : WeakDirichlet g μ 0 0 (uOf z') (a.DuOf z') 0 := by
      refine ⟨h1, fun v hv hvb => ?_⟩
      let v' : testSub m M := ⟨v, hv, hvb⟩
      have h := greenPair_neg_H (z i) v' (g := g) (A := 0) (q := 0)
      rw [neg_zero, ← hc.BH_apply ⟨a.ι μ v', a.ι_mem_H μ v'⟩ (z i), hz] at h
      simpa only [Pi.zero_apply, zero_mul, integral_zero] using h
    exact Subtype.ext (a.eq_zero_of_mem_H hμ hG (z i).2
      (dirichletInjective_laplace (m + 1) M hμ hb _ _ hw))
  obtain ⟨w, hw⟩ := (hsolv ℓ).2 fun i => by rw [hzero i, map_zero]
  refine ⟨uOf w.1, a.DuOf w.1, a.h1Zero_of_mem_H hμ hG w.2, fun v => ?_⟩
  exact (hc.BH_ι w v).symm.trans (hw _)

theorem laplaceSol_pairing_H1Zero {g : Metric (m + 1) M} {μ : Measure M}
    (hμ : MetricVolume g μ) {η v : M → ℝ} (hη : ContMDiff J 𝓘(ℝ, ℝ) ∞ η)
    (hv : LaplaceSol g μ η v) {w : M → ℂ} {Dw : Form (m + 1) M} (hw : H1Zero w Dw) :
    ∫ x, dPair g Dw v x ∂μ = ∫ x, (η x : ℂ) * w x ∂μ := by
  let : IsFiniteMeasure μ := hμ.isFiniteMeasure
  let v' : testSub m M := ⟨fun x => (v x : ℂ),
    Complex.ofRealCLM.contDiff.contMDiff.comp hv.1, fun x hx => by simp [hv.2.1 hx]⟩
  have hη₂ : MemLp (fun x => (η x : ℂ)) 2 μ :=
    T5.memLp_two_of_continuous (Complex.continuous_ofReal.comp hη.continuous)
  obtain ⟨a⟩ := exists_finAtlas (n := m + 1) (M := M)
  obtain ⟨Λ, hc⟩ := a.exists_coeffs g (μ := μ) T5.smoothForm_zero (MemLp.zero : MemLp (0 : M → ℂ) ⊤ μ)
  obtain ⟨b, hb, hba⟩ := a.exists_mem_H_of_density hμ (fun x i j => (hc.hΛ x i j).1)
    (SmoothDens.smoothDensity g hμ) hw
  let z : a.H μ := ⟨a.ι μ v', a.ι_mem_H μ v'⟩
  have hsol : hc.BH z = ellF a μ hη₂ := by
    ext c
    have heq := a.H_ext μ (f := hc.BH z) (g := ellF a μ hη₂)
      (hc.BH z).continuous (ellF a μ hη₂).continuous ?_
    exact congrFun heq c
    intro ψ
    rw [hc.BH_apply, ← greenPair_of_ae z (a.coeFn_ι μ v') ψ, ellF_ι hη₂ ψ]
    have hre : ContMDiff J 𝓘(ℝ, ℝ) ∞ (fun x => ((ψ : M → ℂ) x).re) :=
      Complex.reCLM.contDiff.contMDiff.comp ψ.2.1
    have him : ContMDiff J 𝓘(ℝ, ℝ) ∞ (fun x => ((ψ : M → ℂ) x).im) :=
      Complex.imCLM.contDiff.contMDiff.comp ψ.2.1
    rw [T5.greenPair_zero_smooth' hμ hv.1 ψ.2.1]
    simp_rw [g.symm _ _ (grad g v _)]
    rw [hv.2.2 _ hre (fun x hx => by simp [ψ.2.2 hx]),
      hv.2.2 _ him (fun x hx => by simp [ψ.2.2 hx])]
    have hi (f : M → ℝ) (hf : Continuous f) : Integrable (fun x => (η x * f x : ℝ)) μ :=
      (hη.continuous.mul hf).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_const_mul,
      ← integral_add (hi _ hre.continuous).ofReal ((hi _ him.continuous).ofReal.const_mul _)]
    congr 1
    funext x
    push_cast
    calc
      _ = (η x : ℂ) * (((((ψ : M → ℂ) x).re : ℝ) : ℂ) +
          ((((ψ : M → ℂ) x).im : ℝ) : ℂ) * Complex.I) := by ring
      _ = _ := by rw [Complex.re_add_im]
  have h := greenPair_neg_of_ae ⟨b, hb⟩ hba v' (g := g) (A := 0) (q := 0)
  rw [neg_zero, greenPair_laplace_real g μ w Dw hv.1,
    ← hc.BH_apply z ⟨b, hb⟩, hsol, ellF_apply] at h
  refine h.trans (integral_congr_ae ?_)
  filter_upwards [hba] with x hx
  simp only [uOf, hx, jet, jetAt_none]

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M] in
def variationJetCoeff (g : Metric (m + 1) M) (k : Tensor (m + 1) M)
    (u : M → ℝ) (p : M) (l : Fin (m + 1)) (y : E (m + 1)) : ℝ :=
  ∑ i, ∑ j,
    (1 / 2 * (coeff g p y)⁻¹ i j * (∑ a, (coeff g p y)⁻¹ a l * T1Form.duC u p y a) -
      (∑ a, (coeff g p y)⁻¹ i a * T1Form.duC u p y a) * (coeff g p y)⁻¹ j l) *
        tensorCoeff k p i j y

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M] in
theorem variation_eq_sum_jetCoeff (g : Metric (m + 1) M) {k : Tensor (m + 1) M}
    (hk : SymmetricL2 k) (u v : M → ℝ) (p : M) {y : E (m + 1)}
    (hy : y ∈ (extChartAt J p).target) :
    variation g k u v ((extChartAt J p).symm y) =
      ∑ l, variationJetCoeff g k u p l y * T1Form.duC v p y l := by
  rw [T1Form.variation_chart g k u v p hy hk.1]
  have halg := T1Form.alg_var ((coeff g p y)⁻¹) (Matrix.of fun i j => tensorCoeff k p i j y)
    (fun i => ∑ a, (coeff g p y)⁻¹ i a * T1Form.duC u p y a)
    (fun j => ∑ a, (coeff g p y)⁻¹ j a * T1Form.duC v p y a)
    (∑ i, ∑ j, (coeff g p y)⁻¹ i j * T1Form.duC u p y i * T1Form.duC v p y j)
  simp only [Matrix.of_apply] at halg
  rw [halg]
  let C := (coeff g p y)⁻¹
  let du := T1Form.duC u p y
  let dv := T1Form.duC v p y
  let B (i j l : Fin (m + 1)) :=
    (1 / 2 * C i j * (∑ a, C a l * du a) - (∑ a, C i a * du a) * C j l) *
      tensorCoeff k p i j y
  have hinner : (∑ a, ∑ l, C a l * du a * dv l) = ∑ l, (∑ a, C a l * du a) * dv l := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul]
  change (∑ i, ∑ j,
    (1 / 2 * C i j * (∑ a, ∑ l, C a l * du a * dv l) -
      (∑ a, C i a * du a) * (∑ l, C j l * dv l)) * tensorCoeff k p i j y) =
      ∑ l, (∑ i, ∑ j, B i j l) * dv l
  calc
    _ = ∑ i, ∑ j, ∑ l, B i j l * dv l := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hinner, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro l _
      unfold B
      ring
    _ = ∑ i, ∑ l, ∑ j, B i j l * dv l :=
      Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ l, ∑ i, ∑ j, B i j l * dv l := Finset.sum_comm
    _ = _ := by simp only [Finset.sum_mul]

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M] in
theorem localL2_variationJetCoeff (g : Metric (m + 1) M) {k : Tensor (m + 1) M}
    (hk : SymmetricL2 k) {u : M → ℝ} (hu : ContMDiff J 𝓘(ℝ, ℝ) ∞ u)
    (p : M) (l : Fin (m + 1)) :
    LocalL2 (extChartAt J p).target (variationJetCoeff g k u p l) := by
  let c (i j : Fin (m + 1)) (y : E (m + 1)) :=
    1 / 2 * (coeff g p y)⁻¹ i j * (∑ a, (coeff g p y)⁻¹ a l * T1Form.duF u p a y) -
      (∑ a, (coeff g p y)⁻¹ i a * T1Form.duF u p a y) * (coeff g p y)⁻¹ j l
  have hc (i j) : ContinuousOn (c i j) (extChartAt J p).target := by
    have hC := T1Form.continuousOn_inv_coeff g p
    have huC := T1Form.continuousOn_duF hu p
    exact ((continuousOn_const.mul (hC i j)).mul (continuousOn_finsetSum _ fun a _ =>
      (hC a l).mul (huC a))).sub ((continuousOn_finsetSum _ fun a _ =>
      (hC i a).mul (huC a)).mul (hC j l))
  have hl : LocalL2 (extChartAt J p).target
      (fun y => ∑ i, ∑ j, c i j y * tensorCoeff k p i j y) :=
    LocalL2.sum _ fun i _ => LocalL2.sum _ fun j _ =>
      LocalL2.smul_continuousOn (hc i j) (hk.2 p i j)
  refine T1Form.localL2_congr_ae hl ?_
  exact T1Form.ae_target_of_interior p (ae_restrict_of_forall_mem isOpen_interior.measurableSet
    (fun y hy => by simp [variationJetCoeff, c, T1Form.duC_eq_duF hu p hy]))

omit [CompactSpace M] [ConnectedSpace M] in
theorem memLp_variationJetCoeff (a : FinAtlas (m + 1) M)
    {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    {k : Tensor (m + 1) M} (hk : SymmetricL2 k) {u : M → ℝ}
    (hu : ContMDiff J 𝓘(ℝ, ℝ) ∞ u) (l : Fin (m + 1)) :
    MemLp (fun x => variationJetCoeff g k u (a.sel x) l (extChartAt J (a.sel x) x)) 2 μ := by
  let f (i : Fin a.N) (x : M) :=
    variationJetCoeff g k u (a.pt i) l (extChartAt J (a.pt i) x)
  have hf (i : Fin a.N) : MemLp (f i) 2 (μ.restrict (a.S i)) := by
    refine hμ.memLp_restrict_chart (a.pt i) (a.isCompact_K i) (a.K_sub i) ?_
    refine (localL2_variationJetCoeff g hk hu (a.pt i) l _ (a.K_sub i) (a.isCompact_K i)).ae_eq ?_
    exact ae_restrict_of_forall_mem (a.isCompact_K i).measurableSet (fun y hy => by
      simp only [f, (extChartAt J (a.pt i)).right_inv (a.K_sub i hy)])
  have h (i : Fin a.N) :
      MemLp (fun x => variationJetCoeff g k u (a.sel x) l (extChartAt J (a.sel x) x)) 2
        (μ.restrict (a.P i)) :=
    ((hf i).mono_measure (Measure.restrict_mono (a.P_sub_S i) le_rfl)).ae_eq
      (ae_restrict_of_forall_mem (a.measurableSet_P i) (fun x hx => by
        have he : a.idx x = i := hx
        simp [f, sel, he]))
  have hcover : (⋃ i ∈ (Finset.univ : Finset (Fin a.N)), a.P i) = univ := by
    ext x
    simp only [Finset.mem_univ, iUnion_true, mem_iUnion, mem_univ, iff_true]
    exact ⟨a.idx x, rfl⟩
  have hmem := memLp_biUnion a.P h Finset.univ
  rwa [hcover, Measure.restrict_univ] at hmem

theorem exists_BSol_succ {g : Metric (m + 1) M} {μ : Measure M}
    (hμ : MetricVolume g μ) (hb : ((J).boundary M).Nonempty)
    {k : Tensor (m + 1) M} (hk : SymmetricL2 k)
    {u : M → ℝ} (hu : ContMDiff J 𝓘(ℝ, ℝ) ∞ u) :
    ∃ w Dw, BSol g μ k u w Dw := by
  let : IsFiniteMeasure μ := hμ.isFiniteMeasure
  obtain ⟨a⟩ := exists_finAtlas (n := m + 1) (M := M)
  let c (l : Fin (m + 1)) (x : M) : ℂ :=
    (variationJetCoeff g k u (a.sel x) l (extChartAt J (a.sel x) x) : ℂ)
  have hc (l) : MemLp (c l) 2 μ := (memLp_variationJetCoeff a hμ hk hu l).ofReal
  let d (l : Fin (m + 1)) : Lp (Jet (m + 1)) 2 μ →L[ℂ] Lp ℂ 2 μ :=
    (EuclideanSpace.proj (𝕜 := ℂ) (some l : Option (Fin (m + 1)))).compLpL 2 μ
  let ℓl (l : Fin (m + 1)) : a.H μ →L[ℂ] ℂ :=
    (innerSL ℂ ((hc l).star.toLp _)).comp ((d l).comp (a.H μ).subtypeL)
  let ℓ : a.H μ →L[ℂ] ℂ := ∑ l, ℓl l
  obtain ⟨w, Dw, hw, hpair⟩ := laplace_solve_jet_functional a hμ hb ℓ
  refine ⟨w, Dw, hw, fun v hv hvb => ?_⟩
  let v' : testSub m M := ⟨fun x => (v x : ℂ), Complex.ofRealCLM.contDiff.contMDiff.comp hv,
    fun x hx => by simp [hvb hx]⟩
  let z : a.H μ := ⟨a.ι μ v', a.ι_mem_H μ v'⟩
  have hℓ (l : Fin (m + 1)) : ℓl l z = ∫ x, c l x * d l z.1 x ∂μ := by
    unfold ℓl
    rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp ((hc l).star)] with x hx
    simp [hx, RCLike.inner_apply, mul_comm]
  have hdl (l : Fin (m + 1)) : ∀ᵐ x ∂μ, d l z.1 x =
      ((T1Form.duC v (a.sel x) (extChartAt J (a.sel x) x) l : ℝ) : ℂ) := by
    filter_upwards [ContinuousLinearMap.coeFn_compLpL
      (EuclideanSpace.proj (𝕜 := ℂ) (some l : Option (Fin (m + 1)))) z.1,
      a.coeFn_ι μ v'] with x hdx hx
    have hinv := (extChartAt J (a.sel x)).left_inv (a.sel_source x)
    change d l z.1 x = _
    rw [hdx]
    change (z.1 x) (some l) = _
    rw [show z.1 x = a.jet v' (dform v') x from hx, jet, jetAt_some]
    unfold T1Form.duC fr dform
    erw [hinv]
    exact T1.mfderiv_ofReal hv x _
  rw [← greenPair_laplace_real g μ w Dw hv, hpair v']
  change ℓ z = _
  rw [show ℓ z = ∑ l, ℓl l z by simp [ℓ], Finset.sum_congr rfl (fun l _ => hℓ l)]
  rw [← integral_finsetSum Finset.univ (f := fun l x => c l x * d l z.1 x) (fun l _ => (hc l).integrable_mul (Lp.memLp (d l z.1)))]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.2 hdl] with x hdx
  have hinv := (extChartAt J (a.sel x)).left_inv (a.sel_source x)
  have hvar := variation_eq_sum_jetCoeff g hk u v (a.sel x)
    ((extChartAt J (a.sel x)).map_source (a.sel_source x))
  rw [hinv] at hvar
  rw [hvar, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [hdx]
  push_cast
  rfl

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M] in
theorem exists_chart_test_real (p : M) {U : Set M}
    {φ : E (m + 1) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ (extChartAt J p).target ∩ (extChartAt J p).symm ⁻¹' U) :
    ∃ η : M → ℝ, ContMDiff J 𝓘(ℝ, ℝ) ∞ η ∧ tsupport η ⊆ U ∧
      (∀ x ∉ (extChartAt J p).source, η x = 0) ∧
      ∀ y ∈ (extChartAt J p).target, η ((extChartAt J p).symm y) = φ y := by
  let e := extChartAt J p
  let η := e.source.indicator (φ ∘ e)
  have hK : IsCompact (e.symm '' tsupport φ) :=
    hc.isCompact.image_of_continuousOn ((continuousOn_extChartAt_symm (I := J) p).mono
      (hφU.trans inter_subset_left))
  have hη0 (x : M) (hx : x ∉ e.symm '' tsupport φ) : η x = 0 := by
    by_cases he : x ∈ e.source
    · rw [show η x = φ (e x) from Set.indicator_of_mem he _]
      exact image_eq_zero_of_notMem_tsupport (fun h => hx ⟨e x, h, e.left_inv he⟩)
    · exact Set.indicator_of_notMem he _
  have heo := isOpen_extChartAt_source (I := J) p
  refine ⟨η, ?_, ?_, fun _ hx => Set.indicator_of_notMem hx _, ?_⟩
  · intro x
    by_cases hx : x ∈ e.source
    · refine ((hφ.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt (I := J) (n := ∞)
        (x := p))).contMDiffAt (by
          rw [← extChartAt_source J p]
          exact heo.mem_nhds hx)).congr_of_eventuallyEq ?_
      filter_upwards [heo.mem_nhds hx] with x' hx'
      exact Set.indicator_of_mem hx' _
    · have hxK : x ∉ e.symm '' tsupport φ := fun ⟨y, hy, hxy⟩ => hx
        (hxy ▸ e.map_target (hφU hy).1)
      refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with x' hx'
      exact hη0 x' hx'
  · exact (closure_minimal (s := Function.support η) (fun x hx => by by_contra h; exact hx (hη0 x h)) hK.isClosed).trans
      (fun _ ⟨y, hy, hxy⟩ => hxy ▸ (hφU hy).2)
  · intro y hy
    show e.source.indicator (φ ∘ e) (e.symm y) = _
    rw [Set.indicator_of_mem (e.map_target hy)]
    exact congrArg φ (e.right_inv hy)

omit [ConnectedSpace M] in
theorem ae_zero_of_manifold_tests {g : Metric (m + 1) M} {μ : Measure M}
    (hμ : MetricVolume g μ) {U : Set M} (hU : IsOpen U) (hUi : U ⊆ (J).interior M)
    {F : M → ℂ}
    (hF : ∀ p : M, LocalL2 ((extChartAt J p).target ∩ (extChartAt J p).symm ⁻¹' U)
      (fun y => F ((extChartAt J p).symm y)))
    (htest : ∀ η : M → ℝ, ContMDiff J 𝓘(ℝ, ℝ) ∞ η → tsupport η ⊆ U →
      (∫ x, (η x : ℂ) * F x ∂μ) = 0) :
    ∀ᵐ x ∂μ.restrict U, F x = 0 := by
  have hchart (p : M) : ∀ᵐ x ∂μ.restrict (extChartAt J p).source, x ∈ U → F x = 0 := by
    let e := extChartAt J p
    let W := e.target ∩ e.symm ⁻¹' U
    have hWo := isOpen_chart_field_domain p hU hUi
    let f (y : E (m + 1)) := Real.sqrt (coeff g p y).det • F (e.symm y)
    have hf : LocalL2 W f := LocalL2.smul_continuousOn
      ((coeff_det_continuousOn g p).mono inter_subset_left) (hF p)
    have hloc : LocallyIntegrableOn f W volume := by
      apply (locallyIntegrableOn_iff hWo.isLocallyClosed).2
      intro K hKW hK
      let : IsFiniteMeasure (volume.restrict K) := ⟨by
        rw [Measure.restrict_apply_univ]
        exact hK.measure_lt_top⟩
      exact (hf K hKW hK).integrable (by norm_num)
    have hzero := hWo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
      (fun φ hφ hc hs => by
        obtain ⟨η, hη, hηU, hη₀, hηr⟩ := exists_chart_test_real p hφ hc hs
        have ht := htest η hη hηU
        rw [hμ.integral_chart p (fun x hx => by simp [hη₀ x hx])] at ht
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := e.target)]
        · refine (setIntegral_congr_fun (measurableSet_extChartAt_target p) ?_).trans ht
          intro y hy
          have h := hηr y hy
          change φ y • f y = Real.sqrt (coeff g p y).det • ((η (e.symm y) : ℂ) * F (e.symm y))
          rw [h]
          simp [f, Complex.real_smul, mul_left_comm]
        · intro y hy
          rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hs h).1), zero_smul])
    apply (hμ.ae_iff_chart p _).2
    filter_upwards [ae_restrict_of_ae hzero, ae_restrict_mem (measurableSet_extChartAt_target p)]
      with y hy hyT hyU
    have hcoeff : Real.sqrt (coeff g p y).det ≠ 0 :=
      (Real.sqrt_pos.2 (coeff_det_pos g p hyT)).ne'
    exact (smul_eq_zero.1 (hy ⟨hyT, hyU⟩)).resolve_left hcoeff
  obtain ⟨a⟩ := exists_finAtlas (n := m + 1) (M := M)
  have hA (i : Fin a.N) := (ae_restrict_iff' (measurableSet_extChartAt_source (a.pt i))).1
    (hchart (a.pt i))
  filter_upwards [ae_restrict_of_ae (ae_all_iff.2 hA), ae_restrict_mem hU.measurableSet]
    with x hx hxU
  exact hx (a.idx x) (a.sel_source x) hxU

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M] in
theorem localL2_field_observation {g : Metric (m + 1) M} {k : Tensor (m + 1) M}
    {U : Set M} (hU : IsOpen U) (hUi : U ⊆ (J).interior M)
    {X : ∀ x : M, TangentSpace J x} (hX : LieOn g k X U)
    {u : M → ℝ} (hu : ContMDiff J 𝓘(ℝ, ℝ) ∞ u) (p : M) :
    LocalL2 ((extChartAt J p).target ∩ (extChartAt J p).symm ⁻¹' U)
      (fun y => (T1Div.dr m u ((extChartAt J p).symm y)
        (X ((extChartAt J p).symm y)) : ℂ)) := by
  let e := extChartAt J p
  let W := e.target ∩ e.symm ⁻¹' U
  obtain ⟨_, hV, _, _⟩ := hX p
  have h0 : LocalL2 W (T1Div.xu (u ∘ e.symm) (components X p)) := by
    apply LocalL2.sum Finset.univ
    intro a _
    refine T1Form.localL2_congr_ae
      (LocalL2.smul_continuousOn ((T1Form.continuousOn_duF hu p a).mono inter_subset_left) (hV a)) ?_
    exact ae_restrict_of_forall_mem (isOpen_chart_field_domain p hU hUi).measurableSet (fun y hy => by
      have hT : e.target ∈ 𝓝 y :=
        Filter.mem_of_superset ((isOpen_chart_field_domain p hU hUi).mem_nhds hy) inter_subset_left
      have hr : range J ∈ 𝓝 y := Filter.mem_of_superset hT (extChartAt_target_subset_range p)
      simp only [smul_eq_mul, T1Form.duF, e, T1Div.psi, fderivWithin_of_mem_nhds hT,
        fderivWithin_of_mem_nhds hr])
  intro K hK hKc
  refine ((h0 K hK hKc).ofReal).ae_eq ?_
  exact ae_restrict_of_forall_mem hKc.measurableSet fun y hy =>
    congrArg Complex.ofReal (T1Div.sum_partial_mul_comp p (hK hy).1 u X)

omit [T2Space M] [ConnectedSpace M] in
theorem integrable_manifold_test_mul {g : Metric (m + 1) M} {μ : Measure M}
    (hμ : MetricVolume g μ) {U : Set M} {F : M → ℂ}
    (hF : ∀ p : M, LocalL2 ((extChartAt J p).target ∩ (extChartAt J p).symm ⁻¹' U)
      (fun y => F ((extChartAt J p).symm y)))
    {η : M → ℝ} (hη : Continuous η) (hηU : tsupport η ⊆ U) :
    Integrable (fun x => (η x : ℂ) * F x) μ := by
  let : IsFiniteMeasure μ := hμ.isFiniteMeasure
  apply MemLp.integrable (q := 2) (by norm_num)
  apply hμ.memLp_two_of_localL2
  intro p K hK hKc
  let e := extChartAt J p
  let K' := K ∩ e.symm ⁻¹' tsupport η
  have hK'c : IsCompact K' := hKc.of_isClosed_subset
    (((continuousOn_extChartAt_symm (I := J) p).mono hK).preimage_isClosed_of_isClosed
      hKc.isClosed (isClosed_tsupport η)) inter_subset_left
  have hK' : K' ⊆ e.target ∩ e.symm ⁻¹' U := fun _ ⟨hy, hyη⟩ => ⟨hK hy, hηU hyη⟩
  let f (y : E (m + 1)) := (η (e.symm y) : ℂ) * F (e.symm y)
  have hf : MemLp f 2 (volume.restrict K') := by
    have hη' : ContinuousOn (fun y => (η (e.symm y) : ℂ)) (e.target ∩ e.symm ⁻¹' U) :=
      Complex.continuous_ofReal.comp_continuousOn
        (hη.comp_continuousOn ((continuousOn_extChartAt_symm (I := J) p).mono inter_subset_left))
    exact LocalL2.smul_continuousOn hη' (hF p) K' hK' hK'c
  have hm : MemLp (K'.indicator f) 2 (volume.restrict K) := by
    rw [memLp_indicator_iff_restrict hK'c.measurableSet.nullMeasurableSet,
      Measure.restrict_restrict hK'c.measurableSet, inter_eq_left.2 inter_subset_left]
    exact hf
  refine hm.ae_eq (ae_restrict_of_forall_mem hKc.measurableSet fun y hy => ?_)
  change K'.indicator f y = f y
  by_cases h : y ∈ K'
  · exact Set.indicator_of_mem h _
  · rw [Set.indicator_of_notMem h, show f y = 0 by
      simp [f, image_eq_zero_of_notMem_tsupport (fun hs => h ⟨hy, hs⟩) ]]

omit [IsManifold J ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M] in
variable (m M) in
/-- T8 follows by testing the vanishing corrected kernel against the fixed cap
source and arbitrary smooth sources supported in the Lie domain. -/
theorem field_identity_of_KX_vanish_succ (hT7 : KX_vanishStmt (m + 1) M) :
    field_identityStmt (m + 1) M := by
  intro _ _ _ _ _ _ hn Γ hΓ c g g' μ μ' hμ hμ' hg k k' hk hck hinv
    U hU hUc hUi hEU X hX hXE E₀ hE₀ hE₀E α u hα hαE hu w Dw hw
  let F : M → ℂ := fun x => w x + (T1Div.dr m u x (X x) : ℂ)
  apply Filter.Eventually.mono (p := fun x => F x = 0) ?_ (fun x hx => ?_)
  · apply ae_zero_of_manifold_tests hμ' hU hUi
    · intro p
      obtain ⟨hw₀, _, _⟩ := hw.1 p
      intro K hK hKc
      exact (hw₀ K (hK.trans inter_subset_left) hKc).add
        (localL2_field_observation hU hUi hX hu.1 p K hK hKc)
    · intro η hη hηU
      have hb := hΓ.1.mono hΓ.2.1
      obtain ⟨v, hv⟩ := T5.exists_sol hμ' hb hη
      have hαcap : tsupport α ⊆ c.E := hαE.trans (subset_closure.trans hE₀E)
      have hαU := hαcap.trans hEU
      have hvan := hT7 hn hΓ c hμ hμ' hg hk hck hinv hU hUc hUi hEU hX hXE
        hα hαU hη hηU hu hv
      have hαzero (x : M) : α x * T1Div.dr m v x (X x) = 0 := by
        by_cases hx : x ∈ c.E
        · simp [hXE x hx]
        · simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hαcap h))]
      have hvan' : (∫ x, variation g' k' u v x ∂μ') +
          ∫ x, η x * T1Div.dr m u x (X x) ∂μ' = 0 := by
        change (∫ x, variation g' k' u v x ∂μ') +
          ∫ x, (α x * T1Div.dr m v x (X x) + η x * T1Div.dr m u x (X x)) ∂μ' = 0 at hvan
        simpa only [hαzero, zero_add] using hvan
      have hwη := (hw.2 v hv.1 hv.2.1).symm.trans (laplaceSol_pairing_H1Zero hμ' hη hv hw.1)
      have h₀ : Integrable (fun x => (η x : ℂ) * w x) μ' :=
        integrable_manifold_test_mul hμ' (fun p K hK hKc =>
          (hw.1 p).1 K (hK.trans inter_subset_left) hKc) hη.continuous hηU
      have h₁ : Integrable (fun x => (η x : ℂ) * (T1Div.dr m u x (X x) : ℂ)) μ' :=
        integrable_manifold_test_mul hμ' (localL2_field_observation hU hUi hX hu.1)
          hη.continuous hηU
      have he : (∫ x, (η x : ℂ) * F x ∂μ') = (∫ x, (η x : ℂ) * w x ∂μ') +
          ∫ x, (η x : ℂ) * (T1Div.dr m u x (X x) : ℂ) ∂μ' := by
        simpa only [F, mul_add] using integral_add h₀ h₁
      rw [he, ← hwη]
      simp only [← Complex.ofReal_mul, integral_complex_ofReal, ← Complex.ofReal_add, hvan',
        Complex.ofReal_zero]
  · exact eq_neg_of_add_eq_zero_right hx

section General

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

omit [IsManifold (𝓡∂ n) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M] in
theorem field_identity_of_KX_vanish (hT7 : KX_vanishStmt n M) :
    field_identityStmt n M := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 :=
    ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne n)).symm⟩
  exact field_identity_of_KX_vanish_succ r M hT7

theorem exists_BSol {g : Metric n M} {μ : Measure M}
    (hμ : MetricVolume g μ) (hb : ((𝓡∂ n).boundary M).Nonempty)
    {k : Tensor n M} (hk : SymmetricL2 k) {u : M → ℝ}
    (hu : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ u) :
    ∃ w Dw, BSol g μ k u w Dw := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 :=
    ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne n)).symm⟩
  exact exists_BSol_succ hμ hb hk hu

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M] in
theorem capTensor_eq {Γ : Set M} (c : Cap n Γ) {k k₁ k₂ : Tensor n M}
    (h₁ : CapTensor c k k₁) (h₂ : CapTensor c k k₂) : k₁ = k₂ := by
  funext y
  by_cases hy : y ∈ range c.emb
  · obtain ⟨x, rfl⟩ := hy
    have hs : Function.Surjective (mfderiv (𝓡∂ n) (𝓡∂ n) c.emb x) :=
      LinearMap.surjective_of_injective
        (f := (mfderiv (𝓡∂ n) (𝓡∂ n) c.emb x : E n →L[ℝ] E n).toLinearMap)
        (Cap.mfderiv_emb_injective c x)
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    obtain ⟨v', rfl⟩ := hs v
    obtain ⟨w', rfl⟩ := hs w
    exact (h₁.1 x v' w').trans (h₂.1 x v' w').symm
  · exact (h₁.2 y hy).trans (h₂.2 y hy).symm

theorem exists_cap_BSol {Γ : Set M} (c : Cap n Γ)
    {g' : Metric n M} {μ' : Measure M} (hμ' : MetricVolume g' μ')
    {k k' : Tensor n M} (hk : SymmetricL2 k) (hc : CapTensor c k k')
    {u : M → ℝ} (hu : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ u) :
    ∃ w Dw, BSol g' μ' k' u w Dw := by
  obtain ⟨q, hq, hq₂⟩ := exists_capTensor n M c hk
  rw [capTensor_eq c hc hq]
  exact exists_BSol hμ' (c.patch_Γstar.1.mono c.patch_Γstar.2.1) hq₂ hu

end General

end LocalCalderon.Global

#print axioms LocalCalderon.Global.laplaceSol_pairing_H1Zero
#print axioms LocalCalderon.Global.exists_cap_BSol
#print axioms LocalCalderon.Global.field_identity_of_KX_vanish
