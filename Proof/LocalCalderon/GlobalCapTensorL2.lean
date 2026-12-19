module

public import Proof.LocalCalderon.GlobalDefs
public import Proof.LocalCalderon.GlobalCapTensor
public import Proof.LocalCalderon.TransportChart
import Mathlib

/-! # T4: the `L²` step, part 1 -- a Euclidean change-of-variables lemma -/

@[expose] public section
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LocalCalderon.Global.Cap
open Set Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

section Euclid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem memLp_two_mul_cont {μ : Measure E} {W : Set E} (hW : IsCompact W) {κ c : E → ℝ}
    (hκ : MemLp κ 2 (μ.restrict W)) (hc : ContinuousOn c W) :
    MemLp (fun u => c u * κ u) 2 (μ.restrict W) := by
  obtain ⟨C, hC⟩ := hW.exists_bound_of_continuousOn hc
  have hm : AEStronglyMeasurable (fun u => c u * κ u) (μ.restrict W) :=
    (hc.aestronglyMeasurable hW.measurableSet).mul hκ.aestronglyMeasurable
  refine MemLp.of_le (hκ.const_mul (max C 0)) hm ?_
  filter_upwards [ae_restrict_mem hW.measurableSet] with u hu
  rw [norm_mul, norm_mul]
  refine mul_le_mul ?_ le_rfl (norm_nonneg _) (norm_nonneg _)
  exact (hC u hu).trans ((le_max_left _ _).trans (le_abs_self _))

/-- `L²` on the image of a compact set under an injective map with continuous derivative,
for a function whose pullback is a continuous combination of `L²` functions. -/
theorem memLp_image_of_chart (μ : Measure E) [μ.IsAddHaarMeasure]
    {W : Set E} (hW : IsCompact W) {G : E → E} {G' : E → E →L[ℝ] E}
    (hG' : ∀ u ∈ W, HasFDerivWithinAt G (G' u) W u) (hinj : InjOn G W)
    (hcont : ContinuousOn G' W)
    {ι : Type*} [Fintype ι] (κ c : ι → E → ℝ) (hκ : ∀ b, MemLp (κ b) 2 (μ.restrict W))
    (hc : ∀ b, ContinuousOn (c b) W)
    (f : E → ℝ) (hf : ∀ u ∈ W, f (G u) = ∑ b, c b u * κ b u) :
    MemLp f 2 (μ.restrict (G '' W)) := by
  have hWm : MeasurableSet W := hW.measurableSet
  have : IsFiniteMeasure (μ.restrict W) := ⟨by simpa using hW.measure_lt_top⟩
  have hdet : ContinuousOn (fun u => |(G' u).det|) W :=
    (continuous_abs.comp ContinuousLinearMap.continuous_det).comp_continuousOn hcont
  have hh : MemLp (fun u => ∑ b, c b u * κ b u) 2 (μ.restrict W) :=
    memLp_finsetSum Finset.univ fun b _ => memLp_two_mul_cont hW (hκ b) (hc b)
  have hhm := hh.aestronglyMeasurable
  -- integrability of `f` on the image
  have hf1 : Integrable f (μ.restrict (G '' W)) := by
    have := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ hWm hG' hinj f).2
    refine this ?_
    have h1 : Integrable (fun u => |(G' u).det| • ∑ b, c b u * κ b u) (μ.restrict W) := by
      obtain ⟨C, hC⟩ := hW.exists_bound_of_continuousOn hdet
      simp only [smul_eq_mul]
      refine Integrable.bdd_mul (c := C) (hh.integrable one_le_two) (hdet.aestronglyMeasurable hWm) ?_
      filter_upwards [ae_restrict_mem hWm] with u hu
      exact hC u hu
    refine h1.congr ?_
    filter_upwards [ae_restrict_mem hWm] with u hu
    rw [hf u hu]
  have hfm : AEStronglyMeasurable f (μ.restrict (G '' W)) := hf1.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hfm).2 ?_
  have := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ hWm hG' hinj
    (fun y => ‖f y‖ ^ 2)).2
  refine this ?_
  have h2 : Integrable (fun u => ‖∑ b, c b u * κ b u‖ ^ 2) (μ.restrict W) :=
    (memLp_two_iff_integrable_sq_norm hhm).1 hh
  have h1 : Integrable (fun u => |(G' u).det| • ‖∑ b, c b u * κ b u‖ ^ 2) (μ.restrict W) := by
    obtain ⟨C, hC⟩ := hW.exists_bound_of_continuousOn hdet
    simp only [smul_eq_mul]
    refine Integrable.bdd_mul (c := C) h2 (hdet.aestronglyMeasurable hWm) ?_
    filter_upwards [ae_restrict_mem hWm] with u hu
    exact hC u hu
  refine h1.congr ?_
  filter_upwards [ae_restrict_mem hWm] with u hu
  rw [hf u hu]

end Euclid

section ChartOp

variable {n : ℕ} [NeZero n]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M]

local notation "J" => 𝓡∂ n

-- Adapted from `LocalCalderon.frame_identity` (TransportChart.lean), for an arbitrary smooth map.
/-- **Operator form of the frame identity.** -/
theorem frame_op {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace n) N]
    [IsManifold (𝓡∂ n) ∞ N] {f : N → M} (hf : ContMDiff J J ∞ f) (p : M) (q : N) {y : LocalCalderon.E n}
    (hy : y ∈ LocalCalderon.chartRepDom (n := n) f p q) (v : LocalCalderon.E n) :
    (mfderiv J J f ((extChartAt J q).symm y)
        (mfderivWithin 𝓘(ℝ, LocalCalderon.E n) J (extChartAt J q).symm (range J) y v) : LocalCalderon.E n) =
      (mfderivWithin 𝓘(ℝ, LocalCalderon.E n) J (extChartAt J p).symm (range J)
        (LocalCalderon.chartRep (n := n) f p q y)
        (fderivWithin ℝ (LocalCalderon.chartRep (n := n) f p q) (range J) y v) : LocalCalderon.E n) := by
  have hS := LocalCalderon.chartRepDom_relOpen (n := n) hf.continuous p q
  have hτ := LocalCalderon.contDiffOn_chartRep (n := n) hf p q
  have hsub : LocalCalderon.chartRepDom (n := n) f p q ⊆ range J := hS.subset_range
  have hA := (LocalCalderon.mdifferentiableWithinAt_chart_symm q hy.1).hasMFDerivWithinAt.mono hsub
  have hB : HasMFDerivWithinAt J J f Set.univ ((extChartAt J q).symm y)
      (mfderiv J J f ((extChartAt J q).symm y)) :=
    ((hf.mdifferentiableAt (by simp)).hasMFDerivAt).hasMFDerivWithinAt
  have hL := HasMFDerivWithinAt.comp y hB hA (fun _ _ => mem_univ _)
  have hτ1 : HasFDerivWithinAt (LocalCalderon.chartRep (n := n) f p q)
      (fderivWithin ℝ (LocalCalderon.chartRep (n := n) f p q) (LocalCalderon.chartRepDom f p q) y)
      (LocalCalderon.chartRepDom f p q) y := ((hτ.differentiableOn (by simp)) y hy).hasFDerivWithinAt
  have hτ2 := hτ1.hasMFDerivWithinAt
  have hC := (LocalCalderon.mdifferentiableWithinAt_chart_symm p
    (LocalCalderon.mapsTo_chartRep f p q hy)).hasMFDerivWithinAt
  have hR := HasMFDerivWithinAt.comp y hC hτ2
    (fun z hz => (LocalCalderon.chartTarget_relOpen (n := n) p).subset_range
      (LocalCalderon.mapsTo_chartRep f p q hz))
  have hR' := hR.congr_of_eventuallyEq
    (f₁ := fun z => f ((extChartAt J q).symm z))
    (eventuallyEq_of_mem self_mem_nhdsWithin (fun z hz => (LocalCalderon.symm_chartRep hz).symm))
    (LocalCalderon.symm_chartRep hy).symm
  have hU : UniqueMDiffWithinAt 𝓘(ℝ, LocalCalderon.E n) (LocalCalderon.chartRepDom (n := n) f p q) y :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (hS.uniqueDiffOn y hy)
  have heq := hU.eq hL hR'
  have h1 : (mfderiv J J f ((extChartAt J q).symm y)
        (mfderivWithin 𝓘(ℝ, LocalCalderon.E n) J (extChartAt J q).symm (range J) y v) : LocalCalderon.E n) =
      (mfderivWithin 𝓘(ℝ, LocalCalderon.E n) J (extChartAt J p).symm (range J)
        (LocalCalderon.chartRep (n := n) f p q y)
        (fderivWithin ℝ (LocalCalderon.chartRep (n := n) f p q) (LocalCalderon.chartRepDom f p q) y v) : LocalCalderon.E n) :=
    congrFun (congrArg DFunLike.coe heq) v
  rw [h1, LocalCalderon.fderivWithin_range_eq hS _ hy]

theorem tensor_congr_point (k : Tensor n M) {x₁ x₂ : M} (h : x₁ = x₂)
    (v w : LocalCalderon.E n) : (k x₁ v w : ℝ) = k x₂ v w := by
  subst h; rfl

theorem clm_exp (L : LocalCalderon.E n →L[ℝ] ℝ) (v : LocalCalderon.E n) :
    L v = ∑ a, v a * L (LocalCalderon.axis a) := by
  conv_lhs => rw [LocalCalderon.eq_sum_axis v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, smul_eq_mul]

theorem bilin_expand (L : LocalCalderon.E n →L[ℝ] LocalCalderon.E n →L[ℝ] ℝ)
    (v w : LocalCalderon.E n) :
    L v w = ∑ a, ∑ b, v a * w b * L (LocalCalderon.axis a) (LocalCalderon.axis b) := by
  have h1 := clm_exp (L.flip w) v
  simp only [ContinuousLinearMap.flip_apply] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [clm_exp (L (LocalCalderon.axis a)) w, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => by ring

/-- The pointwise chart formula for the pushed tensor. -/
theorem pushTensor_coeff_eq {Γ : Set M} (c : Cap n Γ) (k : Tensor n M) (p x₀ : M)
    {u : LocalCalderon.E n} (hu : u ∈ LocalCalderon.chartRepDom (n := n) c.emb p x₀)
    (B : LocalCalderon.E n →L[ℝ] LocalCalderon.E n)
    (hB : (fderivWithin ℝ (LocalCalderon.chartRep (n := n) c.emb p x₀) (range J) u).comp B =
      ContinuousLinearMap.id ℝ _) (i j : Fin n) :
    tensorCoeff (pushTensor c k) p i j (LocalCalderon.chartRep (n := n) c.emb p x₀ u) =
      ∑ a, ∑ b, B (LocalCalderon.axis i) a * B (LocalCalderon.axis j) b *
        tensorCoeff k x₀ a b u := by
  set G := LocalCalderon.chartRep (n := n) c.emb p x₀ with hG
  have hsymm : (extChartAt J p).symm (G u) = c.emb ((extChartAt J x₀).symm u) :=
    LocalCalderon.symm_chartRep hu
  have hfr : ∀ v : LocalCalderon.E n, frame p (G u) i = frame p (G u) i := fun _ => rfl
  have hax : ∀ m : Fin n, (frame p (G u) m : LocalCalderon.E n) =
      mfderiv J J c.emb ((extChartAt J x₀).symm u)
        (mfderivWithin 𝓘(ℝ, LocalCalderon.E n) J (extChartAt J x₀).symm (range J) u
          (B (LocalCalderon.axis m))) := by
    intro m
    rw [frame_op c.smooth p x₀ hu]
    have : fderivWithin ℝ G (range J) u (B (LocalCalderon.axis m)) = LocalCalderon.axis m :=
      congrArg (fun L => L (LocalCalderon.axis m)) hB
    rw [this]
    rfl
  unfold tensorCoeff
  refine (tensor_congr_point (pushTensor c k) hsymm _ _).trans ?_
  have hcap := (pushTensor_capTensor c k).1 ((extChartAt J x₀).symm u)
  let Φ' : LocalCalderon.E n →L[ℝ] LocalCalderon.E n :=
    mfderivWithin 𝓘(ℝ, LocalCalderon.E n) J (extChartAt J x₀).symm (range J) u
  rw [hax i, hax j]
  erw [hcap]
  have := bilin_expand (ContinuousLinearMap.bilinearComp
    (show LocalCalderon.E n →L[ℝ] LocalCalderon.E n →L[ℝ] ℝ from k ((extChartAt J x₀).symm u)) Φ' Φ')
    (B (LocalCalderon.axis i)) (B (LocalCalderon.axis j))
  exact this

theorem isUnit_chartRep_deriv {Γ : Set M} (c : Cap n Γ) (p x₀ : M) {u : LocalCalderon.E n}
    (hu : u ∈ LocalCalderon.chartRepDom (n := n) c.emb p x₀) :
    IsUnit (fderivWithin ℝ (LocalCalderon.chartRep (n := n) c.emb p x₀) (range J) u) := by
  set G' := fderivWithin ℝ (LocalCalderon.chartRep (n := n) c.emb p x₀) (range J) u with hG'
  have hinj : Function.Injective G' := by
    refine (injective_iff_map_eq_zero G').2 fun v hv => ?_
    have h1 := frame_op c.smooth p x₀ hu v
    rw [← hG', hv] at h1
    have h1' := h1.trans (map_zero (mfderivWithin 𝓘(ℝ, LocalCalderon.E n) J (extChartAt J p).symm (range J) (LocalCalderon.chartRep (n := n) c.emb p x₀ u)))
    have h2 : (mfderivWithin 𝓘(ℝ, LocalCalderon.E n) J (extChartAt J x₀).symm (range J) u v :
        LocalCalderon.E n) = 0 :=
      mfderiv_emb_injective c _ (h1'.trans (map_zero (mfderiv J J c.emb ((extChartAt J x₀).symm u))).symm)
    obtain ⟨A, hA⟩ := isInvertible_mfderivWithin_extChartAt_symm (I := J) (x := x₀) hu.1
    have hAv : (A v : LocalCalderon.E n) = 0 := by
      rw [show (A v : LocalCalderon.E n) = (mfderivWithin 𝓘(ℝ, LocalCalderon.E n) J (extChartAt J x₀).symm (range J) u v : LocalCalderon.E n) from by rw [← hA]; rfl]
      exact h2
    exact A.injective (hAv.trans (map_zero A).symm)
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  exact ⟨hinj, LinearMap.surjective_of_injective (f := (G' : LocalCalderon.E n →ₗ[ℝ] LocalCalderon.E n)) hinj⟩

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
theorem coeff_memLp_piece {Γ : Set M} (c : Cap n Γ) {k : Tensor n M} (hk : SymmetricL2 k)
    (p x₀ : M) {N : Set M} (hN : IsCompact N)
    (hNsub : N ⊆ (extChartAt J x₀).source ∩ c.emb ⁻¹' (extChartAt J p).source) (i j : Fin n) :
    MemLp (tensorCoeff (pushTensor c k) p i j) 2
      (volume.restrict (LocalCalderon.chartRep (n := n) c.emb p x₀ '' (extChartAt J x₀ '' N))) := by
  set ψ := extChartAt J x₀ with hψ
  set G := LocalCalderon.chartRep (n := n) c.emb p x₀ with hG
  set dom := LocalCalderon.chartRepDom (n := n) c.emb p x₀ with hdom
  set W := ψ '' N with hW
  have hWc : IsCompact W :=
    hN.image_of_continuousOn ((continuousOn_extChartAt (I := J) x₀).mono (fun x hx => (hNsub hx).1))
  have hWdom : W ⊆ dom := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨ψ.map_source (hNsub hx).1, ?_⟩
    show c.emb (ψ.symm (ψ x)) ∈ (extChartAt J p).source
    rw [ψ.left_inv (hNsub hx).1]
    exact (hNsub hx).2
  have hS := LocalCalderon.chartRepDom_relOpen (n := n) c.smooth.continuous p x₀
  have hGd := LocalCalderon.contDiffOn_chartRep (n := n) c.smooth p x₀
  let G' : LocalCalderon.E n → LocalCalderon.E n →L[ℝ] LocalCalderon.E n :=
    fun u => fderivWithin ℝ G (range J) u
  have hG'W : ∀ u ∈ W, HasFDerivWithinAt G (G' u) W u := by
    intro u hu
    have := ((hGd.differentiableOn (by simp)) u (hWdom hu)).hasFDerivWithinAt
    have h2 : G' u = fderivWithin ℝ G dom u := LocalCalderon.fderivWithin_range_eq hS _ (hWdom hu)
    rw [h2]
    exact this.mono hWdom
  have hcont : ContinuousOn G' W := by
    have h1 := (hGd.continuousOn_fderivWithin hS.uniqueDiffOn (by simp)).mono hWdom
    refine h1.congr fun u hu => ?_
    exact LocalCalderon.fderivWithin_range_eq hS _ (hWdom hu)
  have hinj : InjOn G W := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ hxx
    have e1 : G (ψ x) = extChartAt J p (c.emb x) := by
      show extChartAt J p (c.emb (ψ.symm (ψ x))) = _
      rw [ψ.left_inv (hNsub hx).1]
    have e2 : G (ψ x') = extChartAt J p (c.emb x') := by
      show extChartAt J p (c.emb (ψ.symm (ψ x'))) = _
      rw [ψ.left_inv (hNsub hx').1]
    rw [e1, e2] at hxx
    have := (extChartAt J p).injOn (hNsub hx).2 (hNsub hx').2 hxx
    rw [c.left_inv.injective this]
  have hunit : ∀ u ∈ W, IsUnit (G' u) := fun u hu =>
    isUnit_chartRep_deriv c p x₀ (hWdom hu)
  let B : LocalCalderon.E n → LocalCalderon.E n →L[ℝ] LocalCalderon.E n :=
    fun u => Ring.inverse (G' u)
  have hBcont : ContinuousOn B W := by
    intro u hu
    have h1 : ContinuousAt Ring.inverse (G' u) := by
      obtain ⟨U, hU⟩ := hunit u hu
      have := NormedRing.inverse_continuousAt U
      rwa [hU] at this
    exact h1.comp_continuousWithinAt (hcont u hu)
  have hBG : ∀ u ∈ W, (G' u).comp (B u) = ContinuousLinearMap.id ℝ _ := by
    intro u hu
    exact Ring.mul_inverse_cancel _ (hunit u hu)
  have hev : ∀ (m : Fin n) (a : Fin n), ContinuousOn (fun u => B u (LocalCalderon.axis m) a) W := by
    intro m a
    have : Continuous (fun T : LocalCalderon.E n →L[ℝ] LocalCalderon.E n =>
        (EuclideanSpace.proj a : LocalCalderon.E n →L[ℝ] ℝ) (T (LocalCalderon.axis m))) :=
      (EuclideanSpace.proj a).continuous.comp
        ((ContinuousLinearMap.apply ℝ (LocalCalderon.E n) (LocalCalderon.axis m)).continuous)
    exact this.comp_continuousOn hBcont
  have hκ : ∀ b : Fin n × Fin n, MemLp (tensorCoeff k x₀ b.1 b.2) 2 (volume.restrict W) :=
    fun b => hk.2 x₀ b.1 b.2 W (by
      rintro _ ⟨x, hx, rfl⟩
      exact ψ.map_source (hNsub hx).1) hWc
  refine memLp_image_of_chart (ι := Fin n × Fin n) volume hWc hG'W hinj hcont
    (fun (b : Fin n × Fin n) => tensorCoeff k x₀ b.1 b.2)
    (fun (b : Fin n × Fin n) u => B u (LocalCalderon.axis i) b.1 * B u (LocalCalderon.axis j) b.2) hκ
    (fun (b : Fin n × Fin n) => (hev i b.1).mul (hev j b.2)) _ ?_
  intro u hu
  rw [Fintype.sum_prod_type]
  exact pushTensor_coeff_eq c k p x₀ (hWdom hu) (B u) (hBG u hu) i j

theorem memLp_biUnion_finset {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    {ι : Type*} (t : Finset ι) (A : ι → Set X) (h : ∀ x ∈ t, MemLp f 2 (μ.restrict (A x))) :
    MemLp f 2 (μ.restrict (⋃ x ∈ t, A x)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.set_biUnion_insert]
    exact ((h a (Finset.mem_insert_self _ _)).add_measure
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))).mono_measure (Measure.restrict_union_le _ _)

theorem tensorCoeff_zero_of_not_mem {Γ : Set M} (c : Cap n Γ) (k : Tensor n M) (p : M) (i j : Fin n)
    {y : LocalCalderon.E n} (hy : (extChartAt J p).symm y ∉ range c.emb) :
    tensorCoeff (pushTensor c k) p i j y = 0 := by
  have h0 : pushTensor c k ((extChartAt J p).symm y) = 0 := by
    show pushTensorE c k _ = 0
    rw [pushTensorE, if_neg hy]
  unfold tensorCoeff
  rw [h0]
  rfl

theorem pushTensor_localL2 {Γ : Set M} [CompactSpace M] (c : Cap n Γ) {k : Tensor n M}
    (hk : SymmetricL2 k) (p : M) (i j : Fin n) :
    LocalCalderon.LocalL2 (extChartAt J p).target (tensorCoeff (pushTensor c k) p i j) := by
  intro K hKt hK
  set e := extChartAt J p with he
  set f := tensorCoeff (pushTensor c k) p i j with hf
  have hK' : IsCompact (e.symm '' K) :=
    hK.image_of_continuousOn ((continuousOn_extChartAt_symm (I := J) p).mono hKt)
  have hC : IsCompact (c.emb ⁻¹' (e.symm '' K)) :=
    (hK'.isClosed.preimage c.smooth.continuous).isCompact
  let U : M → Set M := fun x => (extChartAt J x).source ∩ c.emb ⁻¹' e.source
  have hU : ∀ x ∈ c.emb ⁻¹' (e.symm '' K), U x ∈ 𝓝 x := by
    intro x hx
    refine (isOpen_extChartAt_source (I := J) x).inter
      ((isOpen_extChartAt_source (I := J) p).preimage c.smooth.continuous) |>.mem_nhds ⟨mem_extChartAt_source x, ?_⟩
    obtain ⟨y, hy, hyx⟩ := hx
    show c.emb x ∈ e.source
    rw [← hyx]
    exact e.map_target (hKt hy)
  choose! N hNn hNU hNc using fun x (hx : x ∈ c.emb ⁻¹' (e.symm '' K)) =>
    local_compact_nhds (hU x hx)
  obtain ⟨t, htC, hcov⟩ := hC.elim_nhds_subcover N fun x hx => hNn x hx
  let A : M → Set (LocalCalderon.E n) := fun x =>
    LocalCalderon.chartRep (n := n) c.emb p x '' (extChartAt J x '' N x)
  have hA : ∀ x ∈ t, MemLp f 2 (volume.restrict (A x)) := fun x hx =>
    coeff_memLp_piece c hk p x (hNc x (htC x hx)) (hNU x (htC x hx)) i j
  have hAc : ∀ x ∈ t, IsCompact (A x) := by
    intro x hx
    have hx' := htC x hx
    have h1 : IsCompact (extChartAt J x '' N x) :=
      (hNc x hx').image_of_continuousOn
        ((continuousOn_extChartAt (I := J) x).mono (fun z hz => (hNU x hx' hz).1))
    have hdom : extChartAt J x '' N x ⊆ LocalCalderon.chartRepDom (n := n) c.emb p x := by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨(extChartAt J x).map_source (hNU x hx' hz).1, ?_⟩
      show c.emb ((extChartAt J x).symm (extChartAt J x z)) ∈ e.source
      rw [(extChartAt J x).left_inv (hNU x hx' hz).1]
      exact (hNU x hx' hz).2
    exact h1.image_of_continuousOn
      ((LocalCalderon.contDiffOn_chartRep (n := n) c.smooth p x).continuousOn.mono hdom)
  have hUn : MemLp f 2 (volume.restrict (⋃ x ∈ t, A x)) := memLp_biUnion_finset t A hA
  have hUc : MeasurableSet (⋃ x ∈ t, A x) :=
    Finset.measurableSet_biUnion t fun x hx => (hAc x hx).measurableSet
  have hZ : MemLp f 2 (volume.restrict (K \ ⋃ x ∈ t, A x)) := by
    have : f =ᵐ[volume.restrict (K \ ⋃ x ∈ t, A x)] 0 := by
      refine (ae_restrict_iff' (hK.measurableSet.diff hUc)).2 (Filter.Eventually.of_forall ?_)
      rintro y ⟨hyK, hyA⟩
      refine tensorCoeff_zero_of_not_mem c k p i j ?_
      rintro ⟨x₁, hx₁⟩
      apply hyA
      have hx₁C : x₁ ∈ c.emb ⁻¹' (e.symm '' K) := ⟨y, hyK, hx₁.symm⟩
      have := hcov hx₁C
      simp only [mem_iUnion] at this
      obtain ⟨x, hx, hxN⟩ := this
      simp only [mem_iUnion]
      refine ⟨x, hx, extChartAt J x x₁, ⟨x₁, hxN, rfl⟩, ?_⟩
      have hx1 := (hNU x (htC x hx) hxN)
      show extChartAt J p (c.emb ((extChartAt J x).symm (extChartAt J x x₁))) = y
      rw [(extChartAt J x).left_inv hx1.1, hx₁]
      exact e.right_inv (hKt hyK)
    exact (MemLp.zero (p := 2)).ae_eq this.symm
  have hsub : K ⊆ (⋃ x ∈ t, A x) ∪ (K \ ⋃ x ∈ t, A x) := by
    intro y hy
    by_cases h : y ∈ ⋃ x ∈ t, A x
    · exact Or.inl h
    · exact Or.inr ⟨hy, h⟩
  exact (hUn.add_measure hZ).mono_measure
    ((Measure.restrict_mono hsub le_rfl).trans (Measure.restrict_union_le _ _))

theorem exists_capTensor_aux {Γ : Set M} [CompactSpace M] (c : Cap n Γ) {k : Tensor n M}
    (hk : SymmetricL2 k) : ∃ k' : Tensor n M, CapTensor c k k' ∧ SymmetricL2 k' :=
  exists_capTensor_of_localL2 c hk fun p i j => pushTensor_localL2 c hk p i j

end ChartOp

end LocalCalderon.Global.Cap
