module

public import Proof.LocalCalderon.GlobalT1FormGlue
import Mathlib
import TauCeti.Analysis.Sobolev.Leibniz

/-! # B6 and the chart formula for `Xu` (B1, part 2)

Chart readings `û = u ∘ e_p.symm` of smooth functions are smooth up to the boundary; they
are bounded with their first and second derivatives on compact subsets of the target. -/

@[expose] public section
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LocalCalderon.Global.T1Form
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal
open LocalCalderon

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

local notation "J" => 𝓡∂ n
local notation "T" => TangentSpace (𝓡∂ n)

theorem contDiffOn_read {u : M → ℝ} (hu : ContMDiff J 𝓘(ℝ, ℝ) ∞ u) (p : M) :
    ContDiffOn ℝ ∞ (u ∘ (extChartAt J p).symm) (extChartAt J p).target := by
  rw [← contMDiffOn_iff_contDiffOn]
  exact hu.comp_contMDiffOn (contMDiffOn_extChartAt_symm p)

theorem uniqueDiffOn_target (p : M) : UniqueDiffOn ℝ (extChartAt J p).target := by
  rw [extChartAt_target, inter_comm]
  exact (J).uniqueDiffOn.inter ((chartAt (EuclideanHalfSpace n) p).open_target.preimage
    (J).continuous_symm)

theorem bounds_read (p : M) {û : E n → ℝ} (hd : ContDiffOn ℝ ∞ û (extChartAt J p).target)
    {K : Set (E n)} (hK : IsCompact K) (hKt : K ⊆ (extChartAt J p).target) :
    ∃ C : ℝ, ∀ y ∈ K ∩ interior (extChartAt J p).target,
      ‖fderiv ℝ û y‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ û) y‖ ≤ C := by
  set T0 := (extChartAt J p).target
  have hs := uniqueDiffOn_target (n := n) p
  have hg1 : ContDiffOn ℝ 1 (fderivWithin ℝ û T0) T0 :=
    hd.fderivWithin hs (by norm_num)
  have c1 : ContinuousOn (fderivWithin ℝ û T0) T0 :=
    hd.continuousOn_fderivWithin hs (by norm_num)
  have c2 : ContinuousOn (fderivWithin ℝ (fderivWithin ℝ û T0) T0) T0 :=
    hg1.continuousOn_fderivWithin hs le_rfl
  obtain ⟨C1, h1⟩ := hK.exists_bound_of_continuousOn (f := fderivWithin ℝ û T0) (c1.mono hKt)
  obtain ⟨C2, h2⟩ := hK.exists_bound_of_continuousOn
    (f := fderivWithin ℝ (fderivWithin ℝ û T0) T0) (c2.mono hKt)
  refine ⟨max C1 C2, fun y ⟨hyK, hyi⟩ => ?_⟩
  have hnh : T0 ∈ 𝓝 y := mem_interior_iff_mem_nhds.1 hyi
  have e1 : fderiv ℝ û y = fderivWithin ℝ û T0 y := (fderivWithin_of_mem_nhds hnh).symm
  have e2 : fderiv ℝ (fderiv ℝ û) y = fderivWithin ℝ (fderivWithin ℝ û T0) T0 y := by
    rw [fderivWithin_of_mem_nhds hnh]
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [isOpen_interior.mem_nhds hyi] with z hz
    exact (fderivWithin_of_mem_nhds (Filter.mem_of_superset (isOpen_interior.mem_nhds hz)
      interior_subset)).symm
  exact ⟨e1 ▸ (h1 y hyK).trans (le_max_left _ _), e2 ▸ (h2 y hyK).trans (le_max_right _ _)⟩

theorem fderiv_read_axis {u : M → ℝ} (hu : ContMDiff J 𝓘(ℝ, ℝ) ∞ u) (p : M) {y : E n}
    (hy : y ∈ interior (extChartAt J p).target) (a : Fin n) :
    fderiv ℝ (u ∘ (extChartAt J p).symm) y (axis a) =
      mfderiv J 𝓘(ℝ, ℝ) u ((extChartAt J p).symm y) (frame p y a) := by
  have hyt : y ∈ (extChartAt J p).target := interior_subset hy
  have hint : range J ∈ 𝓝 y := mem_interior_iff_mem_nhds.1 (interior_target_subset p hy)
  have h1 : MDifferentiableAt J 𝓘(ℝ, ℝ) u ((extChartAt J p).symm y) :=
    (hu.mdifferentiable (by simp)) _
  have h2 : MDifferentiableWithinAt 𝓘(ℝ, E n) J (extChartAt J p).symm (range J) y :=
    mdifferentiableWithinAt_extChartAt_symm hyt
  have h3 := mfderivWithin_comp (I := 𝓘(ℝ, E n)) (I' := J) (I'' := 𝓘(ℝ, ℝ))
    (g := u) (f := (extChartAt J p).symm) (s := range J) (u := univ) y
    h1.mdifferentiableWithinAt h2 (fun _ _ => mem_univ _) (by
      rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact (uniqueDiffWithinAt_of_mem_nhds hint))
  rw [mfderivWithin_univ] at h3
  have h4 : mfderivWithin 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) (u ∘ (extChartAt J p).symm) (range J) y =
      fderiv ℝ (u ∘ (extChartAt J p).symm) y := by
    rw [mfderivWithin_eq_fderivWithin, fderivWithin_of_mem_nhds hint]
    ext v; rfl
  rw [← h4, h3]; rfl

/-- The derivative of `u` along the field `X`. -/
def Xu (u : M → ℝ) (X : ∀ x : M, T x) : M → ℝ := fun x =>
  (show ℝ from mfderiv J 𝓘(ℝ, ℝ) u x (X x))

theorem xu_read {u : M → ℝ} (hu : ContMDiff J 𝓘(ℝ, ℝ) ∞ u) (X : ∀ x : M, T x) (p : M)
    {y : E n} (hy : y ∈ interior (extChartAt J p).target) :
    Xu u X ((extChartAt J p).symm y) =
      ∑ a, components X p a y * partialD a (u ∘ (extChartAt J p).symm) y := by
  have hyt : y ∈ (extChartAt J p).target := interior_subset hy
  set x := (extChartAt J p).symm y with hx
  have hxs : x ∈ (extChartAt J p).source := (extChartAt J p).map_target hyt
  have hyx : extChartAt J p x = y := (extChartAt J p).right_inv hyt
  unfold Xu
  conv_lhs => rw [eq_sum_fr p hxs (X x)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, partialD, fderiv_read_axis hu p hy a]
  have hfr : fr p x a = frame p y a := by unfold fr; rw [hyx]
  rw [hfr]
  rfl

/-- The chart formula for the derivative of `X u` (real form). -/
def cFormR (û : E n → ℝ) (V : Fin n → E n → ℝ) (D : Fin n → Fin n → E n → ℝ) (i : Fin n)
    (y : E n) : ℝ :=
  ∑ a, (D i a y * partialD a û y + V a y * partialD i (partialD a û) y)

theorem xu_weak (p : M) {û : E n → ℝ} (hd : ContDiffOn ℝ ∞ û (extChartAt J p).target)
    (V : Fin n → E n → ℝ) (D : Fin n → Fin n → E n → ℝ)
    (hD : ∀ i a, WeakPartial (extChartAt J p).target i (V a) (D i a)) (i : Fin n) :
    TauCeti.HasWeakLineDerivOn volume ⟨interior (extChartAt J p).target, isOpen_interior⟩
      (fun y => ∑ a, V a y * partialD a û y) (cFormR û V D i) (axis i) := by
  let Ω : Opens (E n) := ⟨interior (extChartAt J p).target, isOpen_interior⟩
  have hdΩ : ContDiffOn ℝ ∞ û (Ω : Set (E n)) := hd.mono interior_subset
  have hψ : ∀ a, ContDiffOn ℝ ∞ (partialD a û) (Ω : Set (E n)) := fun a => by
    have h0 : ContDiffOn ℝ ∞ (fun y => fderiv ℝ û y) (Ω : Set (E n)) :=
      hdΩ.fderiv_of_isOpen Ω.isOpen (by simp)
    exact h0.clm_apply (contDiffOn_const (c := (axis a : E n)))
  have h1 : ∀ a ∈ (Finset.univ : Finset (Fin n)), TauCeti.HasWeakLineDerivOn volume Ω
      (fun y => partialD a û y • V a y)
      (fun y => partialD a û y • D i a y + fderiv ℝ (partialD a û) y (axis i) • V a y)
      (axis i) := fun a _ =>
    ((hD i a).2.mono (le_refl _)).contDiffOn_smul (hψ a)
  have h2 := TauCeti.HasWeakLineDerivOn.sum Finset.univ h1
  refine (h2.congr_ae ?_).congr_ae_deriv ?_
  · exact Eventually.of_forall fun y => Finset.sum_congr rfl fun a _ => by
      simp [mul_comm]
  · exact Eventually.of_forall fun y => by
      simp only [cFormR, partialD]
      exact Finset.sum_congr rfl fun a _ => by simp [mul_comm]

theorem memLp_mul_bounded {μ : Measure (E n)} {g : E n → ℝ} (hg : MemLp g 2 μ) {ψ : E n → ℝ}
    (hψm : Measurable ψ) {C : ℝ} (hb : ∀ᵐ y ∂μ, ‖ψ y‖ ≤ C) :
    MemLp (fun y => g y * ψ y) 2 μ := by
  refine hg.of_le_mul (c := C) (hg.aestronglyMeasurable.mul hψm.aestronglyMeasurable) ?_
  filter_upwards [hb] with y hy
  rw [norm_mul, mul_comm C]
  exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)

theorem norm_partialD_le (f : E n → ℝ) (y : E n) (a : Fin n) :
    ‖partialD a f y‖ ≤ ‖fderiv ℝ f y‖ := by
  unfold partialD
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  simp [axis]

theorem memLp_sum_fin {α ι : Type*} [MeasurableSpace α] {μ : Measure α} (s : Finset ι)
    (f : ι → α → ℝ) (h : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun y => ∑ i ∈ s, f i y) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (MemLp.zero : MemLp (0 : α → ℝ) 2 μ)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem cFormR_L2 (p : M) {û : E n → ℝ} (hd : ContDiffOn ℝ ∞ û (extChartAt J p).target)
    (V : Fin n → E n → ℝ) (D : Fin n → Fin n → E n → ℝ)
    (hV : ∀ a, LocalL2 (extChartAt J p).target (V a))
    (hD : ∀ i a, WeakPartial (extChartAt J p).target i (V a) (D i a)) (i : Fin n) :
    LocalL2 (extChartAt J p).target (cFormR û V D i) := by
  intro K hKt hK
  obtain ⟨C, hC⟩ := bounds_read p hd hK hKt
  have hnull : ∀ᵐ y ∂(volume.restrict K), y ∈ interior (extChartAt J p).target := by
    refine (ae_restrict_iff' hK.isClosed.measurableSet).2 ?_
    rw [ae_iff]
    refine measure_mono_null ?_ (volume_target_diff_interior (n := n) p)
    intro y hy
    simp only [mem_ofPred_eq, not_imp] at hy
    exact ⟨hKt hy.1, hy.2⟩
  have hd1 : ∀ a, ∀ᵐ y ∂(volume.restrict K), ‖partialD a û y‖ ≤ |C| := by
    intro a
    filter_upwards [hnull, ae_restrict_mem hK.isClosed.measurableSet] with y hy hyK
    exact (norm_partialD_le û y a).trans ((hC y ⟨hyK, hy⟩).1.trans (le_abs_self _))
  have hd2 : ∀ i a, ∀ᵐ y ∂(volume.restrict K), ‖partialD i (partialD a û) y‖ ≤ |C| := by
    intro i a
    filter_upwards [hnull, ae_restrict_mem hK.isClosed.measurableSet] with y hy hyK
    have hdA : ContDiffAt ℝ ∞ û y := hd.contDiffAt (mem_interior_iff_mem_nhds.1 hy)
    have hdf : DifferentiableAt ℝ (fderiv ℝ û) y :=
      (hdA.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
    have hda : DifferentiableAt ℝ (fun z => fderiv ℝ û z (axis a)) y :=
      hdf.clm_apply (differentiableAt_const _)
    have : partialD i (partialD a û) y = fderiv ℝ (fderiv ℝ û) y (axis i) (axis a) := by
      unfold partialD
      rw [fderiv_clm_apply hdf (differentiableAt_const _)]
      simp
    rw [this]
    refine le_trans ?_ ((hC y ⟨hyK, hy⟩).2.trans (le_abs_self _))
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ û) y) (axis i)
    have h2 : ‖axis a‖ = 1 := by simp [axis]
    have h3 : ‖axis i‖ = 1 := by simp [axis]
    rw [h2, mul_one]
    calc ‖(fderiv ℝ (fderiv ℝ û) y) (axis i)‖ ≤ ‖fderiv ℝ (fderiv ℝ û) y‖ * ‖axis i‖ := h1
      _ = _ := by rw [h3, mul_one]
  unfold cFormR
  refine memLp_sum_fin _ _ fun a _ => ?_
  refine MemLp.add ?_ ?_
  · exact memLp_mul_bounded ((hD i a).1 K hKt hK) (measurable_fderiv_apply_const ℝ û (axis a)) (hd1 a)
  · exact memLp_mul_bounded (hV a K hKt hK)
      (measurable_fderiv_apply_const ℝ (fun z => fderiv ℝ û z (axis a)) (axis i)) (hd2 i a)

/-- The complex chart formula. -/
def cFormC (û : E n → ℝ) (V : Fin n → E n → ℝ) (D : Fin n → Fin n → E n → ℝ) (i : Fin n)
    (y : E n) : ℂ := ((cFormR û V D i y : ℝ) : ℂ)

theorem xu_weakPartial {u : M → ℝ} (hu : ContMDiff J 𝓘(ℝ, ℝ) ∞ u) (X : ∀ x : M, T x) (p : M)
    {D : Fin n → Fin n → E n → ℝ}
    (hV : ∀ a, LocalL2 (extChartAt J p).target (components X p a))
    (hD : ∀ i a, WeakPartial (extChartAt J p).target i (components X p a) (D i a)) (i : Fin n) :
    WeakPartial (extChartAt J p).target i
      (fun y => ((Xu u X ((extChartAt J p).symm y) : ℝ) : ℂ))
      (cFormC (u ∘ (extChartAt J p).symm) (components X p) D i) := by
  have hd := contDiffOn_read hu p
  refine ⟨?_, ?_⟩
  · intro K hKt hK
    exact (cFormR_L2 p hd _ D hV hD i K hKt hK).ofReal
  · have h := (xu_weak p hd (components X p) D (fun i a => hD i a) i).clm_comp
      Complex.ofRealCLM
    refine h.congr_ae ?_
    refine ae_restrict_of_forall_mem isOpen_interior.measurableSet fun y hy => ?_
    simp only [Complex.ofRealCLM_apply]
    rw [xu_read hu X p hy]

theorem ae_interior_of_subset (p : M) {K : Set (E n)} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt J p).target) :
    ∀ᵐ y ∂(volume.restrict K), y ∈ interior (extChartAt J p).target := by
  refine (ae_restrict_iff' hK.isClosed.measurableSet).2 ?_
  rw [ae_iff]
  refine measure_mono_null ?_ (volume_target_diff_interior (n := n) p)
  intro y hy
  simp only [mem_ofPred_eq, not_imp] at hy
  exact ⟨hKt hy.1, hy.2⟩

theorem xu_L2 {u : M → ℝ} (hu : ContMDiff J 𝓘(ℝ, ℝ) ∞ u) (X : ∀ x : M, T x) (p : M)
    (hV : ∀ a, LocalL2 (extChartAt J p).target (components X p a)) :
    LocalL2 (extChartAt J p).target (fun y => ((Xu u X ((extChartAt J p).symm y) : ℝ) : ℂ)) := by
  intro K hKt hK
  have hd := contDiffOn_read hu p
  obtain ⟨C, hC⟩ := bounds_read p hd hK hKt
  have h1 : MemLp (fun y => ∑ a, components X p a y * partialD a (u ∘ (extChartAt J p).symm) y)
      2 (volume.restrict K) := by
    refine memLp_sum_fin _ _ fun a _ => ?_
    refine memLp_mul_bounded (hV a K hKt hK) (measurable_fderiv_apply_const ℝ _ (axis a))
      (C := |C|) ?_
    filter_upwards [ae_interior_of_subset p hK hKt, ae_restrict_mem hK.isClosed.measurableSet]
      with y hy hyK
    exact (norm_partialD_le _ y a).trans ((hC y ⟨hyK, hy⟩).1.trans (le_abs_self _))
  refine h1.ofReal.ae_eq ?_
  filter_upwards [ae_interior_of_subset p hK hKt] with y hy
  rw [xu_read hu X p hy]
  rfl

end LocalCalderon.Global.T1Form
