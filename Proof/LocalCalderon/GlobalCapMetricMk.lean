module

public import Proof.LocalCalderon.GlobalCapField
import Mathlib

/-! # C2, step 0: metrics from smooth chart coefficients

`bilinPull` pulls back bilinear forms. A metric is smooth in this chart sense
(`smoothOn_of_metric`), and conversely a symmetric positive definite field that is smooth in
this sense is a `Metric n M` (`mkMetric`). -/

@[expose] public section
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
namespace LocalCalderon.Global.Cap
open Set Filter Bundle ContinuousLinearMap
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n]

/-- Bilinear forms on `E n`. The explicit instances below short-circuit instance search,
which otherwise fails on continuous linear maps between such spaces. -/
abbrev BilinE (n : ℕ) : Type := LocalCalderon.E n →L[ℝ] LocalCalderon.E n →L[ℝ] ℝ

instance instNormedAddCommGroupBilinE : NormedAddCommGroup (BilinE n) :=
  inferInstanceAs (NormedAddCommGroup (LocalCalderon.E n →L[ℝ] LocalCalderon.E n →L[ℝ] ℝ))
instance instNormedSpaceBilinE : NormedSpace ℝ (BilinE n) :=
  inferInstanceAs (NormedSpace ℝ (LocalCalderon.E n →L[ℝ] LocalCalderon.E n →L[ℝ] ℝ))

/-- Pre-composition in the first argument. -/
def precompL (n : ℕ) : (LocalCalderon.E n →L[ℝ] LocalCalderon.E n) →L[ℝ] BilinE n →L[ℝ] BilinE n :=
  (ContinuousLinearMap.compL ℝ (LocalCalderon.E n) (LocalCalderon.E n)
    (LocalCalderon.E n →L[ℝ] ℝ)).flip

/-- Swapping the arguments. -/
def flipL (n : ℕ) : BilinE n →L[ℝ] BilinE n :=
  (ContinuousLinearMap.flipₗᵢ ℝ (LocalCalderon.E n) (LocalCalderon.E n) ℝ).toContinuousLinearEquiv.toContinuousLinearMap

theorem flipL_apply (β : BilinE n) (v w : LocalCalderon.E n) : flipL n β v w = β w v := rfl

theorem precompL_apply (L : LocalCalderon.E n →L[ℝ] LocalCalderon.E n) (β : BilinE n)
    (v w : LocalCalderon.E n) : precompL n L β v w = β (L v) w := rfl

/-- Pull-back of bilinear forms: `(P L β) v w = β (L v) (L w)`. -/
def bilinPull (n : ℕ) [NeZero n] : PullOp n (BilinE n) where
  P L := (((flipL n).comp (precompL n L)).comp (flipL n)).comp (precompL n L)
  smooth := by
    have h1 : ContDiff ℝ ∞ (fun L : LocalCalderon.E n →L[ℝ] LocalCalderon.E n => precompL n L) :=
      (precompL n).contDiff
    exact ((contDiff_const.clm_comp h1).clm_comp contDiff_const).clm_comp h1
  comp L L' β := by
    ext v w
    rfl
  id β := by
    ext v w
    rfl

theorem bilinPull_apply (L : LocalCalderon.E n →L[ℝ] LocalCalderon.E n) (β : BilinE n)
    (v w : LocalCalderon.E n) : (bilinPull n).P L β v w = β (L v) (L w) := rfl

/-- A positive definite bilinear form is coercive. -/
theorem exists_coercive {β : LocalCalderon.E n →L[ℝ] LocalCalderon.E n →L[ℝ] ℝ} (hpos : ∀ v, v ≠ 0 → 0 < β v v) :
    ∃ C > 0, ∀ v, C * ‖v‖ ^ 2 ≤ β v v := by
  set S := Metric.sphere (0 : LocalCalderon.E n) 1
  have hS : IsCompact S := isCompact_sphere 0 1
  have hne : S.Nonempty := by
    refine ⟨LocalCalderon.axis (0 : Fin n), ?_⟩
    simp [S, LocalCalderon.axis]
  have hcont : ContinuousOn (fun v => β v v) S :=
    (β.continuous₂.comp (continuous_id.prodMk continuous_id)).continuousOn
  obtain ⟨v₀, hv₀S, hmin⟩ := hS.exists_isMinOn hne hcont
  have hv₀ : v₀ ≠ 0 := by
    intro h; rw [h] at hv₀S; simp [S] at hv₀S
  refine ⟨β v₀ v₀, hpos v₀ hv₀, fun v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set u := ‖v‖⁻¹ • v
    have hu : u ∈ S := by
      simp only [S, mem_sphere_iff_norm, sub_zero, u, norm_smul, norm_inv, norm_norm]
      field_simp
    have h1 : β v₀ v₀ ≤ β u u := hmin hu
    have h2 : β v v = ‖v‖ ^ 2 * β u u := by
      have : v = ‖v‖ • u := by
        simp only [u, smul_smul, mul_inv_cancel₀ hnv.ne', one_smul]
      conv_lhs => rw [this]
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
    rw [h2]
    nlinarith [sq_nonneg ‖v‖]

/-- Positive definiteness is an open condition. -/
theorem eventually_posDef {β₀ : LocalCalderon.E n →L[ℝ] LocalCalderon.E n →L[ℝ] ℝ}
    (hpos : ∀ v, v ≠ 0 → 0 < β₀ v v) :
    ∀ᶠ β : LocalCalderon.E n →L[ℝ] LocalCalderon.E n →L[ℝ] ℝ in 𝓝 β₀, ∀ v, v ≠ 0 → 0 < β v v := by
  obtain ⟨C, hC, hcoer⟩ := exists_coercive hpos
  filter_upwards [Metric.ball_mem_nhds β₀ hC] with β hβ v hv
  have hd : ‖β - β₀‖ < C := by rwa [Metric.mem_ball, dist_eq_norm] at hβ
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hb : |(β - β₀) v v| ≤ ‖β - β₀‖ * ‖v‖ * ‖v‖ := by
    rw [← Real.norm_eq_abs]; exact (β - β₀).le_opNorm₂ v v
  have hsplit : β v v = β₀ v v + (β - β₀) v v := by
    simp only [sub_apply]; ring
  have := hcoer v
  have h3 : ‖β - β₀‖ * ‖v‖ * ‖v‖ < C * ‖v‖ ^ 2 := by
    have : 0 < ‖v‖ * ‖v‖ := mul_pos hnv hnv
    nlinarith
  rw [hsplit]
  nlinarith [neg_abs_le ((β - β₀) v v)]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M]

local notation "J" => 𝓡∂ n

/-- The hom-bundle trivialization of a bilinear field, read through frames. -/
theorem triv_bilin_apply (h : ∀ x : M, TangentSpace J x →L[ℝ] TangentSpace J x →L[ℝ] ℝ)
    (x₀ x : M) (hx : x ∈ (chartAt (EuclideanHalfSpace n) x₀).source) (v w : LocalCalderon.E n) :
    (trivializationAt (LocalCalderon.E n →L[ℝ] LocalCalderon.E n →L[ℝ] ℝ)
      (fun x : M => TangentSpace J x →L[ℝ] TangentSpace J x →L[ℝ] ℝ) x₀ ⟨x, h x⟩).2 v w =
    h x (frameL x₀ (extChartAt J x₀ x) v) (frameL x₀ (extChartAt J x₀ x) w) := by
  have hs : ∀ u, (trivializationAt (LocalCalderon.E n) (TangentSpace J) x₀).symm x u =
      frameL x₀ (extChartAt J x₀ x) u := by
    intro u
    have h1 := congrArg (fun L => L u) (TangentBundle.symmL_trivializationAt (I := J) hx)
    have h2 := (trivializationAt (LocalCalderon.E n) (TangentSpace J) x₀).symmL_apply (R := ℝ)
      (b := x) (by simpa using hx) u
    exact h2.symm.trans h1
  simp only [hom_trivializationAt_apply]
  rw [inCoordinates_apply_eq₂ (by simpa using hx) (by simpa using hx) (by simp)]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization]
  rw [hs, hs]
  rfl

theorem triv_bilin_eq (h : ∀ x : M, TangentSpace J x →L[ℝ] TangentSpace J x →L[ℝ] ℝ)
    (x₀ x : M) (hx : x ∈ (chartAt (EuclideanHalfSpace n) x₀).source) :
    (trivializationAt (LocalCalderon.E n →L[ℝ] LocalCalderon.E n →L[ℝ] ℝ)
      (fun x : M => TangentSpace J x →L[ℝ] TangentSpace J x →L[ℝ] ℝ) x₀ ⟨x, h x⟩).2 =
    fieldRep (bilinPull n) (fun y => (h y : BilinE n)) x₀ (extChartAt J x₀ x) := by
  ext v w
  rw [triv_bilin_apply h x₀ x hx v w]
  have hl := (extChartAt J x₀).left_inv (by simpa using hx : x ∈ (extChartAt J x₀).source)
  simp only [fieldRep]
  rw [hl]
  exact (bilinPull_apply _ _ v w).symm

/-- A metric is smooth in the chart sense. -/
theorem smoothOn_of_metric (g : Metric n M) :
    SmoothOn (bilinPull n) (fun y => (g.inner y : BilinE n)) univ := by
  intro p
  rw [preimage_univ, inter_univ]
  set σ : M → BilinE n := fun x =>
    (trivializationAt (LocalCalderon.E n →L[ℝ] LocalCalderon.E n →L[ℝ] ℝ)
      (fun x : M => TangentSpace J x →L[ℝ] TangentSpace J x →L[ℝ] ℝ) p ⟨x, g.inner x⟩).2
  have hσ : ContMDiffOn J 𝓘(ℝ, BilinE n) ∞ σ (chartAt (EuclideanHalfSpace n) p).source := by
    have h := ((trivializationAt (LocalCalderon.E n →L[ℝ] LocalCalderon.E n →L[ℝ] ℝ)
      (fun x : M => TangentSpace J x →L[ℝ] TangentSpace J x →L[ℝ] ℝ) p).contMDiffOn_section_baseSet_iff
        (IB := J) (n := ∞) (s := fun x => g.inner x)).mp g.contMDiff.contMDiffOn
    refine h.mono fun x hx => ?_
    simp only [hom_trivializationAt_baseSet, Trivial.fiberBundle_trivializationAt',
      Trivial.trivialization_baseSet, inter_univ, TangentBundle.trivializationAt_baseSet]
    exact ⟨hx, hx⟩
  have hc := (contMDiffOn_iff.mp hσ).2 p (0 : BilinE n)
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_source,
    preimage_univ, inter_univ, Function.id_comp] at hc
  refine (hc.mono fun z hz => ⟨hz, ?_⟩).congr fun z hz => ?_
  · have := (extChartAt J p).map_target hz
    rwa [extChartAt_source] at this
  · have hzs : (extChartAt J p).symm z ∈ (chartAt (EuclideanHalfSpace n) p).source := by
      have := (extChartAt J p).map_target hz
      rwa [extChartAt_source] at this
    simp only [Function.comp, σ]
    rw [triv_bilin_eq _ p _ hzs, (extChartAt J p).right_inv hz]

/-- **Metric from smooth chart coefficients.** -/
def mkMetric (h : M → BilinE n) (hsymm : ∀ x v w, h x v w = h x w v)
    (hpos : ∀ x v, v ≠ 0 → 0 < h x v v) (hsm : SmoothOn (bilinPull n) h univ) : Metric n M where
  inner x := h x
  symm := hsymm
  pos := hpos
  isVonNBounded x := by
    obtain ⟨C, hC, hcoer⟩ := exists_coercive (hpos x)
    refine (NormedSpace.isVonNBounded_ball ℝ (LocalCalderon.E n) (Real.sqrt (1 / C))).subset ?_
    intro v hv
    replace hv : h x v v < 1 := hv
    rw [mem_ball_zero_iff, Real.lt_sqrt (norm_nonneg _), lt_div_iff₀' hC]
    exact lt_of_le_of_lt (hcoer v) hv
  contMDiff := by
    intro x₀
    refine (contMDiffAt_section_iff (IB := J) (n := ∞)
      (F := BilinE n) (E := fun x : M => TangentSpace J x →L[ℝ] TangentSpace J x →L[ℝ] ℝ)
      (s := fun x => (h x : TangentSpace J x →L[ℝ] TangentSpace J x →L[ℝ] ℝ)) x₀).2 ?_
    have hrep : ContDiffOn ℝ ∞ (fieldRep (bilinPull n) h x₀) (extChartAt J x₀).target := by
      have := hsm x₀; rwa [preimage_univ, inter_univ] at this
    have hσ : ContMDiffOn J 𝓘(ℝ, BilinE n) ∞ (fun x => fieldRep (bilinPull n) h x₀ (extChartAt J x₀ x))
        (extChartAt J x₀).source := by
      have h2 : ContMDiffOn J 𝓘(ℝ, LocalCalderon.E n) ∞ (extChartAt J x₀) (extChartAt J x₀).source := by
        have := contMDiffOn_extChartAt (I := J) (x := x₀) (n := ∞)
        rwa [← extChartAt_source (I := J)] at this
      exact (contMDiffOn_iff_contDiffOn.mpr hrep).comp h2 (fun y hy => (extChartAt J x₀).map_source hy)
    have hat := hσ.contMDiffAt ((isOpen_extChartAt_source x₀).mem_nhds (mem_extChartAt_source x₀))
    refine hat.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_extChartAt_source (I := J) x₀).mem_nhds (mem_extChartAt_source x₀)] with x hx
    rw [extChartAt_source] at hx
    exact triv_bilin_eq (fun y => h y) x₀ x hx

theorem mkMetric_inner (h : M → BilinE n) (hsymm : ∀ x v w, h x v w = h x w v)
    (hpos : ∀ x v, v ≠ 0 → 0 < h x v v) (hsm : SmoothOn (bilinPull n) h univ) (x : M) :
    (mkMetric h hsymm hpos hsm).inner x = h x := rfl

end LocalCalderon.Global.Cap
