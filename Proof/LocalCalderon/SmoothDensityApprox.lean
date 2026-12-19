module

public import Proof.LocalCalderon.Geometry
import Mathlib
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Analysis.Sobolev.Mollification.GraphNorm
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.Basic
import TauCeti.MeasureTheory.Function.Lp.Translation

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon.SmoothDens
open Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal Manifold

variable {n : ℕ} [NeZero n]

theorem exists_cutoff {K V : Set (E n)} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ θ : E n → ℝ, ContDiff ℝ ∞ θ ∧ (∀ᶠ y in 𝓝ˢ K, θ y = 1) ∧ HasCompactSupport θ ∧
      tsupport θ ⊆ V ∧ ∀ y, θ y ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨θ, h, h1, hc, hs, hI⟩ := hK.exists_contMDiff_one_nhds_tsupport_subset 𝓘(ℝ, E n) hV hKV
  exact ⟨θ, contMDiff_iff_contDiff.mp h, h1, hc, hs, hI⟩

theorem cutoff_tendsto {θ : E n → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
    {K : Set (E n)} (hθ1 : ∀ᶠ y in 𝓝ˢ K, θ y = 1) (hθI : ∀ y, θ y ∈ Icc (0 : ℝ) 1)
    {F : E n → ℂ} {G : Fin n → E n → ℂ} (hFm : AEStronglyMeasurable F volume)
    (hGm : ∀ i, AEStronglyMeasurable (G i) volume)
    (hF : ∀ y ∉ K, F y = 0) (hG : ∀ i, ∀ y ∉ K, G i y = 0)
    (ψ : ℕ → E n → ℂ) (hψ : ∀ k, ContDiff ℝ ∞ (ψ k))
    (h0 : Tendsto (fun k => eLpNorm (ψ k - F) 2 volume) atTop (𝓝 0))
    (h1 : ∀ i, Tendsto (fun k => eLpNorm (fun y => fderiv ℝ (ψ k) y (axis i) - G i y) 2 volume)
      atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm ((fun y => θ y • ψ k y) - F) 2 volume) atTop (𝓝 0) ∧
    ∀ i, Tendsto (fun k => eLpNorm
      (fun y => fderiv ℝ (fun z => θ z • ψ k z) y (axis i) - G i y) 2 volume) atTop (𝓝 0) := by
  have hθ1' : ∀ y ∈ K, θ y = 1 := fun y hy => hθ1.self_of_nhdsSet y hy
  have hFθ : ∀ y, θ y • F y = F y := fun y => by
    by_cases hy : y ∈ K
    · rw [hθ1' y hy, one_smul]
    · rw [hF y hy, smul_zero]
  have hGθ : ∀ i y, θ y • G i y = G i y := fun i y => by
    by_cases hy : y ∈ K
    · rw [hθ1' y hy, one_smul]
    · rw [hG i y hy, smul_zero]
  have hdθ : ∀ y ∈ K, fderiv ℝ θ y = 0 := fun y hy => by
    have : θ =ᶠ[𝓝 y] fun _ => (1 : ℝ) := hθ1.filter_mono (nhds_le_nhdsSet hy)
    rw [this.fderiv_eq]; exact (hasFDerivAt_const (1 : ℝ) y).fderiv
  have hdθF : ∀ i y, fderiv ℝ θ y (axis i) • F y = 0 := fun i y => by
    by_cases hy : y ∈ K
    · rw [hdθ y hy]; simp
    · rw [hF y hy, smul_zero]
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ y, ‖fderiv ℝ θ y‖ ≤ C :=
    (hθ.continuous_fderiv (by simp)).bounded_above_of_compact_support (hθc.fderiv (𝕜 := ℝ))
  have hax : ∀ i : Fin n, ‖(axis i : E n)‖ = 1 := fun i => by simp [axis]
  have hCi : ∀ i y, ‖fderiv ℝ θ y (axis i)‖ ≤ C := fun i y => by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [hax, mul_one]; exact hC y
  have hθc' : Continuous θ := hθ.continuous
  have hcont : ∀ k, Continuous fun y => θ y • ψ k y := fun k => hθc'.smul (hψ k).continuous
  refine ⟨?_, fun i => ?_⟩
  · have hb : ∀ k, eLpNorm ((fun y => θ y • ψ k y) - F) 2 volume ≤
        ENNReal.ofReal 1 * eLpNorm (ψ k - F) 2 volume := fun k => by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((hcont k).aestronglyMeasurable.sub hFm) ?_ 2
      refine Eventually.of_forall fun y => ?_
      have : θ y • ψ k y - F y = θ y • (ψ k y - F y) := by rw [smul_sub, hFθ]
      simp only [Pi.sub_apply]
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hθI y).1]
      exact mul_le_mul_of_nonneg_right (hθI y).2 (norm_nonneg _)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun k => bot_le) hb
    have := ENNReal.Tendsto.const_mul h0 (Or.inr (ENNReal.ofReal_ne_top (r := 1)))
    simpa using this
  · have hdiff : ∀ k y, fderiv ℝ (fun z => θ z • ψ k z) y (axis i) - G i y =
        θ y • (fderiv ℝ (ψ k) y (axis i) - G i y) +
          fderiv ℝ θ y (axis i) • (ψ k y - F y) := by
      intro k y
      have hd : HasFDerivAt (fun z => θ z • ψ k z)
          (θ y • fderiv ℝ (ψ k) y + (fderiv ℝ θ y).smulRight (ψ k y)) y :=
        (hθ.differentiable (by simp) y).hasFDerivAt.smul
          (((hψ k).differentiable (by simp)) y).hasFDerivAt
      rw [hd.fderiv]
      have e : (θ y • fderiv ℝ (ψ k) y + (fderiv ℝ θ y).smulRight (ψ k y)) (axis i) =
          θ y • fderiv ℝ (ψ k) y (axis i) + fderiv ℝ θ y (axis i) • ψ k y := rfl
      rw [e]
      have := hdθF i y
      rw [smul_sub, smul_sub, hGθ, this]
      abel
    have hA : ∀ k, AEStronglyMeasurable
        (fun y => θ y • (fderiv ℝ (ψ k) y (axis i) - G i y)) volume := fun k =>
      hθc'.aestronglyMeasurable.smul
        ((((hψ k).continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable.sub
          (hGm i))
    have hB : ∀ k, AEStronglyMeasurable
        (fun y => fderiv ℝ θ y (axis i) • (ψ k y - F y)) volume := fun k =>
      (((hθ.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable).smul
        ((hψ k).continuous.aestronglyMeasurable.sub hFm)
    have hb : ∀ k, eLpNorm (fun y => fderiv ℝ (fun z => θ z • ψ k z) y (axis i) - G i y) 2 volume ≤
        ENNReal.ofReal 1 * eLpNorm (fun y => fderiv ℝ (ψ k) y (axis i) - G i y) 2 volume +
        ENNReal.ofReal C * eLpNorm (ψ k - F) 2 volume := fun k => by
      have e : (fun y => fderiv ℝ (fun z => θ z • ψ k z) y (axis i) - G i y) =
          (fun y => θ y • (fderiv ℝ (ψ k) y (axis i) - G i y)) +
          (fun y => fderiv ℝ θ y (axis i) • (ψ k y - F y)) := funext (hdiff k)
      rw [e]
      refine (eLpNorm_add_le (by norm_num)).trans (add_le_add ?_ ?_)
      · refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hA k) (Eventually.of_forall fun y => ?_) 2
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hθI y).1]
        exact mul_le_mul_of_nonneg_right (hθI y).2 (norm_nonneg _)
      · refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hB k) (Eventually.of_forall fun y => ?_) 2
        simp only [Pi.sub_apply]
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hCi i y) (norm_nonneg _)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun k => bot_le) hb
    have h2 := ENNReal.Tendsto.const_mul (h1 i) (Or.inr (ENNReal.ofReal_ne_top (r := 1)))
    have h3 := ENNReal.Tendsto.const_mul h0 (Or.inr (ENNReal.ofReal_ne_top (r := C)))
    simpa using h2.add h3

/-- Smooth compactly supported functions with support in the open half-space approximate in the
graph norm a `W^{1,2}(ℝⁿ)` function with compact support in the closed half-space. -/
theorem approx_whole {K : Set (E n)} (hK : IsCompact K) (hK0 : ∀ y ∈ K, 0 ≤ y 0)
    {U : Set (E n)} (hU : IsOpen U) (hKU : K ⊆ U)
    {f : E n → ℂ} {g : Fin n → E n → ℂ}
    (hf : MemLp f 2 volume) (hg : ∀ i, MemLp (g i) 2 volume)
    (hfK : ∀ y ∉ K, f y = 0) (hgK : ∀ i, ∀ y ∉ K, g i y = 0)
    (hw : ∀ i, TauCeti.HasWeakLineDerivOn volume ⊤ f (g i) (axis i)) {η : ℝ} (hη : 0 < η) :
    ∃ φ : E n → ℂ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ U ∩ {y | 0 < y 0} ∧
      eLpNorm (φ - f) 2 volume < ENNReal.ofReal η ∧
      ∀ i, eLpNorm (fun y => fderiv ℝ φ y (axis i) - g i y) 2 volume < ENNReal.ofReal η := by
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_thickening_subset_open hU hKU
  have hhalf : 0 < η / 2 := by positivity
  -- the shifted data
  set sh : ℝ → E n := fun ε => -(ε • (axis (0 : Fin n) : E n)) with hsh
  have hsh0 : Tendsto sh (𝓝[>] 0) (𝓝 0) := by
    have : Continuous sh := by fun_prop
    have h := this.tendsto 0
    simp only [hsh, zero_smul, neg_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hT : ∀ F : E n → ℂ, MemLp F 2 volume →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), eLpNorm (fun y => F (y + sh ε) - F y) 2 volume <
        ENNReal.ofReal (η / 2) := by
    intro F hF
    have h := (hF.tendsto_eLpNorm_comp_add_sub (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
    exact (h.comp hsh0).eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hhalf))
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < δ ∧
      eLpNorm (fun y => f (y + sh ε) - f y) 2 volume < ENNReal.ofReal (η / 2) ∧
      ∀ i, eLpNorm (fun y => g i (y + sh ε) - g i y) 2 volume < ENNReal.ofReal (η / 2) := by
    have e1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := eventually_mem_nhdsWithin
    have e2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < δ := by filter_upwards [Ioo_mem_nhdsGT hδ] with x hx; exact hx.2
    have e4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, eLpNorm (fun y => g i (y + sh ε) - g i y) 2 volume <
        ENNReal.ofReal (η / 2) := eventually_all.2 fun i => hT (g i) (hg i)
    exact e1.and (e2.and ((hT f hf).and e4))
  obtain ⟨ε, hε0, hεδ, hfε, hgε⟩ := hev.exists
  have hmp : MeasurePreserving (fun y : E n => y + sh ε) volume volume :=
    measurePreserving_add_right volume (sh ε)
  set fε : E n → ℂ := fun y => f (y + sh ε) with hfε_def
  set gε : Fin n → E n → ℂ := fun i y => g i (y + sh ε) with hgε_def
  have hfεL : MemLp fε 2 volume := hf.comp_measurePreserving hmp
  have hgεL : ∀ i, MemLp (gε i) 2 volume := fun i => (hg i).comp_measurePreserving hmp
  have hwε : ∀ i, TauCeti.HasWeakLineDerivOn volume ⊤ fε (gε i) (axis i) := fun i =>
    (hw i).comp_add_right (V := ⊤) (h := sh ε) (fun _ _ => by simp)
  set Kε : Set (E n) := (fun y => y + ε • (axis (0 : Fin n) : E n)) '' K with hKε
  have hKεc : IsCompact Kε := hK.image (by fun_prop)
  have hfεK : ∀ y ∉ Kε, fε y = 0 := fun y hy => by
    apply hfK
    intro hyK
    apply hy
    refine ⟨y + sh ε, hyK, ?_⟩
    simp [hsh]
  have hgεK : ∀ i, ∀ y ∉ Kε, gε i y = 0 := fun i y hy => by
    apply hgK i
    intro hyK
    apply hy
    refine ⟨y + sh ε, hyK, ?_⟩
    simp [hsh]
  have hKεV : Kε ⊆ U ∩ {y | 0 < y 0} := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨hthick ?_, ?_⟩
    · rw [Metric.mem_thickening_iff]
      refine ⟨z, hz, ?_⟩
      rw [dist_eq_norm]
      simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
      simp [axis, hεδ]
    · have := hK0 z hz
      simp [axis]
      linarith
  have hVo : IsOpen (U ∩ {y : E n | 0 < y 0}) := hU.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin n) : E n →L[ℝ] ℝ).continuous)
  obtain ⟨θ, hθ, hθ1, hθc, hθV, hθI⟩ := exists_cutoff hKεc hVo hKεV
  -- smooth compactly supported approximation of the shifted data
  obtain ⟨u, hu, hu0, hA⟩ := hfεL.exists_seq_contDiff_hasCompactSupport_tendsto_graph
    (Y := ℂ) (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have hu1 : ∀ i, Tendsto (fun k => eLpNorm (fun y => fderiv ℝ (u k) y (axis i) - gε i y) 2 volume)
      atTop (𝓝 0) := by
    intro i
    have := hA (N := 1) (fun _ => 1) (fun _ _ => axis i) (fun _ => ContinuousLinearMap.id ℝ ℂ)
      (hgεL i) (fun φ hφ hφc => by
        have h := (hwε i).integral_lineDeriv_smul_eq_neg_integral_smul ⟨φ, hφ, hφc, subset_univ _⟩
        simp only [TestFunction.coe_mk] at h
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          iteratedFDeriv_one_apply, ContinuousLinearMap.id_apply, pow_one, neg_smul, one_smul]
        have e : ∀ x, lineDeriv ℝ φ x (axis i) = fderiv ℝ φ x (axis i) := fun x =>
          ((hφ.differentiable (by simp)) x).lineDeriv_eq_fderiv
        simp only [e] at h
        rw [h, neg_neg])
    refine this.congr fun k => ?_
    congr 1
    funext y
    simp
  obtain ⟨hc0, hc1⟩ := cutoff_tendsto hθ hθc hθ1 hθI hfεL.aestronglyMeasurable (fun i => (hgεL i).aestronglyMeasurable) hfεK hgεK u
    (fun k => (hu k).1) hu0 hu1
  have hlt : ∀ᶠ k in atTop, eLpNorm ((fun y => θ y • u k y) - fε) 2 volume <
      ENNReal.ofReal (η / 2) ∧ ∀ i, eLpNorm
      (fun y => fderiv ℝ (fun z => θ z • u k z) y (axis i) - gε i y) 2 volume <
        ENNReal.ofReal (η / 2) := by
    refine ((hc0.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hhalf))).and ?_)
    exact eventually_all.2 fun i => (hc1 i).eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hhalf))
  obtain ⟨k, hk0, hk1⟩ := hlt.exists
  have hsum : ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) = ENNReal.ofReal η := by
    rw [← ENNReal.ofReal_add hhalf.le hhalf.le]; congr 1; ring
  refine ⟨fun y => θ y • u k y, hθ.smul (hu k).1, (by exact (hu k).2.smul_left (f := θ)), ?_, ?_, fun i => ?_⟩
  · exact (tsupport_smul_subset_left _ _).trans (hθV)
  · have e : ((fun y => θ y • u k y) - f) = ((fun y => θ y • u k y) - fε) + (fun y => f (y + sh ε) - f y) := by
      funext y; simp [hfε_def]
    rw [e]
    refine (eLpNorm_add_le (by norm_num)).trans_lt ?_
    rw [← hsum]
    exact ENNReal.add_lt_add hk0 hfε
  · have e : (fun y => fderiv ℝ (fun z => θ z • u k z) y (axis i) - g i y) =
        (fun y => fderiv ℝ (fun z => θ z • u k z) y (axis i) - gε i y) +
          (fun y => g i (y + sh ε) - g i y) := by
      funext y; simp [hgε_def]
    rw [e]
    refine (eLpNorm_add_le (by norm_num)).trans_lt ?_
    rw [← hsum]
    exact ENNReal.add_lt_add (hk1 i) (hgε i)

end LocalCalderon.SmoothDens
