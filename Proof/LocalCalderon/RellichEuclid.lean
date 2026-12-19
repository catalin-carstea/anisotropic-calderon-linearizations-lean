module

public import Proof.LocalCalderon.Geometry
import Mathlib
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov

/-! Euclidean compactness for compactly supported first-order Sobolev data on `E n`,
reduced to Tau Ceti's Rellich--Kondrachov theorem on a ball. -/

@[expose] public section
noncomputable section
namespace LocalCalderon
open Set MeasureTheory TopologicalSpace Filter Metric
open scoped ContDiff Topology ENNReal

/-- Real-valued Rellich compactness on a ball: bounded `L²` data with bounded `L²`
weak partials along the axes have a subsequence converging in `L²` of the ball. -/
theorem rellich_real {n : ℕ} [NeZero n] (R : ℝ) (u : ℕ → E n → ℝ)
    (g : ℕ → Fin n → E n → ℝ) (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hu : ∀ k, MemLp (u k) 2 volume) (hg : ∀ k i, MemLp (g k i) 2 volume)
    (hder : ∀ k i, TauCeti.HasWeakLineDerivOn volume (⊤ : Opens (E n)) (u k) (g k i) (axis i))
    (hbu : ∀ k, eLpNorm (u k) 2 volume ≤ C) (hbg : ∀ k i, eLpNorm (g k i) 2 volume ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z : E n → ℝ, MemLp z 2 (volume.restrict (ball (0 : E n) R)) ∧
      Tendsto (fun k => eLpNorm (u (φ k) - z) 2 (volume.restrict (ball (0 : E n) R)))
        atTop (𝓝 0) := by
  classical
  let B : Opens (E n) := ⟨ball (0 : E n) R, isOpen_ball⟩
  let b : Module.Basis (Fin n) ℝ (E n) := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let c : Fin n → (E n →L[ℝ] ℝ) := fun i => (b.coord i).toContinuousLinearMap
  have hc1 : ∀ i, ‖c i‖ ≤ 1 := by
    intro i
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    simp only [c, b, one_mul]
    simpa using PiLp.norm_apply_le x i
  let D : ℕ → E n → E n →L[ℝ] ℝ := fun k x => ∑ i, (c i).smulRight (g k i x)
  have hbi : ∀ i, b i = axis i := fun i => by simp [b, axis]
  have hDder : ∀ k, TauCeti.HasWeakFDerivOn volume B (u k) (D k) := fun k =>
    b.hasWeakFDerivOn_sum_smulRight
      (((hu k).locallyIntegrable (by norm_num)).locallyIntegrableOn _)
      (fun i => by
        have := (hder k i).mono (le_top : B ≤ ⊤)
        rwa [← hbi i] at this)
  have hDbound : ∀ k x, ‖D k x‖ ≤ ∑ i, ‖g k i x‖ := fun k x => by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_of_le_one_left (norm_nonneg _) (hc1 i)
  have hDmeas : ∀ k, AEStronglyMeasurable (D k) volume := fun k => by
    have h := Finset.aestronglyMeasurable_sum (μ := volume) Finset.univ
      (f := fun i x => (c i).smulRight (g k i x)) fun i _ =>
      ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (E n) ℝ (c i)).continuous.comp_aestronglyMeasurable
        (hg k i).aestronglyMeasurable)
    convert h using 1
    ext x
    simp [D]
  have hDsum : ∀ k, eLpNorm (D k) 2 volume ≤ n * C := fun k => by
    calc eLpNorm (D k) 2 volume ≤ eLpNorm (fun x => ∑ i, ‖g k i x‖) 2 volume := by
          exact eLpNorm_mono_ae_real (hDmeas k) (Eventually.of_forall (hDbound k))
      _ ≤ ∑ i, eLpNorm (fun x => ‖g k i x‖) 2 volume := by
          have := eLpNorm_sum_le (μ := volume) (p := 2) (s := Finset.univ)
            (f := fun i x => ‖g k i x‖) (by norm_num)
          simpa [Finset.sum_fn] using this
      _ ≤ ∑ i : Fin n, C := Finset.sum_le_sum fun i _ => by
          rw [eLpNorm_norm _ (hg k i).aestronglyMeasurable]; exact hbg k i
      _ = n * C := by simp
  have hDmem : ∀ k, MemLp (D k) 2 (volume.restrict (B : Set (E n))) := fun k => by
    exact MemLp.restrict _ ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
      (lt_of_le_of_lt (hDsum k) (ENNReal.mul_lt_top (by simp) hC.lt_top)))
  choose v hv1 hv2 using fun k => TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    (mu := volume) (Omega := B) (p := 2) ((hu k).restrict (B : Set (E n))) (hDmem k) (hDder k)
  have hven : ∀ k, ‖v k‖ₑ ≤ C + n * C := fun k => by
    refine (TauCeti.W1p.enorm_le_eLpNorm_add_eLpNorm_of_ae_eq (hv1 k) (hv2 k)).trans ?_
    exact add_le_add ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hbu k))
      ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hDsum k))
  set K : ℝ := (C + n * C).toReal with hK
  have hCn : C + n * C ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hC, ENNReal.mul_ne_top (by simp) hC⟩
  have hvn : ∀ k, ‖v k‖ ≤ K := fun k => by
    exact (ENNReal.ofReal_le_iff_le_toReal hCn).1 ((ofReal_norm (v k)).le.trans (hven k))
  have hcpt := (isCompactOperator_iff_isCompact_closure_image_ball
    (TauCeti.W1p.value (mu := volume) (Omega := B) (p := 2)).toLinearMap
    (r := K + 1) (by positivity)).1
    (TauCeti.W1p.isCompactOperator_value_ball (p := 2) (0 : E n) R)
  obtain ⟨z, -, ψ, hψ, hz⟩ := hcpt.tendsto_subseq fun k =>
    subset_closure ⟨v k, mem_ball_zero_iff.2 ((hvn k).trans_lt (lt_add_one K)), rfl⟩
  refine ⟨ψ, hψ, (z : E n → ℝ), Lp.memLp z, ?_⟩
  have := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hz
  refine this.congr fun j => ?_
  refine eLpNorm_congr_ae ?_
  filter_upwards [hv1 (ψ j)] with x hx
  simp [hx]


theorem eLpNorm_le_re_add_im {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : α → ℂ)
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ≤ eLpNorm (fun x => (f x).re) 2 μ + eLpNorm (fun x => (f x).im) 2 μ := by
  have hre : AEStronglyMeasurable (fun x => (f x).re) μ :=
    Complex.continuous_re.comp_aestronglyMeasurable hf
  have him : AEStronglyMeasurable (fun x => (f x).im) μ :=
    Complex.continuous_im.comp_aestronglyMeasurable hf
  calc eLpNorm f 2 μ ≤ eLpNorm (fun x => ‖(f x).re‖ + ‖(f x).im‖) 2 μ :=
        eLpNorm_mono_ae_real hf (Eventually.of_forall fun x => by
          simpa [Real.norm_eq_abs] using Complex.norm_le_abs_re_add_abs_im (f x))
    _ ≤ eLpNorm (fun x => ‖(f x).re‖) 2 μ + eLpNorm (fun x => ‖(f x).im‖) 2 μ :=
        eLpNorm_add_le (by norm_num)
    _ = _ := by rw [eLpNorm_norm _ hre, eLpNorm_norm _ him]

/-- Complex-valued Rellich compactness for data supported in a ball. -/
theorem rellich_euclid {n : ℕ} [NeZero n] (R : ℝ) (w : ℕ → E n → ℂ)
    (d : ℕ → Fin n → E n → ℂ) (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hsupp : ∀ k y, y ∉ ball (0 : E n) R → w k y = 0)
    (hw : ∀ k, MemLp (w k) 2 volume) (hd : ∀ k i, MemLp (d k i) 2 volume)
    (hder : ∀ k i, TauCeti.HasWeakLineDerivOn volume (⊤ : Opens (E n)) (w k) (d k i) (axis i))
    (hbw : ∀ k, eLpNorm (w k) 2 volume ≤ C) (hbd : ∀ k i, eLpNorm (d k i) 2 volume ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z : E n → ℂ, MemLp z 2 volume ∧
      Tendsto (fun k => eLpNorm (w (φ k) - z) 2 volume) atTop (𝓝 0) := by
  classical
  have hre : ∀ (f : E n → ℂ), MemLp f 2 volume →
      eLpNorm (fun x => (f x).re) 2 volume ≤ eLpNorm f 2 volume := fun f hf =>
    eLpNorm_mono (Complex.continuous_re.comp_aestronglyMeasurable hf.aestronglyMeasurable)
      fun x => by simpa using Complex.abs_re_le_norm (f x)
  have him : ∀ (f : E n → ℂ), MemLp f 2 volume →
      eLpNorm (fun x => (f x).im) 2 volume ≤ eLpNorm f 2 volume := fun f hf =>
    eLpNorm_mono (Complex.continuous_im.comp_aestronglyMeasurable hf.aestronglyMeasurable)
      fun x => by simpa using Complex.abs_im_le_norm (f x)
  have hderRe : ∀ k i, TauCeti.HasWeakLineDerivOn volume (⊤ : Opens (E n))
      (fun x => (w k x).re) (fun x => (d k i x).re) (axis i) := fun k i =>
    (hder k i).clm_comp Complex.reCLM
  have hderIm : ∀ k i, TauCeti.HasWeakLineDerivOn volume (⊤ : Opens (E n))
      (fun x => (w k x).im) (fun x => (d k i x).im) (axis i) := fun k i =>
    (hder k i).clm_comp Complex.imCLM
  obtain ⟨φ₁, hφ₁, z₁, hz₁, hz₁t⟩ := rellich_real R (fun k x => (w k x).re)
    (fun k i x => (d k i x).re) C hC (fun k => (hw k).re) (fun k i => (hd k i).re) hderRe
    (fun k => (hre _ (hw k)).trans (hbw k)) (fun k i => (hre _ (hd k i)).trans (hbd k i))
  obtain ⟨φ₂, hφ₂, z₂, hz₂, hz₂t⟩ := rellich_real R (fun k x => (w (φ₁ k) x).im)
    (fun k i x => (d (φ₁ k) i x).im) C hC (fun k => (hw _).im) (fun k i => (hd _ i).im)
    (fun k i => hderIm _ i)
    (fun k => (him _ (hw _)).trans (hbw _)) (fun k i => (him _ (hd _ i)).trans (hbd _ i))
  set B : Set (E n) := ball (0 : E n) R with hB
  have hBm : MeasurableSet B := isOpen_ball.measurableSet
  let zc : E n → ℂ := fun y => (z₁ y : ℂ) + (z₂ y : ℂ) * Complex.I
  have hzc : MemLp zc 2 (volume.restrict B) :=
    (Complex.ofRealCLM.comp_memLp' hz₁).add
      ((Complex.ofRealCLM.comp_memLp' hz₂).mul_const Complex.I)
  refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, B.indicator zc, ?_, ?_⟩
  · exact (memLp_indicator_iff_restrict hBm.nullMeasurableSet).2 hzc
  · have hA := (hz₁t.comp hφ₂.tendsto_atTop).add hz₂t
    rw [add_zero] at hA
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hA
      (fun _ => bot_le) fun k => ?_
    simp only [Function.comp_apply]
    set m := φ₁ (φ₂ k)
    have hind : w m - B.indicator zc = B.indicator (w m - zc) := by
      ext y
      by_cases hy : y ∈ B
      · simp [hy]
      · simp [hy, hsupp m y hy]
    have hwr : MemLp (w m) 2 (volume.restrict B) := (hw m).restrict B
    rw [hind, eLpNorm_indicator_eq_eLpNorm_restrict hBm.nullMeasurableSet]
    refine (eLpNorm_le_re_add_im _ (hwr.aestronglyMeasurable.sub hzc.aestronglyMeasurable)).trans ?_
    refine add_le_add (le_of_eq (eLpNorm_congr_ae ?_)) (le_of_eq (eLpNorm_congr_ae ?_))
    · filter_upwards with x
      simp [zc]
    · filter_upwards with x
      simp [zc]

end LocalCalderon
