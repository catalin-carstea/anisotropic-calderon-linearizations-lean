module

public import Proof.LocalCalderon.DirichletDefs
public import Proof.LocalCalderon.Frames
public import Proof.LocalCalderon.Volume
public import Proof.LocalCalderon.RellichBounds
public import Proof.LocalCalderon.RellichChart
public import Proof.LocalCalderon.RellichEuclid
public import Proof.LocalCalderon.RellichMeasure
import Mathlib

/-! Estimates and compactness on one cutoff chart piece. -/

@[expose] public section
noncomputable section
namespace LocalCalderon
open Set MeasureTheory Filter Metric
open scoped ContDiff Manifold Topology ENNReal

theorem enorm_sq_eq {F : Type*} [NormedAddCommGroup F] (z : F) :
    ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem eLpNorm_two_pow {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  have := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := f) (p := 2) (by norm_num) hf
  simpa using this

theorem eLpNorm_two_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : AEStronglyMeasurable f μ) {X : ℝ≥0∞}
    (h : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ ≤ X) : eLpNorm f 2 μ ≤ X ^ (1 / 2 : ℝ) := by
  have h1 : eLpNorm f 2 μ ^ 2 ≤ X := (eLpNorm_two_pow hf).le.trans h
  calc eLpNorm f 2 μ = (eLpNorm f 2 μ ^ 2) ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    _ ≤ X ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow h1 (by norm_num)

theorem eLpNorm_two_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : AEStronglyMeasurable f μ) : eLpNorm f 2 μ = (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  rw [← eLpNorm_two_pow hf, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

theorem memLp_two_of_lintegral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : AEStronglyMeasurable f μ) {X : ℝ≥0∞} (hX : X ≠ ⊤)
    (h : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ ≤ X) : MemLp f 2 μ := by
  refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
  exact lt_of_le_of_lt (eLpNorm_two_le hf h) (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hX)


section Chart

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

local notation "J" => 𝓡∂ n

variable (n) in
/-- The open set of the model space cutting out the chart target. -/
def chartO (p : M) : Set (E n) := (𝓡∂ n).symm ⁻¹' (chartAt (EuclideanHalfSpace n) p).target

theorem isOpen_chartO (p : M) : IsOpen (chartO n p) := by
  unfold chartO
  exact (chartAt (EuclideanHalfSpace n) p).open_target.preimage (𝓡∂ n).continuous_symm

theorem hs_eq_range : hs n = range (𝓡∂ n) :=
  (range_modelWithCornersEuclideanHalfSpace n).symm

theorem target_eq (p : M) : (extChartAt J p).target = chartO n p ∩ hs n := by
  rw [extChartAt_target, hs_eq_range]
  rfl

/-- Cutoff data for the chart at `p`. -/
structure CutoffOK (p : M) (χ : E n → ℝ) (r : ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ χ
  compact : HasCompactSupport χ
  subO : tsupport χ ⊆ chartO n p
  nonneg : ∀ y, 0 ≤ χ y
  le_one : ∀ y, χ y ≤ 1
  rpos : 0 < r
  one : ∀ y ∈ closedBall (extChartAt J p p) r, χ y = 1

theorem CutoffOK.subT {p : M} {χ : E n → ℝ} {r : ℝ} (h : CutoffOK p χ r) :
    tsupport χ ∩ hs n ⊆ (extChartAt J p).target := by
  rw [target_eq]
  exact fun y hy => ⟨h.subO hy.1, hy.2⟩

theorem exists_cutoff (p : M) : ∃ (χ : E n → ℝ) (r : ℝ), CutoffOK p χ r := by
  have hmem : extChartAt J p p ∈ chartO n p := by
    have := mem_extChartAt_target (I := J) p
    rw [target_eq] at this
    exact this.1
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_chartO p) _ hmem
  let f : ContDiffBump (extChartAt J p p) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  refine ⟨f, ε / 4, ⟨f.contDiff, f.hasCompactSupport, ?_, f.nonneg', ?_, by positivity, ?_⟩⟩
  · rw [f.tsupport_eq]
    exact (closedBall_subset_ball (by show ε / 2 < ε; linarith)).trans hball
  · exact fun y => f.le_one
  · exact fun y hy => f.one_of_mem_closedBall hy


theorem zeroExtData_of_H1Zero {u : M → ℂ} {Du : Form n M} (hu : H1Zero u Du) (p : M)
    {χ : E n → ℝ} {r : ℝ} (hχ : CutoffOK p χ r) :
    ZeroExtData (chartO n p) χ (fun y => u ((extChartAt J p).symm y))
      (fun i y => Du ((extChartAt J p).symm y) (frame p y i)) := by
  obtain ⟨hL, hW, hB⟩ := hu p
  have hKc : IsCompact (tsupport χ ∩ hs n) := hχ.compact.inter_right isClosed_hs
  have hKT := hχ.subT
  refine ⟨isOpen_chartO p, hχ.contDiff, hχ.compact, hχ.subO, hL _ hKT hKc,
    fun i => (hW i).1 _ hKT hKc, fun i => ?_, fun ϑ hϑ hϑc hsub => ?_⟩
  · have h := (hW i).2
    rw [target_eq] at h
    exact h
  · have hsub' : tsupport ϑ ∩ range J ⊆ (extChartAt J p).target := by
      rw [target_eq, ← hs_eq_range]
      exact hsub
    have h := hB ϑ hϑ hϑc hsub'
    rw [target_eq] at h
    exact h

theorem formNormSq_chart (g : Metric n M) (p : M) {y : E n}
    (hy : y ∈ (extChartAt J p).target) (Du : Form n M) :
    formNormSq g Du ((extChartAt J p).symm y) =
      ∑ i, ∑ j, (coeff g p y)⁻¹ i j *
        (Du ((extChartAt J p).symm y) (frame p y i) *
          (starRingEnd ℂ) (Du ((extChartAt J p).symm y) (frame p y j))).re := by
  have h := congrArg Complex.re (gram_contraction_eq_coeff g p hy
    (Du ((extChartAt J p).symm y))
    ((Complex.conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.comp (Du ((extChartAt J p).symm y))))
  simp only [mul_assoc, Complex.re_ofReal_mul, Complex.re_sum, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at h
  unfold formNormSq
  rw [h]


/-- Chart representatives of the covariant components of `Du`. -/
def pd (g : Metric n M) (p : M) (Du : Form n M) (i : Fin n) (y : E n) : ℂ :=
  Du ((extChartAt J p).symm y) (frame p y i)

/-- The chart quadratic form attached to the components of `Du`. -/
def Qd (g : Metric n M) (p : M) (Du : Form n M) (y : E n) : ℝ :=
  ∑ i, ∑ j, (coeff g p y)⁻¹ i j * (pd g p Du i y * (starRingEnd ℂ) (pd g p Du j y)).re

theorem piece_bound (g : Metric n M) [MeasurableSpace M] [BorelSpace M] [T2Space M]
    {μ : Measure M} (hμ : MetricVolume g μ) (p : M)
    {χ : E n → ℝ} {r : ℝ} (hχ : CutoffOK p χ r) :
    ∃ Λ : ℝ≥0∞, Λ ≠ ⊤ ∧ ∀ (u : M → ℂ) (Du : Form n M) (C : ℝ≥0∞), H1Zero u Du →
      ∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2 + formNormSq g Du x) ∂μ ≤ C →
      (∫⁻ y, ‖zext χ (u ∘ (extChartAt J p).symm) y‖ₑ ^ 2 ≤ Λ * C) ∧
      ∀ i, ∫⁻ y, ‖zextD χ (u ∘ (extChartAt J p).symm) (pd g p Du i) i y‖ₑ ^ 2 ≤ Λ * C := by
  classical
  have hKc : IsCompact (tsupport χ ∩ hs n) := hχ.compact.inter_right isClosed_hs
  have hKm : MeasurableSet (tsupport χ ∩ hs n) := hKc.measurableSet
  have hKT := hχ.subT (p := p)
  obtain ⟨c, hc, hcq⟩ := exists_quadratic_lower_bound g p hKc hKT
  obtain ⟨ρ₀, ρ₁, hρ₀, hρ⟩ := exists_rho_bounds g p hKc hKT
  obtain ⟨L, hL0, hL⟩ := exists_fderiv_bound hχ.contDiff hKc
  set K := tsupport χ ∩ hs n with hKdef
  set K0 : ℝ := 1 + 2 / c + 2 * L ^ 2 with hK0
  have hK0pos : 0 ≤ K0 := by positivity
  refine ⟨ENNReal.ofReal K0 * (ENNReal.ofReal ρ₀)⁻¹, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hρ₀).ne'), ?_⟩
  intro u Du C hu hC
  have hz := zeroExtData_of_H1Zero hu p hχ
  set v : E n → ℂ := u ∘ (extChartAt J p).symm with hv
  have hz' : ZeroExtData (chartO n p) χ v (pd g p Du) := hz
  have hvm : AEMeasurable v (volume.restrict K) := hz'.memv.aestronglyMeasurable.aemeasurable
  have hdm : ∀ i, AEMeasurable (pd g p Du i) (volume.restrict K) :=
    fun i => (hz'.memd i).aestronglyMeasurable.aemeasurable
  have hQm : AEMeasurable (Qd g p Du) (volume.restrict K) := by
    unfold Qd
    refine Finset.aemeasurable_fun_sum _ fun i _ => Finset.aemeasurable_fun_sum _ fun j _ => ?_
    refine AEMeasurable.mul ?_ ?_
    · exact (coeff_inv_continuousOn g p i j).mono hKT |>.aemeasurable hKm
    · exact Complex.measurable_re.comp_aemeasurable ((hdm i).mul (Complex.continuous_conj.measurable.comp_aemeasurable (hdm j)))
  have hQnn : ∀ y ∈ K, 0 ≤ Qd g p Du y := by
    intro y hy
    have := hcq y hy (fun i => pd g p Du i y)
    have h2 : 0 ≤ c * ∑ i, ‖pd g p Du i y‖ ^ 2 := by positivity
    exact h2.trans this
  let G : E n → ℝ≥0∞ := K.indicator (fun y => ENNReal.ofReal (‖v y‖ ^ 2 + Qd g p Du y))
  have hGm : AEMeasurable G (volume.restrict K) := by
    refine AEMeasurable.indicator ?_ hKm
    have h1 : AEMeasurable (fun y => ‖v y‖ ^ 2) (volume.restrict K) := hvm.norm.pow_const 2
    exact (h1.add hQm).ennreal_ofReal
  have hGK : ∀ y ∉ K, G y = 0 := fun y hy => by simp [G, hy]
  have key := lintegral_chart_eq hμ p hKT hKm hGm hGK
  have hle1 : ∫⁻ x, (extChartAt J p).source.indicator (fun x => G (extChartAt J p x)) x ∂μ ≤ C := by
    refine le_trans (lintegral_mono fun x => ?_) hC
    by_cases hx : x ∈ (extChartAt J p).source
    · rw [indicator_of_mem hx]
      by_cases hxK : extChartAt J p x ∈ K
      · simp only [G, indicator_of_mem hxK]
        have hy : extChartAt J p x ∈ (extChartAt J p).target := hKT hxK
        have hf := formNormSq_chart g p hy Du
        rw [(extChartAt J p).left_inv hx] at hf
        refine le_of_eq ?_
        simp only [hv, Function.comp_apply, (extChartAt J p).left_inv hx]
        congr 2
        rw [hf]
        have hl := (extChartAt J p).left_inv hx
        simp only [Qd, pd]
        rw [hl]
      · simp only [G, indicator_of_notMem hxK]
        exact bot_le
    · rw [indicator_of_notMem hx]
      exact bot_le
  have hlow : ENNReal.ofReal ρ₀ * ∫⁻ y in K, ENNReal.ofReal (‖v y‖ ^ 2 + Qd g p Du y) ≤ C := by
    refine le_trans ?_ (key ▸ hle1)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hKm fun y hy => ?_
    simp only [G, indicator_of_mem hy]
    gcongr
    exact (hρ y hy).1
  have hX : ∫⁻ y in K, ENNReal.ofReal (‖v y‖ ^ 2 + Qd g p Du y) ≤ (ENNReal.ofReal ρ₀)⁻¹ * C :=
    (ENNReal.mul_le_iff_le_inv (ENNReal.ofReal_pos.2 hρ₀).ne' ENNReal.ofReal_ne_top).1 hlow
  have gen : ∀ T : E n → ℂ, (∀ y ∉ K, T y = 0) →
      (∀ y ∈ K, ‖T y‖ ^ 2 ≤ K0 * (‖v y‖ ^ 2 + Qd g p Du y)) →
      ∫⁻ y, ‖T y‖ₑ ^ 2 ≤ ENNReal.ofReal K0 * (ENNReal.ofReal ρ₀)⁻¹ * C := by
    intro T hT0 hT
    calc ∫⁻ y, ‖T y‖ₑ ^ 2
        ≤ ∫⁻ y, K.indicator (fun y => ENNReal.ofReal K0 *
            ENNReal.ofReal (‖v y‖ ^ 2 + Qd g p Du y)) y := by
          refine lintegral_mono fun y => ?_
          by_cases hy : y ∈ K
          · rw [indicator_of_mem hy, enorm_sq_eq, ← ENNReal.ofReal_mul hK0pos]
            exact ENNReal.ofReal_le_ofReal (hT y hy)
          · simp [hy, hT0 y hy]
      _ = ENNReal.ofReal K0 * ∫⁻ y in K, ENNReal.ofReal (‖v y‖ ^ 2 + Qd g p Du y) := by
          rw [lintegral_indicator hKm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal K0 * ((ENNReal.ofReal ρ₀)⁻¹ * C) := by gcongr
      _ = _ := by rw [mul_assoc]
  refine ⟨gen _ (fun y hy => by rw [zext, indicator_of_notMem hy]) fun y hy => ?_, fun i => gen _ (fun y hy => by rw [zextD, indicator_of_notMem hy]) fun y hy => ?_⟩
  · have hQ := hQnn y hy
    have hy' : y ∈ tsupport χ ∩ hs n := hy
    simp only [zext, indicator_of_mem hy', norm_smul, Real.norm_eq_abs]
    have h0 := hχ.nonneg y
    have h1 := hχ.le_one y
    rw [abs_of_nonneg h0, mul_pow]
    have : χ y ^ 2 ≤ 1 := by nlinarith
    have hv2 := sq_nonneg ‖v y‖
    have : 0 ≤ 2 / c := by positivity
    have : 0 ≤ L ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right (show χ y ^ 2 ≤ 1 by nlinarith) hv2]
  · have hQ := hQnn y hy
    have hy' : y ∈ tsupport χ ∩ hs n := hy
    simp only [zextD, indicator_of_mem hy']
    have h0 := hχ.nonneg y
    have h1 := hχ.le_one y
    have hLy := hL y hy i
    have hdi : ‖pd g p Du i y‖ ^ 2 ≤ Qd g p Du y / c := by
      have h := hcq y hy (fun i => pd g p Du i y)
      have h2 : ‖pd g p Du i y‖ ^ 2 ≤ ∑ j, ‖pd g p Du j y‖ ^ 2 :=
        Finset.single_le_sum (f := fun j => ‖pd g p Du j y‖ ^ 2) (fun j _ => by positivity)
          (Finset.mem_univ i)
      rw [le_div_iff₀ hc]
      unfold Qd
      nlinarith
    have hn : ‖χ y • pd g p Du i y + fderiv ℝ χ y (axis i) • v y‖ ≤
        ‖pd g p Du i y‖ + L * ‖v y‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
        exact mul_le_of_le_one_left (norm_nonneg _) h1
      · rw [norm_smul]
        exact mul_le_mul_of_nonneg_right hLy (norm_nonneg _)
    have hsq : ‖χ y • pd g p Du i y + fderiv ℝ χ y (axis i) • v y‖ ^ 2 ≤
        2 * ‖pd g p Du i y‖ ^ 2 + 2 * L ^ 2 * ‖v y‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hn 2
      nlinarith [sq_nonneg (‖pd g p Du i y‖ - L * ‖v y‖)]
    refine hsq.trans ?_
    have h3 : 2 * ‖pd g p Du i y‖ ^ 2 ≤ 2 / c * Qd g p Du y := by
      have : ‖pd g p Du i y‖ ^ 2 ≤ Qd g p Du y / c := hdi
      calc 2 * ‖pd g p Du i y‖ ^ 2 ≤ 2 * (Qd g p Du y / c) := by linarith
        _ = 2 / c * Qd g p Du y := by ring
    have hv2 := sq_nonneg ‖v y‖
    have h4 : 0 ≤ 2 / c := by positivity
    have h5 : 0 ≤ L ^ 2 := by positivity
    simp only [hK0]
    nlinarith [mul_nonneg h4 hQ, mul_nonneg h5 hv2, mul_nonneg h4 hv2, mul_nonneg h5 hQ]


theorem piece_memLp (g : Metric n M) [MeasurableSpace M] [BorelSpace M] [T2Space M]
    {μ : Measure M} (hμ : MetricVolume g μ) (p : M)
    {χ : E n → ℝ} {r : ℝ} (hχ : CutoffOK p χ r)
    (u : M → ℂ) (Du : Form n M) (C : ℝ≥0∞) (hC : C ≠ ⊤) (hH : H1Zero u Du)
    (hB : ∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2 + formNormSq g Du x) ∂μ ≤ C) :
    MemLp (zext χ (u ∘ (extChartAt J p).symm)) 2 volume := by
  obtain ⟨Λ, hΛ, hbd⟩ := piece_bound g hμ p hχ
  exact memLp_two_of_lintegral_le (zeroExtData_of_H1Zero hH p hχ).integrable_zext.aestronglyMeasurable
    (ENNReal.mul_ne_top hΛ hC) (hbd u Du C hH hB).1

theorem piece_rellich (g : Metric n M) [MeasurableSpace M] [BorelSpace M] [T2Space M]
    {μ : Measure M} (hμ : MetricVolume g μ) (p : M)
    {χ : E n → ℝ} {r : ℝ} (hχ : CutoffOK p χ r)
    (u : ℕ → M → ℂ) (Du : ℕ → Form n M) (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (hH : ∀ k, H1Zero (u k) (Du k))
    (hB : ∀ k, ∫⁻ x, ENNReal.ofReal (‖u k x‖ ^ 2 + formNormSq g (Du k) x) ∂μ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z : E n → ℂ, MemLp z 2 volume ∧
      Tendsto (fun k => eLpNorm (zext χ (u (φ k) ∘ (extChartAt J p).symm) - z) 2 volume)
        atTop (𝓝 0) := by
  obtain ⟨Λ, hΛ, hbd⟩ := piece_bound g hμ p hχ
  have hZ := fun k => zeroExtData_of_H1Zero (hH k) p hχ
  have hbd' := fun k => hbd (u k) (Du k) C (hH k) (hB k)
  have hΛC : Λ * C ≠ ⊤ := ENNReal.mul_ne_top hΛ hC
  obtain ⟨R, hR⟩ := hχ.compact.isBounded.subset_ball (0 : E n)
  have hKm : MeasurableSet (tsupport χ ∩ hs n) := (hχ.compact.inter_right isClosed_hs).measurableSet
  have hmem : ∀ k, MemLp (zext χ (u k ∘ (extChartAt J p).symm)) 2 volume := fun k =>
    memLp_two_of_lintegral_le (hZ k).integrable_zext.aestronglyMeasurable hΛC (hbd' k).1
  have hmemd : ∀ k i, MemLp (zextD χ (u k ∘ (extChartAt J p).symm) (pd g p (Du k) i) i) 2 volume :=
    fun k i => memLp_two_of_lintegral_le ((hZ k).integrable_zextD i).aestronglyMeasurable hΛC
      ((hbd' k).2 i)
  obtain ⟨φ, hφ, z, hz, hlim⟩ := rellich_euclid (n := n) R
    (fun k => zext χ (u k ∘ (extChartAt J p).symm))
    (fun k i => zextD χ (u k ∘ (extChartAt J p).symm) (pd g p (Du k) i) i)
    ((Λ * C) ^ (1 / 2 : ℝ)) (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hΛC)
    (fun k y hy => by
      have : y ∉ tsupport χ ∩ hs n := fun h => hy (hR h.1)
      simp only [zext, indicator_of_notMem this])
    hmem hmemd (fun k i => (hZ k).hasWeakLineDerivOn_zext i)
    (fun k => eLpNorm_two_le (hZ k).integrable_zext.aestronglyMeasurable (hbd' k).1)
    (fun k i => eLpNorm_two_le ((hZ k).integrable_zextD i).aestronglyMeasurable
      ((hbd' k).2 i))
  exact ⟨φ, hφ, z, hz, hlim⟩


/-- The cutoff pulled back to `M`. -/
def psi (p : M) (χ : E n → ℝ) (x : M) : ℝ :=
  (extChartAt J p).source.indicator (fun x => χ (extChartAt J p x)) x

theorem psi_nonneg (p : M) {χ : E n → ℝ} (hχ : ∀ y, 0 ≤ χ y) (x : M) : 0 ≤ psi p χ x := by
  unfold psi
  by_cases hx : x ∈ (extChartAt J p).source
  · rw [indicator_of_mem hx]; exact hχ _
  · rw [indicator_of_notMem hx]

theorem psi_le_one (p : M) {χ : E n → ℝ} (hχ : ∀ y, χ y ≤ 1) (hχ0 : ∀ y, 0 ≤ χ y) (x : M) :
    psi p χ x ≤ 1 := by
  unfold psi
  by_cases hx : x ∈ (extChartAt J p).source
  · rw [indicator_of_mem hx]; exact hχ _
  · rw [indicator_of_notMem hx]; exact zero_le_one

theorem transfer_bound (g : Metric n M) [MeasurableSpace M] [BorelSpace M] [T2Space M]
    {μ : Measure M} (hμ : MetricVolume g μ) (p : M)
    {χ : E n → ℝ} {r : ℝ} (hχ : CutoffOK p χ r) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ f : M → ℂ,
      AEStronglyMeasurable (f ∘ (extChartAt J p).symm)
        (volume.restrict (tsupport χ ∩ hs n)) →
      ∫⁻ x, ‖psi p χ x • f x‖ₑ ^ 2 ∂μ ≤
        B * ∫⁻ y, ‖zext χ (f ∘ (extChartAt J p).symm) y‖ₑ ^ 2 := by
  classical
  have hKc : IsCompact (tsupport χ ∩ hs n) := hχ.compact.inter_right isClosed_hs
  have hKm : MeasurableSet (tsupport χ ∩ hs n) := hKc.measurableSet
  have hKT := hχ.subT (p := p)
  obtain ⟨ρ₀, ρ₁, hρ₀, hρ⟩ := exists_rho_bounds g p hKc hKT
  set K := tsupport χ ∩ hs n with hKdef
  refine ⟨ENNReal.ofReal ρ₁, ENNReal.ofReal_ne_top, fun f hf => ?_⟩
  set v : E n → ℂ := f ∘ (extChartAt J p).symm with hv
  let G : E n → ℝ≥0∞ := fun y => ‖zext χ v y‖ₑ ^ 2
  have hGK : ∀ y ∉ K, G y = 0 := fun y hy => by
    have hy' : y ∉ tsupport χ ∩ hs n := hy
    simp only [G, zext, indicator_of_notMem hy']; simp
  have hGm : AEMeasurable G (volume.restrict K) := by
    have h1 : AEMeasurable (fun y => ‖χ y • v y‖ₑ ^ 2) (volume.restrict K) :=
      ((hχ.contDiff.continuous.aemeasurable.smul hf.aemeasurable).eNorm).pow_const 2
    refine h1.congr ?_
    filter_upwards [ae_restrict_mem hKm] with y hy
    have hy' : y ∈ tsupport χ ∩ hs n := hy
    simp only [G, zext, indicator_of_mem hy']
  have key := lintegral_chart_eq hμ p hKT hKm hGm hGK
  have hpt : ∀ x, ‖psi p χ x • f x‖ₑ ^ 2 =
      (extChartAt J p).source.indicator (fun x => G (extChartAt J p x)) x := by
    intro x
    by_cases hx : x ∈ (extChartAt J p).source
    · rw [indicator_of_mem hx]
      have hy : extChartAt J p x ∈ (extChartAt J p).target := (extChartAt J p).map_source hx
      have hl := (extChartAt J p).left_inv hx
      have hpsi : psi p χ x = χ (extChartAt J p x) := by unfold psi; rw [indicator_of_mem hx]
      by_cases hxK : extChartAt J p x ∈ K
      · have hxK' : extChartAt J p x ∈ tsupport χ ∩ hs n := hxK
        simp only [G, zext, indicator_of_mem hxK', hpsi, hv, Function.comp_apply, hl]
      · have hyT : extChartAt J p x ∈ chartO n p ∩ hs n := by rw [← target_eq]; exact hy
        have hnt : extChartAt J p x ∉ tsupport χ := fun h => hxK ⟨h, hyT.2⟩
        have h0 : χ (extChartAt J p x) = 0 := image_eq_zero_of_notMem_tsupport hnt
        rw [hGK _ hxK, hpsi, h0]
        simp
    · rw [indicator_of_notMem hx]
      have : psi p χ x = 0 := by unfold psi; rw [indicator_of_notMem hx]
      rw [this]; simp
  calc ∫⁻ x, ‖psi p χ x • f x‖ₑ ^ 2 ∂μ
      = ∫⁻ x, (extChartAt J p).source.indicator (fun x => G (extChartAt J p x)) x ∂μ :=
        lintegral_congr hpt
    _ = ∫⁻ y in K, ENNReal.ofReal (Real.sqrt (coeff g p y).det) * G y := key
    _ ≤ ∫⁻ y in K, ENNReal.ofReal ρ₁ * G y := by
        refine setLIntegral_mono' hKm fun y hy => ?_
        gcongr
        exact (hρ y hy).2
    _ = ENNReal.ofReal ρ₁ * ∫⁻ y, G y := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        refine setLIntegral_eq_of_support_subset ?_
        intro y hy
        by_contra hyK
        exact hy (hGK y hyK)


theorem aesm_psi [MeasurableSpace M] [BorelSpace M] {μ : Measure M} (p : M) {χ : E n → ℝ}
    (hχ : Continuous χ) {f : M → ℂ} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun x => psi p χ x • f x) μ := by
  have hS := measurableSet_extChartAt_source (n := n) p
  have : (fun x => psi p χ x • f x) =
      (extChartAt J p).source.indicator (fun x => χ (extChartAt J p x) • f x) := by
    ext x
    by_cases hx : x ∈ (extChartAt J p).source
    · rw [psi, indicator_of_mem hx, indicator_of_mem hx]
    · rw [psi, indicator_of_notMem hx, indicator_of_notMem hx]; simp
  rw [this, aestronglyMeasurable_indicator_iff hS]
  exact ((hχ.comp_continuousOn (continuousOn_extChartAt (I := J) p)).aestronglyMeasurable hS).smul
    (hf.mono_measure Measure.restrict_le_self)

theorem transfer_eLpNorm (g : Metric n M) [MeasurableSpace M] [BorelSpace M] [T2Space M]
    {μ : Measure M} (hμ : MetricVolume g μ) (p : M)
    {χ : E n → ℝ} {r : ℝ} (hχ : CutoffOK p χ r) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ f : M → ℂ, AEStronglyMeasurable f μ →
      AEStronglyMeasurable (f ∘ (extChartAt J p).symm) (volume.restrict (tsupport χ ∩ hs n)) →
      eLpNorm (fun x => psi p χ x • f x) 2 μ ≤
        B * eLpNorm (zext χ (f ∘ (extChartAt J p).symm)) 2 volume := by
  obtain ⟨B, hB, hb⟩ := transfer_bound g hμ p hχ
  refine ⟨B ^ (1 / 2 : ℝ), ENNReal.rpow_ne_top_of_nonneg (by norm_num) hB, fun f hf hfc => ?_⟩
  have hKm : MeasurableSet (tsupport χ ∩ hs n) := (hχ.compact.inter_right isClosed_hs).measurableSet
  have hw : AEStronglyMeasurable (zext χ (f ∘ (extChartAt J p).symm)) volume := by
    unfold zext
    rw [aestronglyMeasurable_indicator_iff hKm]
    exact hχ.contDiff.continuous.aestronglyMeasurable.smul hfc
  calc eLpNorm (fun x => psi p χ x • f x) 2 μ
      ≤ (B * ∫⁻ y, ‖zext χ (f ∘ (extChartAt J p).symm) y‖ₑ ^ 2) ^ (1 / 2 : ℝ) :=
        eLpNorm_two_le (aesm_psi p hχ.contDiff.continuous hf) (hb f hfc)
    _ = B ^ (1 / 2 : ℝ) * eLpNorm (zext χ (f ∘ (extChartAt J p).symm)) 2 volume := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), eLpNorm_two_eq hw]

end Chart

end LocalCalderon
