module

public import Proof.LocalCalderon.H10Smooth
public import Proof.LocalCalderon.H10Form
import Mathlib

/-! # Elements of `H` have `H¹₀` data

The jets in the closure `H` of smooth zero-trace jets satisfy `H1Zero`, by passing to the limit
in the chart identities of the approximating smooth functions. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon
open Set MeasureTheory Filter
open scoped ContDiff Manifold Topology ENNReal

section Euclid

variable {n : ℕ} [NeZero n] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F]

theorem memLp_two_of_lintegral {ν : Measure (E n)} {f : E n → F} (hf : AEStronglyMeasurable f ν)
    (h : ∫⁻ y, ‖f y‖ₑ ^ 2 ∂ν < ⊤) : MemLp f 2 ν := by
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hf]
  simpa [ENNReal.rpow_two] using h

/-- `L²` convergence on a compact set gives convergence of the pairings with a continuous
function. -/
theorem tendsto_setIntegral_smul {K : Set (E n)} (hK : IsCompact K) {a : E n → ℝ}
    (ha : Continuous a) {f : ℕ → E n → F} {g : E n → F}
    (hf : ∀ k, MemLp (f k) 2 (volume.restrict K)) (hg : MemLp g 2 (volume.restrict K))
    (hfg : Tendsto (fun k => ∫⁻ y in K, ‖f k y - g y‖ₑ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ y in K, a y • f k y) atTop (𝓝 (∫ y in K, a y • g y)) := by
  haveI : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn ha.continuousOn
  refine tendsto_integral_of_L1 _ (integrable_smul_of_memLp hK ha hg).aestronglyMeasurable
    (Eventually.of_forall fun k => integrable_smul_of_memLp hK ha (hf k)) ?_
  set c : ℝ≥0∞ := volume K ^ (1 - (2 : ℝ)⁻¹)
  have hc : c ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK.measure_lt_top.ne
  have hbound : ∀ k, ∫⁻ y in K, ‖a y • f k y - a y • g y‖ₑ ≤
      ENNReal.ofReal (max A 0) * ((∫⁻ y in K, ‖f k y - g y‖ₑ ^ 2) ^ (1 / (2 : ℝ)) * c) := by
    intro k
    have h1 : ∫⁻ y in K, ‖a y • f k y - a y • g y‖ₑ ≤
        ∫⁻ y in K, ENNReal.ofReal (max A 0) * ‖f k y - g y‖ₑ := by
      refine setLIntegral_mono' hK.measurableSet fun y hy => ?_
      rw [← smul_sub, enorm_smul]
      gcongr
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((hA y hy).trans (le_max_left _ _))
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1
    refine h1.trans ?_
    gcongr
    have h2 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (μ := volume.restrict K)
      (by norm_num) ((hf k).aestronglyMeasurable.sub hg.aestronglyMeasurable)
    rw [eLpNorm_one_eq_lintegral_eNorm ((hf k).aestronglyMeasurable.sub hg.aestronglyMeasurable),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        ((hf k).aestronglyMeasurable.sub hg.aestronglyMeasurable)] at h2
    simp only [ENNReal.toReal_one, ENNReal.toReal_ofNat, ENNReal.rpow_two, div_one, one_div,
      Measure.restrict_apply_univ, ENNReal.rpow_one] at h2
    simpa [c] using h2
  have hlim : Tendsto (fun k => ENNReal.ofReal (max A 0) *
      ((∫⁻ y in K, ‖f k y - g y‖ₑ ^ 2) ^ (1 / (2 : ℝ)) * c)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => (∫⁻ y in K, ‖f k y - g y‖ₑ ^ 2) ^ (1 / (2 : ℝ))) atTop
        (𝓝 0) := by
      have := (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).tendsto 0 |>.comp hfg
      simp only [ENNReal.zero_rpow_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)] at this
      exact this
    have h2 := ENNReal.Tendsto.mul_const h1 (Or.inr hc)
    have h3 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (max A 0)) h2
      (Or.inr ENNReal.ofReal_ne_top)
    simpa using h3
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun k => bot_le) hbound

end Euclid

section Forward

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M]

local notation "J" => 𝓡∂ (m + 1)

theorem chart_ae {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ) (p : M)
    {K : Set (E (m + 1))} (hKT : K ⊆ (extChartAt J p).target) {P : M → Prop}
    (h : ∀ᵐ x ∂μ, P x) : ∀ᵐ y ∂(volume.restrict K), P ((extChartAt J p).symm y) :=
  ae_restrict_of_ae_restrict_of_subset hKT ((hμ.ae_iff_chart p P).1 (ae_restrict_of_ae h))

theorem lintegral_chart_le_ae {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    (p : M) {K : Set (E (m + 1))} (hK : MeasurableSet K) (hKT : K ⊆ (extChartAt J p).target)
    {c : ℝ} (hc : ∀ y ∈ K, c ≤ Real.sqrt (coeff g p y).det) {F : M → ℝ≥0∞}
    (hF : AEMeasurable F μ) :
    ENNReal.ofReal c * ∫⁻ y in K, F ((extChartAt J p).symm y) ≤ ∫⁻ x, F x ∂μ := by
  have h1 := hμ.lintegral_chart_le p hK hKT hc hF.measurable_mk
  rw [lintegral_congr_ae hF.ae_eq_mk]
  refine le_trans (le_of_eq ?_) h1
  congr 1
  exact lintegral_congr_ae (chart_ae hμ p hKT hF.ae_eq_mk)

/-- Frame readings of reconstructed forms are controlled by the jet. -/
theorem norm_sq_recon_frame_le (𝒜 : FinAtlas (m + 1) M) (g : Metric (m + 1) M) {Λ : ℝ}
    (hΛ : ∀ x i j, |𝒜.Gm g x i j| ≤ Λ) (p : M) (y : E (m + 1)) (i : Fin (m + 1))
    (c : Jet (m + 1)) :
    ‖recon (𝒜.sel ((extChartAt J p).symm y)) ((extChartAt J p).symm y)
        (fun j => c (some j)) (frame p y i)‖ ^ 2 ≤
      coeff g p y i i * (((m + 1 : ℕ) : ℝ) * Λ) * ‖c‖ ^ 2 := by
  set x := (extChartAt J p).symm y
  set α := recon (𝒜.sel x) x (fun j => c (some j))
  have h1 := norm_sq_apply_le g x α (frame p y i)
  have h2 := fns_le g (𝒜.sel x) (𝒜.sel_source x) (fun i j => hΛ x i j) α
  have h3 : ∑ j, ‖α (fr (𝒜.sel x) x j)‖ ^ 2 ≤ ‖c‖ ^ 2 := by
    have hr : ∀ j, α (fr (𝒜.sel x) x j) = c (some j) := fun j =>
      recon_fr _ (𝒜.sel_source x) _ j
    rw [norm_sq_jet]
    simp only [hr]
    nlinarith [norm_nonneg (c none)]
  have hg : 0 ≤ coeff g p y i i := inner_self_nonneg g x _
  have hΛ0 : 0 ≤ Λ := le_trans (abs_nonneg _) (hΛ x 0 0)
  have hN : 0 ≤ ((m + 1 : ℕ) : ℝ) * Λ := mul_nonneg (Nat.cast_nonneg _) hΛ0
  have h4 : fns g x α ≤ ((m + 1 : ℕ) : ℝ) * Λ * ‖c‖ ^ 2 :=
    h2.trans (mul_le_mul_of_nonneg_left h3 hN)
  calc ‖α (frame p y i)‖ ^ 2 ≤ fns g x α * coeff g p y i i := h1
    _ ≤ (((m + 1 : ℕ) : ℝ) * Λ * ‖c‖ ^ 2) * coeff g p y i i := mul_le_mul_of_nonneg_right h4 hg
    _ = _ := by ring

theorem norm_none_le (c : Jet (m + 1)) : ‖c none‖ ≤ ‖c‖ := by
  have h := norm_sq_jet c
  have : 0 ≤ ∑ j : Fin (m + 1), ‖c (some j)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith [norm_nonneg (c none), norm_nonneg c]

/-- Transfer of `L²` convergence from `M` to a compact set of a chart. -/
theorem chart_limit {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ) (p : M)
    {K : Set (E (m + 1))} (hK : IsCompact K) (hKT : K ⊆ (extChartAt J p).target)
    {G : ℕ → M → Jet (m + 1)} {a : M → Jet (m + 1)} (hG : ∀ k, AEStronglyMeasurable (G k) μ)
    (ha : AEStronglyMeasurable a μ)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun k => G k x) atTop (𝓝 (a x)))
    (hL2 : Tendsto (fun k => ∫⁻ x, ‖G k x - a x‖ₑ ^ 2 ∂μ) atTop (𝓝 0))
    {f : ℕ → E (m + 1) → ℂ} {f' : E (m + 1) → ℂ} {C : ℝ}
    (hf : ∀ k, MemLp (f k) 2 (volume.restrict K))
    (hb : ∀ k, ∀ y ∈ K, ‖f k y - f' y‖ ≤
      C * ‖G k ((extChartAt J p).symm y) - a ((extChartAt J p).symm y)‖) :
    MemLp f' 2 (volume.restrict K) ∧
      Tendsto (fun k => ∫⁻ y in K, ‖f k y - f' y‖ₑ ^ 2) atTop (𝓝 0) := by
  obtain ⟨Λ₁, _, mK, hmK, hK1⟩ := exists_chart_bounds g p hK hKT
  have hKm : MeasurableSet K := hK.measurableSet
  -- pointwise convergence on `K`
  have hlim : ∀ᵐ y ∂(volume.restrict K), Tendsto (fun k => f k y) atTop (𝓝 (f' y)) := by
    filter_upwards [ae_restrict_mem hKm, chart_ae hμ p hKT hae] with y hy hy'
    rw [tendsto_iff_norm_sub_tendsto_zero] at hy' ⊢
    have h0 : Tendsto (fun k => C * ‖G k ((extChartAt J p).symm y) -
        a ((extChartAt J p).symm y)‖) atTop (𝓝 0) := by
      simpa using hy'.const_mul C
    exact squeeze_zero (fun k => norm_nonneg _) (fun k => hb k y hy) h0
  have hmeas : AEStronglyMeasurable f' (volume.restrict K) :=
    aestronglyMeasurable_of_tendsto_ae _ (fun k => (hf k).aestronglyMeasurable) hlim
  -- the lintegral bound
  set F : ℕ → M → ℝ≥0∞ := fun k x => ‖G k x - a x‖ₑ ^ 2
  have hFm : ∀ k, AEMeasurable (F k) μ := fun k => ((hG k).sub ha).enorm.pow_const 2
  have hmK0 : ENNReal.ofReal mK ≠ 0 := by simpa using hmK
  have hbound : ∀ k, ∫⁻ y in K, ‖f k y - f' y‖ₑ ^ 2 ≤
      ENNReal.ofReal (C ^ 2) * ((∫⁻ x, F k x ∂μ) / ENNReal.ofReal mK) := by
    intro k
    have h1 : ∫⁻ y in K, ‖f k y - f' y‖ₑ ^ 2 ≤
        ∫⁻ y in K, ENNReal.ofReal (C ^ 2) * F k ((extChartAt J p).symm y) := by
      refine setLIntegral_mono' hKm fun y hy => ?_
      simp only [F, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_mul (sq_nonneg C)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := hb k y hy
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) this 2
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1
    refine h1.trans ?_
    refine mul_le_mul' le_rfl ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl hmK0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact lintegral_chart_le_ae hμ p hKm hKT (fun y hy => (hK1 y hy).2.1) (hFm k)
  have hlim2 : Tendsto (fun k => ENNReal.ofReal (C ^ 2) * ((∫⁻ x, F k x ∂μ) /
      ENNReal.ofReal mK)) atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.div_const hL2 (Or.inr hmK0)
    have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (C ^ 2)) h1
      (Or.inr ENNReal.ofReal_ne_top)
    simpa using h2
  have hconv : Tendsto (fun k => ∫⁻ y in K, ‖f k y - f' y‖ₑ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim2 (fun k => bot_le) hbound
  refine ⟨?_, hconv⟩
  obtain ⟨k, hk⟩ := (hconv.eventually (gt_mem_nhds zero_lt_one)).exists
  have hd : MemLp (fun y => f k y - f' y) 2 (volume.restrict K) :=
    memLp_two_of_lintegral ((hf k).aestronglyMeasurable.sub hmeas)
      (hk.trans ENNReal.one_lt_top)
  have := (hf k).sub hd
  refine this.congr_norm hmeas (Eventually.of_forall fun y => ?_)
  simp

namespace FinAtlas

variable (𝒜 : FinAtlas (m + 1) M) {μ : Measure M} [IsFiniteMeasure μ]

/-- Elements of `H` are a.e. and `L²` limits of jets of smooth zero-trace functions. -/
theorem exists_seq_of_mem_H {a : Lp (Jet (m + 1)) 2 μ} (ha : a ∈ 𝒜.H μ) :
    ∃ v : ℕ → testSub m M,
      (∀ᵐ x ∂μ, Tendsto (fun k => 𝒜.jet (v k) (dform (v k)) x) atTop (𝓝 (a x))) ∧
      Tendsto (fun k => ∫⁻ x, ‖𝒜.jet (v k) (dform (v k)) x - a x‖ₑ ^ 2 ∂μ) atTop (𝓝 0) := by
  have ha' : a ∈ closure (Set.range (𝒜.ι μ)) := by
    have h : a ∈ ((𝒜.H μ : Submodule ℂ _) : Set (Lp (Jet (m + 1)) 2 μ)) := ha
    rwa [FinAtlas.H, Submodule.topologicalClosure_coe, LinearMap.coe_range] at h
  obtain ⟨w, hw, hwa⟩ := mem_closure_iff_seq_limit.1 ha'
  choose v hv using hw
  have hL : Tendsto (fun k => 𝒜.ι μ (v k)) atTop (𝓝 a) := by
    have : (fun k => 𝒜.ι μ (v k)) = w := funext hv
    rw [this]; exact hwa
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hL).exists_seq_tendsto_ae
  refine ⟨fun k => v (ns k), ?_, ?_⟩
  · have hc : ∀ᵐ x ∂μ, ∀ k, (𝒜.ι μ (v (ns k)) : M → Jet (m + 1)) x =
        𝒜.jet (v (ns k)) (dform (v (ns k))) x := ae_all_iff.2 fun k => 𝒜.coeFn_ι μ _
    filter_upwards [hae, hc] with x hx hcx
    exact hx.congr hcx
  · have hL' : Tendsto (fun k => 𝒜.ι μ (v (ns k)) - a) atTop (𝓝 0) :=
      tendsto_sub_nhds_zero_iff.2 (hL.comp hns.tendsto_atTop)
    have h1 : Tendsto (fun k => ENNReal.ofReal (‖𝒜.ι μ (v (ns k)) - a‖ ^ 2)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun k => ‖𝒜.ι μ (v (ns k)) - a‖ ^ 2) atTop (𝓝 0) := by
        simpa using ((continuous_norm.tendsto (0 : Lp (Jet (m + 1)) 2 μ)).comp hL').pow 2
      have h3 := (ENNReal.continuous_ofReal.tendsto 0).comp h2
      rw [ENNReal.ofReal_zero] at h3
      exact h3
    refine h1.congr fun k => ?_
    rw [L2_norm_sq, ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq _)
      (Eventually.of_forall fun x => sq_nonneg _)]
    refine lintegral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (𝒜.ι μ (v (ns k))) a, 𝒜.coeFn_ι μ (v (ns k))] with x hx hx'
    rw [hx, Pi.sub_apply, hx', ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

/-- **Elements of `H` have `H¹₀` data.** -/
theorem h1Zero_of_mem_H {g : Metric (m + 1) M} (hμ : MetricVolume g μ) {Λ : ℝ}
    (hΛ : ∀ x i j, |𝒜.Gm g x i j| ≤ Λ) {a : Lp (Jet (m + 1)) 2 μ} (ha : a ∈ 𝒜.H μ) :
    H1Zero (uOf a) (𝒜.DuOf a) := by
  obtain ⟨v, hae, hL2⟩ := 𝒜.exists_seq_of_mem_H ha
  set G : ℕ → M → Jet (m + 1) := fun k => 𝒜.jet (v k) (dform (v k)) with hGdef
  have hG : ∀ k, AEStronglyMeasurable (G k) μ := fun k =>
    (Lp.aestronglyMeasurable (𝒜.ι μ (v k))).congr (𝒜.coeFn_ι μ (v k))
  have haM : AEStronglyMeasurable (a : M → Jet (m + 1)) μ := Lp.aestronglyMeasurable a
  intro p
  have hS := fun k => h1Zero_of_smooth (v k).2.1 (v k).2.2 p
  set e := extChartAt J p with he
  have hval : ∀ K ⊆ e.target, IsCompact K →
      MemLp (fun y => uOf a (e.symm y)) 2 (volume.restrict K) ∧
      Tendsto (fun k => ∫⁻ y in K, ‖(v k : M → ℂ) (e.symm y) - uOf a (e.symm y)‖ₑ ^ 2) atTop
        (𝓝 0) := by
    intro K hKT hK
    refine chart_limit hμ p hK hKT hG haM hae hL2 (C := 1)
      (f := fun k y => (v k : M → ℂ) (e.symm y)) (fun k => (hS k).1 K hKT hK) fun k y hy => ?_
    have h : (G k (e.symm y) - a (e.symm y)) none = (v k : M → ℂ) (e.symm y) - uOf a (e.symm y) := by
      simp [G, FinAtlas.jet, uOf]
    rw [one_mul, ← h]
    exact norm_none_le _
  have hder : ∀ i, ∀ K ⊆ e.target, IsCompact K →
      MemLp (fun y => 𝒜.DuOf a (e.symm y) (frame p y i)) 2 (volume.restrict K) ∧
      Tendsto (fun k => ∫⁻ y in K, ‖dform (n := m + 1) (v k : M → ℂ) (e.symm y) (frame p y i) -
        𝒜.DuOf a (e.symm y) (frame p y i)‖ₑ ^ 2) atTop (𝓝 0) := by
    intro i K hKT hK
    obtain ⟨Λ₁, hΛ₁, mK, hmK, hK1⟩ := exists_chart_bounds g p hK hKT
    have hΛ0 : 0 ≤ Λ := le_trans (abs_nonneg _) (hΛ p 0 0)
    have hX : 0 ≤ Λ₁ * (((m + 1 : ℕ) : ℝ) * Λ) :=
      mul_nonneg (by linarith) (mul_nonneg (Nat.cast_nonneg _) hΛ0)
    refine chart_limit hμ p hK hKT hG haM hae hL2 (C := Real.sqrt (Λ₁ * (((m + 1 : ℕ) : ℝ) * Λ)))
      (f := fun k y => dform (n := m + 1) (v k : M → ℂ) (e.symm y) (frame p y i))
      (fun k => ((hS k).2.1 i).1 K hKT hK) fun k y hy => ?_
    set x := e.symm y
    have h1 : dform (n := m + 1) (v k : M → ℂ) x =
        recon (𝒜.sel x) x (fun j => G k x (some j)) :=
      (recon_self _ (𝒜.sel_source x) _).symm
    have hrec : dform (n := m + 1) (v k : M → ℂ) x - 𝒜.DuOf a x =
        recon (𝒜.sel x) x (fun j => (G k x - a x) (some j)) := by
      rw [h1, FinAtlas.DuOf, ← recon_sub]
      congr 1
    have hb := norm_sq_recon_frame_le 𝒜 g hΛ p y i (G k x - a x)
    rw [← hrec, _root_.sub_apply] at hb
    have hcoef : coeff g p y i i ≤ Λ₁ := le_trans (le_abs_self _) ((hK1 y hy).1 i i).1
    have hb2 : ‖dform (n := m + 1) (v k : M → ℂ) x (frame p y i) - 𝒜.DuOf a x (frame p y i)‖ ^ 2
        ≤ Λ₁ * (((m + 1 : ℕ) : ℝ) * Λ) * ‖G k x - a x‖ ^ 2 := by
      refine hb.trans ?_
      have := mul_nonneg (mul_nonneg (Nat.cast_nonneg (m + 1)) hΛ0) (sq_nonneg ‖G k x - a x‖)
      nlinarith
    rw [← Real.sqrt_sq (norm_nonneg (_ - _)), ← Real.sqrt_sq (norm_nonneg (G k x - a x)),
      ← Real.sqrt_mul hX]
    exact Real.sqrt_le_sqrt hb2
  have hloc : ∀ {w : E (m + 1) → ℂ}, LocalL2 e.target w →
      LocallyIntegrableOn w (interior e.target) volume := by
    intro w hw
    rw [locallyIntegrableOn_iff isOpen_interior.isLocallyClosed]
    intro K hK hKc
    haveI : IsFiniteMeasure (volume.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hKc.measure_lt_top⟩
    exact (hw K (hK.trans interior_subset) hKc).integrable one_le_two
  dsimp only
  refine ⟨fun K hKT hK => (hval K hKT hK).1,
    fun i => ⟨fun K hKT hK => (hder i K hKT hK).1, ?_⟩, ?_⟩
  · rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
    refine ⟨inferInstance, hloc (fun K hKT hK => (hval K hKT hK).1),
      hloc (fun K hKT hK => (hder i K hKT hK).1), fun φ => ?_⟩
    set K := tsupport (φ : E (m + 1) → ℝ)
    have hKc : IsCompact K := φ.hasCompactSupport
    have hKT : K ⊆ e.target := φ.tsupport_subset.trans interior_subset
    have hφ := φ.contDiff
    have hld : (fun y => lineDeriv ℝ (φ : E (m + 1) → ℝ) y (axis i)) =
        fun y => fderiv ℝ (φ : E (m + 1) → ℝ) y (axis i) :=
      funext fun y => ((hφ.differentiable (by simp)) y).lineDeriv_eq_fderiv
    have hcont : Continuous fun y => lineDeriv ℝ (φ : E (m + 1) → ℝ) y (axis i) := by
      rw [hld]; exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hz1 : ∀ y ∉ K, lineDeriv ℝ (φ : E (m + 1) → ℝ) y (axis i) = 0 := by
      intro y hy
      have h0 : fderiv ℝ (φ : E (m + 1) → ℝ) y = 0 :=
        Function.notMem_support.1 fun h => hy (support_fderiv_subset ℝ h)
      rw [show lineDeriv ℝ (φ : E (m + 1) → ℝ) y (axis i) = fderiv ℝ φ y (axis i) from
        congrFun hld y, h0]
      rfl
    have hz2 : ∀ y ∉ K, (φ : E (m + 1) → ℝ) y = 0 := fun y hy =>
      image_eq_zero_of_notMem_tsupport hy
    have hk : ∀ k, ∫ y in K, lineDeriv ℝ (φ : E (m + 1) → ℝ) y (axis i) •
        (v k : M → ℂ) (e.symm y) =
        -∫ y in K, (φ : E (m + 1) → ℝ) y • dform (n := m + 1) (v k : M → ℂ) (e.symm y)
          (frame p y i) := by
      intro k
      have h := (TauCeti.hasWeakLineDerivOn_iff_testFunction.1 ((hS k).2.1 i).2).2.2.2 φ
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by simp [hz1 y hy]),
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by simp [hz2 y hy])]
      exact h
    have hL := tendsto_setIntegral_smul hKc hcont (fun k => (hS k).1 K hKT hKc)
      (hval K hKT hKc).1 (hval K hKT hKc).2
    have hR := tendsto_setIntegral_smul hKc φ.continuous (fun k => ((hS k).2.1 i).1 K hKT hKc)
      (hder i K hKT hKc).1 (hder i K hKT hKc).2
    have hlim := tendsto_nhds_unique ((hL.congr hk)) hR.neg
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by simp [hz1 y hy]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by simp [hz2 y hy])] at hlim
    exact hlim
  · intro φ hφ hφc hφs
    set K := tsupport φ ∩ range J
    have hKc : IsCompact K := hφc.isCompact.inter_right (J).isClosed_range
    have hKT : K ⊆ e.target := hφs
    have hT : e.target ⊆ range J := extChartAt_target_subset_range p
    have hTm : MeasurableSet e.target := measurableSet_extChartAt_target (n := m + 1) p
    have hpd : partialD 0 φ = fun y => fderiv ℝ φ y (axis 0) := rfl
    have hcont : Continuous (partialD 0 φ) := by
      rw [hpd]; exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hz1 : ∀ y ∈ e.target \ K, partialD 0 φ y = 0 := by
      intro y ⟨hy, hyK⟩
      have hy' : y ∉ tsupport φ := fun h => hyK ⟨h, hT hy⟩
      have h0 : fderiv ℝ φ y = 0 :=
        Function.notMem_support.1 fun h => hy' (support_fderiv_subset ℝ h)
      rw [hpd]; dsimp only; rw [h0]; rfl
    have hz2 : ∀ y ∈ e.target \ K, φ y = 0 := fun y ⟨hy, hyK⟩ =>
      image_eq_zero_of_notMem_tsupport fun h => hyK ⟨h, hT hy⟩
    have hk : ∀ k, ∫ y in K, partialD 0 φ y • (v k : M → ℂ) (e.symm y) =
        -∫ y in K, φ y • dform (n := m + 1) (v k : M → ℂ) (e.symm y) (frame p y 0) := by
      intro k
      have h := (hS k).2.2 φ hφ hφc hφs
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hTm hKT
          (fun y hy => by simp [hz1 y hy]),
        setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hTm hKT
          (fun y hy => by simp [hz2 y hy])] at h
      exact h
    have hL := tendsto_setIntegral_smul hKc hcont (fun k => (hS k).1 K hKT hKc)
      (hval K hKT hKc).1 (hval K hKT hKc).2
    have hR := tendsto_setIntegral_smul hKc hφ.continuous (fun k => ((hS k).2.1 0).1 K hKT hKc)
      (hder 0 K hKT hKc).1 (hder 0 K hKT hKc).2
    have hlim := tendsto_nhds_unique ((hL.congr hk)) hR.neg
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hTm hKT
        (fun y hy => by simp [hz1 y hy]),
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hTm hKT
        (fun y hy => by simp [hz2 y hy])]
    exact hlim

end FinAtlas

end Forward

end LocalCalderon
