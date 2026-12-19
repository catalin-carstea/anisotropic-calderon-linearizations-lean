module

public import Mathlib
public import Proof.LocalCalderon.GlobalN1BNormal
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

public section
noncomputable section

namespace LocalCalderon.GlobalN1

open MeasureTheory Filter
open scoped Topology ContDiff

/-- The exponential of the cut off normal primitive of the magnetic form. -/
def normalMagneticGauge (χ : ℝ → ℝ) (A : ℝ → ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (χ t : ℂ) * ∫ s in (0 : ℝ)..t, A s)

@[simp] theorem normalMagneticGauge_zero (χ : ℝ → ℝ) (A : ℝ → ℂ) :
    normalMagneticGauge χ A 0 = 1 := by
  simp [normalMagneticGauge]

theorem normalMagneticGauge_ne_zero (χ : ℝ → ℝ) (A : ℝ → ℂ) (t : ℝ) :
    normalMagneticGauge χ A t ≠ 0 :=
  Complex.exp_ne_zero _

theorem normalMagneticGauge_eq_one {χ : ℝ → ℝ} {A : ℝ → ℂ} {t : ℝ} (ht : χ t = 0) :
    normalMagneticGauge χ A t = 1 := by
  simp [normalMagneticGauge, ht]

/-- A smooth family of signed collar coefficients has a jointly smooth normal gauge. -/
theorem contDiff_normalMagneticGauge {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {χ : ℝ → ℝ} {A : Y × ℝ → ℂ} (hχ : ContDiff ℝ ∞ χ) (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (fun p : Y × ℝ => normalMagneticGauge χ (fun s => A (p.1, s)) p.2) := by
  let F (p : (Y × ℝ) × ℝ) := A (p.1.1, p.2 * p.1.2)
  have hF : ContDiff ℝ ∞ F :=
    hA.comp ((contDiff_fst.comp contDiff_fst).prodMk
      (contDiff_snd.mul (contDiff_snd.comp contDiff_fst)))
  have hparam : ContDiff ℝ ∞ (fun p : Y × ℝ => ∫ r : unitInterval, F (p, r)) := by
    rw [← contDiffOn_univ]
    simpa only [one_smul] using
      (TauCeti.contDiffOn_integral_smul_of_contDiffOn
        (μ := volume) (U := Set.univ) (W := Set.univ) (ι := fun r : unitInterval => (r : ℝ))
        (g := fun _ => (1 : ℝ)) (integrable_const _)
        continuous_subtypeVal isOpen_univ hF.contDiffOn (fun _ _ _ => Set.mem_univ _))
  have he (p : Y × ℝ) :
      (∫ s in (0 : ℝ)..p.2, A (p.1, s)) = p.2 • ∫ r : unitInterval, F (p, r) := by
    rw [unitInterval.volume_def, integral_subtype_comap (measurableSet_Icc : MeasurableSet unitInterval) (fun r => F (p, r)),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    by_cases ht : p.2 = 0
    · simp [ht]
    · dsimp only [F]
      rw [intervalIntegral.integral_comp_mul_right (fun s => A (p.1, s)) ht,
        zero_mul, one_mul, smul_smul, mul_inv_cancel₀ ht, one_smul]
  simp only [normalMagneticGauge, he]
  exact ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hχ.comp contDiff_snd))).mul
    (contDiff_snd.smul hparam)).cexp

/-- In the germ where the cutoff is one, the normal magnetic component
vanishes with the sign convention in `Gauges`. -/
theorem normalMagneticGauge_cancels {χ : ℝ → ℝ} {A : ℝ → ℂ} (hA : Continuous A)
    {t : ℝ} (hχ : χ =ᶠ[𝓝 t] fun _ => 1) :
    A t - Complex.I * (normalMagneticGauge χ A t)⁻¹ *
      deriv (normalMagneticGauge χ A) t = 0 := by
  have hpr := intervalIntegral.integral_hasDerivAt_right
    (hA.intervalIntegrable 0 t) hA.stronglyMeasurable.stronglyMeasurableAtFilter hA.continuousAt
  have hd := (hpr.const_mul (-Complex.I)).cexp
  have he : (fun x => Complex.exp (-Complex.I * ∫ s in (0 : ℝ)..x, A s)) =ᶠ[𝓝 t]
      normalMagneticGauge χ A := by
    filter_upwards [hχ] with s hs
    simp [normalMagneticGauge, hs]
  have hz := normalMagneticGauge_ne_zero χ A t
  rw [(hd.congr_of_eventuallyEq he.symm).deriv, he.eq_of_nhds]
  calc
    _ = A t + Complex.I ^ 2 * ((normalMagneticGauge χ A t)⁻¹ *
      normalMagneticGauge χ A t) * A t := by ring
    _ = 0 := by simp [Complex.I_sq, hz]

/-- A smooth coefficient equal to one on the face can be made positive
by postcomposition while preserving its entire germ at every face point. -/
theorem exists_pos_contDiff_same_germ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : E → ℝ} (hc : ContDiff ℝ ∞ c) :
    ∃ cPos : E → ℝ, ContDiff ℝ ∞ cPos ∧ (∀ x, 0 < cPos x) ∧
      ∀ x, c x = 1 → cPos =ᶠ[𝓝 x] c := by
  let η : ContDiffBump (1 : ℝ) :=
    { rIn := 1 / 4, rOut := 1 / 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let φ (s : ℝ) := η s * s + (1 - η s)
  have hφ : ContDiff ℝ ∞ φ :=
    (η.contDiff.mul contDiff_id).add (contDiff_const.sub η.contDiff)
  have hφpos (s : ℝ) : 0 < φ s := by
    by_cases hs : 0 < s
    · by_cases hη : η s = 0
      · simp [φ, hη]
      · have hp : 0 < η s := lt_of_le_of_ne η.nonneg (Ne.symm hη)
        exact add_pos_of_pos_of_nonneg (mul_pos hp hs) (sub_nonneg.mpr η.le_one)
    · have hn : s ∉ Function.support η := by
        rw [η.support_eq]
        simp only [Metric.mem_ball, η, Real.dist_eq, not_lt]
        exact le_trans (by norm_num : (1 : ℝ) / 2 ≤ 1)
          (le_trans (by linarith) (neg_le_abs (s - 1)))
      have hη : η s = 0 := Function.notMem_support.mp hn
      simp [φ, hη]
  refine ⟨φ ∘ c, hφ.comp hc, fun x => hφpos (c x), ?_⟩
  intro x hx
  have ht : Tendsto c (𝓝 x) (𝓝 (1 : ℝ)) := hx ▸ hc.continuous.continuousAt.tendsto
  filter_upwards [η.eventuallyEq_one.comp_tendsto ht] with y hy
  have hη : η (c y) = 1 := hy
  simp [φ, hη]

namespace Normal

variable {d : ℕ}

/-- The collar Laplacian depends on the germ of its argument. -/
theorem lapC_germ_congr (C : Collar d) {f g : (Fin d → ℝ) × ℝ → ℝ}
    {p : (Fin d → ℝ) × ℝ} (h : f =ᶠ[𝓝 p] g) :
    lapC C f =ᶠ[𝓝 p] lapC C g := by
  have hdt {a b : (Fin d → ℝ) × ℝ → ℝ} (hab : a =ᶠ[𝓝 p] b) :
      dt a =ᶠ[𝓝 p] dt b := by
    filter_upwards [hab.fderiv (𝕜 := ℝ)] with z hz
    simp only [dt, hz]
  have hdx (i : Fin d) {a b : (Fin d → ℝ) × ℝ → ℝ} (hab : a =ᶠ[𝓝 p] b) :
      dx i a =ᶠ[𝓝 p] dx i b := by
    filter_upwards [hab.fderiv (𝕜 := ℝ)] with z hz
    simp only [dx, hz]
  have htang (i j : Fin d) :
      dx i (fun z => C.vol z.1 z.2 * (C.h z.1 z.2)⁻¹ i j * dx j f z) =ᶠ[𝓝 p]
      dx i (fun z => C.vol z.1 z.2 * (C.h z.1 z.2)⁻¹ i j * dx j g z) := by
    apply hdx
    filter_upwards [hdx j h] with z hz
    rw [hz]
  have hAll := Filter.eventually_all.2 (fun i : Fin d =>
    Filter.eventually_all.2 (htang i))
  filter_upwards [hdt h, hdt (hdt h), hAll] with z hz hzz htan
  simp only [lapC, hz, hzz, htan]

/-- A positive conformal factor realizes the normal Taylor normalization in
the signed collar, with value one and zero first normal derivative. -/
theorem collar_pos_normal_laplacian_jets (C : Collar d) :
    ∃ c : (Fin d → ℝ) × ℝ → ℝ, ContDiff ℝ ∞ c ∧ (∀ p, 0 < c p) ∧
      (∀ x, c (x, 0) = 1) ∧ (∀ x, deriv (fun t => c (x, t)) 0 = 0) ∧
      ∀ k : ℕ, ∀ x : Fin d → ℝ,
        iteratedDeriv k (fun t => -lapC C c (x, t) + (C.q x t).re * c (x, t)) 0 = 0 := by
  obtain ⟨raw, hraw, hval, hder, hjets⟩ := collar_normal_laplacian_jets C
  obtain ⟨c, hc, hpos, hgerm⟩ := exists_pos_contDiff_same_germ hraw
  have hs (x : Fin d → ℝ) : Tendsto (fun t : ℝ => (x, t)) (𝓝 0) (𝓝 (x, 0)) :=
    (continuous_const.prodMk continuous_id').continuousAt.tendsto
  refine ⟨c, hc, hpos, fun x => (hgerm (x, 0) (hval x)).eq_of_nhds.trans (hval x),
    fun x => ?_, fun k x => ?_⟩
  · exact ((hgerm (x, 0) (hval x)).comp_tendsto (hs x)).deriv_eq.trans (hder x)
  · have he := hgerm (x, 0) (hval x)
    have hl := (lapC_germ_congr C he).comp_tendsto (hs x)
    have he' := he.comp_tendsto (hs x)
    have hL : (fun t => -lapC C c (x, t) + (C.q x t).re * c (x, t)) =ᶠ[𝓝 0]
        (fun t => -lapC C raw (x, t) + (C.q x t).re * raw (x, t)) := by
      filter_upwards [hl, he'] with t ht ht'
      change lapC C c (x, t) = lapC C raw (x, t) at ht
      change c (x, t) = raw (x, t) at ht'
      rw [ht, ht']
    exact (hL.iteratedDeriv_eq k).trans (hjets k x)

end Normal

end LocalCalderon.GlobalN1
