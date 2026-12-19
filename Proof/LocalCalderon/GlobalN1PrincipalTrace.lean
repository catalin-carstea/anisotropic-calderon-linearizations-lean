module

public import Proof.LocalCalderon.GlobalN1Principal

public section
noncomputable section

namespace LocalCalderon.GlobalN1

open Set MeasureTheory Filter Matrix Polynomial
open CalderonPatch.BoundaryLayer
open LocalCalderon.Global.Cap
open scoped ContDiff Manifold Topology

variable {d : ℕ}

theorem tangentialWave_neg_mul (ξ : Fin d → ℝ) (h : ℝ) (y : E d) :
    tangentialWave ξ h y * tangentialWave (-ξ) h y = 1 := by
  have hp : tangentialPhaseRead (-ξ) h = -tangentialPhaseRead ξ h := by
    ext i; simp [tangentialPhaseRead, Finset.sum_neg_distrib]
  simp only [tangentialWave, hp, _root_.neg_apply, Complex.ofReal_neg, mul_neg,
    ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

theorem traceCoefficient_continuousOn {ξ : Fin d → ℝ} {V : Set (E d)}
    (B : BoundaryLayerCoefficients ξ V) (hV : IsOpen V) {K : Set (E d)} (hK : IsClosed K)
    {a : E d → ℂ} (ha : ContDiffOn ℝ ∞ a V) (ha₀ : ∀ y ∉ K, a y = 0) (j : ℕ) :
    ContinuousOn (B.traceCoefficient a j) V := by
  have hp := (B.layerPolynomial_properties hV hK a ha ha₀ j).1
  have hκ : ContinuousOn (fun y => (B.kappa y : ℂ)) V :=
    Complex.continuous_ofReal.comp_continuousOn B.kappa_smooth.continuousOn
  have hformula (y : E d) :
      B.traceCoefficient a j y = (B.layerPolynomial a j y).coeff 1 -
        (B.kappa y : ℂ) * (B.layerPolynomial a j y).coeff 0 := by
    simp [BoundaryLayerCoefficients.traceCoefficient, profileDerivative, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
  exact ((hp 1).continuousOn.sub (hκ.mul (hp 0).continuousOn)).congr
    (fun y _ => hformula y)

namespace SignedMagneticReads

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace (d + 1)) M] [IsManifold (𝓡∂ (d + 1)) ∞ M]
  {D : ProductBoundaryChart (d + 1) M} {g : Metric (d + 1) M} {A : Form (d + 1) M}
  {q : M → ℂ} {y₀ : E (d + 1)} (S : SignedMagneticReads D g A q y₀)

theorem face_point_mem_modelChartTarget {z : E d} (hz : z ∈ S.signedFaceDomain) :
    euclideanCollar d (z, 0) ∈ modelChartTarget D := by
  change euclideanCollar d (z, 0) ∈ Metric.ball y₀ S.r at hz
  rw [modelChartTarget_eq]
  exact ⟨S.ambient_sub hz, by
    change 0 ≤ (euclideanCollar d (z, 0)) 0
    simp⟩

theorem normalFlux_on_face (U : E (d + 1) → ℂ) {z : E d}
    (hz : z ∈ S.signedFaceDomain)
    (hN : ∀ y ∈ modelChartTarget D, modelChartGramWithin g D y 0 0 = 1)
    (hOrth : ∀ y ∈ modelChartTarget D, ∀ i : Fin (d + 1), i ≠ 0 →
      modelChartGramWithin g D y 0 i = 0) :
    let y := euclideanCollar d (z, 0)
    S.flux U 0 y = (S.density y : ℂ) *
      (partialD 0 U y + Complex.I * S.magnetic y 0 * U y) := by
  let y := euclideanCollar d (z, 0)
  have hy := S.face_point_mem_modelChartTarget hz
  have hyb : y ∈ Metric.ball y₀ S.r ∩ halfSpace (d + 1) :=
    ⟨hz, (modelChartTarget_eq D ▸ hy).2⟩
  have hp := metricGramOfDerivative_posDef g _ (modelChartInverse_mfderivWithin_injective D hy)
  have hG := inv_normalBlock hp (hN _ hy) (fun i => hOrth _ hy _ (Fin.succ_ne_zero i))
  have hn : S.inverse y 0 0 = 1 := (congrFun (congrFun (S.inverse_eq hyb) 0) 0).trans hG.1
  have ht (i : Fin d) : S.inverse y i.succ 0 = 0 :=
    (congrFun (congrFun (S.inverse_eq hyb) i.succ) 0).trans (hG.2.1 i).2
  change S.flux U 0 y = (S.density y : ℂ) * (partialD 0 U y + Complex.I * S.magnetic y 0 * U y)
  unfold flux magneticDensityFlux weightedInverse
  simp [Fin.sum_univ_succ, hn, ht, Matrix.of_apply]

/-- The conormal pairing of a principal trial and its opposite-phase
boundary trace converges to the weighted tangential decay rate. -/
theorem tendsto_principalTrial_conormal {ξ : Fin d → ℝ} (hξ : ξ ≠ 0)
    {K : Set (E d)} (hK : IsCompact K) (hKV : K ⊆ S.signedFaceDomain)
    (a : E d → ℂ) (ha : ContDiffOn ℝ ∞ a S.signedFaceDomain) (ha₀ : ∀ z ∉ K, a z = 0)
    (η : ContDiffBump (0 : ℝ))
    (hN : ∀ y ∈ modelChartTarget D, modelChartGramWithin g D y 0 0 = 1)
    (hOrth : ∀ y ∈ modelChartTarget D, ∀ i : Fin (d + 1), i ≠ 0 →
      modelChartGramWithin g D y 0 i = 0)
    (v : ℕ → M → ℂ)
    (hv : ∀ k z, z ∈ K → v k (modelChartInverse D (euclideanCollar d (z, 0))) =
      tangentialWave (-ξ) (reciprocalFrequency k) z * a z) :
    Tendsto (fun k => -(reciprocalFrequency k : ℂ) *
      ∫ z : E d, S.flux (S.principalTrial hξ a η k) 0 (euclideanCollar d (z, 0)) *
        v k (modelChartInverse D (euclideanCollar d (z, 0)))) atTop
      (𝓝 (∫ z in K, (S.density (euclideanCollar d (z, 0)) : ℂ) *
        ((S.principalLayerCoeffs hξ).kappa z : ℂ) * a z ^ 2)) := by
  let B := S.principalLayerCoeffs hξ
  let y (z : E d) := euclideanCollar d (z, 0)
  let R (z : E d) : ℂ := S.density (y z)
  let T (j : ℕ) (z : E d) : ℂ := -R z * B.traceCoefficient a j z * a z
  let P (z : E d) : ℂ := -R z * (Complex.I * S.magnetic (y z) 0) * a z ^ 2
  have hy : Continuous y := (euclideanCollar d).continuous.comp (continuous_id'.prodMk continuous_const)
  have hR : Continuous R := Complex.continuous_ofReal.comp (S.density_smooth.continuous.comp hy)
  have ht (j : ℕ) : IntegrableOn (T j) K := by
    apply ContinuousOn.integrableOn_compact hK
    exact ((hR.neg.continuousOn.mul
      ((traceCoefficient_continuousOn B S.isOpen_signedFaceDomain hK.isClosed ha ha₀ j).mono
        hKV)).mul (ha.continuousOn.mono hKV))
  have hp : IntegrableOn P K := by
    apply ContinuousOn.integrableOn_compact hK
    exact (hR.neg.continuousOn.mul (continuous_const.mul
      ((S.magnetic_smooth 0).continuous.comp hy)).continuousOn).mul
      ((ha.continuousOn.mono hKV).pow 2)
  have hη₀ := η.one_of_mem_closedBall (Metric.mem_closedBall_self η.rIn_pos.le)
  have hη : HasDerivAt (η : ℝ → ℝ) 0 0 :=
    ((η.contDiff.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) 0).hasDerivAt).congr_deriv
      (cutoff_deriv_zero_inner η (Metric.mem_ball_self η.rIn_pos))
  have hformula (k : ℕ) :
      -(reciprocalFrequency k : ℂ) *
        (∫ z : E d, S.flux (S.principalTrial hξ a η k) 0 (y z) *
          v k (modelChartInverse D (y z))) =
        (∫ z in K, T 0 z) +
          (reciprocalFrequency k : ℂ) * ((∫ z in K, T 1 z) + ∫ z in K, P z) +
          (reciprocalFrequency k : ℂ)^2 * (∫ z in K, T 2 z) := by
    let h : ℂ := reciprocalFrequency k
    have hh : h ≠ 0 := Complex.ofReal_ne_zero.mpr (reciprocalFrequency_pos k).ne'
    obtain ⟨hU, -, hs⟩ := S.principalTrial_support hξ hK hKV a ha ha₀ η k
    have hzero (z : E d) (hz : z ∉ K) :
        S.flux (S.principalTrial hξ a η k) 0 (y z) * v k (modelChartInverse D (y z)) = 0 := by
      have hz' : y z ∉ tsupport (S.flux (S.principalTrial hξ a η k) 0) := by
        intro hf
        obtain ⟨p, hp, he⟩ := hs (S.flux_tsupport_subset _ _ hf)
        have he' : p = (z, 0) := (euclideanCollar d).injective he
        exact hz (show (z, (0 : ℝ)).1 ∈ K from he' ▸ hp.1)
      rw [image_eq_zero_of_notMem_tsupport hz', zero_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, ← integral_const_mul]
    have hfun : EqOn
        (fun z => -h * (S.flux (S.principalTrial hξ a η k) 0 (y z) *
          v k (modelChartInverse D (y z))))
        (fun z => T 0 z + h * (T 1 z + P z) + h^2 * T 2 z) K := by
      intro z hz
      have hd := modelPartial_euclideanCollar_normal (p := (z, 0))
        (hU.differentiable (by simp) (y z))
      have hd' : partialD 0 (S.principalTrial hξ a η k) (y z) =
          tangentialWave ξ (reciprocalFrequency k) z *
            ((∑ j ∈ Finset.range 3, h ^ j * B.traceCoefficient a j z) / h) := by
        rw [hd]
        have he : (fun t : ℝ => (S.principalTrial hξ a η k ∘ euclideanCollar d) (z, t)) =
            fun t => B.finiteWave a η 2 (reciprocalFrequency k) (z, t) := by
          funext t
          simp only [Function.comp_apply, principalTrial, ContinuousLinearEquiv.symm_apply_apply, B]
        change deriv (fun t : ℝ => (S.principalTrial hξ a η k ∘ euclideanCollar d) (z, t)) 0 = _
        rw [he, (B.hasDerivAt_finiteWave_normal a η hη hη₀ 2 (reciprocalFrequency k) z).deriv]
      change -h * (S.flux (S.principalTrial hξ a η k) 0 (y z) *
        v k (modelChartInverse D (y z))) = _
      rw [S.normalFlux_on_face _ (hKV hz) hN hOrth, hv k z hz, hd', S.principalTrial_face]
      let w := tangentialWave ξ (reciprocalFrequency k) z
      let w' := tangentialWave (-ξ) (reciprocalFrequency k) z
      have hw : w * w' = 1 := tangentialWave_neg_mul ξ _ z
      change -h * ((R z * (w * ((∑ j ∈ Finset.range 3, h ^ j * B.traceCoefficient a j z) / h) +
        Complex.I * S.magnetic (y z) 0 * (w * a z))) * (w' * a z)) = _
      calc
        _ = (w * w') * (-R z) * ((∑ j ∈ Finset.range 3, h ^ j * B.traceCoefficient a j z) * a z +
             h * (Complex.I * S.magnetic (y z) 0) * a z ^ 2) := by field_simp <;> ring
        _ = _ := by rw [hw]; simp [T, P, Finset.sum_range_succ]; ring
    rw [setIntegral_congr_fun hK.measurableSet hfun]
    have e₁ := integral_add ((ht 0).add (((ht 1).add hp).const_mul h)) ((ht 2).const_mul (h^2))
    have e₂ := integral_add (ht 0) (((ht 1).add hp).const_mul h)
    simp only [Pi.add_apply] at e₁ e₂
    rw [e₁, e₂, integral_const_mul, integral_const_mul]
    have e₃ := integral_add (ht 1) hp
    rw [e₃]
  have hlim : Tendsto (fun k => (reciprocalFrequency k : ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_reciprocalFrequency
  have hres : Tendsto (fun k => (∫ z in K, T 0 z) +
      (reciprocalFrequency k : ℂ) * ((∫ z in K, T 1 z) + ∫ z in K, P z) +
      (reciprocalFrequency k : ℂ)^2 * (∫ z in K, T 2 z)) atTop (𝓝 (∫ z in K, T 0 z)) := by
    simpa only [zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero] using
      (tendsto_const_nhds.add (hlim.mul tendsto_const_nhds)).add
        ((hlim.pow 2).mul tendsto_const_nhds)
  rw [show (∫ z in K, (S.density (y z) : ℂ) * ((S.principalLayerCoeffs hξ).kappa z : ℂ) * a z ^ 2) =
      ∫ z in K, T 0 z by
    apply setIntegral_congr_fun hK.measurableSet
    intro z _
    simp only [T, B.traceCoefficient_zero]
    change R z * (B.kappa z : ℂ) * a z ^ 2 = _
    ring]
  exact hres.congr (fun k => (hformula k).symm)

end SignedMagneticReads
end LocalCalderon.GlobalN1
