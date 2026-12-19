module

public import Proof.LocalCalderon.ENodeSetupIIIChartJet
import Proof.LocalCalderon.ENodeE1Reg
import Mathlib

@[expose] public section
noncomputable section

namespace LocalCalderon.Thm21.Geom

open Set TopologicalSpace MeasureTheory Filter
open scoped ContDiff Topology ENNReal
variable {n : ℕ}

attribute [local instance] ENodeE1Reg.instAddHaarP

private theorem chart_norm_two (e : E n ≃L[ℝ] E n) (Q : Set (E n)) (u : E n → ℂ) :
    eLpNorm (u ∘ e) 2 (volume.restrict (e ⁻¹' Q)) =
      ENNReal.ofReal (chartJacobian e)⁻¹ ^ (1 / 2 : ℝ) * eLpNorm u 2 (volume.restrict Q) := by
  have he : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  rw [← he.eLpNorm_map_measure, chart_map_restrict,
    eLpNorm_smul_measure_of_ne_zero_of_ne_top (by norm_num) (by norm_num)]
  norm_num [smul_eq_mul]

/-- Two-sided Green inverses for magnetic operators preserve their kernel
representative under the common linear chart change. -/
theorem greenKernel_linearPull [NeZero n] (e : E n ≃L[ℝ] E n) {U : Opens (E n)}
    {g : MetricField n} (hg : SmoothElliptic U g)
    {A : E n → Fin n → ℂ} (hA : ∀ i, ContDiffOn ℝ ∞ (fun x => A x i) U)
    {q : E n → ℂ} (hq : LInfLoc (U : Set (E n)) q) {G : P n → ℂ}
    (hG : GreenKernel (magOp g A q) U G) :
    GreenKernel (magOp (linearPullMetric e g) (linearPullPotential e A) (q ∘ e))
      ⟨e ⁻¹' (U : Set (E n)), U.isOpen.preimage e.continuous⟩ (G ∘ pairChart e) := by
  let V : Opens (E n) := ⟨e ⁻¹' (U : Set (E n)), U.isOpen.preimage e.continuous⟩
  let L := magOp g A q
  let L' := magOp (linearPullMetric e g) (linearPullPotential e A) (q ∘ e)
  let G' := G ∘ pairChart e
  let c : ℂ := (chartJacobian e : ℂ)
  let d : ℂ := c⁻¹
  have hd : d * c = 1 :=
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (chartJacobian_pos e).ne')
  have hsU : e.symm ⁻¹' (V : Set (E n)) = U := by
    ext x
    change e (e.symm x) ∈ U ↔ x ∈ U
    rw [e.apply_symm_apply]
  have hc (z : ℂ) : (chartJacobian e)⁻¹ • z = d * z := by simp [d, c, Complex.real_smul]
  have kernel (f : E n → ℂ) (x : E n) :
      kernelOp V G' f x = d * kernelOp U G (f ∘ e.symm) (e x) := by
    change (∫ y in e ⁻¹' (U : Set (E n)), G' (x, y) * f y) = _
    have hi := chart_integral e volume (U : Set (E n)) (fun y => G (e x, y) * f (e.symm y))
    simpa only [kernelOp, G', Function.comp_apply, pairChart_apply,
      ContinuousLinearEquiv.symm_apply_apply, hc] using hi
  have Bmem {f : E n → ℂ} (hf : MemLp f 2 volume) : MemLp (f ∘ e.symm) 2 volume := by
    have h := chart_memLp e.symm (Q := (univ : Set (E n))) (by simpa using hf)
    simpa only [preimage_univ, Measure.restrict_univ] using h
  change GreenKernel L' V G'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Q hQ hQc
    let Q' := e '' Q
    have hQ' : Q' ⊆ U := image_subset_iff.mpr hQ
    have hQ'c : IsCompact Q' := hQc.image e.continuous
    obtain ⟨C, hC⟩ := hG.bounded Q' hQ' hQ'c
    let c₁ : ENNReal := ENNReal.ofReal (chartJacobian e)⁻¹ ^ (1 / 2 : ℝ)
    let c₂ : ENNReal := ENNReal.ofReal (chartJacobian e.symm)⁻¹ ^ (1 / 2 : ℝ)
    let D : ENNReal := ‖d‖ₑ * c₁ * ENNReal.ofReal C * c₂
    have hD : D ≠ ⊤ := by
      apply ne_of_lt
      dsimp [D, c₁, c₂]
      repeat' apply ENNReal.mul_lt_top
      all_goals first | exact ENNReal.ofReal_lt_top | exact eNorm_lt_top |
        exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
    refine ⟨D.toReal, fun f hf hfs => ?_⟩
    have hf' : ∀ x ∉ Q', (f ∘ e.symm) x = 0 := fun x hx =>
      hfs (e.symm x) (fun h => hx ⟨e.symm x, h, e.apply_symm_apply x⟩)
    obtain ⟨hi, hb⟩ := hC (f ∘ e.symm) (Bmem hf) hf'
    have hpre : e ⁻¹' Q' = Q := e.injective.preimage_image Q
    constructor
    · have hi' := chart_ae e hi
      rw [hpre] at hi'
      filter_upwards [hi'] with x hx
      have he : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
      have hcomp := he.integrable_map_iff.mp
        (show Integrable (fun y => G (e x,y) * f (e.symm y)) (Measure.map e (volume.restrict V)) by
          change Integrable _ (Measure.map e (volume.restrict (e ⁻¹' (U : Set (E n)))))
          rw [chart_map_restrict]
          exact hx.smul_measure ENNReal.ofReal_ne_top)
      change Integrable (fun y => G (e x, e y) * f (e.symm (e y))) (volume.restrict V) at hcomp
      simpa only [G', Function.comp_apply, pairChart_apply, ContinuousLinearEquiv.symm_apply_apply]
        using hcomp
    · have h₁ := chart_norm_two e Q' (kernelOp U G (f ∘ e.symm))
      rw [hpre] at h₁
      have h₂ := chart_norm_two e.symm univ f
      simp only [preimage_univ, Measure.restrict_univ] at h₂
      rw [show kernelOp V G' f = d • ((kernelOp U G (f ∘ e.symm)) ∘ e) from funext (kernel f),
        eLpNorm_const_smul, h₁, ENNReal.ofReal_toReal hD]
      calc
        _ ≤ ‖d‖ₑ * (c₁ * (ENNReal.ofReal C * eLpNorm (f ∘ e.symm) 2 volume)) := by gcongr
        _ = _ := by rw [h₂]; simp only [D, c₂, mul_assoc]
  · intro f hf hfc hfs φ hφ hφc hφs
    let ψ := φ ∘ e.symm
    have hψ : ContDiff ℝ ∞ ψ := hφ.comp e.symm.contDiff
    have hψc : HasCompactSupport ψ := hφc.comp_homeomorph e.symm.toHomeomorph
    have hψs : tsupport ψ ⊆ U := by
      change tsupport (φ ∘ e.symm) ⊆ _
      rw [chart_tsupport, ← hsU]
      exact preimage_mono hφs
    have hfs' : tsupport (f ∘ e.symm) ⊆ U := by
      rw [chart_tsupport, ← hsU]
      exact preimage_mono hfs
    have hright := hG.right_inv (f ∘ e.symm) (Bmem hf) (hfc.comp_homeomorph e.symm.toHomeomorph)
      hfs' ψ hψ hψc hψs
    have htest : ψ ∘ e = φ := funext fun x => by simp [ψ]
    have ht (x : E n) : L'.appT φ x = c * L.appT ψ (e x) := by
      rw [← htest]
      exact magOp_appT_linearPull_test e U hg hA q hψ hψs x
    calc
      (∫ x, kernelOp V G' f x * L'.appT φ x) =
          ∫ x, (fun y => kernelOp U G (f ∘ e.symm) y * L.appT ψ y) (e x) := by
        congr 1
        funext x
        rw [kernel, ht, mul_mul_mul_comm, hd, one_mul]
      _ = ∫ x, (fun y => (f ∘ e.symm) y * ψ y) (e x) := by
        rw [chart_integral_univ e volume (fun y => kernelOp U G (f ∘ e.symm) y * L.appT ψ y),
          chart_integral_univ e volume (fun y => (f ∘ e.symm) y * ψ y), hright]
      _ = ∫ x, f x * φ x := by simp [ψ]
  · intro u Du D2u hu huc hus
    let w := u ∘ e.symm
    let Dw := fun x => chartDerivative e.symm (Du (e.symm x))
    let D2w := fun x => (chartDerivative e.symm).comp ((D2u (e.symm x)).comp e.symm.toContinuousLinearMap)
    have hw : H2Loc U w Dw D2w := by
      have h := chart_h2 e.symm hu
      have heq : (⟨e.symm ⁻¹' (V : Set (E n)), V.isOpen.preimage e.symm.continuous⟩ :
          Opens (E n)) = U := Opens.ext hsU
      rwa [heq] at h
    have hws : tsupport w ⊆ U := by
      change tsupport (u ∘ e.symm) ⊆ _
      rw [chart_tsupport, ← hsU]
      exact preimage_mono hus
    have hinv := hG.left_inv w Dw D2w hw (huc.comp_homeomorph e.symm.toHomeomorph) hws
    have hp := chart_ae e hinv
    have hj0 := magOp_jet_linearPull e hg hA hq hw
    have hu' : w ∘ e = u := funext fun x => by simp [w]
    have hD (x : E n) : chartDerivative e (Dw (e x)) = Du x := by
      ext v
      simp only [chartDerivative_apply, Dw, ContinuousLinearEquiv.symm_apply_apply]
    have hD2 (x : E n) :
        (chartDerivative e).comp ((D2w (e x)).comp e.toContinuousLinearMap) = D2u x := by
      ext v z
      simp only [ContinuousLinearMap.comp_apply, chartDerivative_apply, D2w,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
    have hj : ∀ᵐ x ∂volume.restrict V,
        L'.jet u Du D2u x = c * L.jet w Dw D2w (e x) := by
      simpa only [hu', hD, hD2, L', L, c, V, EventuallyEq] using hj0
    have hj' := chart_ae e.symm hj
    rw [hsU] at hj'
    have jk (x : E n) :
        kernelOp U G ((L'.jet u Du D2u) ∘ e.symm) (e x) =
          c * kernelOp U G (L.jet w Dw D2w) (e x) := by
      unfold kernelOp
      rw [← integral_const_mul]
      refine integral_congr_ae (hj'.mono fun y hy => ?_)
      change L'.jet u Du D2u (e.symm y) = _ at hy
      simp only [Function.comp_apply, hy, ContinuousLinearEquiv.apply_symm_apply]
      ring
    filter_upwards [hp] with x hx
    rw [kernel, jk, ← mul_assoc, hd, one_mul, hx]
    simp [w]
  · have hpre : pairChart e ⁻¹' (((U : Set (E n)) ×ˢ (U : Set (E n))) ∩ offDiag) =
        ((V : Set (E n)) ×ˢ (V : Set (E n))) ∩ offDiag := by
      rw [preimage_inter, pairChart_offDiag]
      rfl
    have h := chart_l2 (pairChart e) hG.offDiag_l2
    rwa [hpre] at h

end LocalCalderon.Thm21.Geom
