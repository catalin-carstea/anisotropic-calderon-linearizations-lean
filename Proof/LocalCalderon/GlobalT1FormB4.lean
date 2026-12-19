module

public import Proof.LocalCalderon.GlobalT1Form
public import Proof.LocalCalderon.GlobalT1FormAlg
public import Proof.LocalCalderon.GlobalT1FormChart
public import Proof.LocalCalderon.GlobalT1FormPhi
import Mathlib

/-! # B4: the pointwise chart identity -/

@[expose] public section
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LocalCalderon.Global.T1Form
open Set MeasureTheory Filter Finset
open scoped ContDiff Manifold Topology ENNReal
open LocalCalderon

variable {n : ℕ}

theorem contDiffAt_partialD {f : E n → ℝ} {y : E n} (hf : ContDiffAt ℝ ∞ f y) (a : Fin n) :
    ContDiffAt ℝ ∞ (partialD a f) y := by
  have h : ContDiffAt ℝ ∞ (fun z => fderiv ℝ f z) y := hf.fderiv_right (by simp)
  exact h.clm_apply contDiffAt_const

theorem partialD_partialD_symm {f : E n → ℝ} {y : E n} (hf : ContDiffAt ℝ ∞ f y) (i a : Fin n) :
    partialD i (partialD a f) y = partialD a (partialD i f) y := by
  have hs : IsSymmSndFDerivAt ℝ f y :=
    hf.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; simp)
  have hd : DifferentiableAt ℝ (fun z => fderiv ℝ f z) y :=
    (hf.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have h1 : ∀ i a : Fin n, partialD i (partialD a f) y = fderiv ℝ (fderiv ℝ f) y (axis i) (axis a) := by
    intro i a
    unfold partialD
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [h1, h1]
  exact hs _ _

variable [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

local notation "J" => 𝓡∂ n

/-- The density-weighted pairing `Φ = √det G · ⟨du, dv⟩` in the chart `p`. -/
def PhiChart (g : Metric n M) (p : M) (uh vh : E n → ℝ) : E n → ℝ :=
  PhiF (fun z => coeff g p z) (fun i => partialD i uh) (fun i => partialD i vh)

theorem coeff_symm' (g : Metric n M) (p : M) (z : E n) (i j : Fin n) :
    coeff g p z i j = coeff g p z j i := g.symm _ _ _

/-- **B4, pointwise.** -/
theorem chart_pointwise (g : Metric n M) (k : Tensor n M) (hks : ∀ x a b, k x a b = k x b a)
    {u v : M → ℝ} (hu : ContMDiff J 𝓘(ℝ, ℝ) ∞ u) (hv : ContMDiff J 𝓘(ℝ, ℝ) ∞ v)
    (p : M) {y : E n} (hy : y ∈ interior (extChartAt J p).target)
    (Vf : Fin n → E n → ℝ) (D : Fin n → Fin n → ℝ)
    (hK : ∀ i j, tensorCoeff k p i j y = ∑ a,
      (Vf a y * partialD a (fun z => coeff g p z i j) y +
        coeff g p y a j * D i a + coeff g p y i a * D j a)) :
    Real.sqrt (coeff g p y).det *
        (variation g k u v ((extChartAt J p).symm y)
          + ∑ i, ∑ j, (coeff g p y)⁻¹ i j *
              (∑ a, (D i a * partialD a (u ∘ (extChartAt J p).symm) y +
                Vf a y * partialD i (partialD a (u ∘ (extChartAt J p).symm)) y)) *
              duC v p y j
          + ∑ i, ∑ j, (coeff g p y)⁻¹ i j *
              (∑ a, (D i a * partialD a (v ∘ (extChartAt J p).symm) y +
                Vf a y * partialD i (partialD a (v ∘ (extChartAt J p).symm)) y)) *
              duC u p y j) =
      ∑ a, (partialD a (PhiChart g p (u ∘ (extChartAt J p).symm) (v ∘ (extChartAt J p).symm)) y
        * Vf a y + PhiChart g p (u ∘ (extChartAt J p).symm) (v ∘ (extChartAt J p).symm) y
          * D a a) := by
  have hyt : y ∈ (extChartAt J p).target := interior_subset hy
  set uh := u ∘ (extChartAt J p).symm with huh
  set vh := v ∘ (extChartAt J p).symm with hvh
  have hnh : interior (extChartAt J p).target ∈ 𝓝 y := isOpen_interior.mem_nhds hy
  have htn : (extChartAt J p).target ∈ 𝓝 y := Filter.mem_of_superset hnh interior_subset
  have hud : ContDiffAt ℝ ∞ uh y := (contDiffOn_read hu p).contDiffAt htn
  have hvd : ContDiffAt ℝ ∞ vh y := (contDiffOn_read hv p).contDiffAt htn
  have hGd : ∀ i j, ContDiffAt ℝ ∞ (fun z => coeff g p z i j) y := fun i j =>
    (coeff_contDiffOn g p i j).contDiffAt htn
  have hdet := coeff_det_pos g p hyt
  have hP := fun a => fderiv_PhiF (Gf := fun z => coeff g p z) (y := y)
    (fun z i j => coeff_symm' g p z i j) (fun i j => (hGd i j).of_le (by simp)) hdet
    (uf := fun i => partialD i uh) (vf := fun i => partialD i vh)
    (fun i => (contDiffAt_partialD hud i).of_le (by simp))
    (fun i => (contDiffAt_partialD hvd i).of_le (by simp)) a
  have hdu : ∀ i, duC u p y i = partialD i uh y := fun i =>
    (fderiv_read_axis hu p hy i).symm
  have hdv : ∀ i, duC v p y i = partialD i vh y := fun i =>
    (fderiv_read_axis hv p hy i).symm
  have hGs : ∀ i j, coeff g p y i j = coeff g p y j i := fun i j => coeff_symm' g p y i j
  have hunit : IsUnit (coeff g p y).det := isUnit_iff_ne_zero.2 hdet.ne'
  have hGis : ∀ i j, (coeff g p y)⁻¹ i j = (coeff g p y)⁻¹ j i := by
    intro i j
    have hT : Matrix.transpose (coeff g p y) = coeff g p y := by ext a b; exact hGs b a
    have h : Matrix.transpose ((coeff g p y)⁻¹) = (coeff g p y)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hT]
    exact (congrFun (congrFun h i) j).symm
  have hGi : ∀ i j, ∑ l, (coeff g p y)⁻¹ i l * coeff g p y l j = if i = j then 1 else 0 := by
    intro i j
    have h := congrFun (congrFun (Matrix.nonsing_inv_mul (coeff g p y) hunit) i) j
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  have hHu : ∀ i a, partialD i (partialD a uh) y = partialD a (partialD i uh) y :=
    fun i a => partialD_partialD_symm hud i a
  have hHv : ∀ i a, partialD i (partialD a vh) y = partialD a (partialD i vh) y :=
    fun i a => partialD_partialD_symm hvd i a
  have hAlg := alg_B4 (coeff g p y) ((coeff g p y)⁻¹) hGs hGis hGi
    (fun a => Matrix.of fun i j => fderiv ℝ (fun z => coeff g p z i j) y (axis a))
    (fun a => Vf a y) D (fun i => partialD i uh y) (fun i => partialD i vh y)
    (fun i => ∑ k, (coeff g p y)⁻¹ i k * partialD k uh y)
    (fun i => ∑ k, (coeff g p y)⁻¹ i k * partialD k vh y)
    (fun i a => partialD i (partialD a uh) y) (fun i a => partialD i (partialD a vh) y)
    hHu hHv (fun i => rfl) (fun i => rfl) (Real.sqrt (coeff g p y).det)
    (Matrix.of fun i j => tensorCoeff k p i j y) (fun i j => hK i j)
  have hP' : ∀ a, partialD a (PhiChart g p uh vh) y = _ := fun a => hP a
  rw [variation_chart g k u v p hyt hks]
  simp only [hdu, hdv, hP']
  have hswap : ∑ i, ∑ j, (coeff g p y)⁻¹ i j *
        (∑ a, (D i a * partialD a vh y + Vf a y * partialD i (partialD a vh) y)) *
          partialD j uh y =
      ∑ i, ∑ j, (coeff g p y)⁻¹ i j * partialD i uh y *
        ∑ a, (D j a * partialD a vh y + Vf a y * partialD j (partialD a vh) y) := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hGis i j]; ring
  rw [hswap]
  simp only [Matrix.of_apply] at hAlg ⊢
  exact hAlg

/-- Chart reading of `dPair`. -/
theorem dPair_chart (g : Metric n M) (Dw : Form n M) (v : M → ℝ) (p : M) {y : E n}
    (hy : y ∈ (extChartAt J p).target) :
    dPair g Dw v ((extChartAt J p).symm y) =
      ∑ i, ∑ j, (((coeff g p y)⁻¹ i j : ℝ) : ℂ) * Dw ((extChartAt J p).symm y) (frame p y i) *
        ((duC v p y j : ℝ) : ℂ) := by
  unfold dPair
  exact gram_contraction_eq_coeff g p hy (Dw ((extChartAt J p).symm y))
    (Complex.ofRealCLM.comp (mfderiv J 𝓘(ℝ, ℝ) v ((extChartAt J p).symm y)))

variable [MeasurableSpace M] [BorelSpace M]

/-- **B4.** The chart identity, almost everywhere on the interior of the chart target. -/
theorem chart_ae {g : Metric n M} {Γ : Set M} {k : Tensor n M} {X : ∀ x : M, TangentSpace J x}
    (hks : ∀ x a b, k x a b = k x b a)
    {u v : M → ℝ} (hu : ContMDiff J 𝓘(ℝ, ℝ) ∞ u) (hv : ContMDiff J 𝓘(ℝ, ℝ) ∞ v)
    (p : M) {D : Fin n → Fin n → E n → ℝ} (hD : GaugeData g Γ k X p D)
    {Dw Dw' : Form n M}
    (hDw : ∀ i, (fun y => Dw ((extChartAt J p).symm y) (frame p y i)) =ᵐ[volume.restrict
        (extChartAt J p).target]
          cFormC (u ∘ (extChartAt J p).symm) (components X p) D i)
    (hDw' : ∀ i, (fun y => Dw' ((extChartAt J p).symm y) (frame p y i)) =ᵐ[volume.restrict
        (extChartAt J p).target]
          cFormC (v ∘ (extChartAt J p).symm) (components X p) D i) :
    ∀ᵐ y ∂volume.restrict (interior (extChartAt J p).target),
      ((Real.sqrt (coeff g p y).det : ℝ) : ℂ) *
        (((variation g k u v ((extChartAt J p).symm y) : ℝ) : ℂ)
          + dPair g Dw v ((extChartAt J p).symm y) + dPair g Dw' u ((extChartAt J p).symm y)) =
      ((∑ a, (partialD a (PhiChart g p (u ∘ (extChartAt J p).symm) (v ∘ (extChartAt J p).symm)) y
        * components X p a y + PhiChart g p (u ∘ (extChartAt J p).symm)
          (v ∘ (extChartAt J p).symm) y * D a a y) : ℝ) : ℂ) := by
  have hmono : volume.restrict (interior (extChartAt J p).target) ≤
      volume.restrict (extChartAt J p).target := Measure.restrict_mono interior_subset le_rfl
  have h1 := ae_all_iff.2 fun i => ae_all_iff.2 fun j => hD.2.2.2.2 i j
  have h2 := ae_all_iff.2 fun i => (hDw i).filter_mono (ae_mono hmono)
  have h3 := ae_all_iff.2 fun i => (hDw' i).filter_mono (ae_mono hmono)
  have h4 := ae_restrict_mem (μ := volume) (isOpen_interior (s := (extChartAt J p).target)).measurableSet
  filter_upwards [h1, h2, h3, h4] with y hK hdw hdw' hyi
  have hyt : y ∈ (extChartAt J p).target := interior_subset hyi
  rw [dPair_chart g Dw v p hyt, dPair_chart g Dw' u p hyt]
  simp only [hdw, hdw', cFormC, cFormR]
  have := chart_pointwise g k hks hu hv p hyi (components X p) (fun i a => D i a y)
    (fun i j => hK i j)
  rw [← this]
  push_cast
  ring

/-- The global function `⟨du, dv⟩_g`. -/
def innerGrad (g : Metric n M) (u v : M → ℝ) (x : M) : ℝ := g.inner x (grad g u x) (grad g v x)

/-- `Φ` of the chart reading equals `√det · ⟨du, dv⟩` on the interior of the target. -/
theorem phiChart_eq (g : Metric n M) {u v : M → ℝ} (hu : ContMDiff J 𝓘(ℝ, ℝ) ∞ u)
    (hv : ContMDiff J 𝓘(ℝ, ℝ) ∞ v) (p : M) {z : E n} (hz : z ∈ interior (extChartAt J p).target) :
    PhiChart g p (u ∘ (extChartAt J p).symm) (v ∘ (extChartAt J p).symm) z =
      Real.sqrt (coeff g p z).det * innerGrad g u v ((extChartAt J p).symm z) := by
  have hzt : z ∈ (extChartAt J p).target := interior_subset hz
  unfold PhiChart PhiF innerGrad
  congr 1
  rw [inner_grad_eq]
  have := gram_contraction_eq_coeff_real g p hzt (mfderiv J 𝓘(ℝ, ℝ) u ((extChartAt J p).symm z))
    (mfderiv J 𝓘(ℝ, ℝ) v ((extChartAt J p).symm z))
  refine Eq.trans ?_ this.symm
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have h1 := fderiv_read_axis hu p hz i
  have h2 := fderiv_read_axis hv p hz j
  simp only [partialD]
  rw [h1, h2]
  rfl

/-- **B4, in the shape required by the divergence theorem.** With the real density
`cfun y = √det · ⟨du, dv⟩(e.symm y)` and the real function
`F = variation + Re dPair + Re dPair'`. -/
theorem chart_ae_real {g : Metric n M} {Γ : Set M} {k : Tensor n M}
    {X : ∀ x : M, TangentSpace J x}
    (hks : ∀ x a b, k x a b = k x b a)
    {u v : M → ℝ} (hu : ContMDiff J 𝓘(ℝ, ℝ) ∞ u) (hv : ContMDiff J 𝓘(ℝ, ℝ) ∞ v)
    (p : M) {D : Fin n → Fin n → E n → ℝ} (hD : GaugeData g Γ k X p D)
    {Dw Dw' : Form n M}
    (hDw : ∀ i, (fun y => Dw ((extChartAt J p).symm y) (frame p y i)) =ᵐ[volume.restrict
        (extChartAt J p).target]
          cFormC (u ∘ (extChartAt J p).symm) (components X p) D i)
    (hDw' : ∀ i, (fun y => Dw' ((extChartAt J p).symm y) (frame p y i)) =ᵐ[volume.restrict
        (extChartAt J p).target]
          cFormC (v ∘ (extChartAt J p).symm) (components X p) D i) :
    ∀ᵐ y ∂volume.restrict (interior (extChartAt J p).target),
      Real.sqrt (coeff g p y).det *
        (variation g k u v ((extChartAt J p).symm y)
          + (dPair g Dw v ((extChartAt J p).symm y)).re
          + (dPair g Dw' u ((extChartAt J p).symm y)).re) =
      ∑ a, (partialD a (fun z => Real.sqrt (coeff g p z).det *
              innerGrad g u v ((extChartAt J p).symm z)) y * components X p a y +
            Real.sqrt (coeff g p y).det * innerGrad g u v ((extChartAt J p).symm y) * D a a y) := by
  have h4 := ae_restrict_mem (μ := volume)
    (isOpen_interior (s := (extChartAt J p).target)).measurableSet
  filter_upwards [chart_ae hks hu hv p hD hDw hDw', h4] with y hy hyi
  have hev : PhiChart g p (u ∘ (extChartAt J p).symm) (v ∘ (extChartAt J p).symm) =ᶠ[𝓝 y]
      fun z => Real.sqrt (coeff g p z).det * innerGrad g u v ((extChartAt J p).symm z) :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds hyi) fun z hz => phiChart_eq g hu hv p hz
  have hpd : ∀ a, partialD a (fun z => Real.sqrt (coeff g p z).det *
      innerGrad g u v ((extChartAt J p).symm z)) y =
      partialD a (PhiChart g p (u ∘ (extChartAt J p).symm) (v ∘ (extChartAt J p).symm)) y :=
    fun a => by unfold partialD; rw [hev.fderiv_eq]
  have hval := phiChart_eq g hu hv p hyi
  simp only [hpd, ← hval]
  have := congrArg Complex.re hy
  simpa [Complex.mul_re, Complex.add_re] using this

end LocalCalderon.Global.T1Form
