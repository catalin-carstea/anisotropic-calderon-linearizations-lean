module

public import Proof.LocalCalderon.GlobalT13Pullback
import TauCeti.Analysis.Distribution.TestFunction.ChangeOfVariables
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import Mathlib

/-! # T13: transport of distributional divergence through the cap chart -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.Cap
open Set Filter MeasureTheory TopologicalSpace TauCeti
open scoped ContDiff Topology Distributions

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The coordinate divergence equation tested on compactly supported smooth functions. -/
def DivTest (Ω : Opens V) (u : V → V) (g : V → ℝ) : Prop :=
  ∀ φ : 𝓓(Ω, ℝ), (∫ x, fderiv ℝ (φ : V → ℝ) x (u x)) = -(∫ x, φ x * g x)

/-- The inverse differential and the absolute Jacobian transport a weak divergence.
The proof uses the scalar test transported through the inverse change of variables. -/
theorem weakDivergence_piola (e : OpenPartialHomeomorph V V)
    (he : ContDiffOn ℝ ∞ e e.source) (he' : ContDiffOn ℝ ∞ e.symm e.target)
    {Ω : Opens V} (hmap : MapsTo e e.source Ω)
    {u : V → V} {g : V → ℝ} (hu : DivTest Ω u g) :
    let J := fun x => |(fderiv ℝ e x).det|
    let W := fun x => fderiv ℝ e.symm (e x) (u (e x))
    DivTest ⟨e.source, e.open_source⟩
      (fun x => J x • W x) (fun x => J x * g (e x)) := by
  let U : Opens V := ⟨e.source, e.open_source⟩
  let J := fun x => |(fderiv ℝ e x).det|
  let W := fun x => fderiv ℝ e.symm (e x) (u (e x))
  have hJ : ContDiffOn ℝ ∞ J e.source := e.contDiffOn_abs_det_fderiv_of_contDiffOn
    (m := ⊤) (by simp) he he'
  have hdet x hx := e.det_fderiv_ne_zero_of_contDiffOn he he' (by simp) (x := x) hx
  change DivTest U (fun x => J x • W x) (fun x => J x * g (e x))
  intro φ
  let ψ : 𝓓(Ω, ℝ) := TestFunction.pushforwardCLM e he he' (U := U) Subset.rfl hmap
    (TestFunction.smulLeftCLMOfContDiffOn hJ φ)
  have hval (x : V) (hx : x ∈ e.source) : ψ (e x) = φ x := by
    dsimp only [ψ]
    rw [TestFunction.pushforwardCLM_apply_of_mem_source _ hx,
      TestFunction.smulLeftCLMOfContDiffOn_apply]
    change (J x)⁻¹ * (J x * φ x) = φ x
    rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr (hdet x hx)), one_mul]
  have hd (x : V) (hx : x ∈ e.source) :
      fderiv ℝ (φ : V → ℝ) x (W x) = fderiv ℝ (ψ : V → ℝ) (e x) (u (e x)) := by
    obtain ⟨heD, heD'⟩ := e.differentiableAt_and_differentiableAt_symm_of_contDiffOn
      he he' (by simp) hx
    have hψ := (ψ.contDiff.differentiable (by simp) (e x)).hasFDerivAt.comp x heD.hasFDerivAt
    have hφ := hψ.congr_of_eventuallyEq (Filter.eventually_of_mem (e.open_source.mem_nhds hx)
        (fun y hy => (hval y hy).symm))
    have hinv := congrArg (fun L : V →L[ℝ] V => L (u (e x)))
      (e.fderiv_comp_fderiv_symm (e.map_source hx) (by rwa [e.left_inv hx]) heD')
    rw [hφ.fderiv]
    rw [e.left_inv hx] at hinv
    exact congrArg (fderiv ℝ (ψ : V → ℝ) (e x)) hinv
  have hψout (y : V) (hy : y ∉ e.target) : y ∉ tsupport (ψ : V → ℝ) := by
    intro hbad
    obtain ⟨x, hx, rfl⟩ := TestFunction.tsupport_pushforwardCLM_subset _ hbad
    exact hy (e.map_source ((TestFunction.smulLeftCLMOfContDiffOn hJ φ).tsupport_subset hx))
  have hφout (x : V) (hx : x ∉ e.source) : x ∉ tsupport (φ : V → ℝ) :=
    fun hx' => hx (φ.tsupport_subset hx')
  have hJac (f : V → ℝ) :
      (∫ y in e.target, f y) = ∫ x in e.source, J x * f (e x) := by
    exact integral_target_eq_integral_abs_det_fderiv_smul volume
      (fun x hx => ((he.differentiableOn (by simp)).differentiableAt
        (e.open_source.mem_nhds hx)).hasFDerivAt) f
  have hleft :
      (∫ x, fderiv ℝ (φ : V → ℝ) x (J x • W x)) =
        ∫ y, fderiv ℝ (ψ : V → ℝ) y (u y) := by
    have hs : (∫ x in e.source, fderiv ℝ (φ : V → ℝ) x (J x • W x)) =
        ∫ x, fderiv ℝ (φ : V → ℝ) x (J x • W x) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => by rw [fderiv_of_notMem_tsupport ℝ (hφout x hx), _root_.zero_apply])
    have ht : (∫ y in e.target, fderiv ℝ (ψ : V → ℝ) y (u y)) =
        ∫ y, fderiv ℝ (ψ : V → ℝ) y (u y) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hy => by rw [fderiv_of_notMem_tsupport ℝ (hψout y hy), _root_.zero_apply])
    rw [← hs, ← ht, hJac]
    refine setIntegral_congr_fun e.open_source.measurableSet fun x hx => ?_
    rw [map_smul, hd x hx]
    rfl
  have hright :
      (∫ x, φ x * (J x * g (e x))) = ∫ y, ψ y * g y := by
    have hs : (∫ x in e.source, φ x * (J x * g (e x))) =
        ∫ x, φ x * (J x * g (e x)) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => by rw [image_eq_zero_of_notMem_tsupport (hφout x hx), zero_mul])
    have ht : (∫ y in e.target, ψ y * g y) = ∫ y, ψ y * g y :=
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hy => by rw [image_eq_zero_of_notMem_tsupport (hψout y hy), zero_mul])
    rw [← hs, ← ht, hJac]
    refine setIntegral_congr_fun e.open_source.measurableSet fun x hx => ?_
    rw [hval x hx, mul_left_comm]
  exact hleft.trans ((hu ψ).trans
    (congrArg Neg.neg hright.symm))

end LocalCalderon.Global.Cap
