module

public import Proof.LocalCalderon.GlobalDefs
public import Proof.LocalCalderon.GlobalG10
public import Proof.LocalCalderon.GlobalG10a
public import Proof.LocalCalderon.GlobalG7Main
public import Proof.LocalCalderon.GlobalT1Orth
public import Proof.LocalCalderon.GlobalT1Split
import Mathlib

/-! # T5: the Dirichlet Laplacian is invertible on smooth data -/

@[expose] public section
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LocalCalderon.Global.T5
open Bundle Set MeasureTheory Filter
open scoped ContDiff Manifold Topology ENNReal
open LocalCalderon LocalCalderon.Global.T1 LocalCalderon.Global.T1Form

section Aux

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

local notation "J" => 𝓡∂ (m + 1)

/-- Pointwise expansion of the pairing of a complex differential with a real one. -/
theorem pointwise_expand (g : Metric (m + 1) M) {w : M → ℂ}
    (hw : ContMDiff J 𝓘(ℝ, ℂ) ∞ w) {v : M → ℝ} (hv : ContMDiff J 𝓘(ℝ, ℝ) ∞ v) (x : M) :
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (((gram g x)⁻¹ i j : ℝ) : ℂ) *
        dform (n := m + 1) w x (basisAt x i) *
        (((show ℝ from mfderiv J 𝓘(ℝ, ℝ) v x (basisAt x j)) : ℝ) : ℂ)) =
      ((g.inner x (grad g (fun y => (w y).re) x) (grad g v x) : ℝ) : ℂ) +
        Complex.I * ((g.inner x (grad g (fun y => (w y).im) x) (grad g v x) : ℝ) : ℂ) := by
  have hw1 : ContMDiff J 𝓘(ℝ, ℂ) 1 w := hw.of_le (by simp)
  have hsplit : ∀ i, dform (n := m + 1) w x (basisAt x i) =
      (((show ℝ from mfderiv J 𝓘(ℝ, ℝ) (fun y => (w y).re) x (basisAt x i)) : ℝ) : ℂ) +
        Complex.I * (((show ℝ from mfderiv J 𝓘(ℝ, ℝ) (fun y => (w y).im) x (basisAt x i)) : ℝ) : ℂ) := by
    intro i
    rw [mfderiv_re_apply hw1, mfderiv_im_apply hw1]
    have h := Complex.re_add_im (show ℂ from mfderiv J 𝓘(ℝ, ℂ) w x (basisAt x i))
    rw [mul_comm] at h
    exact h.symm
  calc _ = ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ((((gram g x)⁻¹ i j : ℝ) : ℂ) *
        (((show ℝ from mfderiv J 𝓘(ℝ, ℝ) (fun y => (w y).re) x (basisAt x i)) : ℝ) : ℂ) *
        (((show ℝ from mfderiv J 𝓘(ℝ, ℝ) v x (basisAt x j)) : ℝ) : ℂ) +
        Complex.I * ((((gram g x)⁻¹ i j : ℝ) : ℂ) *
        (((show ℝ from mfderiv J 𝓘(ℝ, ℝ) (fun y => (w y).im) x (basisAt x i)) : ℝ) : ℂ) *
        (((show ℝ from mfderiv J 𝓘(ℝ, ℝ) v x (basisAt x j)) : ℝ) : ℂ))) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsplit i]; ring
    _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        refine congrArg₂ (· + ·) ?_ (congrArg₂ (· * ·) rfl ?_)
        · rw [← sum_eq_inner g x (fun y => (w y).re) v]
          exact cast_sum _ _ _
        · rw [← sum_eq_inner g x (fun y => (w y).im) v]
          exact cast_sum _ _ _

theorem integrable_innerGrad {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    {u v : M → ℝ} (hu : ContMDiff J 𝓘(ℝ, ℝ) ∞ u) (hv : ContMDiff J 𝓘(ℝ, ℝ) ∞ v) :
    Integrable (fun x => g.inner x (grad g u x) (grad g v x)) μ := by
  haveI := hμ.isFiniteMeasure
  exact (contMDiff_innerGrad g hu hv).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem memLp_two_of_continuous {μ : Measure M} [IsFiniteMeasure μ] {f : M → ℂ}
    (hf : Continuous f) : MemLp f 2 μ :=
  hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The Laplace pairing of a smooth complex function `w` with a real smooth test function. -/
theorem greenPair_zero_smooth {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    {w : M → ℂ} (hw : ContMDiff J 𝓘(ℝ, ℂ) ∞ w) {u : M → ℂ} {Du : Form (m + 1) M}
    (hDu : ∀ᵐ x ∂μ, Du x = dform (n := m + 1) w x) {v : M → ℝ}
    (hv : ContMDiff J 𝓘(ℝ, ℝ) ∞ v) :
    greenPair g μ (0 : Form (m + 1) M) (0 : M → ℂ) u Du (fun x => ((v x : ℝ) : ℂ)) =
      ((∫ x, g.inner x (grad g (fun y => (w y).re) x) (grad g v x) ∂μ : ℝ) : ℂ) +
        Complex.I * ((∫ x, g.inner x (grad g (fun y => (w y).im) x) (grad g v x) ∂μ : ℝ) : ℂ) := by
  have hre : ContMDiff J 𝓘(ℝ, ℝ) ∞ (fun y => (w y).re) :=
    Complex.reCLM.contDiff.contMDiff.comp hw
  have him : ContMDiff J 𝓘(ℝ, ℝ) ∞ (fun y => (w y).im) :=
    Complex.imCLM.contDiff.contMDiff.comp hw
  have h1 := integrable_innerGrad hμ hre hv
  have h2 := integrable_innerGrad hμ him hv
  unfold greenPair
  have hpt : ∀ᵐ x ∂μ, ((∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (((gram g x)⁻¹ i j : ℝ) : ℂ) *
        (Du x (basisAt x i) + Complex.I * (0 : Form (m + 1) M) x (basisAt x i) * u x) *
        ((show ℂ from mfderiv J 𝓘(ℝ, ℂ) (fun y => ((v y : ℝ) : ℂ)) x (basisAt x j)) -
          Complex.I * (0 : Form (m + 1) M) x (basisAt x j) * ((v x : ℝ) : ℂ)))
        + (0 : M → ℂ) x * u x * ((v x : ℝ) : ℂ)) =
      ((g.inner x (grad g (fun y => (w y).re) x) (grad g v x) : ℝ) : ℂ) +
        Complex.I * ((g.inner x (grad g (fun y => (w y).im) x) (grad g v x) : ℝ) : ℂ) := by
    filter_upwards [hDu] with x hx
    rw [← pointwise_expand g hw hv x]
    simp [hx, mfderiv_ofReal hv x]
  rw [integral_congr_ae hpt, integral_add (h1.ofReal) (h2.ofReal.const_mul _),
    integral_const_mul, integral_complex_ofReal, integral_complex_ofReal]

theorem gi_symm (g : Metric (m + 1) M) (x : M) (i j : Fin (m + 1)) :
    (gram g x)⁻¹ i j = (gram g x)⁻¹ j i := by
  have h : Matrix.transpose ((gram g x)⁻¹) = (gram g x)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, gram_symm]
  exact (congrFun (congrFun h i) j).symm

/-- The Laplace pairing of a smooth real function with a complex smooth test function. -/
theorem greenPair_zero_smooth' {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    {d : M → ℝ} (hd : ContMDiff J 𝓘(ℝ, ℝ) ∞ d) {v : M → ℂ} (hv : ContMDiff J 𝓘(ℝ, ℂ) ∞ v) :
    greenPair g μ (0 : Form (m + 1) M) (0 : M → ℂ) (fun x => ((d x : ℝ) : ℂ))
        (dform (n := m + 1) (fun x => ((d x : ℝ) : ℂ))) v =
      ((∫ x, g.inner x (grad g (fun y => (v y).re) x) (grad g d x) ∂μ : ℝ) : ℂ) +
        Complex.I * ((∫ x, g.inner x (grad g (fun y => (v y).im) x) (grad g d x) ∂μ : ℝ) : ℂ) := by
  have hre : ContMDiff J 𝓘(ℝ, ℝ) ∞ (fun y => (v y).re) :=
    Complex.reCLM.contDiff.contMDiff.comp hv
  have him : ContMDiff J 𝓘(ℝ, ℝ) ∞ (fun y => (v y).im) :=
    Complex.imCLM.contDiff.contMDiff.comp hv
  have h1 := integrable_innerGrad hμ hre hd
  have h2 := integrable_innerGrad hμ him hd
  unfold greenPair
  have hpt : ∀ x, ((∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (((gram g x)⁻¹ i j : ℝ) : ℂ) *
        (dform (n := m + 1) (fun x => ((d x : ℝ) : ℂ)) x (basisAt x i) +
          Complex.I * (0 : Form (m + 1) M) x (basisAt x i) * ((d x : ℝ) : ℂ)) *
        ((show ℂ from mfderiv J 𝓘(ℝ, ℂ) v x (basisAt x j)) -
          Complex.I * (0 : Form (m + 1) M) x (basisAt x j) * v x))
        + (0 : M → ℂ) x * ((d x : ℝ) : ℂ) * v x) =
      ((g.inner x (grad g (fun y => (v y).re) x) (grad g d x) : ℝ) : ℂ) +
        Complex.I * ((g.inner x (grad g (fun y => (v y).im) x) (grad g d x) : ℝ) : ℂ) := by
    intro x
    rw [← pointwise_expand g hv hd x]
    have e1 : ∀ i, dform (n := m + 1) (fun x => ((d x : ℝ) : ℂ)) x (basisAt x i) =
        (((show ℝ from mfderiv J 𝓘(ℝ, ℝ) d x (basisAt x i)) : ℝ) : ℂ) := fun i =>
      mfderiv_ofReal hd x _
    have z0 : ∀ i, (0 : Form (m + 1) M) x (basisAt x i) = 0 := fun i => rfl
    have z2 : ∀ b : TangentSpace J x, (0 : TangentSpace J x →L[ℝ] ℂ) b = 0 := fun b => rfl
    simp only [e1, z0, Pi.zero_apply, z2, mul_zero, zero_mul, add_zero, sub_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [gi_symm g x i j]
    simp only [dform]
    erw [sub_zero]
    rw [mul_right_comm]
    rfl
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_add (h1.ofReal)
    (h2.ofReal.const_mul _), integral_const_mul, integral_complex_ofReal, integral_complex_ofReal]

end Aux

section Main

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

local notation "J" => 𝓡∂ (m + 1)

theorem smoothForm_zero : SmoothForm (0 : Form (m + 1) M) := fun p i => by
  show ContDiffOn ℝ ∞ (fun _ => (0 : ℂ)) _
  exact contDiffOn_const

theorem exists_sol {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    (hb : ((J).boundary M).Nonempty) {η : M → ℝ} (hη : ContMDiff J 𝓘(ℝ, ℝ) ∞ η) :
    ∃ w, LaplaceSol g μ η w := by
  haveI := hμ.isFiniteMeasure
  have hinj := dirichletInjective_laplace (m + 1) M hμ hb
  obtain ⟨-, hsol, -⟩ := dirichlet_solvable (m + 1) M hμ (smoothForm_zero (M := M))
    (q := 0) MemLp.zero hinj
  have hFc : ContMDiff J 𝓘(ℝ, ℂ) ∞ (fun x => ((η x : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.contMDiff.comp hη
  obtain ⟨u, Du, hu⟩ := hsol (fun x => ((η x : ℝ) : ℂ)) (memLp_two_of_continuous hFc.continuous)
  obtain ⟨w, hws, hw0, huw, hDu⟩ := smooth_of_weakDirichlet (n := m + 1) (M := M) hμ
    (smoothForm_zero (M := M)) (q := 0) contMDiff_const hFc hu
  refine ⟨fun x => (w x).re, Complex.reCLM.contDiff.contMDiff.comp hws, fun x hx => by
    simp [hw0 hx], ?_⟩
  intro v hv hv0
  have hvc : ContMDiff J 𝓘(ℝ, ℂ) ∞ (fun x => ((v x : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.contMDiff.comp hv
  have hweak := hu.2 (fun x => ((v x : ℝ) : ℂ)) hvc (fun x hx => by simp [hv0 hx])
  rw [greenPair_zero_smooth hμ hws hDu hv] at hweak
  have hr : ∫ x, ((η x : ℝ) : ℂ) * ((v x : ℝ) : ℂ) ∂μ = ((∫ x, η x * v x ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp
  rw [hr] at hweak
  have := congrArg Complex.re hweak
  simpa using this

theorem unique_sol {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    (hb : ((J).boundary M).Nonempty) {η : M → ℝ} {w₁ w₂ : M → ℝ}
    (h₁ : LaplaceSol g μ η w₁) (h₂ : LaplaceSol g μ η w₂) : w₁ = w₂ := by
  haveI := hμ.isFiniteMeasure
  haveI : μ.IsOpenPosMeasure := ⟨fun s hs hne => (hμ.pos_of_isOpen hs hne).ne'⟩
  obtain ⟨hs₁, hb₁, e₁⟩ := h₁
  obtain ⟨hs₂, hb₂, e₂⟩ := h₂
  set d : M → ℝ := fun x => w₁ x - w₂ x with hd
  have hds : ContMDiff J 𝓘(ℝ, ℝ) ∞ d := hs₁.sub hs₂
  have hdb : EqOn d 0 ((J).boundary M) := fun x hx => by simp [hd, hb₁ hx, hb₂ hx]
  have hdc : ContMDiff J 𝓘(ℝ, ℂ) ∞ (fun x => ((d x : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.contMDiff.comp hds
  have hker : ∀ v : M → ℝ, ContMDiff J 𝓘(ℝ, ℝ) ∞ v → EqOn v 0 ((J).boundary M) →
      ∫ x, g.inner x (grad g v x) (grad g d x) ∂μ = 0 := by
    intro v hv hv0
    have h := e₁ v hv hv0
    have h' := e₂ v hv hv0
    have hsub : ∀ x, g.inner x (grad g v x) (grad g d x) =
        g.inner x (grad g w₁ x) (grad g v x) - g.inner x (grad g w₂ x) (grad g v x) := by
      intro x
      rw [g.symm x (grad g v x) (grad g d x), inner_grad_left, inner_grad_left, inner_grad_left]
      have hm := mfderiv_sub (I := J) (z := x) (f := w₁) (g := w₂)
        (hs₁.mdifferentiableAt (by simp)) (hs₂.mdifferentiableAt (by simp))
      have := congrArg (fun L => L (grad g v x)) hm
      exact this
    rw [integral_congr_ae (Eventually.of_forall hsub),
      integral_sub (integrable_innerGrad hμ hs₁ hv) (integrable_innerGrad hμ hs₂ hv), h, h']
    simp
  have hweak : WeakDirichlet g μ (0 : Form (m + 1) M) (0 : M → ℂ) (fun x => ((d x : ℝ) : ℂ))
      (dform (n := m + 1) (fun x => ((d x : ℝ) : ℂ))) 0 := by
    refine ⟨h1Zero_of_smooth hdc (fun x hx => by simp [hdb hx]), fun v hv hv0 => ?_⟩
    rw [greenPair_zero_smooth' hμ hds hv]
    have hre : ContMDiff J 𝓘(ℝ, ℝ) ∞ (fun y => (v y).re) := Complex.reCLM.contDiff.contMDiff.comp hv
    have him : ContMDiff J 𝓘(ℝ, ℝ) ∞ (fun y => (v y).im) := Complex.imCLM.contDiff.contMDiff.comp hv
    rw [hker _ hre (fun x hx => by simp [hv0 hx]), hker _ him (fun x hx => by simp [hv0 hx])]
    simp
  have hinj := dirichletInjective_laplace (m + 1) M hμ hb
  have hz := hinj _ _ hweak
  have : d = 0 := by
    refine (Continuous.ae_eq_iff_eq μ hds.continuous continuous_const).1 ?_
    filter_upwards [hz] with x hx
    have h0 : ((d x : ℝ) : ℂ) = 0 := hx
    exact Complex.ofReal_eq_zero.1 h0
  funext x
  have := congrFun this x
  simpa [hd, sub_eq_zero] using this

end Main

end LocalCalderon.Global.T5

namespace LocalCalderon.Global
open Set MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

section Final

variable (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]

/-- **T5.** The Dirichlet Laplacian is invertible on smooth data. -/
theorem exists_laplaceSol : exists_laplaceSolStmt n M := by
  intro _ _ _ _ _ _ g μ hμ hb η hη
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne n)).symm⟩
  obtain ⟨w, hw⟩ := T5.exists_sol hμ hb hη
  exact ⟨w, hw, fun w' hw' => T5.unique_sol hμ hb hw' hw⟩

end Final

end LocalCalderon.Global
