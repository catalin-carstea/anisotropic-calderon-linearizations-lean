module

public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.LinearAlgebra.Countable
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Proof.LocalCalderon.GlobalG11ProductLp
import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section
noncomputable section

namespace LocalCalderon.Global.G11
open Set Filter MeasureTheory InnerProductSpace TopologicalSpace
open scoped ENNReal Topology InnerProductSpace

section Rows

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SeparableSpace E]
  [MeasurableSpace X] {μ : Measure X}

/-- A common choice of pointwise bounded evaluations of an operator into (L^2).
The evaluation is built on a countable rational subspace before passing to its closure. -/
theorem exists_pointwise_rows (T : E →L[ℂ] Lp ℂ 2 μ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ f, ∀ᵐ x ∂μ, ‖T f x‖ ≤ B * ‖f‖) :
    ∃ V : X → E →L[ℂ] ℂ, (∀ x, ‖V x‖ ≤ B) ∧
      ∀ f, (fun x => V x f) =ᵐ[μ] fun x => T f x := by
  classical
  letI : NormedSpace ℚ E := NormedSpace.restrictScalars ℚ ℂ E
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq E
  let s : ℕ ⊕ ℕ → E := Sum.elim d (fun j => Complex.I • d j)
  let D := Submodule.span ℚ (range s)
  letI : Countable D := inferInstanceAs (Countable (Submodule.span ℚ (range s)))
  let e : D →L[ℚ] E := D.subtypeL
  have hdD (j : ℕ) : d j ∈ D := Submodule.subset_span ⟨Sum.inl j, rfl⟩
  have hId (j : ℕ) : Complex.I • d j ∈ D := Submodule.subset_span ⟨Sum.inr j, rfl⟩
  have hde : DenseRange e := hd.mono (by rintro _ ⟨j, rfl⟩; exact ⟨⟨_, hdD j⟩, rfl⟩)
  have hie : IsUniformInducing e := isUniformEmbedding_subtypeVal.isUniformInducing
  let Good (x : X) : Prop :=
    (∀ f : D, ‖T f x‖ ≤ B * ‖(f : E)‖) ∧
    (∀ f g : D, T (f + g : D) x = T f x + T g x) ∧
    (∀ (a : ℚ) (f : D), T (a • f : D) x = a • T f x) ∧
    (∀ j, T (Complex.I • d j) x = Complex.I * T (d j) x)
  have hgood : ∀ᵐ x ∂μ, Good x := by
    have hb : ∀ᵐ x ∂μ, ∀ f : D, ‖T f x‖ ≤ B * ‖(f : E)‖ := ae_all_iff.2 fun f => h f
    have ha : ∀ᵐ x ∂μ, ∀ f g : D, T (f + g : D) x = T f x + T g x := by
      apply ae_all_iff.2
      intro f
      apply ae_all_iff.2
      intro g
      change (fun x => T ((f : E) + (g : E)) x) =ᵐ[μ] (fun x => T f x + T g x)
      rw [map_add]
      exact Lp.coeFn_add _ _
    have hm : ∀ᵐ x ∂μ, ∀ (a : ℚ) (f : D), T (a • f : D) x = a • T f x := by
      apply ae_all_iff.2
      intro a
      apply ae_all_iff.2
      intro f
      change (fun x => T (a • (f : E)) x) =ᵐ[μ] (fun x => a • T f x)
      rw [← Rat.cast_smul_eq_qsmul ℂ a (f : E), map_smul]
      filter_upwards [Lp.coeFn_smul (a : ℂ) (T f)] with x hx
      change ((a : ℂ) • T f) x = a • T f x
      rw [hx]
      exact (Rat.cast_smul_eq_qsmul ℂ a (T f x))
    have hi : ∀ᵐ x ∂μ, ∀ j, T (Complex.I • d j) x = Complex.I * T (d j) x := by
      apply ae_all_iff.2
      intro j
      change (fun x => T (Complex.I • d j) x) =ᵐ[μ] (fun x => Complex.I * T (d j) x)
      rw [map_smul]
      exact Lp.coeFn_smul _ _
    filter_upwards [hb, ha, hm, hi] with x a b c d'
    exact ⟨a, b, c, d'⟩
  let L₀ (x : X) (hx : Good x) : D →L[ℚ] ℂ :=
    (show D →ₗ[ℚ] ℂ from
      { toFun := fun f => T f x
        map_add' := hx.2.1
        map_smul' := fun a f => hx.2.2.1 a f }).mkContinuous B hx.1
  let Lr (x : X) (hx : Good x) : E →L[ℝ] ℂ :=
    let Lq := (L₀ x hx).extend e
    Lq.toLinearMap.toAddMonoidHom.toRealLinearMap Lq.continuous
  have hLr (x : X) (hx : Good x) (f : D) : Lr x hx f = T f x :=
    ContinuousLinearMap.extend_eq _ hde hie f
  have hI (x : X) (hx : Good x) (f : E) : Lr x hx (Complex.I • f) = Complex.I • Lr x hx f := by
    refine hd.induction_on f (isClosed_eq ((Lr x hx).continuous.comp (continuous_const_smul _))
      ((continuous_const_smul _).comp (Lr x hx).continuous)) ?_
    intro j
    rw [hLr x hx (⟨_, hId j⟩ : D), hLr x hx (⟨_, hdD j⟩ : D)]
    exact hx.2.2.2 j
  let Lc (x : X) (hx : Good x) : E →L[ℂ] ℂ :=
    { toFun := Lr x hx
      map_add' := map_add (Lr x hx)
      map_smul' := fun c f => by
        have eq : c = (c.re : ℂ) + Complex.I * (c.im : ℂ) := by
          rw [mul_comm]; exact (Complex.re_add_im c).symm
        rw [eq, add_smul, mul_smul, map_add, hI x hx]
        change (Lr x hx) (c.re • f) + Complex.I * (Lr x hx) (c.im • f) =
          ((c.re : ℂ) + Complex.I * (c.im : ℂ)) * (Lr x hx) f
        rw [map_smul, map_smul, Complex.real_smul, Complex.real_smul]
        ring
      cont := (Lr x hx).continuous }
  let V : X → E →L[ℂ] ℂ := fun x => if hx : Good x then Lc x hx else 0
  have heval (x : X) (hx : Good x) (f : D) : V x f = T f x := by
    rw [show V x = Lc x hx from dite_eq_left hx]
    exact hLr x hx f
  have hV : ∀ x, ‖V x‖ ≤ B := by
    intro x
    by_cases hx : Good x
    · refine (V x).opNorm_le_bound hB fun f => ?_
      refine hde.induction_on f (isClosed_le ((V x).continuous.norm)
        (continuous_const.mul continuous_norm)) ?_
      intro f
      exact (heval x hx f).symm ▸ hx.1 f
    · rw [show V x = 0 from dite_eq_right hx, norm_zero]
      exact hB
  refine ⟨V, hV, fun f => ?_⟩
  have hf : f ∈ closure (range d) := hd f
  obtain ⟨a, ha, halim⟩ := mem_closure_iff_seq_limit.mp hf
  obtain ⟨ϕ, hϕmono, hϕ⟩ := (tendstoInMeasure_of_tendsto_Lp (T.continuous.tendsto f |>.comp halim)).exists_seq_tendsto_ae
  filter_upwards [hϕ, hgood] with x hx hxg
  have he : (fun j => V x (a (ϕ j))) = fun j => T (a (ϕ j)) x := by
    funext j
    obtain ⟨k, hk⟩ := ha (ϕ j)
    rw [← hk]
    exact heval x hxg ⟨d k, hdD k⟩
  have hlim : Tendsto (fun j => V x (a (ϕ j))) atTop (𝓝 (V x f)) :=
    ((V x).continuous.tendsto f).comp (halim.comp (hϕmono.tendsto_atTop))
  exact tendsto_nhds_unique hlim (he.symm ▸ hx)

end Rows

section Kernel

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  [IsFiniteMeasure μ] [SigmaFinite ν] [SeparableSpace (Lp ℂ 2 ν)]

/-- A continuous (L^2) operator with a uniform (L^2)-to-(L^infty) bound has a
square-integrable kernel on a finite-measure output space. -/
theorem exists_l2_kernel_of_ae_bound (T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ f, ∀ᵐ x ∂μ, ‖T f x‖ ≤ B * ‖f‖) :
    ∃ K : X × Y → ℂ, MemLp K 2 (μ.prod ν) ∧
      ∀ f : Lp ℂ 2 ν, (T f : X → ℂ) =ᵐ[μ] fun x => ∫ y, K (x, y) * f y ∂ν := by
  obtain ⟨V, hV, hrep⟩ := exists_pointwise_rows T hB h
  let b : X → Lp ℂ 2 ν := fun x => (toDual ℂ (Lp ℂ 2 ν)).symm (V x)
  have heval (f : Lp ℂ 2 ν) : (fun x => inner ℂ (b x) f) =ᵐ[μ] fun x => T f x := by
    simpa only [b, toDual_symm_apply] using hrep f
  have hb : AEStronglyMeasurable b μ := by
    let H := Lp ℂ 2 ν
    letI : MeasurableSpace H := borel H
    letI : BorelSpace H := ⟨rfl⟩
    obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq H
    let e : H → ℕ → ℂ := fun v j => inner ℂ (d j) v
    have he : Continuous e := continuous_pi fun j => (innerSL ℂ (d j)).continuous
    have hei : Function.Injective e := by
      intro v w hvw
      have hclosed : IsClosed {p : H | inner ℂ p v = inner ℂ p w} :=
        isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
      have heq : ∀ p : H, inner ℂ p v = inner ℂ p w := fun p =>
        hd.induction_on p hclosed fun j => congrFun hvw j
      have h := heq (v - w)
      have hzero : inner ℂ (v - w) (v - w) = 0 := by rw [inner_sub_right, h, sub_self]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)
    refine ((he.measurableEmbedding hei).aemeasurable_comp_iff.mp
      (aemeasurable_pi_lambda fun j => ?_)).aestronglyMeasurable
    have hm : AEMeasurable (fun x => star (T (d j) x)) μ :=
      (Lp.aestronglyMeasurable (T (d j))).star.aemeasurable
    refine hm.congr ?_
    filter_upwards [heval (d j)] with x hx
    change star (T (d j) x) = inner ℂ (d j) (b x)
    rw [← hx, Complex.star_def, inner_conj_symm]
  have hnorm : ∀ x, ‖b x‖ ≤ B := fun x => ((toDual ℂ _).symm.norm_map (V x)).trans_le (hV x)
  have hlp : MemLp b 2 μ :=
    (memLp_top_of_bound hb B (Eventually.of_forall hnorm)).mono_exponent le_top
  obtain ⟨L, hL, hs⟩ := exists_joint_rep hlp
  let K : X × Y → ℂ := fun p => star (L p)
  refine ⟨K, hL.star, fun f => ?_⟩
  filter_upwards [heval f, hs] with x e1 hx
  rw [← e1, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hx] with y hy
  simp only [RCLike.inner_apply, K, Complex.star_def, hy]
  ring

end Kernel

end LocalCalderon.Global.G11
