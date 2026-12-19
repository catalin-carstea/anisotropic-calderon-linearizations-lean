module
public import Proof.LocalCalderon.GlobalDefs
import Proof.LocalCalderon.GlobalCapExt
import Proof.LocalCalderon.GlobalT12ManifoldChart
import Proof.LocalCalderon.H10Smooth
import Proof.LocalCalderon.GlobalG2
public import Proof.LocalCalderon.GlobalL1InteriorDual
import Proof.LocalCalderon.GlobalG7Main
import Proof.LocalCalderon.GlobalT12Defining
import Proof.LocalCalderon.GlobalG10aGlobal
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Global

open Function Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal Manifold Interval

universe u

section Hadamard

variable {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace Y] in
private theorem partial_fderiv_eq {f : X → ℝ → Y} (hf : ContDiff ℝ ∞ (uncurry f))
    (x : X) (t : ℝ) :
    fderiv ℝ (fun y => f y t) x =
      fderiv ℝ (uncurry f) (x, t) ∘SL ContinuousLinearMap.inl ℝ X ℝ := by
  have h := ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (c := t) x))
  exact (((hf.differentiable (by simp)).differentiableAt.hasFDerivAt).comp x h).fderiv

omit [CompleteSpace Y] in
private theorem smooth_partial_fderiv {f : X → ℝ → Y} (hf : ContDiff ℝ ∞ (uncurry f)) :
    ContDiff ℝ ∞ (fun p : X × ℝ => fderiv ℝ (fun x => f x p.2) p.1) := by
  have hfun : (fun p : X × ℝ => fderiv ℝ (fun x => f x p.2) p.1) =
      (fun p => fderiv ℝ (uncurry f) p ∘SL ContinuousLinearMap.inl ℝ X ℝ) := by
    funext p
    exact partial_fderiv_eq hf p.1 p.2
  rw [hfun]
  exact (((ContinuousLinearMap.compL ℝ X (X × ℝ) Y).contDiff.comp
    (hf.fderiv_right (m := ∞) (by simp))).clm_apply contDiff_const)

omit [CompleteSpace Y] in
private theorem hasFDerivAt_unit_integral {f : X → ℝ → Y} (hf : ContDiff ℝ ∞ (uncurry f)) (x : X) :
    HasFDerivAt (fun x => ∫ t in Ioc (0 : ℝ) 1, f x t)
      (∫ t in Ioc (0 : ℝ) 1, fderiv ℝ (fun y => f y t) x) x :=
  hasFDerivAt_integral_of_contDiffOn (μ := volume) univ_mem isCompact_Icc
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    Ioc_subset_Icc_self (hf.contDiffOn.of_le (by simp))

/-- Smoothness is preserved by integration over a fixed compact parameter interval. -/
theorem n7_smooth_unit_integral {f : X → ℝ → Y} (hf : ContDiff ℝ ∞ (uncurry f)) :
    ContDiff ℝ ∞ (fun x => ∫ t in Ioc (0 : ℝ) 1, f x t) := by
  have h (k : ℕ) :
      ∀ {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
        {F : X → ℝ → Z}, ContDiff ℝ ∞ (uncurry F) →
        ContDiff ℝ (k : WithTop ℕ∞) (fun x => ∫ t in Ioc (0 : ℝ) 1, F x t) := by
    induction k with
    | zero =>
      intro Z _ _ _ F hF
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x => (hasFDerivAt_unit_integral hF x).continuousAt)
    | succ k ih =>
      intro Z _ _ _ F hF
      have hD := hasFDerivAt_unit_integral hF
      have hEq : fderiv ℝ (fun x => ∫ t in Ioc (0 : ℝ) 1, F x t) =
          fun x => ∫ t in Ioc (0 : ℝ) 1, fderiv ℝ (fun y => F y t) x :=
        funext (fun x => (hD x).fderiv)
      rw [Nat.cast_succ, contDiff_succ_iff_fderiv, hEq]
      exact ⟨fun x => (hD x).differentiableAt, by simp,
        ih (F := fun x t => fderiv ℝ (fun y => F y t) x) (smooth_partial_fderiv hF)⟩
  exact contDiff_infty.mpr fun k => h k hf

/-- Hadamard factorization along affine line segments. It holds for smooth
functions on the full chart, so it can be applied after Seeley extension. -/
theorem n7_smooth_normal_factor (F : X → Y) (hF : ContDiff ℝ ∞ F)
    (ell : X →L[ℝ] ℝ) (v : X) :
    ∃ H : X → Y, ContDiff ℝ ∞ H ∧
      (∀ x, F x = F (x - ell x • v) + ell x • H x) ∧
      ∀ x, ell x = 0 → H x = fderiv ℝ F x v := by
  let line := fun x t => x - ell x • v + (t * ell x) • v
  let B := fun x t => fderiv ℝ F (line x t) v
  have hLine : ContDiff ℝ ∞ (uncurry line) := by
    exact (contDiff_fst.sub ((ell.contDiff.comp contDiff_fst).smul contDiff_const)).add
      ((contDiff_snd.mul (ell.contDiff.comp contDiff_fst)).smul contDiff_const)
  have hB : ContDiff ℝ ∞ (uncurry B) :=
    ((hF.fderiv_right (m := ∞) (by simp)).comp hLine).clm_apply contDiff_const
  let H := fun x => ∫ t in Ioc (0 : ℝ) 1, B x t
  refine ⟨H, n7_smooth_unit_integral hB, ?_, ?_⟩
  · intro x
    have hDeriv (t : ℝ) : HasDerivAt (fun t => F (line x t)) (ell x • B x t) t := by
      have hL : HasDerivAt (line x) (ell x • v) t := by
        simpa [line] using (((hasDerivAt_id t).mul_const (ell x)).smul_const v).const_add
          (x - ell x • v)
      have h := ((hF.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt t hL
      simpa only [B, comp_def, map_smul] using h
    have hInt : IntervalIntegrable (fun t => ell x • B x t) volume 0 1 :=
      ((continuous_const.smul (hB.continuous.comp (continuous_const.prodMk continuous_id))).continuousOn).intervalIntegrable
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hDeriv t) hInt
    rw [intervalIntegral.integral_smul, intervalIntegral.integral_of_le zero_le_one] at h
    have hx₁ : line x 1 = x := by simp [line]
    have hx₀ : line x 0 = x - ell x • v := by simp [line]
    rw [hx₁, hx₀] at h
    exact eq_add_of_sub_eq' h.symm
  · intro x hx
    have hBx : B x = fun _ => fderiv ℝ F x v := by funext t; simp [B, line, hx]
    simp only [H, hBx, integral_const, measureReal_def, Measure.restrict_apply_univ,
      Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal zero_le_one, one_smul]

end Hadamard


section Chart

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

local notation "J" => 𝓡∂ n
local notation "Ie" => 𝓘(ℝ, E n)
local notation "If" => 𝓘(ℝ, F)

/-- Local division of a Dirichlet field by the preferred boundary coordinate,
with the inward derivative as its boundary value. -/
theorem n7_chart_normal_factor {u : M → F} (hu : ContMDiff J If ∞ u)
    (hzero : EqOn u 0 ((J).boundary M)) {p : M} (hp : p ∈ (J).boundary M) :
    let e := extChartAt J p
    ∃ H : E n → F, ∃ r > 0, ContDiff ℝ ∞ H ∧
      _root_.Metric.ball (e p) r ∩ range J ⊆ e.target ∧
      (∀ y ∈ _root_.Metric.ball (e p) r ∩ range J, u (e.symm y) = y 0 • H y) ∧
      H (e p) = fderivWithin ℝ (u ∘ e.symm) (range J) (e p) (axis 0) := by
  let e := extChartAt J p
  let a := e p
  have haE : a ∈ e.target := e.map_source (mem_extChartAt_source p)
  have haJ : a ∈ range J := extChartAt_target_subset_range p haE
  have ha₀ : a 0 = 0 := G10a.frontier_range_zero
    (G2.extChart_boundary_mem_frontier p (mem_extChartAt_source p) hp)
  obtain ⟨O, hO, hOT⟩ : ∃ O, IsOpen O ∧ e.target = O ∩ range J :=
    ⟨(J).symm ⁻¹' (chartAt (EuclideanHalfSpace n) p).target,
      (chartAt (EuclideanHalfSpace n) p).open_target.preimage (J).continuous_symm,
      extChartAt_target J p⟩
  have haO : a ∈ O := (hOT ▸ haE).1
  have hread : ContDiffOn ℝ ∞ (u ∘ e.symm) (O ∩ range J) :=
    ((hu.comp_contMDiffOn (contMDiffOn_extChartAt_symm p)).contDiffOn).mono hOT.ge
  obtain ⟨U, r, hr, hrO, hU, hUA⟩ :=
    Cap.exists_contDiff_extension_halfSpace hread (hO.mem_nhds haO)
  let ell : E n →L[ℝ] ℝ := EuclideanSpace.proj 0
  let face : E n → E n := fun x => x - ell x • axis (0 : Fin n)
  have hface : Continuous face := continuous_id.sub (ell.continuous.smul continuous_const)
  have hfacea : face a = a := by
    change a - a 0 • axis (0 : Fin n) = a
    simp [ha₀]
  have hn : face ⁻¹' _root_.Metric.ball a r ∩ _root_.Metric.ball a r ∈ 𝓝 a := by
    refine inter_mem (hface.continuousAt.preimage_mem_nhds ?_) (_root_.Metric.ball_mem_nhds a hr)
    rw [hfacea]
    exact _root_.Metric.ball_mem_nhds a hr
  obtain ⟨d, hd, hsub⟩ := _root_.Metric.mem_nhds_iff.mp hn
  obtain ⟨H, hH, hfac, hHa⟩ := n7_smooth_normal_factor U hU ell (axis (0 : Fin n))
  refine ⟨H, d, hd, hH, ?_, ?_, ?_⟩
  · exact fun y hy => hOT.ge ⟨hrO (hsub hy.1).2, hy.2⟩
  · intro y hy
    have hfy : (face y) 0 = 0 := by
      change (y - y 0 • axis (0 : Fin n)) 0 = 0
      simp [axis]
    have hfyJ : face y ∈ range J := mem_range_iff.2 (by rw [hfy])
    have hfyB : face y ∈ _root_.Metric.ball a r := (hsub hy.1).1
    have hfyE : face y ∈ e.target := hOT.ge ⟨hrO hfyB, hfyJ⟩
    have hzero' : U (face y) = 0 := by
      rw [hUA ⟨hfyB, hfyJ⟩]
      apply hzero
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
      exact symm_mem_boundary p hfyE hfy
    have h := hfac y
    change U y = U (face y) + y 0 • H y at h
    rw [hzero', zero_add, hUA ⟨(hsub hy.1).2, hy.2⟩] at h
    exact h
  · have hEq : U =ᶠ[𝓝[range J] a] (u ∘ e.symm) := by
      filter_upwards [nhdsWithin_le_nhds (_root_.Metric.ball_mem_nhds a hr), self_mem_nhdsWithin]
        with z hz hzJ
      exact hUA ⟨hz, hzJ⟩
    have hUD := (hU.differentiable (by simp) a).hasFDerivAt.hasFDerivWithinAt.fderivWithin
      ((J).uniqueDiffOn a haJ)
    rw [hHa a ha₀, ← hUD, hEq.fderivWithin_eq (hUA ⟨_root_.Metric.mem_ball_self hr, haJ⟩)]

end Chart


section Division

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

local notation "J" => 𝓡∂ n
local notation "Cc" => 𝓘(ℝ, ℂ)
local notation "Rr" => 𝓘(ℝ, ℝ)

theorem n7_local_divided_boundary {u : M → ℂ} {t : M → ℝ}
    (hu : ContMDiff J Cc ∞ u) (hu₀ : EqOn u 0 ((J).boundary M))
    (ht : ContMDiff J Rr ∞ t) (ht₀ : EqOn t 0 ((J).boundary M))
    {p : M} (hp : p ∈ (J).boundary M) (hdt : mfderiv J Rr t p ≠ 0) :
    ∃ V, IsOpen V ∧ p ∈ V ∧ ∃ r : M → ℂ, ContMDiffOn J Cc ∞ r V ∧
      (∀ x ∈ V, u x = (t x : ℂ) * r x) ∧
      r p = fderivWithin ℝ (u ∘ (extChartAt J p).symm) (range J) (extChartAt J p p) (axis 0) /
        (fderivWithin ℝ (t ∘ (extChartAt J p).symm) (range J) (extChartAt J p p) (axis 0) : ℂ) := by
  let e := extChartAt J p
  let a := e p
  obtain ⟨U, ru, hru, hU, huE, huF, huD⟩ := n7_chart_normal_factor hu hu₀ hp
  obtain ⟨T, rt, hrt, hT, htE, htF, htD⟩ := n7_chart_normal_factor ht ht₀ hp
  have hpS : p ∈ e.source := mem_extChartAt_source p
  have haE : a ∈ e.target := e.map_source hpS
  have ha₀ : a 0 = 0 := G10a.frontier_range_zero (G2.extChart_boundary_mem_frontier p hpS hp)
  have hta : T a ≠ 0 := by
    rw [htD]
    exact (T12.defining_chart_differential_at_face ht ht₀ p haE ha₀
      (by rwa [e.left_inv hpS])).1
  let B := (_root_.Metric.ball a ru ∩ _root_.Metric.ball a rt) ∩ {y | T y ≠ 0}
  have hB : IsOpen B :=
    (_root_.Metric.isOpen_ball.inter _root_.Metric.isOpen_ball).inter
      (isOpen_ne_fun hT.continuous continuous_const)
  let V := e.source ∩ e ⁻¹' B
  have heS : IsOpen e.source := by rw [extChartAt_source]; exact (chartAt _ p).open_source
  have he : ContMDiffOn J 𝓘(ℝ, E n) ∞ e e.source := by
    rw [extChartAt_source]; exact contMDiffOn_extChartAt
  let r : M → ℂ := fun x => U (e x) / (T (e x) : ℂ)
  have htC : ContDiffOn ℝ ∞ (fun x => (T x : ℂ)) B := (Complex.ofRealCLM.contDiff.comp hT).contDiffOn
  have htCi := htC.inv (fun y hy => Complex.ofReal_ne_zero.mpr hy.2)
  have hR : ContDiffOn ℝ ∞ (fun x => U x / (T x : ℂ)) B := by
    simpa only [div_eq_mul_inv, Pi.inv_apply] using hU.contDiffOn.mul htCi
  refine ⟨V, he.continuousOn.isOpen_inter_preimage heS hB,
    ⟨hpS, ⟨⟨_root_.Metric.mem_ball_self hru, _root_.Metric.mem_ball_self hrt⟩, hta⟩⟩,
    r, hR.contMDiffOn.comp (he.mono inter_subset_left) (fun x hx => hx.2), ?_, ?_⟩
  · intro x hx
    have hxT : e x ∈ range J := extChartAt_target_subset_range p (e.map_source hx.1)
    have huX := huF (e x) ⟨hx.2.1.1, hxT⟩
    have htX := htF (e x) ⟨hx.2.1.2, hxT⟩
    rw [e.left_inv hx.1] at huX htX
    change u x = (t x : ℂ) * (U (e x) / (T (e x) : ℂ))
    rw [huX, htX, smul_eq_mul, Complex.ofReal_mul, Complex.real_smul]
    field_simp [Complex.ofReal_ne_zero.mpr hx.2.2]
  · exact congrArg₂ (fun z (w : ℝ) => z / (w : ℂ)) huD htD

theorem n7_eqOn_of_eqOn_dense_open {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {V D : Set M} (hV : IsOpen V) (hD : Dense D)
    {f g : M → Y} (hf : ContinuousOn f V) (hg : ContinuousOn g V)
    (he : EqOn f g (V ∩ D)) : EqOn f g V := by
  intro x hx
  have hxc : x ∈ closure (V ∩ D) := hV.inter_closure ⟨hx, hD x⟩
  have hEq : f x = g x := by
    by_contra hne
    have hf' := hf.continuousAt (hV.mem_nhds hx)
    have hg' := hg.continuousAt (hV.mem_nhds hx)
    have hO : IsOpen {z : Y × Y | z.1 ≠ z.2} := (isClosed_eq continuous_fst continuous_snd).isOpen_compl
    have hm : {y | f y ≠ g y} ∈ 𝓝 x :=
      (hf'.prodMk hg').eventually_mem (hO.mem_nhds hne)
    have hh := mem_closure_iff_nhds.mp hxc _ hm
    obtain ⟨y, hy, hne'⟩ := hh
    exact hy (he hne')
  exact hEq

/-- Division by a smooth boundary defining function extends smoothly through
the whole boundary, with the normal derivative quotient as its trace. -/
theorem n7_divided_response {u : M → ℂ} {t : M → ℝ}
    (hu : ContMDiff J Cc ∞ u) (hu₀ : EqOn u 0 ((J).boundary M))
    (ht : ContMDiff J Rr ∞ t) (ht₀ : EqOn t 0 ((J).boundary M))
    (htpos : ∀ x ∈ (J).interior M, 0 < t x)
    (hdt : ∀ x ∈ (J).boundary M, mfderiv J Rr t x ≠ 0) :
    ∃ r : M → ℂ, ContMDiff J Cc ∞ r ∧ (∀ x, u x = (t x : ℂ) * r x) ∧
      ∀ p ∈ (J).boundary M,
        r p = fderivWithin ℝ (u ∘ (extChartAt J p).symm) (range J) (extChartAt J p p) (axis 0) /
          (fderivWithin ℝ (t ∘ (extChartAt J p).symm) (range J) (extChartAt J p p) (axis 0) : ℂ) := by
  classical
  have hLoc (p : M) : ∃ V, IsOpen V ∧ p ∈ V ∧ ∃ r : M → ℂ,
      ContMDiffOn J Cc ∞ r V ∧ ∀ x ∈ V, u x = (t x : ℂ) * r x := by
    by_cases hp : p ∈ (J).boundary M
    · obtain ⟨V, hV, hpV, r, hr, he, _⟩ := n7_local_divided_boundary hu hu₀ ht ht₀ hp (hdt p hp)
      exact ⟨V, hV, hpV, r, hr, he⟩
    · let V := (J).interior M
      have hVI : IsOpen V := (J).isOpen_interior (n := ∞) (by simp)
      have hpV : p ∈ V := by
        change p ∈ (J).interior M
        rw [← (J).compl_boundary]
        exact hp
      let tC : M → ℂ := fun x => t x
      have htC : ContMDiff J Cc ∞ tC := Complex.ofRealCLM.contDiff.contMDiff.comp ht
      have hne (x : M) (hx : x ∈ V) : tC x ≠ 0 := Complex.ofReal_ne_zero.mpr (htpos x hx).ne'
      refine ⟨V, hVI, hpV, fun x => u x / (t x : ℂ), ?_, ?_⟩
      · intro x hx
        have hi : ContMDiffAt J Cc ∞ (fun x => (tC x)⁻¹) x :=
          ((contDiffAt_inv ℝ (hne x hx)).contMDiffAt.comp x htC.contMDiffAt)
        have hm : ContDiff ℝ ∞ (fun y : ℂ × ℂ => y.1 * y.2) := contDiff_mul
        exact (hm.contMDiff.contMDiffAt.comp x (hu.contMDiffAt.prodMk_space hi)).contMDiffWithinAt
      · intro x hx
        change u x = tC x * (u x / tC x)
        field_simp [hne x hx]
  choose V hVO hVp r hr he using hLoc
  have hSame {U V : Set M} {s t' : M → ℂ} (hU : IsOpen U) (hV : IsOpen V)
      (hs : ContMDiffOn J Cc ∞ s U) (ht' : ContMDiffOn J Cc ∞ t' V)
      (hes : ∀ x ∈ U, u x = (t x : ℂ) * s x)
      (het : ∀ x ∈ V, u x = (t x : ℂ) * t' x) : EqOn s t' (U ∩ V) := by
    apply n7_eqOn_of_eqOn_dense_open (hU.inter hV) (J).dense_interior_of_finiteDimensional
      (hs.continuousOn.mono inter_subset_left) (ht'.continuousOn.mono inter_subset_right)
    rintro x ⟨⟨hxU, hxV⟩, hxI⟩
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (htpos x hxI).ne')
      ((hes x hxU).symm.trans (het x hxV))
  refine ⟨fun p => r p p, ?_, fun p => he p p (hVp p), ?_⟩
  · intro p
    have hEq : (fun z => r z z) =ᶠ[𝓝 p] r p := by
      filter_upwards [(hVO p).mem_nhds (hVp p)] with z hz
      exact (hSame (hVO z) (hVO p) (hr z) (hr p) (he z) (he p)) ⟨hVp z, hz⟩
    exact ((hr p).contMDiffAt ((hVO p).mem_nhds (hVp p))).congr_of_eventuallyEq hEq
  · intro p hp
    obtain ⟨V', hV', hpV', r', hr', he', hp'⟩ := n7_local_divided_boundary hu hu₀ ht ht₀ hp (hdt p hp)
    exact ((hSame (hVO p) hV' (hr p) hr' (he p) he') ⟨hVp p, hpV'⟩).trans hp'

end Division


section Response

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]

local notation "J" => 𝓡∂ n
local notation "Cc" => 𝓘(ℝ, ℂ)
local notation "Rr" => 𝓘(ℝ, ℝ)

/-- A smooth defining function exists even when the manifold has empty boundary. -/
theorem n7_exists_defining_function {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {V : Set M} (hV : IsOpen V) (hVne : V.Nonempty) (hVi : V ⊆ (J).interior M) :
    ∃ t : M → ℝ, ContMDiff J Rr ∞ t ∧ EqOn t 0 ((J).boundary M) ∧
      (∀ x ∈ (J).interior M, 0 < t x) ∧
      ∀ x ∈ (J).boundary M, mfderiv J Rr t x ≠ 0 := by
  by_cases hb : ((J).boundary M).Nonempty
  · obtain ⟨x, hx⟩ := hVne
    obtain ⟨U, hU, hxU, hUV, _⟩ := exists_open_between_and_isCompact_closure
      (isCompact_singleton (x := x)) hV (singleton_subset_iff.mpr hx)
    obtain ⟨α, t, _, _, _, _, _, hT, hpos, hd⟩ := T12.exists_harmonic_defining_function
      hμ hb hU ⟨x, hxU (mem_singleton x)⟩ (hUV.trans hVi)
    exact ⟨t, hT.1, hT.2.1, hpos, hd⟩
  · exact ⟨1, contMDiff_const, fun x hx => (hb ⟨x, hx⟩).elim,
      fun x hx => one_pos, fun x hx => (hb ⟨x, hx⟩).elim⟩

theorem n7_smoothDirichlet_zero_boundary {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q u F : M → ℂ}
    (hq : ContMDiff J Cc ∞ q) (hu : ContMDiff J Cc ∞ u) (hF : ContMDiff J Cc ∞ F)
    (hW : WeakDirichlet g μ A q u (dform u) F) : EqOn u 0 ((J).boundary M) := by
  obtain ⟨w, hw, hw₀, he, _⟩ := smooth_of_weakDirichlet (n := n) (M := M) hμ hA hq hF hW
  have : μ.IsOpenPosMeasure := ⟨fun U hU hUne => (hμ.pos_of_isOpen hU hUne).ne'⟩
  have h := (hw.continuous.ae_eq_iff_eq μ hu.continuous).mp he.symm
  exact h ▸ hw₀

/-- A single defining function divides the entire family of smooth responses. -/
theorem n7_exists_divided_response_family {g : Metric n M} {μ : Measure M}
    (hμ : MetricVolume g μ) {A : Form n M} (hA : SmoothForm A) {q : M → ℂ}
    (hq : ContMDiff J Cc ∞ q) (R : smoothScalars n M →ₗ[ℂ] smoothScalars n M)
    (hR : ∀ F, WeakDirichlet g μ A q (R F : M → ℂ) (dform (n := n) (R F : M → ℂ)) F)
    {t : M → ℝ} (ht : ContMDiff J Rr ∞ t) (ht₀ : EqOn t 0 ((J).boundary M))
    (htpos : ∀ x ∈ (J).interior M, 0 < t x)
    (hdt : ∀ x ∈ (J).boundary M, mfderiv J Rr t x ≠ 0) :
    ∃ I : smoothScalars n M → smoothScalars n M,
      (∀ F x, (R F : M → ℂ) x = (t x : ℂ) * (I F : M → ℂ) x) ∧
      ∀ F p, p ∈ (J).boundary M →
        (I F : M → ℂ) p =
          fderivWithin ℝ ((R F : M → ℂ) ∘ (extChartAt J p).symm) (range J) (extChartAt J p p) (axis 0) /
            (fderivWithin ℝ (t ∘ (extChartAt J p).symm) (range J) (extChartAt J p p) (axis 0) : ℂ) := by
  have h (F : smoothScalars n M) := n7_divided_response (R F).2
    (n7_smoothDirichlet_zero_boundary hμ hA hq (R F).2 F.2 (hR F)) ht ht₀ htpos hdt
  choose u hu he htrace using h
  exact ⟨fun F => ⟨u F, hu F⟩, he, htrace⟩

end Response


section Extension

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
local notation "J" => 𝓡∂ n
local notation "Cc" => 𝓘(ℝ, ℂ)

theorem n7_smooth_complex_mul_at {p : M} {f g : M → ℂ}
    (hf : ContMDiffAt J Cc ∞ f p) (hg : ContMDiffAt J Cc ∞ g p) :
    ContMDiffAt J Cc ∞ (fun x => f x * g x) p := by
  have h : ContDiff ℝ ∞ (fun z : ℂ × ℂ => z.1 * z.2) := contDiff_mul
  exact h.contMDiff.contMDiffAt.comp p (hf.prodMk_space hg)

theorem n7_smooth_complex_div_at {p : M} {f g : M → ℂ}
    (hf : ContMDiffAt J Cc ∞ f p) (hg : ContMDiffAt J Cc ∞ g p) (hg₀ : g p ≠ 0) :
    ContMDiffAt J Cc ∞ (fun x => f x / g x) p := by
  have hi := (contDiffAt_inv ℝ hg₀).comp_contMDiffAt hg
  simpa only [div_eq_mul_inv, comp_def] using n7_smooth_complex_mul_at hf hi

/-- Local nonzero smooth representatives on open neighborhoods glue uniquely
when they extend a single function on a dense set. -/
theorem n7_extend_nonzero_of_local {W : Set M} (hW : Dense W) {a : M → ℂ}
    (h : ∀ x, ∃ U, IsOpen U ∧ x ∈ U ∧ ∃ f : M → ℂ,
      ContMDiffOn J Cc ∞ f U ∧ EqOn f a (U ∩ W) ∧ f x ≠ 0) :
    ∃ a' : M → ℂ, ContMDiff J Cc ∞ a' ∧ EqOn a' a W ∧ ∀ x, a' x ≠ 0 := by
  choose U hU hxU f hf he hne using h
  let a' := fun x => f x x
  refine ⟨a', ?_, fun x hx => he x ⟨hxU x, hx⟩, hne⟩
  intro x
  have hG : a' =ᶠ[𝓝 x] f x := by
    filter_upwards [(hU x).mem_nhds (hxU x)] with y hy
    have hE : EqOn (f y) (f x) (U y ∩ U x) := by
      apply n7_eqOn_of_eqOn_dense_open ((hU y).inter (hU x)) hW
        ((hf y).continuousOn.mono inter_subset_left) ((hf x).continuousOn.mono inter_subset_right)
      rintro z ⟨⟨hz₁, hz₂⟩, hzW⟩
      exact (he y ⟨hz₁, hzW⟩).trans (he x ⟨hz₂, hzW⟩).symm
    exact hE ⟨hxU y, hy⟩
  exact ((hf x).contMDiffAt ((hU x).mem_nhds (hxU x))).congr_of_eventuallyEq hG

end Extension

end LocalCalderon.Global
