module

public import Proof.LocalCalderon.GlobalN7BoundaryCharts
import Proof.LocalCalderon.GlobalL1Interior
import Proof.LocalCalderon.GlobalCapExt
import Proof.LocalCalderon.GlobalT12ManifoldChart
import Proof.LocalCalderon.GlobalG2
import Proof.LocalCalderon.GlobalG10aGlobal
import Proof.LocalCalderon.GlobalG10
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

import Proof.LocalCalderon.GlobalG7Chart
import Proof.LocalCalderon.GlobalG6Chart
import Proof.LocalCalderon.GlobalG6Forcing
import Proof.LocalCalderon.GlobalT1DivXuTrace
import Proof.LocalCalderon.GlobalG7Main
import Proof.LocalCalderon.GlobalG6CoreC
import Proof.LocalCalderon.WeakGreenChart

import Proof.LocalCalderon.GlobalL1InteriorDual
import Proof.LocalCalderon.GlobalG11Inverse

import Proof.LocalCalderon.GlobalL1PointOrder
import Proof.LocalCalderon.GlobalG11Sol
import Proof.LocalCalderon.GlobalG11Local
import Proof.LocalCalderon.GlobalG11K0Patch
import Proof.LocalCalderon.GlobalPatchG5Ucp
import Proof.LocalCalderon.GreenJoint
import Proof.LocalCalderon.GreenBdSmoothWeak
import Proof.LocalCalderon.GlobalG11Interior
import Proof.LocalCalderon.GlobalPatchMetric
import Proof.LocalCalderon.GlobalPatchG5Patch
import Proof.LocalCalderon.ProductUCPTranspose
import Proof.LocalCalderon.Thm21CrossOps
import Proof.LocalCalderon.GlobalG11Adm
import Proof.LocalCalderon.GlobalPatchG5Adm
import TauCeti.Analysis.Distribution.Support

import TauCeti.Analysis.Distribution.ContDiffMapSupportedIn

import Proof.LocalCalderon.GlobalElectricCapApprox
import Proof.LocalCalderon.GaugeSufficiencyInt
import Proof.LocalCalderon.GlobalG6Main
import Proof.LocalCalderon.WeakGreenHalf
import Proof.LocalCalderon.WeakGreenData
import Proof.LocalCalderon.H10Smooth

import TauCeti.Analysis.Distribution.TestFunction.Frechet
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section
noncomputable section
namespace LocalCalderon.Global

open Set Function Filter
open scoped Manifold ContDiff Topology

variable {n : ℕ} [NeZero n] {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace n) M] [ChartedSpace (EuclideanHalfSpace n) N]

local notation "J" => 𝓡∂ n
local notation "Ie" => 𝓘(ℝ, E n)
local notation "Rr" => 𝓘(ℝ, ℝ)
local notation "Cc" => 𝓘(ℝ, ℂ)

/-- A real ratio of two divided responses, smooth wherever the denominator is nonzero. -/
def n7RealRatio (u v : M → ℂ) (x : M) : ℝ := (u x / v x).re

theorem n7_realRatio_smoothAt {u v : M → ℂ} {p : M} (hu : ContMDiffAt J Cc ∞ u p)
    (hv : ContMDiffAt J Cc ∞ v p) (hv₀ : v p ≠ 0) :
    ContMDiffAt J Rr ∞ (n7RealRatio u v) p :=
  Complex.reCLM.contDiff.contMDiff.contMDiffAt.comp p (n7_smooth_complex_div_at hu hv hv₀)

variable [IsManifold (𝓡∂ n) ∞ M] [IsManifold (𝓡∂ n) ∞ N]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
  [T2Space N] [CompactSpace N] [ConnectedSpace N] [MeasurableSpace N] [BorelSpace N]

variable {g : Metric n M} {g' : Metric n N} {Γ : Set M} {Δ : Set N} {ι : M → N}
  {A : Form n M} {A' : Form n N} {q : M → ℂ} {q' : N → ℂ}
  {S : PreEnlarged n g g' Γ Δ ι A A' q q'} {C : N4Candidate S}

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] [BorelSpace M]
  [T2Space N] [CompactSpace N] [ConnectedSpace N] [BorelSpace N] in
theorem n7_forward_ratio_agree (D : N7MatchedResponses C) (f f₀ : N7MatchedTest S)
    {x : M} (hx : x ∈ C.W) :
    n7RealRatio (D.u₁ f) (D.u₁ f₀) x =
      n7RealRatio (D.u₂ f) (D.u₂ f₀) (C.map x) := by
  let t₁ : ℂ := D.t₁ x
  let t₂ : ℂ := D.t₂ (C.map x)
  have ht₁ : t₁ ≠ 0 := Complex.ofReal_ne_zero.mpr (D.t₁_positive _ (C.matchOn.sub hx)).ne'
  have ht₂ : t₂ ≠ 0 := Complex.ofReal_ne_zero.mpr
    (D.t₂_positive _ (C.matchOn.image (mem_image_of_mem _ hx))).ne'
  have ha := (C.matchOn.pos x hx).1
  have hscale : ∀ f, (D.u₁ f : M → ℂ) x = (C.a x * t₂ / t₁) * (D.u₂ f : N → ℂ) (C.map x) := by
    intro f
    rw [div_mul_eq_mul_div, eq_div_iff ht₁, mul_comm ((D.u₁ f : M → ℂ) x)]
    exact (D.forward f x hx).trans (mul_assoc _ _ _).symm
  have hz : C.a x * t₂ / t₁ ≠ 0 := div_ne_zero (mul_ne_zero ha ht₂) ht₁
  unfold n7RealRatio
  rw [hscale f, hscale f₀]
  exact congrArg Complex.re (mul_div_mul_left _ _ hz)

omit [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold (𝓡∂ n) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N] [MeasurableSpace N] [BorelSpace N] in
/-- A locally smooth real observable admits a globally smooth representative
of its germ. -/
theorem n7_smooth_real_germ {f : M → ℝ} {p : M} {U : Set M} (hU : IsOpen U)
    (hp : p ∈ U) (hf : ContMDiffOn J Rr ∞ f U) :
    ∃ r : M → ℝ, ContMDiff J Rr ∞ r ∧ r =ᶠ[𝓝 p] f := by
  obtain ⟨χ, hχ, hχ₁, _, hχU, _⟩ := (isCompact_singleton (x := p)).exists_contMDiff_one_nhds_tsupport_subset
    J hU (singleton_subset_iff.mpr hp)
  let r := fun x => χ x * f x
  refine ⟨r, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ U
    · exact (hχ.contMDiffAt.mul (hf.contMDiffAt (hU.mem_nhds hx)))
    · have hxt : x ∉ tsupport χ := fun h => hx (hχU h)
      apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hxt] with y hy
      change χ y = 0 at hy
      change χ y * f y = 0
      rw [hy, zero_mul]
  · have h₁ := hχ₁.filter_mono (nhds_le_nhdsSet (mem_singleton p))
    filter_upwards [h₁] with x hx
    change χ x = 1 at hx
    change χ x * f x = f x
    rw [hx, one_mul]

omit [IsManifold (𝓡∂ n) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [MeasurableSpace N] [BorelSpace N] [CompactSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] in
theorem n7_smooth_real_ratio_germ {u v : M → ℂ} (hu : ContMDiff J Cc ∞ u)
    (hv : ContMDiff J Cc ∞ v) {p : M} (hv₀ : v p ≠ 0) :
    ∃ r : M → ℝ, ContMDiff J Rr ∞ r ∧ r =ᶠ[𝓝 p] n7RealRatio u v :=
  n7_smooth_real_germ (isOpen_ne_fun hv.continuous continuous_const) hv₀
    (fun _ hx => (n7_realRatio_smoothAt hu.contMDiffAt hv.contMDiffAt hx).contMDiffWithinAt)


/-- The coordinate columns tangent to the face are prescribed; a nonzero
normal entry in the first row completes the rank. -/
theorem n7_injective_of_boundary_matrix (F : E n →L[ℝ] E n)
    (hzero : ∀ j ≠ (0 : Fin n), (F (axis j)) 0 = 0)
    (hnorm : (F (axis (0 : Fin n))) 0 ≠ 0)
    (htan : ∀ i ≠ 0, ∀ j ≠ 0, (F (axis j)) i = if i = j then 1 else 0) :
    Injective F := by
  have hker (v : E n) (hv : F v = 0) : v = 0 := by
    have hd : v = ∑ i : Fin n, v i • axis i := by
      ext j
      simp [axis, Pi.single_apply]
    have he : F v = ∑ i : Fin n, v i • F (axis i) := by
      calc
        F v = F (∑ i : Fin n, v i • axis i) := congrArg F hd
        _ = _ := by simp only [map_sum, map_smul]
    have hco (i : Fin n) : ∑ j, v j * (F (axis j)) i = 0 := by
      have h := congrArg (EuclideanSpace.proj (𝕜 := ℝ) i) (he.symm.trans hv)
      simp only [map_sum, map_smul, smul_eq_mul, map_zero] at h
      exact h
    have hfirst : v 0 = 0 := by
      have hh : (∑ j, v j * (F (axis j)) 0) = v 0 * (F (axis (0 : Fin n))) 0 := by
        calc
          _ = ∑ j : Fin n, if j = 0 then v 0 * (F (axis (0 : Fin n))) 0 else 0 := by
            apply Finset.sum_congr rfl
            intro j _
            by_cases hj : j = 0
            · simp [hj]
            · simp [hj, hzero j hj]
          _ = _ := by simp
      exact (mul_eq_zero.mp (hh.symm.trans (hco 0))).resolve_right hnorm
    ext i
    by_cases hi : i = 0
    · simpa [hi] using hfirst
    · have hh : (∑ j, v j * (F (axis j)) i) = v i := by
        calc
          _ = ∑ j, if j = i then v i else 0 := by
            apply Finset.sum_congr rfl
            intro j _
            by_cases hj : j = 0
            · simp [hj, hfirst, Ne.symm hi]
            · rw [htan i hi j hj]
              by_cases hij : i = j <;> simp [hij, eq_comm]
          _ = _ := by simp
      exact hh.symm.trans (hco i)
  intro v w h
  exact sub_eq_zero.mp (hker (v - w) (by rw [map_sub, h, sub_self]))

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
  [T2Space N] [CompactSpace N] [ConnectedSpace N] [MeasurableSpace N] [BorelSpace N] in
theorem n7_observables_of_boundary_derivatives {Φ : M → N} {p : M}
    {U : N → E n} (hU : ContMDiff J Ie ∞ U) (hPull : ContMDiffAt J Ie ∞ (U ∘ Φ) p)
    (hzero : ∀ j ≠ (0 : Fin n),
      (fderivWithin ℝ (U ∘ (extChartAt J (Φ p)).symm) (range J) (extChartAt J (Φ p) (Φ p)) (axis j)) 0 = 0)
    (hnorm : (fderivWithin ℝ (U ∘ (extChartAt J (Φ p)).symm) (range J)
      (extChartAt J (Φ p) (Φ p)) (axis (0 : Fin n))) 0 ≠ 0)
    (htan : ∀ i ≠ (0 : Fin n), ∀ j ≠ (0 : Fin n),
      (fderivWithin ℝ (U ∘ (extChartAt J (Φ p)).symm) (range J)
        (extChartAt J (Φ p) (Φ p)) (axis j)) i = if i = j then 1 else 0) :
    N7SmoothObservables (n := n) Φ p := by
  let q := Φ p
  let e := extChartAt J q
  let a := e q
  have haE : a ∈ e.target := e.map_source (mem_extChartAt_source q)
  have haJ : a ∈ range J := extChartAt_target_subset_range q haE
  obtain ⟨O, hO, hOT⟩ : ∃ O, IsOpen O ∧ e.target = O ∩ range J :=
    ⟨(J).symm ⁻¹' (chartAt (EuclideanHalfSpace n) q).target,
      (chartAt (EuclideanHalfSpace n) q).open_target.preimage (J).continuous_symm,
      extChartAt_target J q⟩
  have haO : a ∈ O := (hOT ▸ haE).1
  have hRead : ContDiffOn ℝ ∞ (U ∘ e.symm) (O ∩ range J) :=
    ((hU.comp_contMDiffOn (contMDiffOn_extChartAt_symm q)).contDiffOn).mono hOT.ge
  obtain ⟨F, δ, hδ, hδO, hF, hFA⟩ :=
    Cap.exists_contDiff_extension_halfSpace hRead (hO.mem_nhds haO)
  have hev : F =ᶠ[𝓝[range J] a] (U ∘ e.symm) := by
    filter_upwards [nhdsWithin_le_nhds (_root_.Metric.ball_mem_nhds a hδ), self_mem_nhdsWithin]
      with y hy hJ
    exact hFA ⟨hy, hJ⟩
  have hD : fderiv ℝ F a = fderivWithin ℝ (U ∘ e.symm) (range J) a := by
    rw [← fderivWithin_eq_fderiv ((J).uniqueDiffOn a haJ) (hF.differentiable (by simp) a)]
    exact hev.fderivWithin_eq (hFA ⟨_root_.Metric.mem_ball_self hδ, haJ⟩)
  let L := fderiv ℝ F a
  have hLin : Injective L := by
    change Injective (fderiv ℝ F a)
    rw [hD]
    exact n7_injective_of_boundary_matrix _ hzero hnorm htan
  have hSurj : Surjective L :=
    LinearMap.surjective_of_injective (f := L.toLinearMap) hLin
  let D := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hLin) (LinearMap.range_eq_top.mpr hSurj)
  refine ⟨U, hPull, F, hF.contDiffAt, ?_, D, (hF.differentiable (by simp) a).hasFDerivAt⟩
  change F ∘ e =ᶠ[𝓝 q] U
  have hChart : e.source ∈ 𝓝 q := by
    rw [extChartAt_source]
    exact (chartAt (EuclideanHalfSpace n) q).open_source.mem_nhds (mem_chart_source _ q)
  filter_upwards [hChart, (continuousAt_extChartAt (I := J) q).eventually_mem
    (_root_.Metric.ball_mem_nhds a hδ)] with y hy hyB
  exact (hFA ⟨hyB, extChartAt_target_subset_range q (e.map_source hy)⟩).trans
    (congrArg U (e.left_inv hy))


omit [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] in
/-- The mixed finite jet interpolation needed for the boundary continuation.
At boundary points only tangential derivatives of the divided response are prescribed. -/
def N7MixedJets {T : Type*} (ev : T → M → ℂ) : Prop :=
  ∀ (s : Finset M) (val : M → ℂ) (dval : M → Fin n → ℂ), ∃ f, ∀ p ∈ s,
    ev f p = val p ∧ ∀ i, (i ≠ 0 ∨ p ∈ (J).interior M) →
      fderivWithin ℝ (ev f ∘ (extChartAt J p).symm) (range J) (extChartAt J p p) (axis i) = dval p i

omit [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] in
theorem N7MixedJets.separates {T : Type*} {ev : T → M → ℂ} (h : N7MixedJets (n := n) ev) :
    N4Separates univ ev := by
  classical
  constructor
  · intro x _
    obtain ⟨f, hf⟩ := h {x} 1 0
    exact ⟨f, (hf x (by simp)).1.trans_ne one_ne_zero⟩
  · intro x _ y _ hxy
    obtain ⟨f, hf⟩ := h {x, y} (fun p => if p = x then 1 else 0) 0
    exact ⟨f, by simpa using (hf x (by simp)).1, by simpa [hxy.symm] using (hf y (by simp)).1⟩

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] in
theorem n7_realRatio_chart_deriv_of_zero {u v : M → ℂ} (hu : ContMDiff J Cc ∞ u)
    (hv : ContMDiff J Cc ∞ v) {p : M} (hu₀ : u p = 0) (hv₀ : v p ≠ 0) (w : E n) :
    fderivWithin ℝ (n7RealRatio u v ∘ (extChartAt J p).symm) (range J) (extChartAt J p p) w =
      ((v p)⁻¹ * fderivWithin ℝ (u ∘ (extChartAt J p).symm) (range J) (extChartAt J p p) w).re := by
  let e := extChartAt J p
  let a := e p
  let U := u ∘ e.symm
  let V := v ∘ e.symm
  have hpa : e.symm a = p := e.left_inv (mem_extChartAt_source p)
  have haJ : a ∈ range J := extChartAt_target_subset_range p (e.map_source (mem_extChartAt_source p))
  have hUnique := (J).uniqueDiffOn a haJ
  have hU : ContDiffWithinAt ℝ ∞ U (range J) a :=
    contMDiffWithinAt_iff_contDiffWithinAt.mp (contMDiffAt_iff_source.mp hu.contMDiffAt)
  have hV : ContDiffWithinAt ℝ ∞ V (range J) a :=
    contMDiffWithinAt_iff_contDiffWithinAt.mp (contMDiffAt_iff_source.mp hv.contMDiffAt)
  have hVa : V a = v p := congrArg v hpa
  have hUa : U a = 0 := (congrArg u hpa).trans hu₀
  have hi : DifferentiableWithinAt ℝ (fun x => (V x)⁻¹) (range J) a := by
    have hInv : ContDiffAt ℝ ∞ Inv.inv (V a) := contDiffAt_inv ℝ (hVa.trans_ne hv₀)
    exact (hInv.comp_contDiffWithinAt a hV).differentiableWithinAt (by simp)
  have hne := (hU.differentiableWithinAt (by simp)).hasFDerivWithinAt.mul hi.hasFDerivWithinAt
  have hProd : HasFDerivWithinAt (fun x => U x / V x)
      ((v p)⁻¹ • fderivWithin ℝ U (range J) a) (range J) a := by
    have hz : (0 : ℂ) • fderivWithin ℝ (fun x => (V x)⁻¹) (range J) a = 0 := by
      ext z
      simp [smul_apply, smul_eq_mul]
    rw [show U * (fun x => (V x)⁻¹) = (fun x => U x / V x) from funext (fun x => (div_eq_mul_inv _ _).symm), hUa, hVa, hz, zero_add] at hne
    exact hne
  have hc := Complex.reCLM.hasFDerivAt.comp_hasFDerivWithinAt a hProd
  have hd := hc.fderivWithin hUnique
  exact DFunLike.congr_fun hd w

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- At a nonzero reference evaluation, normalized forward jets prescribe the
real ratio derivatives on the allowed tangent directions. -/
theorem N7MixedJets.ratio_derivatives {T : Type*} {ev : T → M → ℂ}
    (h : N7MixedJets (n := n) ev) (he : ∀ f, ContMDiff J Cc ∞ (ev f))
    {p : M} {f₀ : T} (hf₀ : ev f₀ p ≠ 0) (d : Fin n → ℝ) :
    ∃ f, ∀ i, (i ≠ 0 ∨ p ∈ (J).interior M) →
      fderivWithin ℝ (n7RealRatio (ev f) (ev f₀) ∘ (extChartAt J p).symm)
        (range J) (extChartAt J p p) (axis i) = d i := by
  obtain ⟨f, hF⟩ := h {p} 0 (fun x i => ev f₀ x * (d i : ℂ))
  refine ⟨f, fun i hi => ?_⟩
  have hp := hF p (Finset.mem_singleton_self p)
  have hv : ev f p = 0 := hp.1
  rw [n7_realRatio_chart_deriv_of_zero (he f) (he f₀) hv hf₀, hp.2 i hi,
    ← mul_assoc, inv_mul_cancel₀ hf₀, one_mul, Complex.ofReal_re]


omit [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] in
theorem n7_mfderiv_ne_of_chart_deriv_ne {u : M → ℝ} {p : M} (hu : ContMDiffAt J Rr ∞ u p)
    {w : E n} (h : fderivWithin ℝ (u ∘ (extChartAt J p).symm) (range J) (extChartAt J p p) w ≠ 0) :
    mfderiv J Rr u p ≠ 0 := by
  let e := extChartAt J p
  let a := e p
  have hp := mem_extChartAt_source (I := J) p
  have ha := e.map_source hp
  have haJ := extChartAt_target_subset_range p ha
  have hu' : MDifferentiableAt J Rr u (e.symm a) := by
    rw [e.left_inv hp]
    exact hu.mdifferentiableAt (by simp)
  have he := mfderiv_comp_mfderivWithin a hu' (mdifferentiableWithinAt_extChartAt_symm ha)
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr ((J).uniqueDiffOn a haJ))
  rw [mfderivWithin_eq_fderivWithin] at he
  intro hz
  apply h
  have hh := DFunLike.congr_fun he w
  change fderivWithin ℝ (u ∘ e.symm) (range J) a w =
    mfderiv J Rr u (e.symm a) (mfderivWithin Ie J e.symm (range J) a w) at hh
  rw [hh, e.left_inv hp, hz, zero_apply]
  rfl

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] in
theorem n7_smooth_ratio_germ_positive {u v : M → ℂ} (hu : ContMDiff J Cc ∞ u)
    (hv : ContMDiff J Cc ∞ v) {p : M} (hv₀ : v p ≠ 0)
    {r : M → ℝ} (_hr : ContMDiff J Rr ∞ r) (he : r =ᶠ[𝓝 p] n7RealRatio u v)
    {i : Fin n} (hD : fderivWithin ℝ (n7RealRatio u v ∘ (extChartAt J p).symm)
      (range J) (extChartAt J p p) (axis i) ≠ 0) (g : Metric n M) : 0 < n7GradSq g r p := by
  apply n7_gradSq_pos
  have hne := n7_mfderiv_ne_of_chart_deriv_ne (n7_realRatio_smoothAt hu.contMDiffAt hv.contMDiffAt hv₀) hD
  rw [he.mfderiv_eq (I := J) (I' := Rr)]
  exact hne

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
  [T2Space N] [CompactSpace N] [ConnectedSpace N] [MeasurableSpace N] [BorelSpace N] in
def N7MatchedTest.add (f h : N7MatchedTest S) : N7MatchedTest S :=
  ⟨f.F₁ + h.F₁, f.F₂ + h.F₂, (tsupport_add _ _).trans (union_subset f.supp₁ h.supp₁),
    (tsupport_add _ _).trans (union_subset f.supp₂ h.supp₂), fun x hx => by
      change (f.F₂ : N → ℂ) (S.θ x) + (h.F₂ : N → ℂ) (S.θ x) = _ + _
      exact congrArg₂ (· + ·) (f.agree hx) (h.agree hx)⟩

theorem N7MatchedResponses.u₁_add (D : N7MatchedResponses C) (f h : N7MatchedTest S) :
    (D.u₁ (f.add h) : M → ℂ) = (D.u₁ f : M → ℂ) + D.u₁ h := by
  obtain ⟨R, _, hR⟩ := D.forward₁
  have hD : EqOn (D.u₁ (f.add h) : M → ℂ) ((D.u₁ f : M → ℂ) + D.u₁ h) ((J).interior M) := by
    intro x hx
    have he := congrArg (fun w : smoothScalars n M => (w : M → ℂ) x) (R.map_add f.F₁ h.F₁)
    change (R (f.add h).F₁ : M → ℂ) x = (R f.F₁ : M → ℂ) x + (R h.F₁ : M → ℂ) x at he
    rw [hR, hR, hR, ← mul_add] at he
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (D.t₁_positive x hx).ne') he
  exact funext fun x => hD.closure (D.u₁ (f.add h)).2.continuous
    ((D.u₁ f).2.continuous.add (D.u₁ h).2.continuous) ((J).dense_interior_of_finiteDimensional x)

theorem N7MatchedResponses.u₂_add (D : N7MatchedResponses C) (f h : N7MatchedTest S) :
    (D.u₂ (f.add h) : N → ℂ) = (D.u₂ f : N → ℂ) + D.u₂ h := by
  obtain ⟨R, _, hR⟩ := D.forward₂
  have hD : EqOn (D.u₂ (f.add h) : N → ℂ) ((D.u₂ f : N → ℂ) + D.u₂ h) ((J).interior N) := by
    intro x hx
    have he := congrArg (fun w : smoothScalars n N => (w : N → ℂ) x) (R.map_add f.F₂ h.F₂)
    change (R (f.add h).F₂ : N → ℂ) x = (R f.F₂ : N → ℂ) x + (R h.F₂ : N → ℂ) x at he
    rw [hR, hR, hR, ← mul_add] at he
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (D.t₂_positive x hx).ne') he
  exact funext fun x => hD.closure (D.u₂ (f.add h)).2.continuous
    ((D.u₂ f).2.continuous.add (D.u₂ h).2.continuous) ((J).dense_interior_of_finiteDimensional x)


omit [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] in
theorem n7_ratio_chart_deriv_add {u v d : M → ℂ}
    (hu : ContMDiff J Cc ∞ u) (hv : ContMDiff J Cc ∞ v) (hd : ContMDiff J Cc ∞ d)
    {p : M} (hd₀ : d p ≠ 0) (w : E n) :
    fderivWithin ℝ (n7RealRatio (u + v) d ∘ (extChartAt J p).symm)
        (range J) (extChartAt J p p) w =
      fderivWithin ℝ (n7RealRatio u d ∘ (extChartAt J p).symm) (range J) (extChartAt J p p) w +
      fderivWithin ℝ (n7RealRatio v d ∘ (extChartAt J p).symm) (range J) (extChartAt J p p) w := by
  let e := extChartAt J p
  let a := e p
  have haJ := extChartAt_target_subset_range p (e.map_source (mem_extChartAt_source p))
  have h₁ := contMDiffWithinAt_iff_contDiffWithinAt.mp
    (contMDiffAt_iff_source.mp (n7_realRatio_smoothAt hu.contMDiffAt hd.contMDiffAt hd₀))
  have h₂ := contMDiffWithinAt_iff_contDiffWithinAt.mp
    (contMDiffAt_iff_source.mp (n7_realRatio_smoothAt hv.contMDiffAt hd.contMDiffAt hd₀))
  have he : n7RealRatio (u + v) d ∘ e.symm =
      (n7RealRatio u d ∘ e.symm) + (n7RealRatio v d ∘ e.symm) := by
    funext x
    change ((u (e.symm x) + v (e.symm x)) / d (e.symm x)).re = _
    rw [add_div, Complex.add_re]
    rfl
  change fderivWithin ℝ (n7RealRatio (u + v) d ∘ e.symm) (range J) a w = _
  rw [he, fderivWithin_add ((J).uniqueDiffOn a haJ) (h₁.differentiableWithinAt (by simp))
    (h₂.differentiableWithinAt (by simp)), add_apply]

/-- From mixed jet interpolation, choose a single real ratio with nonzero
differential on both sides of the limiting pair. -/
theorem n7_levels_of_mixed_jets (D : N7MatchedResponses C) (hn : 2 ≤ n)
    (hu₁ : N7MixedJets (n := n) (fun f => (D.u₁ f : M → ℂ)))
    (hu₂ : N7MixedJets (n := n) (fun f => (D.u₂ f : N → ℂ)))
    (hv₁ : N7MixedJets (n := n) (fun f => (D.v₁ f : M → ℂ)))
    (hv₂ : N7MixedJets (n := n) (fun f => (D.v₂ f : N → ℂ)))
    {z : M × N} (hz : z ∈ closure (n7Graph C.W C.map)) : Nonempty (N7LocalLevels D z) := by
  have hUf (x : M) (hx : x ∈ C.W) (f : N7MatchedTest S) :
      (D.u₁ f : M → ℂ) x = (C.a x * (D.t₂ (C.map x) : ℂ) / (D.t₁ x : ℂ)) *
        (D.u₂ f : N → ℂ) (C.map x) := by
    have ht₁ := Complex.ofReal_ne_zero.mpr (D.t₁_positive x (C.matchOn.sub hx)).ne'
    rw [div_mul_eq_mul_div, eq_div_iff ht₁, mul_comm ((D.u₁ f : M → ℂ) x), D.forward f x hx]
    ring
  have hVf (x : M) (hx : x ∈ C.W) (f : N7MatchedTest S) :
      (D.v₁ f : M → ℂ) x = (C.b x * (D.t₂ (C.map x) : ℂ) / (D.t₁ x : ℂ)) *
        (D.v₂ f : N → ℂ) (C.map x) := by
    have ht₁ := Complex.ofReal_ne_zero.mpr (D.t₁_positive x (C.matchOn.sub hx)).ne'
    rw [div_mul_eq_mul_div, eq_div_iff ht₁, mul_comm ((D.v₁ f : M → ℂ) x), D.transpose f x hx]
    ring
  obtain ⟨c, hc, hcu⟩ := n7_closedGraph_scaled (fun f => (D.u₁ f).2.continuous)
    (fun f => (D.u₂ f).2.continuous) (fun p => hu₁.separates.1 p (mem_univ _))
    (fun p => hu₂.separates.1 p (mem_univ _)) hUf hz
  obtain ⟨d, hd, hdv⟩ := n7_closedGraph_scaled (fun f => (D.v₁ f).2.continuous)
    (fun f => (D.v₂ f).2.continuous) (fun p => hv₁.separates.1 p (mem_univ _))
    (fun p => hv₂.separates.1 p (mem_univ _)) hVf hz
  obtain ⟨f₀, hf₀₂⟩ := hu₂.separates.1 z.2 (mem_univ _)
  obtain ⟨h₀, hh₀₂⟩ := hv₂.separates.1 z.2 (mem_univ _)
  have hf₀₁ := (hcu f₀).trans_ne (mul_ne_zero hc hf₀₂)
  have hh₀₁ := (hdv h₀).trans_ne (mul_ne_zero hd hh₀₂)
  let ι : Fin n := ⟨1, by omega⟩
  have hι : ι ≠ 0 := by
    intro hi
    have h := congrArg Fin.val hi
    cases h
  let k₁ (f : N7MatchedTest S) := fderivWithin ℝ
    (n7RealRatio (D.u₁ f) (D.u₁ f₀) ∘ (extChartAt J z.1).symm) (range J) (extChartAt J z.1 z.1) (axis ι)
  let k₂ (f : N7MatchedTest S) := fderivWithin ℝ
    (n7RealRatio (D.u₂ f) (D.u₂ f₀) ∘ (extChartAt J z.2).symm) (range J) (extChartAt J z.2 z.2) (axis ι)
  obtain ⟨f₁, h₁⟩ := hu₁.ratio_derivatives (fun f => (D.u₁ f).2) hf₀₁ (fun _ => 1)
  obtain ⟨f₂, h₂⟩ := hu₂.ratio_derivatives (fun f => (D.u₂ f).2) hf₀₂ (fun _ => 1)
  have hf₁ : k₁ f₁ ≠ 0 := (h₁ ι (Or.inl hι)).trans_ne one_ne_zero
  have hf₂ : k₂ f₂ ≠ 0 := (h₂ ι (Or.inl hι)).trans_ne one_ne_zero
  have hAdd₁ : k₁ (f₁.add f₂) = k₁ f₁ + k₁ f₂ := by
    dsimp only [k₁]
    rw [D.u₁_add]
    exact n7_ratio_chart_deriv_add (D.u₁ f₁).2 (D.u₁ f₂).2 (D.u₁ f₀).2 hf₀₁ _
  have hAdd₂ : k₂ (f₁.add f₂) = k₂ f₁ + k₂ f₂ := by
    dsimp only [k₂]
    rw [D.u₂_add]
    exact n7_ratio_chart_deriv_add (D.u₂ f₁).2 (D.u₂ f₂).2 (D.u₂ f₀).2 hf₀₂ _
  obtain ⟨f, hf₁, hf₂⟩ : ∃ f, k₁ f ≠ 0 ∧ k₂ f ≠ 0 := by
    by_cases H₂ : k₂ f₁ = 0
    · by_cases H₁ : k₁ f₂ = 0
      · exact ⟨f₁.add f₂, by rwa [hAdd₁, H₁, add_zero], by rwa [hAdd₂, H₂, zero_add]⟩
      · exact ⟨f₂, H₁, hf₂⟩
    · exact ⟨f₁, hf₁, H₂⟩
  obtain ⟨r₁, hr₁, hR₁⟩ := n7_smooth_real_ratio_germ (D.u₁ f).2 (D.u₁ f₀).2 hf₀₁
  obtain ⟨r₂, hr₂, hR₂⟩ := n7_smooth_real_ratio_germ (D.u₂ f).2 (D.u₂ f₀).2 hf₀₂
  obtain ⟨U, hU, hUo, hzU⟩ := mem_nhds_iff.mp hR₁
  obtain ⟨V, hV, hVo, hzV⟩ := mem_nhds_iff.mp hR₂
  exact n7_local_levels_of_ratio D hn f₀ h₀ hf₀₁ hf₀₂ hh₀₁ hh₀₂ hr₁ hr₂
    (n7_smooth_ratio_germ_positive (D.u₁ f).2 (D.u₁ f₀).2 hf₀₁ hr₁ hR₁ hf₁ S.g₁)
    (n7_smooth_ratio_germ_positive (D.u₂ f).2 (D.u₂ f₀).2 hf₀₂ hr₂ hR₂ hf₂ S.g₂)
    hUo hVo hzU hzV (fun x hx hxU hxV =>
      (hU hxU).trans ((n7_forward_ratio_agree D f f₀ hx).trans (hV hxV).symm))


omit [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] in
theorem n7_chart_deriv_congr {f g : M → ℝ} {p : M} (h : f =ᶠ[𝓝 p] g) :
    fderivWithin ℝ (f ∘ (extChartAt J p).symm) (range J) (extChartAt J p p) =
      fderivWithin ℝ (g ∘ (extChartAt J p).symm) (range J) (extChartAt J p p) := by
  let e := extChartAt J p
  have hn := e.left_inv (mem_extChartAt_source p)
  have hC := continuousAt_extChartAt_symm (I := J) p
  rw [ContinuousAt, hn] at hC
  have hC' : f ∘ e.symm =ᶠ[𝓝 (e p)] g ∘ e.symm := hC h
  exact (hC'.filter_mono nhdsWithin_le_nhds).fderivWithin_eq
    (by change f (e.symm (e p)) = g (e.symm (e p)); rw [hn, h.eq_of_nhds])

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
  [T2Space N] [CompactSpace N] [ConnectedSpace N] [MeasurableSpace N] [BorelSpace N] in
theorem n7_observable_of_components {Φ : M → N} {p : M} (r : Fin n → N → ℝ)
    (hr : ∀ i, ContMDiff J Rr ∞ (r i)) (hPull : ∀ i, ContMDiffAt J Rr ∞ (r i ∘ Φ) p)
    (hzero : ∀ j ≠ (0 : Fin n),
      fderivWithin ℝ (r 0 ∘ (extChartAt J (Φ p)).symm) (range J) (extChartAt J (Φ p) (Φ p)) (axis j) = 0)
    (hnorm : fderivWithin ℝ (r 0 ∘ (extChartAt J (Φ p)).symm) (range J)
      (extChartAt J (Φ p) (Φ p)) (axis (0 : Fin n)) ≠ 0)
    (htan : ∀ i ≠ (0 : Fin n), ∀ j ≠ (0 : Fin n),
      fderivWithin ℝ (r i ∘ (extChartAt J (Φ p)).symm) (range J)
        (extChartAt J (Φ p) (Φ p)) (axis j) = if i = j then 1 else 0) :
    N7SmoothObservables (n := n) Φ p := by
  let U : N → E n := fun y => ∑ i : Fin n, r i y • axis i
  have h₁ : ContMDiff J Ie ∞ U := by
    apply ContMDiff.sum
    intro i _
    exact (ContinuousLinearMap.toSpanSingleton ℝ (axis i : E n)).contDiff.contMDiff.comp (hr i)
  have h₂ : ContMDiffAt J Ie ∞ (U ∘ Φ) p := by
    change ContMDiffAt J Ie ∞ (fun x => ∑ i : Fin n, (r i ∘ Φ) x • axis i) p
    apply ContMDiffAt.sum
    intro i _
    exact (ContinuousLinearMap.toSpanSingleton ℝ (axis i : E n)).contDiff.contMDiff.contMDiffAt.comp p (hPull i)
  let e := extChartAt J (Φ p)
  let a := e (Φ p)
  let dr (i : Fin n) := fderivWithin ℝ (r i ∘ e.symm) (range J) a
  have haJ : a ∈ range J := extChartAt_target_subset_range (Φ p)
    (e.map_source (mem_extChartAt_source (Φ p)))
  have hd (i : Fin n) : HasFDerivWithinAt (r i ∘ e.symm) (dr i) (range J) a :=
    ((contMDiffWithinAt_iff_contDiffWithinAt.mp
      (contMDiffAt_iff_source.mp (hr i).contMDiffAt)).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hD : HasFDerivWithinAt (U ∘ e.symm)
      (∑ i : Fin n, (ContinuousLinearMap.toSpanSingleton ℝ (axis i : E n)) ∘SL dr i)
      (range J) a := by
    change HasFDerivWithinAt (fun y => ∑ i : Fin n, (r i ∘ e.symm) y • axis i) _ _ _
    exact HasFDerivWithinAt.fun_sum (fun i _ =>
      (ContinuousLinearMap.toSpanSingleton ℝ (axis i : E n)).hasFDerivAt.comp_hasFDerivWithinAt a (hd i))
  have hDeq (i j : Fin n) : (fderivWithin ℝ (U ∘ e.symm) (range J) a (axis j)) i =
      dr i (axis j) := by
    rw [hD.fderivWithin ((J).uniqueDiffOn a haJ)]
    simp [sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      axis, Pi.single_apply]
  exact n7_observables_of_boundary_derivatives h₁ h₂
    (fun j hj => (hDeq 0 j).trans (hzero j hj))
    ((hDeq 0 0).trans_ne hnorm) (fun i hi j hj => (hDeq i j).trans (htan i hi j hj))

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] in
theorem n7_defining_product_deriv {t q : M → ℝ} (ht : ContMDiff J Rr ∞ t)
    (ht₀ : EqOn t 0 ((J).boundary M)) (hq : ContMDiff J Rr ∞ q)
    {p : M} (hp : p ∈ (J).boundary M) (hdt : mfderiv J Rr t p ≠ 0) (hq₀ : 0 < q p) :
    let e := extChartAt J p
    (fderivWithin ℝ ((t * q) ∘ e.symm) (range J) (e p) (axis 0) ≠ 0) ∧
    ∀ j ≠ (0 : Fin n), fderivWithin ℝ ((t * q) ∘ e.symm) (range J) (e p) (axis j) = 0 := by
  let e := extChartAt J p
  let a := e p
  have hpS := mem_extChartAt_source (I := J) p
  have haE := e.map_source hpS
  have haJ := extChartAt_target_subset_range p haE
  have ha₀ := G10a.frontier_range_zero (G2.extChart_boundary_mem_frontier p hpS hp)
  have hy := T12.defining_chart_differential_at_face ht ht₀ p haE ha₀ (by rwa [e.left_inv hpS])
  have hte : DifferentiableWithinAt ℝ (t ∘ e.symm) (range J) a :=
    (contMDiffWithinAt_iff_contDiffWithinAt.mp
      (contMDiffAt_iff_source.mp ht.contMDiffAt)).differentiableWithinAt (by simp)
  have hqe : DifferentiableWithinAt ℝ (q ∘ e.symm) (range J) a :=
    (contMDiffWithinAt_iff_contDiffWithinAt.mp
      (contMDiffAt_iff_source.mp hq.contMDiffAt)).differentiableWithinAt (by simp)
  have he : fderivWithin ℝ ((t * q) ∘ e.symm) (range J) a =
      q p • fderivWithin ℝ (t ∘ e.symm) (range J) a := by
    change fderivWithin ℝ ((t ∘ e.symm) * (q ∘ e.symm)) (range J) a = _
    rw [((hte.hasFDerivWithinAt.mul hqe.hasFDerivWithinAt).fderivWithin ((J).uniqueDiffOn a haJ))]
    change t (e.symm a) • _ + q (e.symm a) • _ = _
    have hpa : e.symm a = p := e.left_inv hpS
    rw [hpa, show t p = 0 from ht₀ hp]
    ext z
    simp [add_apply, smul_apply, smul_eq_mul]
  change _ ≠ _ ∧ _
  refine ⟨?_, ?_⟩
  · rw [he, smul_apply, smul_eq_mul]
    exact mul_ne_zero hq₀.ne' hy.1
  · intro j hj
    rw [he, smul_apply, smul_eq_mul, hy.2 j hj, mul_zero]


omit [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace N] [ConnectedSpace N] [MeasurableSpace N] [BorelSpace N] in
theorem n7_chart_of_mixed_jets {T : Type*} {ev₁ : T → M → ℂ} {ev₂ : T → N → ℂ}
    {e : M ≃ₜ N} {p : M} (hp : e p ∈ (J).boundary N) {f₀ : T}
    (he₁ : ∀ f, ContMDiff J Cc ∞ (ev₁ f)) (he₂ : ∀ f, ContMDiff J Cc ∞ (ev₂ f))
    (hf₁ : ev₁ f₀ p ≠ 0) (hf₂ : ev₂ f₀ (e p) ≠ 0)
    (hJets : N7MixedJets (n := n) ev₂)
    (hRatio : ∀ f, n7RealRatio (ev₁ f) (ev₁ f₀) =ᶠ[𝓝 p]
      n7RealRatio (ev₂ f) (ev₂ f₀) ∘ e)
    {t₁ : M → ℝ} {t₂ : N → ℝ} {P : M → ℝ} {Q : N → ℝ}
    {V : Set N} (hV : IsOpen V) (hpV : e p ∈ V)
    (hQ : ContMDiffOn J Rr ∞ Q V) (hQp : 0 < Q (e p))
    (ht₁ : ContMDiff J Rr ∞ t₁) (ht₂ : ContMDiff J Rr ∞ t₂)
    (ht₂₀ : EqOn t₂ 0 ((J).boundary N)) (ht₂d : mfderiv J Rr t₂ (e p) ≠ 0)
    (hP : ContMDiffAt J Rr ∞ P p)
    (hLevel : (t₁ * P) =ᶠ[𝓝 p] (t₂ * Q) ∘ e) : N7SmoothObservables (n := n) e p := by
  classical
  let q := e p
  obtain ⟨Q', hQ', heQ⟩ := n7_smooth_real_germ hV hpV hQ
  have hQ'p : 0 < Q' q := heQ.eq_of_nhds.symm ▸ hQp
  have hLev : ContMDiffAt J Rr ∞ ((t₂ * Q') ∘ e) p := by
    have hh : (t₂ * Q') ∘ e =ᶠ[𝓝 p] t₁ * P := by
      filter_upwards [e.continuous.continuousAt.tendsto heQ, hLevel] with x hx hL
      change Q' (e x) = Q (e x) at hx
      change t₂ (e x) * Q' (e x) = t₁ x * P x
      rw [hx]
      exact hL.symm
    exact (ht₁.contMDiffAt.mul hP).congr_of_eventuallyEq hh
  have hTang (i : Fin n) := hJets.ratio_derivatives he₂ hf₂ (fun j => if i = j then 1 else 0)
  choose f hf using hTang
  have hr (i : Fin n) := n7_smooth_real_ratio_germ (he₂ (f i)) (he₂ f₀) hf₂
  choose r hrs hrEq using hr
  let obs : Fin n → N → ℝ := fun i => if i = 0 then t₂ * Q' else r i
  have obsSmooth (i : Fin n) : ContMDiff J Rr ∞ (obs i) := by
    by_cases hi : i = 0
    · simpa only [obs, ite_eq_left hi] using ht₂.mul hQ'
    · simpa only [obs, ite_eq_right hi] using hrs i
  have obsPull (i : Fin n) : ContMDiffAt J Rr ∞ (obs i ∘ e) p := by
    by_cases hi : i = 0
    · simpa only [obs, ite_eq_left hi] using hLev
    · have heR' : r i ∘ e =ᶠ[𝓝 p] n7RealRatio (ev₂ (f i)) (ev₂ f₀) ∘ e :=
        e.continuous.continuousAt.tendsto (hrEq i)
      have heR : r i ∘ e =ᶠ[𝓝 p] n7RealRatio (ev₁ (f i)) (ev₁ f₀) :=
        heR'.trans (hRatio (f i)).symm
      have h := (n7_realRatio_smoothAt (he₁ (f i)).contMDiffAt (he₁ f₀).contMDiffAt hf₁).congr_of_eventuallyEq heR
      simpa only [obs, ite_eq_right hi] using h
  obtain ⟨hn, hz⟩ := n7_defining_product_deriv ht₂ ht₂₀ hQ' hp ht₂d hQ'p
  refine n7_observable_of_components obs obsSmooth obsPull
    (fun j hj => by simpa only [obs, ite_eq_left rfl] using hz j hj)
    (by simpa only [obs, ite_eq_left rfl] using hn) ?_
  intro i hi j hj
  rw [show obs i = r i by simp only [obs, ite_eq_right hi], n7_chart_deriv_congr (hrEq i)]
  exact hf i j (Or.inl hj)

theorem n7_forward_ratio_agree_on_completion {Φ : M → N} {a b : M → ℂ}
    (hm : MatchOn S ((J).interior M) Φ a b)
    (D : N7MatchedResponses (⟨_, Φ, a, b, hm⟩ : N4Candidate S))
    {e : M ≃ₜ N} (heW : EqOn e Φ ((J).interior M)) {p : M} {f₀ : N7MatchedTest S}
    (h₁ : (D.u₁ f₀ : M → ℂ) p ≠ 0) (h₂ : (D.u₂ f₀ : N → ℂ) (e p) ≠ 0)
    (f : N7MatchedTest S) :
    n7RealRatio (D.u₁ f) (D.u₁ f₀) =ᶠ[𝓝 p] n7RealRatio (D.u₂ f) (D.u₂ f₀) ∘ e := by
  let U := {x | (D.u₁ f₀ : M → ℂ) x ≠ 0} ∩ e ⁻¹' {y | (D.u₂ f₀ : N → ℂ) y ≠ 0}
  have hU : IsOpen U := (isOpen_ne_fun (D.u₁ f₀).2.continuous continuous_const).inter
    ((isOpen_ne_fun (D.u₂ f₀).2.continuous continuous_const).preimage e.continuous)
  have hpU : p ∈ U := ⟨h₁, h₂⟩
  have hEq : EqOn (n7RealRatio (D.u₁ f) (D.u₁ f₀)) (n7RealRatio (D.u₂ f) (D.u₂ f₀) ∘ e) U := by
    apply n7_eqOn_of_eqOn_dense_open hU (J).dense_interior_of_finiteDimensional
    · intro x hx
      exact (n7_realRatio_smoothAt (D.u₁ f).2.contMDiffAt (D.u₁ f₀).2.contMDiffAt hx.1).continuousAt.continuousWithinAt
    · intro x hx
      exact ((n7_realRatio_smoothAt (D.u₂ f).2.contMDiffAt (D.u₂ f₀).2.contMDiffAt hx.2).continuousAt.comp
        e.continuous.continuousAt).continuousWithinAt
    · rintro x ⟨hxU, hxW⟩
      change n7RealRatio (D.u₁ f) (D.u₁ f₀) x = n7RealRatio (D.u₂ f) (D.u₂ f₀) (e x)
      rw [heW hxW]
      exact n7_forward_ratio_agree D f f₀ hxW
  filter_upwards [hU.mem_nhds hpU] using fun x hx => hEq hx


/-- Mixed first jets are the remaining analytic input to the compact boundary
extension. The chart and scalar extensions then follow from the response geometry. -/
theorem n7_match_boundary_of_mixed_jets (hn : 2 ≤ n)
    {Φ : M → N} {a b : M → ℂ} (hm : MatchOn S ((J).interior M) Φ a b)
    (D : N7MatchedResponses (⟨_, Φ, a, b, hm⟩ : N4Candidate S))
    (hu₁ : N7MixedJets (n := n) (fun f => (D.u₁ f : M → ℂ)))
    (hu₂ : N7MixedJets (n := n) (fun f => (D.u₂ f : N → ℂ)))
    (hv₁ : N7MixedJets (n := n) (fun f => (D.v₁ f : M → ℂ)))
    (hv₂ : N7MixedJets (n := n) (fun f => (D.v₂ f : N → ℂ))) :
    ∃ (Φ' : M ≃ₘ⟮J, J⟯ N) (a' b' : M → ℂ), EqOn Φ' Φ ((J).interior M) ∧
      EqOn a' a ((J).interior M) ∧ EqOn b' b ((J).interior M) ∧
      ContMDiff J Cc ∞ a' ∧ ContMDiff J Cc ∞ b' ∧ ∀ x, a' x ≠ 0 ∧ b' x ≠ 0 := by
  have hLevel (z : M × N) (hz : z ∈ closure (n7Graph ((J).interior M) Φ)) :
      Nonempty (N7LocalLevels D z) := n7_levels_of_mixed_jets D hn hu₁ hu₂ hv₁ hv₂ hz
  have hScaled : ∀ x ∈ (J).interior M, ∀ f,
      (D.u₁ f : M → ℂ) x = (a x * (D.t₂ (Φ x) : ℂ) / (D.t₁ x : ℂ)) * (D.u₂ f : N → ℂ) (Φ x) := by
    intro x hx f
    have ht₁ := Complex.ofReal_ne_zero.mpr (D.t₁_positive x hx).ne'
    rw [div_mul_eq_mul_div, eq_div_iff ht₁, mul_comm ((D.u₁ f : M → ℂ) x), D.forward f x hx]
    ring
  refine n7_match_boundary_of_response_geometry hm D hu₁.separates hu₂.separates
    (fun x => hv₁.separates.1 x (mem_univ _)) (fun x => hv₂.separates.1 x (mem_univ _)) hLevel ?_
  intro e heW heG
  have hTyp (x : M) : x ∈ (J).boundary M ↔ e x ∈ (J).boundary N := by
    obtain ⟨L⟩ := hLevel (x, e x) (heG x)
    rw [← (J).compl_interior (M := M), ← (J).compl_interior (M := N)]
    exact not_congr (L.interior_iff (heG x))
  have hRef (x : M) : ∃ f, (D.u₁ f : M → ℂ) x ≠ 0 ∧ (D.u₂ f : N → ℂ) (e x) ≠ 0 := by
    obtain ⟨f, hf⟩ := hu₂.separates.1 (e x) (mem_univ _)
    obtain ⟨d, hd, he⟩ := n7_closedGraph_scaled (fun f => (D.u₁ f).2.continuous)
      (fun f => (D.u₂ f).2.continuous) (fun x => hu₁.separates.1 x (mem_univ _))
      (fun y => hu₂.separates.1 y (mem_univ _)) hScaled (heG x)
    exact ⟨f, (he f).trans_ne (mul_ne_zero hd hf), hf⟩
  constructor
  · intro p hp
    obtain ⟨L⟩ := hLevel (p, e p) (heG p)
    obtain ⟨f₀, hf₁, hf₂⟩ := hRef p
    have hP := L.smoothP.contMDiffAt (L.openU.mem_nhds L.memU)
    have hL : D.t₁ * L.P =ᶠ[𝓝 p] (D.t₂ * L.Q) ∘ e := by
      filter_upwards [L.openU.mem_nhds L.memU, e.continuous.continuousAt.eventually_mem
        (L.openV.mem_nhds L.memV)] with x hx hy
      exact L.level_agree (x, e x) (heG x) hx hy
    exact n7_chart_of_mixed_jets (e := e) (hTyp p |>.mp hp) (fun f => (D.u₁ f).2) (fun f => (D.u₂ f).2)
      hf₁ hf₂ hu₂ (n7_forward_ratio_agree_on_completion hm D heW hf₁ hf₂) L.openV L.memV
      L.smoothQ (L.posQ _ L.memV) D.t₁_smooth D.t₂_smooth D.t₂_zero (D.t₂_simple _ (hTyp p |>.mp hp)) hP hL
  · intro p hp
    let x := e.symm p
    have heX : e x = p := e.apply_symm_apply p
    have hx : x ∈ (J).boundary M := (hTyp x).mpr (heX.symm ▸ hp)
    obtain ⟨L⟩ := hLevel (x, e x) (heG x)
    obtain ⟨f₀, hf₁, hf₂⟩ := hRef x
    have hf₂' : (D.u₂ f₀ : N → ℂ) p ≠ 0 := heX ▸ hf₂
    have hLp : p ∈ L.V := heX ▸ L.memV
    have hQ := L.smoothQ.contMDiffAt (L.openV.mem_nhds hLp)
    have hL : D.t₂ * L.Q =ᶠ[𝓝 p] (D.t₁ * L.P) ∘ e.symm := by
      filter_upwards [L.openV.mem_nhds hLp, e.symm.continuous.continuousAt.eventually_mem
        (L.openU.mem_nhds L.memU)] with y hyV hyU
      have h := L.level_agree (e.symm y, e (e.symm y)) (heG (e.symm y)) hyU
        ((e.apply_symm_apply y).symm ▸ hyV)
      change D.t₁ (e.symm y) * L.P (e.symm y) = D.t₂ (e (e.symm y)) * L.Q (e (e.symm y)) at h
      exact (h.trans (congrArg (fun w => D.t₂ w * L.Q w) (e.apply_symm_apply y))).symm
    have hRat (f : N7MatchedTest S) :
        n7RealRatio (D.u₂ f) (D.u₂ f₀) =ᶠ[𝓝 p] n7RealRatio (D.u₁ f) (D.u₁ f₀) ∘ e.symm := by
      have h := n7_forward_ratio_agree_on_completion hm D heW hf₁ hf₂ f
      filter_upwards [e.symm.continuous.continuousAt.tendsto h] with y hy
      change n7RealRatio (D.u₁ f) (D.u₁ f₀) (e.symm y) =
        n7RealRatio (D.u₂ f) (D.u₂ f₀) (e (e.symm y)) at hy
      rw [e.apply_symm_apply] at hy
      exact hy.symm
    exact n7_chart_of_mixed_jets (e := e.symm) hx (fun f => (D.u₂ f).2) (fun f => (D.u₁ f).2)
      hf₂' hf₁ hu₁ hRat L.openU L.memU L.smoothP (L.posP _ L.memU)
      D.t₂_smooth D.t₁_smooth D.t₁_zero (D.t₁_simple _ hx) hQ hL


section BoundaryContinuity

open MeasureTheory
open scoped ENNReal

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [UniformSpace X]
  [IsUniformAddGroup X] [ContinuousSMul ℂ X] [BarrelledSpace ℂ X]

/-- One-sided curve evaluation is continuous in a barrelled parameter space,
by applying Banach--Steinhaus to the difference quotients. -/
theorem n7_right_derivative_clm (F : ℝ → X →L[ℂ] ℂ) {D : X → ℂ}
    (h : ∀ x, HasDerivWithinAt (fun s => F s x) (D x) (Ici 0) 0) :
    ∃ L : X →L[ℂ] ℂ, ∀ x, L x = D x := by
  let Λ (s : ℝ) : X →L[ℂ] ℂ := ((s : ℂ)⁻¹) • (F s - F 0)
  have hConv : Tendsto (fun s x => Λ s x) (𝓝[>] (0 : ℝ)) (𝓝 D) := by
    rw [tendsto_pi_nhds]
    intro x
    have hh := hasDerivWithinAt_iff_tendsto_slope.mp (h x)
    have hSet : Ici (0 : ℝ) \ {0} = Ioi 0 := by
      ext u
      simp [lt_iff_le_and_ne, ne_comm]
    rw [hSet] at hh
    have hs : slope (fun s => F s x) 0 = fun t => Λ t x := by
      funext t
      rw [slope_def_module, sub_zero]
      simp [Λ, Complex.real_smul]
    rwa [← hs]
  exact ⟨continuousLinearMapOfTendsto Λ hConv, fun _ => rfl⟩

theorem n7_continuous_right_derivative (F : ℝ → X →L[ℂ] ℂ) {D : X → ℂ}
    (h : ∀ x, HasDerivWithinAt (fun s => F s x) (D x) (Ici 0) 0) :
    Continuous D := by
  obtain ⟨L, hL⟩ := n7_right_derivative_clm F h
  exact L.continuous.congr hL

omit [ConnectedSpace M] in
/-- Preferred-chart derivative evaluations extend continuously to the face,
as functions of a barrelled source parameter whose response is continuous
into (L^2) and pointwise smooth. -/
theorem n7_continuous_chart_first_jet {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    (R : X →ₗ[ℂ] smoothScalars n M) (S : X →L[ℂ] Lp ℂ 2 μ)
    (hS : ∀ x, (S x : M → ℂ) =ᵐ[μ] (R x : M → ℂ))
    (p : M) {y : E n} (hy : y ∈ (extChartAt J p).target) (i : Fin n) :
    Continuous (fun x => fderivWithin ℝ ((R x : M → ℂ) ∘ (extChartAt J p).symm)
      (range J) y (axis i)) := by
  have : IsFiniteMeasure μ := hμ.isFiniteMeasure
  have : μ.IsOpenPosMeasure := ⟨fun s hs hne => (hμ.pos_of_isOpen hs hne).ne'⟩
  have : SecondCountableTopology (EuclideanHalfSpace n) := by
    unfold EuclideanHalfSpace; infer_instance
  let : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace n) M
  have hv (p : M) := continuous_pointValue_of_continuousLp S (fun x => (R x : M → ℂ))
    (fun x => (R x).2.continuous) hS p
  let L := (smoothScalars n M).subtype.comp R
  let ev (q : M) : X →L[ℂ] ℂ := ⟨(LinearMap.proj q).comp L, hv q⟩
  let e := extChartAt J p
  let γ (s : ℝ) : E n := y + s • axis i
  have hyJ : y ∈ range J := extChartAt_target_subset_range p hy
  have hγ : MapsTo γ (Ici 0) (range J) := by
    intro s hs
    apply mem_range_iff.mpr
    change 0 ≤ y 0 + s * (axis i : E n) 0
    have hnorm : 0 ≤ (axis i : E n) 0 := by
      by_cases hi : i = 0 <;> simp [axis, hi, eq_comm]
    exact add_nonneg (mem_range_iff.mp hyJ) (mul_nonneg hs hnorm)
  have hγD : HasDerivWithinAt γ (axis i) (Ici 0) 0 :=
    (by simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const (axis i : E n)).const_add y :
      HasDerivAt γ (axis i) 0).hasDerivWithinAt
  have hγ₀ : γ 0 = y := by simp [γ]
  apply n7_continuous_right_derivative (fun s => ev (e.symm (γ s)))
  intro x
  let u : M → ℂ := R x
  have hRead : ContDiffOn ℝ ∞ (u ∘ e.symm) e.target :=
    ((R x).2.comp_contMDiffOn (contMDiffOn_extChartAt_symm p)).contDiffOn
  have htarget : e.target ∈ 𝓝[range J] y := by
    obtain ⟨O, hO, he⟩ : ∃ O, IsOpen O ∧ e.target = O ∩ range J :=
      ⟨(J).symm ⁻¹' (chartAt (EuclideanHalfSpace n) p).target,
        (chartAt (EuclideanHalfSpace n) p).open_target.preimage (J).continuous_symm,
        extChartAt_target J p⟩
    rw [he]
    exact inter_mem (nhdsWithin_le_nhds (hO.mem_nhds (he ▸ hy).1)) self_mem_nhdsWithin
  have hRead' : ContDiffWithinAt ℝ ∞ (u ∘ e.symm) (range J) y :=
    (hRead y hy).mono_of_mem_nhdsWithin htarget
  have huD := (hRead'.differentiableWithinAt (by simp)).hasFDerivWithinAt
  rw [← hγ₀] at huD
  have hd := huD.comp_hasDerivWithinAt 0 hγD hγ
  rw [hγ₀] at hd
  exact hd

end BoundaryContinuity

end LocalCalderon.Global

namespace LocalCalderon.Global
open Set Function Filter MeasureTheory TopologicalSpace
open LocalCalderon.G6 LocalCalderon.G7
open scoped Manifold ContDiff Topology ENNReal

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M]

local notation "J" => 𝓡∂ (m + 1)
local notation "Cc" => 𝓘(ℝ, ℂ)

theorem n7_chart_smooth_homogeneous {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form (m + 1) M} (hA : SmoothForm A) {q : M → ℂ} (hq : ContMDiff J Cc ∞ q)
    {u : M → ℂ} {Du : Form (m + 1) M} {F : M → ℂ}
    (h : WeakDirichlet g μ A q u Du F) {V : Set M} (hV : IsOpen V)
    (hF : EqOn F 0 V) {x : M} (hx : x ∈ V) :
    let e := extChartAt J x
    ∃ r > (0 : ℝ), ∃ w : E (m + 1) → ℂ,
      _root_.Metric.ball (e x) r ∩ range J ⊆ e.target ∧
      MapsTo e.symm (_root_.Metric.ball (e x) r ∩ range J) V ∧
      ContDiffOn ℝ ∞ w (_root_.Metric.ball (e x) r ∩ range J) ∧
      (u ∘ e.symm) =ᵐ[volume.restrict (_root_.Metric.ball (e x) r ∩ range J)] w := by
  let e := extChartAt J x
  let y₀ := e x
  have hxE : x ∈ e.source := mem_extChartAt_source x
  have hyE : y₀ ∈ e.target := e.map_source hxE
  have hyJ : y₀ ∈ range J := extChartAt_target_subset_range x hyE
  obtain ⟨O, hO, hT⟩ := extChartAt_target_eq_inter (m := m) (M := M) x
  have hVn : e.symm ⁻¹' V ∈ 𝓝 y₀ :=
    (continuousAt_extChartAt_symm (I := J) x).preimage_mem_nhds (by
      change V ∈ 𝓝 (e.symm y₀)
      rw [e.left_inv hxE]
      exact hV.mem_nhds hx)
  obtain ⟨δ, hδ, hδV⟩ := _root_.Metric.mem_nhds_iff.mp hVn
  let B := O ∩ _root_.Metric.ball y₀ δ
  have hB : IsOpen B := hO.inter _root_.Metric.isOpen_ball
  have hBT : B ∩ range J ⊆ e.target := fun _ h => hT.ge ⟨h.1.1, h.2⟩
  have hBV : MapsTo e.symm (B ∩ range J) V := fun y hy => hδV hy.1.2
  have hY : y₀ ∈ B ∩ range J := ⟨⟨(hT ▸ hyE).1, _root_.Metric.mem_ball_self hδ⟩, hyJ⟩
  obtain ⟨hU₀, hD₀, hb₀⟩ := h.1 x
  let U := u ∘ e.symm
  let D := fun i y => Du (e.symm y) (frame x y i)
  have hU : LocalL2 (B ∩ range J) U := fun K hK hKc => hU₀ K (hK.trans hBT) hKc
  have hD : ∀ i, WeakPartial (B ∩ range J) i U (D i) :=
    fun i => ⟨T1Div.localL2_mono (hD₀ i).1 hBT, (hD₀ i).2.mono (interior_mono hBT)⟩
  have hb : ByParts (B ∩ range J) 0 U (D 0) := by
    intro φ hφ hφc hs
    have he := hb₀ φ hφ hφc (hs.trans hBT)
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_extChartAt_target x) hBT
      (fun y hy => ?_), setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (measurableSet_extChartAt_target x) hBT (fun y hy => ?_)] at he
    · exact he
    · have hn : y ∉ tsupport φ := fun hh => hy.2 (hs ⟨hh, extChartAt_target_subset_range x hy.1⟩)
      have hzero : φ y = 0 := image_eq_zero_of_notMem_tsupport hn
      rw [hzero, zero_smul]
    · have hn : y ∉ tsupport φ := fun hh => hy.2 (hs ⟨hh, extChartAt_target_subset_range x hy.1⟩)
      have hzero : partialD 0 φ y = 0 := by unfold partialD; rw [fderiv_of_notMem_tsupport ℝ hn, zero_apply]
      rw [hzero, zero_smul]
  let Jd : E (m + 1) → ℝ := fun y => Real.sqrt (coeff g x y).det
  let gi : E (m + 1) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun y => (coeff g x y)⁻¹
  let α := fun i y => A (e.symm y) (frame x y i)
  let Q := q ∘ e.symm
  let Fc := F ∘ e.symm
  have hJd : ContDiffOn ℝ ∞ Jd (B ∩ range J) := (sqrtDet_contDiffOn g x).mono hBT
  have hgi : ∀ i j, ContDiffOn ℝ ∞ (fun y => gi y i j) (B ∩ range J) :=
    fun i j => (coeffInv_contDiffOn g x i j).mono hBT
  have hα : ∀ i, ContDiffOn ℝ ∞ (α i) (B ∩ range J) := fun i => (hA x i).mono hBT
  have hQs : ContDiffOn ℝ ∞ Q (B ∩ range J) := (contDiffOn_comp_symm hq x).mono hBT
  have hFs : ContDiffOn ℝ ∞ Fc (B ∩ range J) := contDiffOn_const.congr (fun y hy => hF (hBV hy))
  have hQU : LocalL2 (B ∩ range J) (fun y => Q y * U y) := by
    simpa [smul_eq_mul] using LocalL2.smul_continuousOn hQs.continuousOn hU
  have hFc := localL2_of_continuousOn hFs.continuousOn
  have heqC (φ : E (m + 1) → ℂ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
      (hs : tsupport φ ⊆ B ∩ range J) (hpos : ∀ y ∈ tsupport φ, 0 < y 0) :
      (∫ y in B ∩ range J, chartInt g A q u Du x φ y) =
        ∫ y in B ∩ range J, (Jd y : ℂ) * (Fc y * φ y) := by
    have he := chart_weakEq hμ h.2 x hφ hc (hs.trans hBT) hpos
    have hv (y : E (m + 1)) (hy : y ∈ e.target \ (B ∩ range J)) :
        y ∉ tsupport φ := fun hy' => hy.2 (hs hy')
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_extChartAt_target x) hBT
      (fun y hy => ?_), setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (measurableSet_extChartAt_target x) hBT (fun y hy => ?_)] at he
    · exact he
    · have hzero : φ y = 0 := image_eq_zero_of_notMem_tsupport (hv y hy)
      simp [hzero]
    · have hzero : φ y = 0 := image_eq_zero_of_notMem_tsupport (hv y hy)
      have hzero' : fderiv ℝ φ y = 0 := fderiv_of_notMem_tsupport ℝ (hv y hy)
      simp [chartInt, hzero, hzero']
  obtain ⟨-, heq⟩ := forcing_eq hB hU hD hJd hgi hα hQU hFc heqC
  have hTr : RelOpen (B ∩ range J) := ⟨B, hB, rfl⟩
  have ofR : ∀ {f : E (m + 1) → ℝ}, ContDiffOn ℝ ∞ f (B ∩ range J) →
      ContDiffOn ℝ ∞ (fun y => (f y : ℂ)) (B ∩ range J) := fun hf =>
    Complex.ofRealCLM.contDiff.comp_contDiffOn hf
  have hcco := contDiffOn_cco hJd hgi hα
  have hf : ContDiffOn ℝ ∞ (fun y => (Jd y : ℂ) * Fc y) (B ∩ range J) := (ofR hJd).mul hFs
  have hβ : ∀ j, ContDiffOn ℝ ∞ (bco Jd gi α j) (B ∩ range J) := by
    intro j
    unfold bco
    refine (hcco j).add ((ofR hJd).mul (ContDiffOn.sum fun k _ => ?_))
    exact (ofR (hgi j k)).mul (contDiffOn_const.mul (hα k))
  have hc : ContDiffOn ℝ ∞ (c0 Jd gi α Q) (B ∩ range J) := by
    unfold c0
    refine (ContDiffOn.sum fun j _ => contDiffOn_dpart hTr (hcco j) j).sub
      ((ofR hJd).mul ((ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_).add hQs))
    exact (ofR (hgi i j)).mul ((hα i).mul (hα j))
  obtain ⟨r, hr, hrB, w, hw, he⟩ := core_smooth hB hU hD hb
    (a := fun y => Jd y • Matrix.transpose (gi y))
    (fun a b => by simpa [Matrix.smul_apply, Matrix.transpose_apply] using hJd.mul (hgi b a))
    (fun y hy => ((coeff_posDef g x (hBT hy)).inv.transpose).smul
      (Real.sqrt_pos.2 (coeff_det_pos g x (hBT hy))))
    hf hβ hc (fun φ hφ hc hs => by
      have e1 := heq φ hφ hc hs
      simp only [forcing_expand] at e1
      rw [← e1]
      congr 1) hY
  have hrT : _root_.Metric.ball y₀ r ∩ range J ⊆ B ∩ range J := inter_subset_inter hrB Subset.rfl
  exact ⟨r, hr, w, hrT.trans hBT, fun _ hy => hBV (hrT hy), hw, he⟩


theorem n7_smoothOn_of_weakDirichlet_homogeneous_succ [SecondCountableTopology M]
    {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form (m + 1) M} (hA : SmoothForm A) {q : M → ℂ} (hq : ContMDiff J Cc ∞ q)
    {u : M → ℂ} {Du : Form (m + 1) M} {F : M → ℂ}
    (h : WeakDirichlet g μ A q u Du F) {V : Set M} (hV : IsOpen V)
    (hF : EqOn F 0 V) :
    ∃ w : M → ℂ, ContMDiffOn J Cc ∞ w V ∧ u =ᵐ[μ.restrict V] w := by
  classical
  choose r hr wl hsub hmap hwl hu using fun x : V =>
    n7_chart_smooth_homogeneous hμ hA hq h hV hF x.property
  have : μ.IsOpenPosMeasure := ⟨fun s hs hne => (hμ.pos_of_isOpen hs hne).ne'⟩
  let N (x : V) : Set M :=
    (extChartAt J x.val).source ∩ extChartAt J x.val ⁻¹' _root_.Metric.ball (extChartAt J x.val x.val) (r x)
  let W (x : V) (z : M) := wl x (extChartAt J x.val z)
  have hNo (x : V) : IsOpen (N x) :=
    (continuousOn_extChartAt (I := J) x.val).isOpen_inter_preimage
      (isOpen_extChartAt_source x.val) _root_.Metric.isOpen_ball
  have hxN (x : V) : x.val ∈ N x :=
    ⟨mem_extChartAt_source x.val, _root_.Metric.mem_ball_self (hr x)⟩
  have hmaps (x : V) : MapsTo (extChartAt J x.val) (N x)
      (_root_.Metric.ball (extChartAt J x.val x.val) (r x) ∩ range J) :=
    fun _ hz => ⟨hz.2, extChartAt_target_subset_range (I := J) x.val
      ((extChartAt J x.val).map_source hz.1)⟩
  have hNV (x : V) : N x ⊆ V := fun z hz => by
    simpa only [(extChartAt J x.val).left_inv hz.1] using hmap x (hmaps x hz)
  have hWs (x : V) : ContMDiffOn J Cc ∞ (W x) (N x) := by
    have hw : ContMDiffOn 𝓘(ℝ, E (m + 1)) Cc ∞ (wl x)
        (_root_.Metric.ball (extChartAt J x.val x.val) (r x) ∩ range J) :=
      contMDiffOn_iff_contDiffOn.2 (hwl x)
    exact hw.comp ((contMDiffOn_extChartAt (I := J) (x := x.val)).mono
      (fun z hz => by simpa [extChartAt_source] using hz.1)) (hmaps x)
  have huW (x : V) : u =ᵐ[μ.restrict (N x)] W x :=
    ae_chart_ball hμ x.val (hsub x) (P := fun z => u z = W x z) (by
      filter_upwards [hu x, ae_restrict_mem (measurableSet_ball.inter
        (ModelWithCorners.isClosed_range J).measurableSet)] with y hy hyS
      simpa only [Function.comp_apply, W, (extChartAt J x.val).right_inv (hsub x hyS)] using hy)
  have hagree (a b : V) : EqOn (W a) (W b) (N a ∩ N b) :=
    Measure.eqOn_open_of_ae_eq (μ := μ)
      (EventuallyEq.trans (EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset (p := fun z => u z = W a z) inter_subset_left (huW a)))
        (ae_restrict_of_ae_restrict_of_subset (p := fun z => u z = W b z) inter_subset_right (huW b)))
      ((hNo a).inter (hNo b)) ((hWs a).continuousOn.mono inter_subset_left)
      ((hWs b).continuousOn.mono inter_subset_right)
  let w (z : M) : ℂ := if hz : z ∈ V then W ⟨z, hz⟩ z else 0
  have hwW (x : V) : EqOn w (W x) (N x) := fun z hz => by
    change (if hz : z ∈ V then W ⟨z, hz⟩ z else 0) = W x z
    rw [dite_eq_left (hNV x hz)]
    exact hagree ⟨z, hNV x hz⟩ x ⟨hxN ⟨z, hNV x hz⟩, hz⟩
  have huw (x : V) : u =ᵐ[μ.restrict (N x)] w :=
    (huW x).trans ((ae_restrict_mem (hNo x).measurableSet).mono fun z hz => (hwW x hz).symm)
  refine ⟨w, fun z hz => ?_, ?_⟩
  · exact ((hWs ⟨z, hz⟩).congr (hwW ⟨z, hz⟩)).contMDiffAt
      ((hNo ⟨z, hz⟩).mem_nhds (hxN ⟨z, hz⟩)) |>.contMDiffWithinAt
  · have hcover : (⋃ x, N x) = V :=
      subset_antisymm (iUnion_subset hNV) (fun z hz => mem_iUnion.2 ⟨⟨z,hz⟩, hxN ⟨z,hz⟩⟩)
    obtain ⟨t, ht, ht'⟩ := isOpen_iUnion_countable N hNo
    rw [← hcover, ← ht']
    exact (ae_restrict_biUnion_iff N ht (fun z => u z = w z)).2 fun a _ => huw a

section LocalPointEvaluation

open scoped InnerProductSpace

variable {X Y : Type*} [AddCommGroup X] [Module ℂ X] [UniformSpace X]
    [IsUniformAddGroup X] [ContinuousSMul ℂ X] [BarrelledSpace ℂ X]
    [TopologicalSpace Y] [FirstCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {ν : Measure Y} [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]

private def meanCLM (V : Set Y) (hV : MeasurableSet V) : Lp ℂ 2 ν →L[ℂ] ℂ :=
  ((ν.real V : ℂ)⁻¹) •
    innerSL ℂ ((memLp_const (1 : ℂ)).indicator hV.nullMeasurableSet |>.toLp _)

private theorem n7Mean_apply (V : Set Y) (hV : MeasurableSet V) (g : Lp ℂ 2 ν)
    {f : Y → ℂ} (hf : (g : Y → ℂ) =ᵐ[ν.restrict V] f) :
    meanCLM V hV g = (ν.real V : ℂ)⁻¹ * ∫ y in V, f y ∂ν := by
  change (ν.real V : ℂ)⁻¹ * _ = _
  congr 1
  change ⟪_, g⟫_ℂ = _
  rw [L2.inner_def, ← integral_indicator hV]
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' hV).1 hf,
    ((memLp_const (p := 2) (μ := ν) (1 : ℂ)).indicator hV.nullMeasurableSet).coeFn_toLp]
      with y hy hI
  rw [hI]
  by_cases h : y ∈ V <;> simp [h, RCLike.inner_apply, hy]

theorem n7_continuous_pointValue_of_continuousLpOn (S : X →L[ℂ] Lp ℂ 2 ν)
    {U : Set Y} (hU : IsOpen U)
    (f : X → Y → ℂ) (hf : ∀ x, ContinuousOn (f x) U)
    (hae : ∀ x, (S x : Y → ℂ) =ᵐ[ν.restrict U] f x)
    {p : Y} (hpU : p ∈ U) : Continuous (fun x => f x p) := by
  obtain ⟨B, hB⟩ := (𝓝 p).exists_antitone_basis
  choose V hVV hV hp using fun j => mem_nhds_iff.mp
    (inter_mem (hB.mem j) (hU.mem_nhds hpU))
  have hVB (j : ℕ) : V j ⊆ B j := (hVV j).trans inter_subset_left
  have hVU (j : ℕ) : V j ⊆ U := (hVV j).trans inter_subset_right
  let Λ (j : ℕ) := (meanCLM (V j) (hV j).measurableSet).comp S
  have hΛ : Tendsto (fun j x => Λ j x) atTop (𝓝 (fun x => f x p)) := by
    rw [tendsto_pi_nhds]
    intro x
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    have hlocal : {y | dist (f x y) (f x p) < ε / 2} ∈ 𝓝 p :=
      ((hf x).continuousAt (hU.mem_nhds hpU)).preimage_mem_nhds
        (_root_.Metric.ball_mem_nhds _ (by positivity : 0 < ε / 2))
    obtain ⟨N, _, hN⟩ := hB.toHasBasis.mem_iff.mp hlocal
    refine ⟨N, fun j hj => ?_⟩
    have hpos : 0 < ν.real (V j) :=
      ENNReal.toReal_pos ((hV j).measure_pos ν ⟨p, hp j⟩).ne' (measure_ne_top _ _)
    have hnorm : ‖∫ y in V j, (f x y - f x p) ∂ν‖ ≤ (ε / 2) * ν.real (V j) :=
      norm_setIntegral_le_of_norm_le_const (measure_ne_top _ _).lt_top
        (fun y hy => by
          have h := hN (hB.antitone hj (hVB j hy))
          change dist (f x y) (f x p) < ε / 2 at h
          rw [dist_eq_norm] at h
          exact h.le)
    have hInt : IntegrableOn (f x) (V j) ν :=
      ((Lp.memLp (S x)).integrable (by norm_num)).integrableOn.congr
        (ae_restrict_of_ae_restrict_of_subset (hVU j) (hae x))
    have hEq : (ν.real (V j) : ℂ)⁻¹ * (∫ y in V j, (f x y - f x p) ∂ν) = Λ j x - f x p := by
      change _ = meanCLM (V j) (hV j).measurableSet (S x) - _
      rw [n7Mean_apply _ _ _ (ae_restrict_of_ae_restrict_of_subset (hVU j) (hae x)),
        integral_sub hInt (integrable_const _),
        integral_const]
      simp only [Measure.real_def, Measure.restrict_apply MeasurableSet.univ, univ_inter]
      change _ * (_ - ((ν (V j)).toReal : ℂ) * f x p) = _
      have hcast : ((ν (V j)).toReal : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hpos.ne'
      field_simp
    rw [dist_eq_norm, ← hEq, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    calc
      _ ≤ (ν.real (V j))⁻¹ * ((ε / 2) * ν.real (V j)) :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  exact (continuousLinearMapOfTendsto Λ hΛ).continuous

end LocalPointEvaluation


section SeparatedResponses

variable {n : ℕ} [NeZero n] {P : Type*} [TopologicalSpace P]
  [ChartedSpace (EuclideanHalfSpace n) P] [IsManifold (𝓡∂ n) ∞ P] [T2Space P]
  [MeasurableSpace P] [BorelSpace P] [CompactSpace P]

/-- The Banach subspace of sources vanishing almost everywhere on the observation patch. -/
def n7VanishingLp (μ : Measure P) (V : Set P) : Submodule ℂ (Lp ℂ 2 μ) :=
  (LpToLpRestrictCLM P ℂ ℂ μ 2 V).toLinearMap.ker

instance (μ : Measure P) (V : Set P) : CompleteSpace (n7VanishingLp μ V) :=
  letI : IsClosed (n7VanishingLp μ V : Set (Lp ℂ 2 μ)) :=
    (LpToLpRestrictCLM P ℂ ℂ μ 2 V).isClosed_ker
  IsClosed.completeSpace_coe

theorem n7_vanishingLp_ae {μ : Measure P} {V : Set P} (f : n7VanishingLp μ V) :
    (f.val : P → ℂ) =ᵐ[μ.restrict V] 0 := by
  have hzero : LpToLpRestrictCLM P ℂ ℂ μ 2 V f.val = 0 := f.property
  have h := LpToLpRestrictCLM_coeFn ℂ V f.val
  rw [hzero] at h
  exact h.symm.trans (Lp.coeFn_zero _ _ _)

theorem n7_local_weak_responses [ConnectedSpace P] {g : Metric n P} {μ : Measure P} (hμ : MetricVolume g μ)
    {A : Form n P} (hA : SmoothForm A) {q : P → ℂ} (hq : ContMDiff (𝓡∂ n) Cc ∞ q)
    (hinj : DirichletInjective g μ A q) {V : Set P} (hV : IsOpen V) :
    ∃ (R : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (w : n7VanishingLp μ V →ₗ[ℂ] (P → ℂ)),
      (∀ (F : P → ℂ) (hF : MemLp F 2 μ) u Du, WeakDirichlet g μ A q u Du F →
        (R (hF.toLp F) : P → ℂ) =ᵐ[μ] u) ∧
      (∀ f, ContMDiffOn (𝓡∂ n) Cc ∞ (w f) V) ∧
      (∀ f, (R f.val : P → ℂ) =ᵐ[μ.restrict V] w f) ∧
      (∀ p ∈ V, Continuous fun f => w f p) := by
  classical
  have : IsFiniteMeasure μ := hμ.isFiniteMeasure
  have : μ.IsOpenPosMeasure := ⟨fun s hs hne => (hμ.pos_of_isOpen hs hne).ne'⟩
  have : SecondCountableTopology (EuclideanHalfSpace n) := by
    unfold EuclideanHalfSpace
    infer_instance
  letI : SecondCountableTopology P :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace n) P
  have hqLp : MemLp q ⊤ μ :=
    hq.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨_, hsolv, _⟩ := dirichlet_solvable n P hμ hA hqLp hinj
  obtain ⟨R, hR⟩ := G11.exists_dirichletInverse hμ hA hqLp hinj
  have hlocal (f : n7VanishingLp μ V) : ∃ u : P → ℂ,
      ContMDiffOn (𝓡∂ n) Cc ∞ u V ∧ (R f.val : P → ℂ) =ᵐ[μ.restrict V] u := by
    obtain ⟨u, Du, hu⟩ := hsolv f.val (Lp.memLp f.val)
    let F := Vᶜ.indicator (f.val : P → ℂ)
    have hF : EqOn F 0 V := fun p hp => indicator_of_notMem (by simpa using hp) _
    have hFae : (f.val : P → ℂ) =ᵐ[μ] F := by
      filter_upwards [(ae_restrict_iff' hV.measurableSet).1 (n7_vanishingLp_ae f)] with p hp
      by_cases h : p ∈ V
      · rw [hF h, hp h]
      · exact (indicator_of_mem (mem_compl h) _).symm
    have huF : WeakDirichlet g μ A q u Du F :=
      ⟨hu.1, fun φ hφ hφb =>
        (hu.2 φ hφ hφb).trans (integral_congr_ae (hFae.mono fun p hp => congrArg (fun t => t * φ p) hp))⟩
    have hreg : ∃ w : P → ℂ, ContMDiffOn (𝓡∂ n) Cc ∞ w V ∧ u =ᵐ[μ.restrict V] w := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 :=
        ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne n)).symm⟩
      exact n7_smoothOn_of_weakDirichlet_homogeneous_succ hμ hA hq huF hV hF
    obtain ⟨w, hw, he⟩ := hreg
    have hresponse := hR f.val (Lp.memLp f.val) u Du hu
    rw [Lp.toLp_coeFn] at hresponse
    exact ⟨w, hw, EventuallyEq.trans (ae_restrict_of_ae hresponse) he⟩
  choose w hw hwae using hlocal
  let w₀ (f : n7VanishingLp μ V) := V.indicator (w f)
  have hw₀ (f : n7VanishingLp μ V) : ContMDiffOn (𝓡∂ n) Cc ∞ (w₀ f) V :=
    (hw f).congr fun p hp => indicator_of_mem hp _
  have hw₀ae (f : n7VanishingLp μ V) : (R f.val : P → ℂ) =ᵐ[μ.restrict V] w₀ f :=
    (hwae f).trans ((ae_restrict_mem hV.measurableSet).mono fun p hp =>
      (indicator_of_mem hp _).symm)
  let W : n7VanishingLp μ V →ₗ[ℂ] (P → ℂ) :=
    { toFun := w₀
      map_add' := fun f h => by
        have hAE : w₀ (f + h) =ᵐ[μ.restrict V] w₀ f + w₀ h := by
          have hRadd : R (f + h).val = R f.val + R h.val := R.map_add _ _
          filter_upwards [hw₀ae (f + h), hw₀ae f, hw₀ae h,
            ae_restrict_of_ae (Lp.coeFn_add (R f.val) (R h.val))] with p h1 h2 h3 ha
          exact h1.symm.trans (congrFun (congrArg (fun v : Lp ℂ 2 μ => (v : P → ℂ)) hRadd) p) |>.trans (ha.trans (congrArg₂ (· + ·) h2 h3))
        have hEq := Measure.eqOn_open_of_ae_eq hAE hV (hw₀ (f + h)).continuousOn
          ((hw₀ f).continuousOn.add (hw₀ h).continuousOn)
        funext p
        by_cases hp : p ∈ V
        · exact hEq hp
        · simp [w₀, hp]
      map_smul' := fun c f => by
        have hAE : w₀ (c • f) =ᵐ[μ.restrict V] c • w₀ f := by
          have hRsmul : R (c • f).val = c • R f.val := R.map_smul c _
          filter_upwards [hw₀ae (c • f), hw₀ae f,
            ae_restrict_of_ae (Lp.coeFn_smul c (R f.val))] with p h1 h2 ha
          simpa only [hRsmul, ha, Pi.smul_apply, h2] using h1.symm
        have hEq := Measure.eqOn_open_of_ae_eq hAE hV (hw₀ (c • f)).continuousOn
          ((hw₀ f).continuousOn.const_smul c)
        funext p
        by_cases hp : p ∈ V
        · exact hEq hp
        · simp [w₀, hp] }
  exact ⟨R, W, hR, hw₀, hw₀ae, fun p hp => n7_continuous_pointValue_of_continuousLpOn
    (R.domRestrict (n7VanishingLp μ V)) hV W (fun f => (hw₀ f).continuousOn) hw₀ae hp⟩

end SeparatedResponses

end LocalCalderon.Global

namespace LocalCalderon.Global
open Set Filter Function
open scoped Manifold ContDiff Topology

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [UniformSpace X]
    [IsUniformAddGroup X] [ContinuousSMul ℂ X] [BarrelledSpace ℂ X]

variable {n : ℕ} [NeZero n]
local notation "J" => 𝓡∂ n

/-- Derivative evaluations on a relatively open half-space patch are continuous linear
whenever its point evaluations are continuous linear and each response is smooth. -/
theorem n7_partial_clm_on_halfSpace (u : X → E n → ℂ) {O : Set (E n)} (hO : IsOpen O)
    (hu : ∀ x, ContDiffOn ℝ ∞ (u x) (range J ∩ O))
    (hEv : ∀ y ∈ range J ∩ O, ∃ L : X →L[ℂ] ℂ, ∀ x, L x = u x y)
    {y : E n} (hy : y ∈ range J ∩ O) (i : Fin n) :
    ∃ L : X →L[ℂ] ℂ, ∀ x, L x = fderivWithin ℝ (u x) (range J ∩ O) y (axis i) := by
  classical
  let B := range J ∩ O
  let γ (s : ℝ) : E n := y + s • axis i
  have hγ (s : ℝ) (hs : 0 ≤ s) : γ s ∈ range J := by
    apply mem_range_iff.mpr
    change 0 ≤ y 0 + s * (axis i : E n) 0
    have hnorm : 0 ≤ (axis i : E n) 0 := by
      by_cases hi : i = 0 <;> simp [axis, hi, eq_comm]
    exact add_nonneg (mem_range_iff.mp hy.1) (mul_nonneg hs hnorm)
  have hγ₀ : γ 0 = y := by simp [γ]
  have hγD : HasDerivAt γ (axis i) 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const (axis i : E n)).const_add y
  let F (s : ℝ) : X →L[ℂ] ℂ := if hs : γ s ∈ B then (hEv (γ s) hs).choose else 0
  have hF {s : ℝ} (hs : γ s ∈ B) (x : X) : F s x = u x (γ s) := by
    change (if hs : γ s ∈ B then (hEv (γ s) hs).choose else 0) x = _
    rw [dite_eq_left hs]
    exact (hEv (γ s) hs).choose_spec x
  have hγB : ∀ᶠ s in 𝓝[Ici 0] (0 : ℝ), γ s ∈ B := by
    have hO' : ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ O :=
      hγD.continuousAt.preimage_mem_nhds (hO.mem_nhds (hγ₀ ▸ hy.2))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hO'] with s hs hO
    exact ⟨hγ s hs, hO⟩
  apply n7_right_derivative_clm F
  intro x
  have hIB : B ∈ 𝓝[range J] y :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hO.mem_nhds hy.2))
  have hD := ((hu x y hy).mono_of_mem_nhdsWithin hIB).differentiableWithinAt (by simp)
  have hDf : fderivWithin ℝ (u x) (range J) y = fderivWithin ℝ (u x) B y :=
    (hD.hasFDerivWithinAt.mono (inter_subset_left : B ⊆ range J)).fderivWithin
      (((J).uniqueDiffOn.inter hO) y hy) |>.symm
  have hD' := hD.hasFDerivWithinAt
  rw [← hγ₀] at hD'
  have hcomp := hD'.comp_hasDerivWithinAt 0 (hγD.hasDerivWithinAt (s := Ici 0)) (fun s hs => hγ s hs)
  rw [hγ₀, hDf] at hcomp
  exact hcomp.congr_of_eventuallyEq (hγB.mono fun s hs => hF hs x) (hF (hγ₀.symm ▸ hy) x)

theorem n7_second_partial_clm_on_halfSpace (u : X → E n → ℂ) {O : Set (E n)} (hO : IsOpen O)
    (hu : ∀ x, ContDiffOn ℝ ∞ (u x) (range J ∩ O))
    (hEv : ∀ y ∈ range J ∩ O, ∃ L : X →L[ℂ] ℂ, ∀ x, L x = u x y)
    {y : E n} (hy : y ∈ range J ∩ O) (i j : Fin n) :
    ∃ L : X →L[ℂ] ℂ, ∀ x, L x =
      fderivWithin ℝ (fun z => fderivWithin ℝ (u x) (range J ∩ O) z (axis i))
        (range J ∩ O) y (axis j) := by
  apply n7_partial_clm_on_halfSpace _ hO _ _ hy j
  · intro x
    exact ((hu x).fderivWithin ((J).uniqueDiffOn.inter hO) (by simp)).clm_apply contDiffOn_const
  · intro z hz
    exact n7_partial_clm_on_halfSpace u hO hu hEv hz i

end LocalCalderon.Global

namespace LocalCalderon.Global
open Set Function Filter MeasureTheory TopologicalSpace Distribution
open scoped ContDiff Manifold Topology Distributions ENNReal

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]

local notation "J" => 𝓡∂ n
local notation "Cc" => 𝓘(ℝ, ℂ)

theorem n7_response_patch_operator {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : ContMDiff J Cc ∞ q)
    (hinj : DirichletInjective g μ A q)
    (R : smoothScalars n M →ₗ[ℂ] smoothScalars n M)
    (hR : ∀ F, WeakDirichlet g μ A q (R F : M → ℂ) (dform (n := n) (R F : M → ℂ)) F)
    (c : CoordPatch n M) {Ω : Opens (E n)} (hΩ : (Ω : Set (E n)) ⊆ (c.U : Set (E n)))
    (φ χ : 𝓓(Ω, ℂ)) (hχ : (χ : E n → ℂ) = (patchOp c g A q).app φ) :
    R (pushPatchTest c hΩ (volumeTestCLM g c hΩ χ)) = pushPatchTest c hΩ φ := by
  have : IsFiniteMeasure μ := hμ.isFiniteMeasure
  have : μ.IsOpenPosMeasure := ⟨fun s hs hne => (hμ.pos_of_isOpen hs hne).ne'⟩
  have hqLp : MemLp q ⊤ μ :=
    hq.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨-, hsolv, -⟩ := dirichlet_solvable n M hμ hA hqLp hinj
  have lin := (G11.sol_main hμ hA hqLp hinj hsolv).2
  obtain ⟨hF, D, hW⟩ :=
    G11.greenConverse hμ hA hqLp c φ (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ))
      (Thm21.GK.h2Loc_smooth c.U φ.contDiff φ.hasCompactSupport)
      φ.hasCompactSupport (φ.tsupport_subset.trans hΩ)
  have hjet : (patchOp c g A q).jet φ ((tsupport φ).indicator (fderiv ℝ φ))
      ((tsupport φ).indicator (fderiv ℝ (fderiv ℝ φ))) = χ := by
    rw [hχ]
    have hD : (tsupport φ).indicator (fderiv ℝ (φ : E n → ℂ)) = fderiv ℝ (φ : E n → ℂ) :=
      indicator_eq_self.2 ((subset_tsupport _).trans (tsupport_fderiv_subset ℝ (f := (φ : E n → ℂ))))
    have hD2 : (tsupport φ).indicator (fderiv ℝ (fderiv ℝ (φ : E n → ℂ))) =
        fderiv ℝ (fderiv ℝ (φ : E n → ℂ)) :=
      indicator_eq_self.2 ((subset_tsupport _).trans ((tsupport_fderiv_subset ℝ (f := fderiv ℝ (φ : E n → ℂ))).trans
        (tsupport_fderiv_subset ℝ (f := (φ : E n → ℂ)))))
    rw [hD, hD2]
    rfl
  rw [hjet] at hF hW
  let F := pushPatchTest c hΩ (volumeTestCLM g c hΩ χ)
  let v := pushPatchTest c hΩ φ
  have hsrc : (F : M → ℂ) = G11.Fsrc g c χ := by
    funext x
    change G11.patchExt c (volumeTestCLM g c hΩ χ) x = _
    unfold G11.patchExt G11.Fsrc
    by_cases hx : x ∈ c.φ '' (c.U : Set (E n))
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      unfold volumeTestCLM
      rw [TestFunction.smulLeftCLMOfContDiffOn_apply, Complex.real_smul, Pi.inv_apply, Complex.ofReal_inv, div_eq_mul_inv]
      ring
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
  have hw' : WeakDirichlet g μ A q (v : M → ℂ) D F := hsrc.symm ▸ hW
  have hFLp : MemLp (F : M → ℂ) 2 μ := hsrc.symm ▸ hF
  have he : (R F : M → ℂ) =ᵐ[μ] (v : M → ℂ) := by
    have he := lin F F F hFLp hFLp hFLp 1 0
      (Eventually.of_forall (fun x => by simp)) _ _ _ _ _ _ hw' hw' (hR F)
    simpa using he
  have hv : (R F : M → ℂ) = (v : M → ℂ) :=
    ((show ContMDiff J Cc ∞ (R F : M → ℂ) from (R F).2).continuous.ae_eq_iff_eq μ
      (show ContMDiff J Cc ∞ (v : M → ℂ) from v.2).continuous).1 he
  exact Subtype.ext hv


theorem n7_localZeroSet_contains_patch
    {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : ContMDiff J Cc ∞ q)
    (hinj : DirichletInjective g μ A q)
    (R : smoothScalars n M →ₗ[ℂ] smoothScalars n M)
    (hR : ∀ F, WeakDirichlet g μ A q (R F : M → ℂ) (dform (n := n) (R F : M → ℂ)) F)
    (T : smoothScalars n M →ₗ[ℂ] ℂ) (c : CoordPatch n M)
    (hT : ∀ F : supportedSmoothScalars n M (c.φ '' (c.U : Set (E n))), T F = 0)
    (w : M → ℂ) (hw : MemLp w 2 μ)
    (hrep : ∀ F : supportedSmoothScalars n M (c.φ '' (c.U : Set (E n))),
      T (R F) = ∫ y, w y * (F.val : M → ℂ) y ∂μ)
    (hconn : IsConnected (c.U : Set (E n)))
    (hmeet : ((c.φ '' (c.U : Set (E n))) ∩ localJetZeroSet (T.comp R)).Nonempty) :
    (c.φ '' (c.U : Set (E n))) ⊆ localJetZeroSet (T.comp R) := by
  let U := c.φ '' (c.U : Set (E n))
  let Λ := T.comp R
  have : IsFiniteMeasure μ := hμ.isFiniteMeasure
  have hqLp : MemLp q ⊤ μ :=
    hq.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let u := w ∘ c.φ
  have hwloc : L2Loc (c.U : Set (E n)) u := by
    intro K hK hKc
    change MemLp (fun y => w (c.φ y)) 2 (volume.restrict K)
    obtain ⟨b, hb, hcomp⟩ := G11.comp_bound hμ c hKc hK
    rw [memLp_iff, inhmgELpNorm_eq_eLpNorm (by norm_num : (1 : ℝ≥0∞) ≤ 2)]
    exact (hcomp w hw.aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hw.eLpNorm_lt_top)
  have hChart (φ : 𝓓(c.U, ℂ)) :
      Λ (pushPatchTest c Subset.rfl (volumeTestCLM g c Subset.rfl φ)) = ∫ y, u y * φ y := by
    let F : supportedSmoothScalars n M U :=
      ⟨pushPatchTest c Subset.rfl (volumeTestCLM g c Subset.rfl φ),
        (tsupport_pushPatchTest_volumeTest_subset g c Subset.rfl φ).trans
          (image_mono φ.tsupport_subset)⟩
    calc
      _ = ∫ y, w y * (F.val : M → ℂ) y ∂μ := hrep F
      _ = ∫ y in (c.U : Set (E n)), u y * φ y := by
        change (∫ y, w y * (pushPatchTest c Subset.rfl (volumeTestCLM g c Subset.rfl φ) : M → ℂ) y ∂μ) = _
        rw [pushPatchTest_volumeTest, G11.integral_Fsrc hμ]
        rfl
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hy (φ.tsupport_subset h)), mul_zero]
  have hA' : SmoothForm (-A) := fun p i => (hA p i).neg
  have hAdm := G11.patchOp_admissible hμ c hA hqLp
  have hAdj : ∀ φ : E n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (c.U : Set (E n)) → ∫ y, u y * (patchOp c g (-A) q).appT φ y = 0 := by
    intro φ hφ hc hsφ
    let test : 𝓓(c.U, ℂ) := ⟨φ, hφ, hc, hsφ⟩
    let opTest := chartAppTest (patchOp c g A q) hAdm.1 hAdm.2.1 (patchOp_contDiffOn_c c g hA hq) test
    have h := n7_response_patch_operator hμ hA hq hinj R hR c Subset.rfl test opTest rfl
    have ht : Λ (pushPatchTest c Subset.rfl (volumeTestCLM g c Subset.rfl opTest)) = 0 := by
      change T (R _) = 0
      rw [h]
      exact hT ⟨pushPatchTest c Subset.rfl test,
        (tsupport_patchExt_subset c hc hsφ).trans (image_mono hsφ)⟩
    rw [hChart opTest] at ht
    convert ht using 1
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ (c.U : Set (E n))
    · change u y * (patchOp c g (-A) q).appT φ y = u y * (patchOp c g A q).app φ y
      simpa only [neg_neg] using congrArg (u y * ·) (G11.patch_appT_eq c hA' q hφ hy)
    · rw [Thm21.appT_eq_zero_of_not_mem_tsupport _ (fun h => hy (hsφ h)),
        image_eq_zero_of_notMem_tsupport (fun h => hy (opTest.tsupport_subset h))]
  obtain ⟨x, ⟨y, hy, rfl⟩, hx⟩ := hmeet
  obtain ⟨V, hV, hyV, hzero⟩ := hx
  let W := (c.U : Set (E n)) ∩ c.φ ⁻¹' V
  have hW : IsOpen W := c.smooth.continuousOn.isOpen_inter_preimage c.U.isOpen hV
  have hw0 : u =ᵐ[volume.restrict W] 0 := by
    apply (ae_restrict_iff' hW.measurableSet).mpr
    apply hW.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    · apply (locallyIntegrableOn_iff hW.isLocallyClosed).2
      intro K hK hKc
      have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hKc.measure_lt_top.ne
      exact (hwloc K (hK.trans inter_subset_left) hKc).integrable (by norm_num)
    · intro χ hχ hχc hχW
      have htest := Thm21.Cross.testFn_ofReal hχ hχc (hχW.trans inter_subset_left)
      let φ : 𝓓(c.U, ℂ) := ⟨fun y => (χ y : ℂ), htest.1, htest.2.1, htest.2.2⟩
      have hφ := hChart φ
      have ht : tsupport (φ : E n → ℂ) ⊆ tsupport χ := by
        apply closure_mono
        intro t ht hzt
        exact ht (by change ((χ t : ℝ) : ℂ) = 0; simp [show χ t = 0 from hzt])
      let F : supportedSmoothScalars n M V :=
        ⟨_, (tsupport_pushPatchTest_volumeTest_subset g c Subset.rfl φ).trans
          (fun z ⟨y, hy, hz⟩ => hz ▸ (hχW (ht hy)).2)⟩
      have he : Λ F = 0 := hzero F
      change Λ (pushPatchTest c Subset.rfl (volumeTestCLM g c Subset.rfl φ)) = 0 at he
      rw [hφ] at he
      change (∫ y, u y * (χ y : ℂ)) = 0 at he
      simpa only [Complex.real_smul, mul_comm] using he
  have hzeroU := GP.ucp_op c.U hconn (patchOp c g (-A) q) (G11.patchOp_admissible hμ c hA' hqLp)
    u hwloc hAdj W hW ⟨y, hy, hyV⟩ inter_subset_left hw0
  have hwU : w =ᵐ[μ.restrict U] 0 := (ae_patch n M hμ c (fun x => w x = 0)).2 hzeroU
  intro x hx
  refine ⟨U, c.isOpen_image, hx, fun f => ?_⟩
  change T (R f) = 0
  rw [hrep f]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun y hy => by rw [image_eq_zero_of_notMem_tsupport (fun h => hy (f.2 h)), mul_zero])]
  exact integral_eq_zero_of_ae (hwU.mono fun y hy => by simp [hy])


theorem n7_punctured_interior_subset_localZeroSet
    (hn : 2 ≤ n) {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : ContMDiff J Cc ∞ q)
    (hinj : DirichletInjective g μ A q)
    (R : smoothScalars n M →ₗ[ℂ] smoothScalars n M)
    (hR : ∀ F, WeakDirichlet g μ A q (R F : M → ℂ) (dform (n := n) (R F : M → ℂ)) F)
    (s : Finset M) (T : smoothScalars n M →ₗ[ℂ] ℂ)
    (hOff : ∀ {U : Set M}, Disjoint (s : Set M) (closure U) →
      ∀ F : supportedSmoothScalars n M U, T F = 0)
    (hRep : ∀ {U : Set M}, Disjoint (s : Set M) (closure U) →
      ∃ w : M → ℂ, MemLp w 2 μ ∧
      ∀ F : supportedSmoothScalars n M U, T (R F) = ∫ y, w y * (F.val : M → ℂ) y ∂μ)
    {E₀ : Set M} (hE₀ : IsOpen E₀) (hne : E₀.Nonempty) (hEi : E₀ ⊆ (J).interior M)
    (hT : ∀ f : supportedSmoothScalars n M E₀, T (R f) = 0) :
    ((J).interior M \ (s : Set M)) ⊆ localJetZeroSet (T.comp R) := by
  let Z := localJetZeroSet (T.comp R)
  have hZo : IsOpen Z := isOpen_localJetZeroSet _
  have hEZ : E₀ ⊆ Z := fun x hx => ⟨E₀, hE₀, hx, hT⟩
  have hneZ : (((J).interior M \ (s : Set M)) ∩ Z).Nonempty := by
    obtain ⟨x, hx, hxs⟩ := open_interior_sdiff_finset_nonempty hn s hE₀ hne hEi
    exact ⟨x, ⟨hEi hx, hxs⟩, hEZ hx⟩
  apply (isPreconnected_interior_sdiff_finset hn s).subset_of_closure_inter_subset hZo hneZ
  rintro x ⟨hxZ, hxi, hxs⟩
  have ho := s.finite_toSet.isClosed.isOpen_compl
  obtain ⟨W, hW, hxW, hWcl⟩ := isCompact_singleton.exists_isOpen_closure_subset
    (show (s : Set M)ᶜ ∈ 𝓝ˢ ({x} : Set M) by rw [nhdsSet_singleton]; exact ho.mem_nhds hxs)
  obtain ⟨c, hcx, hconn, hcW⟩ := GP.exists_patch hxi hW (hxW rfl)
  have hpC : x ∈ c.φ '' (c.U : Set (E n)) := ⟨0, c.zero_mem, hcx⟩
  have hsep : Disjoint (s : Set M) (closure (c.φ '' (c.U : Set (E n)))) :=
    Set.disjoint_left.2 fun y hy hc => (hWcl (closure_mono hcW hc)) hy
  have hmeet : ((c.φ '' (c.U : Set (E n))) ∩ Z).Nonempty :=
    mem_closure_iff.mp hxZ _ c.isOpen_image hpC
  obtain ⟨w, hw, hrep⟩ := hRep hsep
  exact n7_localZeroSet_contains_patch hμ hA hq hinj R hR T c (hOff hsep) w hw hrep hconn hmeet hpC



theorem n7_functional_zero_on_singleton_patch
    {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : ContMDiff J Cc ∞ q)
    (hinj : DirichletInjective g μ A q)
    (R : smoothScalars n M →ₗ[ℂ] smoothScalars n M)
    (hR : ∀ F, WeakDirichlet g μ A q (R F : M → ℂ) (dform (n := n) (R F : M → ℂ)) F)
    (s : Finset M) (T : smoothScalars n M →ₗ[ℂ] ℂ)
    (hZ : ((J).interior M \ (s : Set M)) ⊆ localJetZeroSet (T.comp R))
    (c : CoordPatch n M) (hc : (c.φ '' (c.U : Set (E n))) ∩ (s : Set M) ⊆ {c.φ 0})
    (hC : Continuous fun φ : 𝓓(c.U, ℂ) => T (R (pushPatchTest c Subset.rfl φ)))
    (hFirst : ∀ φ : 𝓓(c.U, ℂ), φ 0 = 0 → fderiv ℝ (φ : E n → ℂ) 0 = 0 →
      T (pushPatchTest c Subset.rfl φ) = 0) :
    (∀ φ : 𝓓(c.U, ℂ), T (R (pushPatchTest c Subset.rfl (volumeTestCLM g c Subset.rfl φ))) = 0) ∧
    (∀ φ : 𝓓(c.U, ℂ), T (pushPatchTest c Subset.rfl φ) = 0) := by
  let L : 𝓓(c.U, ℂ) →L[ℂ] ℂ := ⟨T.comp (R.comp (pushPatchTest c Subset.rfl)), hC⟩
  let W : 𝓓(c.U, ℂ) →L[ℝ] ℂ := (L.restrictScalars ℝ).comp (volumeTestCLM g c Subset.rfl)
  let D : 𝓓'(c.U, ℂ) := W.comp (TestFunction.postcompCLM Complex.ofRealCLM)
  have hPair (φ : 𝓓(c.U, ℂ)) : D.complexPairing φ = W φ := by
    rw [Distribution.complexPairing_apply]
    let a := TestFunction.postcompCLM Complex.ofRealCLM (TestFunction.postcompCLM Complex.reCLM φ)
    let b := TestFunction.postcompCLM Complex.ofRealCLM (TestFunction.postcompCLM Complex.imCLM φ)
    change L (volumeTestCLM g c Subset.rfl a) + Complex.I * L (volumeTestCLM g c Subset.rfl b) = _
    let C := volumeTestCLM g c (show (c.U : Set (E n)) ⊆ c.U from Subset.rfl)
    have he : C a + Complex.I • C b = C φ := by
      apply DFunLike.ext
      intro y
      change C a y + Complex.I * C b y = C φ y
      simp only [C, volumeTestCLM,
        TestFunction.smulLeftCLMOfContDiffOn_apply, Complex.real_smul, a, b,
        TestFunction.postcompCLM_apply, Function.comp_apply, Complex.ofRealCLM_apply,
        Complex.reCLM_apply, Complex.imCLM_apply]
      conv_rhs => rw [← Complex.re_add_im (φ y)]
      ring
    change L (C a) + Complex.I * L (C b) = L (C φ)
    rw [← smul_eq_mul, ← map_smul L, ← map_add L, he]
  have hSuppRel : Distribution.dsupport D ∩ (c.U : Set (E n)) ⊆ {0} := by
    rintro y ⟨hy, hyU⟩
    by_contra hy0
    have hyp : c.φ y ∈ (J).interior M \ (s : Set M) := by
      refine ⟨c.image_interior ⟨y, hyU, rfl⟩, ?_⟩
      intro hys
      have heq : c.φ y = c.φ 0 := hc ⟨⟨y, hyU, rfl⟩, hys⟩
      exact hy0 ((c.left_inv _ hyU).symm.trans ((congrArg c.ψ heq).trans (c.left_inv _ c.zero_mem)))
    obtain ⟨V, hV, hyV, hzero⟩ := hZ hyp
    let O := (c.U : Set (E n)) ∩ c.φ ⁻¹' V
    have hO : IsOpen O := c.smooth.continuousOn.isOpen_inter_preimage c.U.isOpen hV
    apply (Distribution.notMem_dsupport_iff y).mpr _ hy
    refine ⟨O, ?_, hO, hyU, hyV⟩
    intro ψ hψ
    let φ := TestFunction.postcompCLM Complex.ofRealCLM ψ
    have hsub : Function.support (φ : E n → ℂ) ⊆ Function.support (ψ : E n → ℝ) := by
      intro t ht hz
      apply ht
      change (ψ t : ℂ) = 0
      simp [show ψ t = 0 from hz]
    have hS : tsupport φ ⊆ O := (closure_mono hsub).trans hψ
    let F : supportedSmoothScalars n M V :=
      ⟨pushPatchTest c Subset.rfl (volumeTestCLM g c Subset.rfl φ),
        (tsupport_pushPatchTest_volumeTest_subset g c Subset.rfl φ).trans
          (fun z ⟨t, ht, hz⟩ => hz ▸ (hS ht).2)⟩
    exact hzero F
  have hSupp : Distribution.dsupport D ⊆ {0} := by
    intro y hy
    by_contra hy0
    apply (Distribution.notMem_dsupport_iff y).mpr _ hy
    refine ⟨{(0 : E n)}ᶜ, ?_, isOpen_compl_singleton, hy0⟩
    intro φ hφ
    apply Distribution.map_eq_zero_of_disjoint_dsupport D
    exact Set.disjoint_left.2 fun t ht hd => (hφ ht) (hSuppRel ⟨hd, φ.tsupport_subset ht⟩)
  have : IsFiniteMeasure μ := hμ.isFiniteMeasure
  have hqLp : MemLp q ⊤ μ :=
    hq.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hAdm := G11.patchOp_admissible hμ c hA hqLp
  have hco := patchOp_contDiffOn_c c g hA hq
  have hD : D = 0 := chart_distribution_zero_at_singleton c g hAdm.1 hAdm.2.1 hco D hSupp
    (fun φ hφ0 hφ1 => by
      rw [hPair]
      change T (R (pushPatchTest c Subset.rfl (volumeTestCLM g c Subset.rfl
        (chartAppTest (patchOp c g A q) hAdm.1 hAdm.2.1 hco φ)))) = 0
      rw [n7_response_patch_operator hμ hA hq hinj R hR c Subset.rfl φ _ rfl]
      exact hFirst φ hφ0 hφ1)
  have hW (φ : 𝓓(c.U, ℂ)) : W φ = 0 := by
    rw [← hPair, hD]
    simp [Distribution.complexPairing_apply]
  refine ⟨hW, fun φ => ?_⟩
  let ψ := chartAppTest (patchOp c g A q) hAdm.1 hAdm.2.1 hco φ
  rw [← n7_response_patch_operator hμ hA hq hinj R hR c Subset.rfl φ ψ rfl]
  exact hW ψ


end LocalCalderon.Global

namespace LocalCalderon.Global
open Set Function Filter MeasureTheory TopologicalSpace
open scoped ContDiff Manifold Topology InnerProductSpace Distributions

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]

local notation "J" => 𝓡∂ n
local notation "Cc" => 𝓘(ℝ, ℂ)

def n7ChartPartial (u : M → ℂ) (p : M) (i : Fin n) : E n → ℂ :=
  fun y => fderivWithin ℝ (u ∘ (extChartAt J p).symm) (range J) y (axis i)

def n7ChartSecond (u : M → ℂ) (p : M) (i j : Fin n) : ℂ :=
  fderivWithin ℝ (n7ChartPartial u p i) (range J) (extChartAt J p p) (axis j)

theorem n7_extChart_ball_of_open {V : Set M} (hV : IsOpen V) {p : M} (hp : p ∈ V) :
    let e := extChartAt J p
    ∃ r > (0 : ℝ), range J ∩ _root_.Metric.ball (e p) r ⊆ e.target ∧
      MapsTo e.symm (range J ∩ _root_.Metric.ball (e p) r) V := by
  let e := extChartAt J p
  let O := (J).symm ⁻¹' (chartAt (EuclideanHalfSpace n) p).target
  have hO : IsOpen O :=
    (chartAt (EuclideanHalfSpace n) p).open_target.preimage (J).continuous_symm
  have he : e.target = O ∩ range J := extChartAt_target J p
  have hxE : p ∈ e.source := mem_extChartAt_source p
  have hyE : e p ∈ e.target := e.map_source hxE
  have hVn : e.symm ⁻¹' V ∈ 𝓝 (e p) :=
    (continuousAt_extChartAt_symm (I := J) p).preimage_mem_nhds (by
      change V ∈ 𝓝 (e.symm (e p))
      rw [e.left_inv hxE]
      exact hV.mem_nhds hp)
  obtain ⟨r, hr, hrB⟩ := _root_.Metric.mem_nhds_iff.mp
    (inter_mem (hO.mem_nhds (he ▸ hyE).1) hVn)
  exact ⟨r, hr, fun _ hz => he.ge ⟨(hrB hz.2).1, hz.1⟩, fun _ hz => (hrB hz.2).2⟩

theorem n7_local_chart_dual {X : Type*} [AddCommGroup X] [Module ℂ X] [UniformSpace X]
    [IsUniformAddGroup X] [ContinuousSMul ℂ X] [BarrelledSpace ℂ X]
    (w : X →ₗ[ℂ] (M → ℂ)) {V : Set M} (hV : IsOpen V)
    (hw : ∀ f, ContMDiffOn J Cc ∞ (w f) V)
    (hval : ∀ p ∈ V, Continuous fun f => w f p)
    {p : M} (hp : p ∈ V) :
    (∀ i, ∃ L : X →L[ℂ] ℂ, ∀ f, L f = n7ChartPartial (w f) p i (extChartAt J p p)) ∧
    (∀ i j : Fin n, ∃ L : X →L[ℂ] ℂ, ∀ f, L f = n7ChartSecond (w f) p i j) := by
  let e := extChartAt J p
  let y := e p
  obtain ⟨r, hr, hB, hm⟩ := n7_extChart_ball_of_open (n := n) hV hp
  let O := _root_.Metric.ball y r
  let U (f : X) := w f ∘ e.symm
  have hO : IsOpen O := _root_.Metric.isOpen_ball
  have hU (f : X) : ContDiffOn ℝ ∞ (U f) (range J ∩ O) :=
    ((hw f).comp ((contMDiffOn_extChartAt_symm (I := J) (n := ∞) p).mono hB) hm).contDiffOn
  have hEv (z : E n) (hz : z ∈ range J ∩ O) :
      ∃ L : X →L[ℂ] ℂ, ∀ f, L f = U f z :=
    ⟨⟨(LinearMap.proj (e.symm z)).comp w, hval _ (hm hz)⟩, fun _ => rfl⟩
  have hy : y ∈ range J ∩ O :=
    ⟨extChartAt_target_subset_range p (e.map_source (mem_extChartAt_source p)),
      _root_.Metric.mem_ball_self hr⟩
  constructor
  · intro i
    obtain ⟨L, hL⟩ := n7_partial_clm_on_halfSpace U hO hU hEv hy i
    refine ⟨L, fun f => ?_⟩
    rw [hL, fderivWithin_inter (hO.mem_nhds hy.2)]
    rfl
  · intro i j
    obtain ⟨L, hL⟩ := n7_second_partial_clm_on_halfSpace U hO hU hEv hy i j
    refine ⟨L, fun f => ?_⟩
    have he : (fun z => fderivWithin ℝ (U f) (range J ∩ O) z (axis i)) =ᶠ[𝓝 y]
        n7ChartPartial (w f) p i := by
      filter_upwards [hO.mem_nhds hy.2] with z hz
      exact congrFun (congrArg DFunLike.coe (fderivWithin_inter (𝕜 := ℝ)
        (f := U f) (s := range J) (hO.mem_nhds hz))) (axis i)
    rw [hL, he.fderivWithin_eq_of_nhds, fderivWithin_inter (hO.mem_nhds hy.2)]
    rfl

theorem n7_chart_jets_congr {u v : M → ℂ} {p : M} (h : u =ᶠ[𝓝 p] v) :
    (∀ i, n7ChartPartial u p i (extChartAt J p p) = n7ChartPartial v p i (extChartAt J p p)) ∧
    (∀ i j : Fin n, n7ChartSecond u p i j = n7ChartSecond v p i j) := by
  let e := extChartAt J p
  let y := e p
  have hsymm : Tendsto e.symm (𝓝 y) (𝓝 p) := by
    have hh : Tendsto e.symm (𝓝 y) (𝓝 (e.symm y)) :=
      (continuousAt_extChartAt_symm (I := J) p).tendsto
    rwa [e.left_inv (mem_extChartAt_source p)] at hh
  have he : u ∘ e.symm =ᶠ[𝓝 y] v ∘ e.symm := h.comp_tendsto hsymm
  have hpartial (i : Fin n) : n7ChartPartial u p i =ᶠ[𝓝 y] n7ChartPartial v p i :=
    (eventually_eventually_nhds.2 he).mono fun z hz =>
      congrFun (congrArg DFunLike.coe ((show u ∘ e.symm =ᶠ[𝓝 z] v ∘ e.symm from hz).fderivWithin_eq_of_nhds (s := range J))) (axis i)
  exact ⟨fun i => (hpartial i).eq_of_nhds,
    fun i j => congrFun (congrArg DFunLike.coe
      ((hpartial i).fderivWithin_eq_of_nhds (s := range J))) (axis j)⟩


abbrev N7Directions (p : M) := {i : Fin n // i ≠ 0 ∨ p ∈ (J).interior M}

abbrev N7RawData (s : Finset M) := (p : {p // p ∈ s}) → ℂ × (N7Directions (n := n) p.val → ℂ)

/-- At a face point record the inward derivative and its tangential first derivatives.
At an interior point record the ordinary first jet. -/
def n7RawJet (s : Finset M) (u : M → ℂ) : N7RawData (n := n) s := by
  classical
  exact fun p =>
    if p.val ∈ (J).interior M then
      (u p.val, fun i => n7ChartPartial u p.val i.val (extChartAt J p.val p.val))
    else
      (n7ChartPartial u p.val 0 (extChartAt J p.val p.val),
        fun i => n7ChartSecond u p.val 0 i.val)

theorem n7_exists_rawJetCLM {X : Type*} [AddCommGroup X] [Module ℂ X] [UniformSpace X]
    [IsUniformAddGroup X] [ContinuousSMul ℂ X] [BarrelledSpace ℂ X]
    (w : X →ₗ[ℂ] (M → ℂ)) {V : Set M} (hV : IsOpen V)
    (hw : ∀ f, ContMDiffOn J Cc ∞ (w f) V)
    (hval : ∀ p ∈ V, Continuous fun f => w f p)
    (s : Finset M) (hs : (s : Set M) ⊆ V) :
    ∃ L : X →L[ℂ] N7RawData (n := n) s, ∀ f, L f = n7RawJet s (w f) := by
  classical
  have hlocal (p : {p // p ∈ s}) :
      ∃ L : X →L[ℂ] (ℂ × (N7Directions (n := n) p.val → ℂ)),
        ∀ f, L f = n7RawJet s (w f) p := by
    obtain ⟨h₁, h₂⟩ := n7_local_chart_dual w hV hw hval (hs p.property)
    choose a ha using h₁
    choose b hb using h₂
    by_cases hp : p.val ∈ (J).interior M
    · let ev : X →L[ℂ] ℂ := ⟨(LinearMap.proj p.val).comp w, hval _ (hs p.property)⟩
      refine ⟨ev.prod (ContinuousLinearMap.pi fun i : N7Directions (n := n) p.val => a i.val), ?_⟩
      intro f
      simp only [n7RawJet, if_pos hp]
      exact Prod.ext rfl (funext fun i => ha i.val f)
    · refine ⟨(a 0).prod (ContinuousLinearMap.pi fun i : N7Directions (n := n) p.val =>
        b 0 i.val), ?_⟩
      intro f
      simp only [n7RawJet, if_neg hp]
      exact Prod.ext (ha 0 f) (funext fun i => hb 0 i.val f)
  choose L hL using hlocal
  exact ⟨ContinuousLinearMap.pi L, fun f => funext fun p => hL p f⟩

theorem n7_rawJet_congr (s : Finset M) {u v : M → ℂ}
    (h : ∀ p ∈ s, u =ᶠ[𝓝 p] v) : n7RawJet (n := n) s u = n7RawJet s v := by
  classical
  funext p
  obtain ⟨h₁, h₂⟩ := n7_chart_jets_congr (n := n) (h p.val p.property)
  by_cases hp : p.val ∈ (J).interior M
  · simp only [n7RawJet, if_pos hp]
    exact Prod.ext (h p.val p.property).eq_of_nhds (funext fun i => h₁ i.val)
  · simp only [n7RawJet, if_neg hp]
    exact Prod.ext (h₁ 0) (funext fun i => h₂ 0 i.val)

theorem n7_rawJet_linear_combo (s : Finset M) (u v : smoothScalars n M) (a b : ℂ) :
    n7RawJet (n := n) s ((a • u + b • v : smoothScalars n M) : M → ℂ) =
      a • n7RawJet (n := n) s (u : M → ℂ) + b • n7RawJet (n := n) s (v : M → ℂ) := by
  let W : ℂ × ℂ →ₗ[ℂ] (M → ℂ) :=
    ((LinearMap.lsmul ℂ (M → ℂ)).flip (u : M → ℂ)).comp (LinearMap.fst ℂ ℂ ℂ) +
      ((LinearMap.lsmul ℂ (M → ℂ)).flip (v : M → ℂ)).comp (LinearMap.snd ℂ ℂ ℂ)
  have hW (c : ℂ × ℂ) : W c = (c.1 • (u : M → ℂ) + c.2 • (v : M → ℂ)) := rfl
  obtain ⟨L, hL⟩ := n7_exists_rawJetCLM W isOpen_univ
    (fun c => by
      rw [hW]
      exact ((c.1 • u + c.2 • v : smoothScalars n M).2).contMDiffOn)
    (fun p _ => ((LinearMap.proj p).comp W).continuous_of_finiteDimensional)
    s (subset_univ (s : Set M))
  have he : (a,b) = a • ((1,0) : ℂ × ℂ) + b • (0,1) := by ext <;> simp
  have hU : W (1,0) = (u : M → ℂ) := by simp [hW]
  have hV : W (0,1) = (v : M → ℂ) := by simp [hW]
  have hEq := congrArg L he
  rw [map_add, map_smul, map_smul, hL, hL, hL, hU, hV] at hEq
  exact hEq

def n7RawJetMap (s : Finset M) : smoothScalars n M →ₗ[ℂ] N7RawData (n := n) s where
  toFun u := n7RawJet s (u : M → ℂ)
  map_add' u v := by simpa using n7_rawJet_linear_combo s u v 1 1
  map_smul' c u := by simpa using n7_rawJet_linear_combo s u u c 0


theorem n7_rawJet_controlled_by_lp
    {X : Type*} [AddCommGroup X] [Module ℂ X] [UniformSpace X]
    [IsUniformAddGroup X] [ContinuousSMul ℂ X] [BarrelledSpace ℂ X]
    {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    (R : X →ₗ[ℂ] smoothScalars n M) (S : X →L[ℂ] Lp ℂ 2 μ)
    (hS : ∀ x, (S x : M → ℂ) =ᵐ[μ] (R x : M → ℂ)) (s : Finset M) :
    ∃ L : X →L[ℂ] N7RawData (n := n) s, ∀ x, L x = n7RawJetMap s (R x) := by
  have : IsFiniteMeasure μ := hμ.isFiniteMeasure
  have : μ.IsOpenPosMeasure := ⟨fun s hs hne => (hμ.pos_of_isOpen hs hne).ne'⟩
  have : SecondCountableTopology (EuclideanHalfSpace n) := by
    unfold EuclideanHalfSpace
    infer_instance
  letI : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace n) M
  exact n7_exists_rawJetCLM ((smoothScalars n M).subtype.comp R) isOpen_univ
    (fun f => (R f).2.contMDiffOn)
    (fun p _ => continuous_pointValue_of_continuousLp S (fun f => R f)
      (fun f => (R f).2.continuous) hS p) s (subset_univ (s : Set M))

theorem n7_exists_separated_rawJet_integral
    {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : ContMDiff J Cc ∞ q)
    (hinj : DirichletInjective g μ A q)
    (R : smoothScalars n M →ₗ[ℂ] smoothScalars n M)
    (hR : ∀ F, WeakDirichlet g μ A q (R F : M → ℂ) (dform (R F : M → ℂ)) F)
    (s : Finset M) (T : N7RawData (n := n) s →ₗ[ℂ] ℂ) {U : Set M}
    (hsep : Disjoint (s : Set M) (closure U)) :
    ∃ w : M → ℂ, MemLp w 2 μ ∧ ∀ F : supportedSmoothScalars n M U,
      T (n7RawJetMap s (R F)) = ∫ y, w y * (F.val : M → ℂ) y ∂μ := by
  classical
  have : IsFiniteMeasure μ := hμ.isFiniteMeasure
  have : μ.IsOpenPosMeasure := ⟨fun s hs hne => (hμ.pos_of_isOpen hs hne).ne'⟩
  let V := (closure U)ᶜ
  have hV : IsOpen V := isClosed_closure.isOpen_compl
  have hs : (s : Set M) ⊆ V := fun p hp hcl => Set.disjoint_left.mp hsep hp hcl
  obtain ⟨S, w, hS, hw, hwae, hv⟩ := n7_local_weak_responses hμ hA hq hinj hV
  obtain ⟨L, hL⟩ := n7_exists_rawJetCLM w hV hw hv s hs
  let T' := T.toContinuousLinearMap
  have hLp (f : smoothScalars n M) : MemLp (f : M → ℂ) 2 μ :=
    f.2.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let F : smoothScalars n M →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := fun f => (hLp f).toLp f
      map_add' := fun f h => MemLp.toLp_add (hLp f) (hLp h)
      map_smul' := fun c f => MemLp.toLp_const_smul c (hLp f) }
  let P := supportedSmoothScalars n M U
  let H := F.comp P.subtype
  let Λ := T.comp ((n7RawJetMap s).comp (R.comp P.subtype))
  have hVanish (f : P) : H f ∈ n7VanishingLp μ V := by
    apply LinearMap.mem_ker.mpr
    apply Lp.ext
    filter_upwards [LpToLpRestrictCLM_coeFn ℂ V (H f),
      ae_restrict_of_ae ((hLp f.val).coeFn_toLp), ae_restrict_mem hV.measurableSet,
      Lp.coeFn_zero (α := M) ℂ 2 (μ.restrict V)] with p h1 h2 hp hz
    change _ = 0 at hz
    change LpToLpRestrictCLM M ℂ ℂ μ 2 V (H f) p = _
    rw [h1]
    change F f.val p = _
    change F f.val p = (f.val : M → ℂ) p at h2
    rw [h2, hz]
    exact image_eq_zero_of_notMem_tsupport (fun h => hp (subset_closure (f.2 h)))
  have hJet (f : P) : L ⟨H f, hVanish f⟩ = n7RawJetMap s (R f.val) := by
    rw [hL]
    have he₀ := hwae (⟨H f, hVanish f⟩ : n7VanishingLp μ V)
    have he₁ := ae_restrict_of_ae (hS f.val (hLp f.val) _ _ (hR f.val))
      (s := V)
    have he := Measure.eqOn_open_of_ae_eq (EventuallyEq.trans he₀.symm he₁) hV
      (hw ⟨H f, hVanish f⟩).continuousOn (R f.val).2.continuous.continuousOn
    apply n7_rawJet_congr
    intro p hp
    exact Filter.Eventually.mono (hV.mem_nhds (hs hp)) (fun x hx => he hx)
  have hBound (f : P) : ‖Λ f‖ ≤ (‖T'‖ * ‖L‖) * ‖H f‖ := by
    rw [mul_assoc]
    exact (T'.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (show ‖n7RawJetMap s (R f.val)‖ ≤ ‖L‖ * ‖H f‖ from
        hJet f ▸ L.le_opNorm ⟨H f, hVanish f⟩) (norm_nonneg _))
  obtain ⟨z, hz⟩ := exists_inner_rep_of_norm_le (X := P) (H := Lp ℂ 2 μ) H Λ (‖T'‖ * ‖L‖) hBound
  refine ⟨fun y => star (z y), (Lp.memLp z).star, fun f => ?_⟩
  change Λ f = _
  rw [hz, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(hLp f.val).coeFn_toLp] with y hy
  change H f y = (f.val : M → ℂ) y at hy
  simp only [RCLike.inner_apply]
  change H f y * star (z y) = star (z y) * (f.val : M → ℂ) y
  rw [hy, mul_comm]

theorem n7_rawJetResponse_chart_continuous
    {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : ContMDiff J Cc ∞ q)
    (hinj : DirichletInjective g μ A q)
    (R : smoothScalars n M →ₗ[ℂ] smoothScalars n M)
    (hR : ∀ F, WeakDirichlet g μ A q (R F : M → ℂ) (dform (R F : M → ℂ)) F)
    (s : Finset M) (T : N7RawData (n := n) s →ₗ[ℂ] ℂ)
    (c : CoordPatch n M) {Ω : Opens (E n)} (hΩ : (Ω : Set (E n)) ⊆ c.U) :
    Continuous fun φ : 𝓓(Ω, ℂ) => T (n7RawJetMap s (R (pushPatchTest c hΩ φ))) := by
  let L := T.comp ((n7RawJetMap s).comp (R.comp (pushPatchTest c hΩ)))
  apply TestFunction.continuous_iff_continuous_comp L |>.2
  intro K hK
  have : IsFiniteMeasure μ := hμ.isFiniteMeasure
  have : BaireSpace 𝓓_{K}(E n, ℂ) := ContDiffMapSupportedIn.instBaireSpace
  have : BarrelledSpace ℂ 𝓓_{K}(E n, ℂ) := BaireSpace.instBarrelledSpace
  let F := pushPatchChart c (hK.trans hΩ)
  obtain ⟨V, hV⟩ := exists_pushPatchChartLp (μ := μ) c (hK.trans hΩ)
  obtain ⟨S, hS⟩ := exists_responseLpCLM hμ hA hq hinj R hR F V hV
  obtain ⟨Kjet, hJ⟩ := n7_rawJet_controlled_by_lp hμ (R.comp F) S hS s
  refine (T.continuous_of_finiteDimensional.comp Kjet.continuous).congr fun φ => ?_
  rw [Function.comp_apply, hJ]
  rfl

end LocalCalderon.Global

namespace LocalCalderon.Global
open Set Function Filter MeasureTheory TopologicalSpace
open scoped ContDiff Manifold Topology Distributions

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]

local notation "J" => 𝓡∂ n
local notation "Cc" => 𝓘(ℝ, ℂ)

theorem n7_rawJetMap_zero_of_disjoint {s : Finset M} {U : Set M}
    (h : Disjoint (s : Set M) U) (F : supportedSmoothScalars n M U) : n7RawJetMap s F.val = 0 := by
  rw [← map_zero (n7RawJetMap s)]
  apply n7_rawJet_congr
  intro p hp
  exact notMem_tsupport_iff_eventuallyEq.1 (fun ht => Set.disjoint_left.mp h hp (F.2 ht))

theorem n7_chartPartial_eq_dform (u : smoothScalars n M) (p : M) (i : Fin n) :
    n7ChartPartial (u : M → ℂ) p i (extChartAt J p p) =
      dform (n := n) (u : M → ℂ) p (basisAt p i) := by
  unfold dform mfderiv
  rw [if_pos (u.2.mdifferentiableAt (by simp))]
  rfl

private theorem n7_patch_test_jet_zero {s : Finset M} (c : CoordPatch n M)
    (hc : c.φ '' (c.U : Set (E n)) ∩ (s : Set M) ⊆ {c.φ 0})
    (φ : 𝓓(c.U, ℂ)) (hφ₀ : φ 0 = 0) (hφ₁ : fderiv ℝ (φ : E n → ℂ) 0 = 0) :
    n7RawJetMap s (pushPatchTest c Subset.rfl φ) = 0 := by
  let v := pushPatchTest c Subset.rfl φ
  have hS : tsupport (v : M → ℂ) ⊆ c.φ '' (c.U : Set (E n)) :=
    (tsupport_patchExt_subset c φ.hasCompactSupport φ.tsupport_subset).trans
      (image_mono φ.tsupport_subset)
  funext p
  by_cases hp : p.val = c.φ 0
  · have hpi : p.val ∈ (J).interior M := hp ▸ c.image_interior ⟨0, c.zero_mem, rfl⟩
    change n7RawJet s (v : M → ℂ) p = 0
    simp only [n7RawJet, ite_eq_left hpi]
    refine Prod.ext ?_ (funext fun i => ?_)
    · rw [hp]
      exact (G11.patchExt_apply c φ c.zero_mem).trans hφ₀
    · let k : Fin n := i.val
      change n7ChartPartial (v : M → ℂ) p.val k (extChartAt J p.val p.val) = 0
      rw [n7_chartPartial_eq_dform v, hp]
      let D : E n →L[ℝ] TangentSpace J (c.φ 0) := mfderiv 𝓘(ℝ, E n) J c.φ 0
      have hsurj : Function.Surjective D :=
        (LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp (GP.mfderiv_injective c c.zero_mem)
      obtain ⟨a, ha⟩ := hsurj (basisAt (c.φ 0) k)
      have he : (v : M → ℂ) ∘ c.φ =ᶠ[𝓝 (0 : E n)] φ := by
        filter_upwards [c.U.isOpen.mem_nhds c.zero_mem] with y hy
        exact G11.patchExt_apply c φ hy
      have hφ : MDifferentiableAt 𝓘(ℝ, E n) J c.φ 0 :=
        ((c.smooth _ c.zero_mem).contMDiffAt (c.U.isOpen.mem_nhds c.zero_mem)).mdifferentiableAt (by simp)
      have hd : (dform (n := n) (v : M → ℂ) (c.φ 0)).comp D =
          fderiv ℝ (φ : E n → ℂ) 0 := by
        change (mfderiv J Cc (v : M → ℂ) (c.φ 0)).comp (mfderiv 𝓘(ℝ, E n) J c.φ 0) = _
        rw [← mfderiv_comp 0 (v.2.mdifferentiableAt (by simp)) hφ, mfderiv_eq_fderiv]
        exact he.fderiv_eq
      rw [hφ₁] at hd
      exact ha ▸ DFunLike.congr_fun hd a
  · have he : (v : M → ℂ) =ᶠ[𝓝 p.val] 0 :=
      notMem_tsupport_iff_eventuallyEq.1 (fun h => hp (hc ⟨hS h, p.property⟩))
    obtain ⟨h₁, h₂⟩ := n7_chart_jets_congr (n := n) he
    have hLocal : n7RawJet (n := n) s (v : M → ℂ) p = n7RawJet s 0 p := by
      classical
      by_cases hi : p.val ∈ (J).interior M
      · simp only [n7RawJet, ite_eq_left hi]
        exact Prod.ext he.eq_of_nhds (funext fun i => h₁ i.val)
      · simp only [n7RawJet, ite_eq_right hi]
        exact Prod.ext (h₁ 0) (funext fun i => h₂ 0 i.val)
    exact hLocal.trans (congrFun ((n7RawJetMap s).map_zero) p)

theorem n7_volumeTestCLM_surjective (g : Metric n M) (c : CoordPatch n M) :
    Function.Surjective (volumeTestCLM g c Subset.rfl : 𝓓(c.U, ℂ) →L[ℝ] 𝓓(c.U, ℂ)) := by
  intro φ
  let C := TestFunction.smulLeftCLMOfContDiffOn (F := ℂ)
    (Thm21.contDiffOn_Jg (pullMetric_smoothElliptic g c))
  refine ⟨C φ, DFunLike.ext _ _ fun y => ?_⟩
  by_cases hy : y ∈ (c.U : Set (E n))
  · simp only [volumeTestCLM, TestFunction.smulLeftCLMOfContDiffOn_apply, Pi.inv_apply, C,
      smul_smul, inv_mul_cancel₀ (GP.jg_pos g c hy).ne', one_smul]
  · have h₁ := image_eq_zero_of_notMem_tsupport
        (fun h => hy ((volumeTestCLM g c Subset.rfl (C φ)).tsupport_subset h))
    have h₂ := image_eq_zero_of_notMem_tsupport (fun h => hy (φ.tsupport_subset h))
    exact h₁.trans h₂.symm

theorem n7_interior_localZeroSet
    (hn : 2 ≤ n) {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : ContMDiff J Cc ∞ q)
    (hinj : DirichletInjective g μ A q)
    (R : smoothScalars n M →ₗ[ℂ] smoothScalars n M)
    (hR : ∀ F, WeakDirichlet g μ A q (R F : M → ℂ) (dform (R F : M → ℂ)) F)
    (s : Finset M) (T : N7RawData (n := n) s →ₗ[ℂ] ℂ)
    {E₀ : Set M} (hE₀ : IsOpen E₀) (hne : E₀.Nonempty) (hEi : E₀ ⊆ (J).interior M)
    (hT : ∀ F : supportedSmoothScalars n M E₀, T (n7RawJetMap s (R F)) = 0) :
    (J).interior M ⊆ localJetZeroSet (T.comp ((n7RawJetMap s).comp R)) := by
  let Q := T.comp (n7RawJetMap s)
  have hZ := n7_punctured_interior_subset_localZeroSet hn hμ hA hq hinj R hR s Q
    (fun hdis F => by
      change T (n7RawJetMap s F.val) = 0
      rw [n7_rawJetMap_zero_of_disjoint (hdis.mono_right subset_closure), map_zero])
    (fun hdis => n7_exists_separated_rawJet_integral hμ hA hq hinj R hR s T hdis)
    hE₀ hne hEi hT
  intro p hp
  by_cases hs : p ∈ s
  · let V := ((s : Set M) \ {p})ᶜ
    have hV : IsOpen V := (s.finite_toSet.sdiff.isClosed).isOpen_compl
    have hpV : p ∈ V := fun h => h.2 rfl
    obtain ⟨c, hcp, -, hcV⟩ := GP.exists_patch hp hV hpV
    have hc : c.φ '' (c.U : Set (E n)) ∩ (s : Set M) ⊆ {c.φ 0} := by
      rintro x ⟨hx, hxs⟩
      rw [hcp]
      by_contra hh
      exact hcV hx ⟨hxs, hh⟩
    obtain ⟨hlocal, _⟩ := n7_functional_zero_on_singleton_patch hμ hA hq hinj R hR s Q hZ c hc
      (n7_rawJetResponse_chart_continuous hμ hA hq hinj R hR s T c Subset.rfl)
      (fun φ hφ₀ hφ₁ => by
        change T (n7RawJetMap s (pushPatchTest c Subset.rfl φ)) = 0
        rw [n7_patch_test_jet_zero c hc φ hφ₀ hφ₁, map_zero])
    refine ⟨_, c.isOpen_image, ⟨0, c.zero_mem, hcp⟩, fun F => ?_⟩
    obtain ⟨φ, hφ⟩ := exists_pushPatchTest_eq c F.val F.property
    obtain ⟨ψ, hψ⟩ := n7_volumeTestCLM_surjective g c φ
    change Q (R F.val) = 0
    simpa only [hψ, hφ] using hlocal ψ
  · exact hZ ⟨hp, hs⟩

end LocalCalderon.Global

namespace LocalCalderon.Global
open Set Function Filter MeasureTheory TopologicalSpace
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [T2Space M]
  [CompactSpace M]

local notation "J" => 𝓡∂ n
local notation "Cc" => 𝓘(ℝ, ℂ)

theorem n7_localZeroSet_vanishes_on_supported
    (L : smoothScalars n M →ₗ[ℂ] ℂ) (u : smoothScalars n M)
    (hu : tsupport (u : M → ℂ) ⊆ localJetZeroSet L) : L u = 0 := by
  classical
  let K := tsupport (u : M → ℂ)
  have hK : IsCompact K := isClosed_tsupport _ |>.isCompact
  choose V hV hp hvanish using fun x : K => hu x.property
  obtain ⟨m, χ, j, hχ, hsum⟩ := hK.exists_finite_smooth_sum_eq_one_subordinate J hV
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hp ⟨x, hx⟩⟩)
  let part (k : Fin m) : smoothScalars n M :=
    ⟨fun x => (χ k x : ℂ) * u.val x,
      fun x => n7_smooth_complex_mul_at
        (Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt.comp x (χ k).contMDiff.contMDiffAt)
        (u.2.contMDiffAt : ContMDiffAt J Cc ∞ (u : M → ℂ) x)⟩
  have hpart (k : Fin m) : tsupport (part k : M → ℂ) ⊆ V (j k) := by
    apply subset_trans tsupport_mul_subset_left
    have hs : Function.support (fun x => (χ k x : ℂ)) ⊆ Function.support (χ k : M → ℝ) :=
      fun x hx hxχ => hx (by simp [show χ k x = 0 from hxχ])
    exact (closure_mono hs).trans (hχ k)
  have heq : ∑ k, part k = u := by
    apply Subtype.ext
    funext x
    have he (k : Fin m) : ((part k : smoothScalars n M) : M → ℂ) x = (χ k x : ℂ) * u.val x := rfl
    change (∑ k, part k).val x = _
    change ((smoothScalars n M).subtype (∑ k, part k)) x = _
    rw [map_sum, Finset.sum_apply]
    change (∑ k, ((part k : smoothScalars n M) : M → ℂ) x) = _
    simp only [he, ← Finset.sum_mul, ← Complex.ofReal_sum]
    by_cases hx : x ∈ K
    · simp [hsum x hx]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  rw [← heq, map_sum]
  exact Finset.sum_eq_zero fun k _ => hvanish (j k) ⟨part k, hpart k⟩

end LocalCalderon.Global

namespace LocalCalderon.Global
open Set Function Filter MeasureTheory TopologicalSpace
open scoped ContDiff Manifold Topology Distributions

variable {n : ℕ} [NeZero n]

def n7D (i : Fin n) (u : E n → ℂ) (y : E n) : ℂ := fderiv ℝ u y (axis i)

theorem n7D_contDiff (i : Fin n) {u : E n → ℂ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (n7D i u) := (hu.fderiv_right (by simp)).clm_apply contDiff_const

theorem n7D_tsupport (i : Fin n) (u : E n → ℂ) : tsupport (n7D i u) ⊆ tsupport u :=
  tsupport_fderiv_apply_subset ℝ (axis i)

structure N7AmbientOp (n : ℕ) [NeZero n] where
  wgt : E n → ℂ
  invWgt : E n → ℂ
  a : Fin n → Fin n → E n → ℂ
  α : Fin n → E n → ℂ
  q : E n → ℂ
  sw : ContDiff ℝ ∞ wgt
  si : ContDiff ℝ ∞ invWgt
  sa : ∀ i j, ContDiff ℝ ∞ (a i j)
  sα : ∀ i, ContDiff ℝ ∞ (α i)
  sq : ContDiff ℝ ∞ q

namespace N7AmbientOp

def flux (P : N7AmbientOp n) (u : E n → ℂ) (j : Fin n) (y : E n) : ℂ :=
  ∑ i, P.a i j y * (n7D i u y + Complex.I * P.α i y * u y)

def app (P : N7AmbientOp n) (u : E n → ℂ) (y : E n) : ℂ :=
  P.invWgt y * ((P.wgt y * P.q y) * u y -
    ∑ j, (n7D j (P.flux u j) y + Complex.I * P.α j y * P.flux u j y))

theorem flux_smooth (P : N7AmbientOp n) {u : E n → ℂ} (hu : ContDiff ℝ ∞ u) (j : Fin n) :
    ContDiff ℝ ∞ (P.flux u j) :=
  ContDiff.sum fun i _ => (P.sa i j).mul ((n7D_contDiff i hu).add
    ((contDiff_const.mul (P.sα i)).mul hu))

theorem flux_support (P : N7AmbientOp n) (u : E n → ℂ) (j : Fin n) :
    tsupport (P.flux u j) ⊆ tsupport u := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro y hy
  by_contra hn
  apply hy
  have hyu : u y = 0 := image_eq_zero_of_notMem_tsupport hn
  have hd (i : Fin n) : n7D i u y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hn (n7D_tsupport i u h))
  simp [flux, hyu, hd]

theorem app_smooth (P : N7AmbientOp n) {u : E n → ℂ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (P.app u) :=
  P.si.mul (((P.sw.mul P.sq).mul hu).sub (ContDiff.sum fun j _ =>
    (n7D_contDiff j (P.flux_smooth hu j)).add
      ((contDiff_const.mul (P.sα j)).mul (P.flux_smooth hu j))))

theorem app_support (P : N7AmbientOp n) (u : E n → ℂ) :
    tsupport (P.app u) ⊆ tsupport u := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro y hy
  by_contra hn
  apply hy
  have hyu : u y = 0 := image_eq_zero_of_notMem_tsupport hn
  have hf (j : Fin n) : P.flux u j y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hn (P.flux_support u j h))
  have hd (j : Fin n) : n7D j (P.flux u j) y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hn (P.flux_support u j (n7D_tsupport j _ h)))
  simp [app, hyu, hf, hd]

end N7AmbientOp

theorem n7_complex_testPair {D : Set (E n)}
    (hD : ∃ O, IsOpen O ∧ D = O ∩ range (𝓡∂ n)) {i : Fin n} {w dw H : E n → ℂ}
    (hw : LocalL2 D w) (hdw : LocalL2 D dw) (hby : ByParts D i w dw)
    (hH : ContDiff ℝ ∞ H) (hc : HasCompactSupport H)
    (hs : tsupport H ∩ range (𝓡∂ n) ⊆ D) :
    IntegrableOn (fun y => H y * dw y + n7D i H y * w y) D ∧
      (∫ y in D, (H y * dw y + n7D i H y * w y)) = 0 := by
  let a := Complex.reCLM ∘ H
  let b := Complex.imCLM ∘ H
  have hsa : tsupport a ⊆ tsupport H :=
    closure_mono fun y hy hz => hy (by simp [a, show H y = 0 from hz])
  have hsb : tsupport b ⊆ tsupport H :=
    closure_mono fun y hy hz => hy (by simp [b, show H y = 0 from hz])
  have ha := Complex.reCLM.contDiff.comp hH
  have hb := Complex.imCLM.contDiff.comp hH
  have hac := hc.isCompact.of_isClosed_subset (isClosed_tsupport _) hsa
  have hbc := hc.isCompact.of_isClosed_subset (isClosed_tsupport _) hsb
  have hsa' := (inter_subset_inter_left (range (𝓡∂ n)) hsa).trans hs
  have hsb' := (inter_subset_inter_left (range (𝓡∂ n)) hsb).trans hs
  have hia := integrableOn_testPair hD i hw hdw ha hac hsa'
  have hib := integrableOn_testPair hD i hw hdw hb hbc hsb'
  have hea := integral_testPair_eq_zero hD hw hdw hby ha hac hsa'
  have heb := integral_testPair_eq_zero hD hw hdw hby hb hbc hsb'
  have heq : (fun y => H y * dw y + n7D i H y * w y) =
      fun y => (a y • dw y + partialD i a y • w y) +
        Complex.I • (b y • dw y + partialD i b y • w y) := by
    funext y
    have hd := hH.differentiable (by simp) y
    have e₁ : partialD i a y = (n7D i H y).re := by
      unfold partialD a n7D
      rw [(Complex.reCLM.hasFDerivAt.comp y hd.hasFDerivAt).fderiv]
      rfl
    have e₂ : partialD i b y = (n7D i H y).im := by
      unfold partialD b n7D
      rw [(Complex.imCLM.hasFDerivAt.comp y hd.hasFDerivAt).fderiv]
      rfl
    rw [e₁, e₂]
    simp only [a, b, Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      Complex.real_smul, smul_eq_mul]
    conv_lhs =>
      rw [← Complex.re_add_im (H y), ← Complex.re_add_im (n7D i H y)]
    ring
  rw [heq]
  refine ⟨hia.add (hib.smul Complex.I), ?_⟩
  change (∫ y in D, (a y • dw y + partialD i a y • w y) +
    (Complex.I • (fun z => b z • dw z + partialD i b z • w z)) y) = 0
  rw [integral_add hia (hib.smul Complex.I), hea]
  change 0 + (∫ y in D, Complex.I • (b y • dw y + partialD i b y • w y)) = 0
  rw [integral_smul, heb, smul_zero, add_zero]


section WeakOperator

open SmoothDens

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

local notation "J" => 𝓡∂ (m + 1)
local notation "Cc" => 𝓘(ℝ, ℂ)

/-- A local ambient extension of the coefficients in the preferred boundary chart. -/
structure N7ChartOp (g : Metric (m + 1) M) (A : Form (m + 1) M) (q : M → ℂ) (p : M) where
  O : Set (E (m + 1))
  open_O : IsOpen O
  mem_O : extChartAt J p p ∈ O
  target : O ∩ range J ⊆ (extChartAt J p).target
  P : N7AmbientOp (m + 1)
  wgt_eq : ∀ y ∈ O ∩ range J, P.wgt y = (Real.sqrt (coeff g p y).det : ℂ)
  inv_eq : ∀ y ∈ O ∩ range J, P.invWgt y * P.wgt y = 1
  a_eq : ∀ y ∈ O ∩ range J, ∀ i j, P.a i j y =
    P.wgt y * (((coeff g p y)⁻¹ i j : ℝ) : ℂ)
  α_eq : ∀ y ∈ O ∩ range J, ∀ i,
    P.α i y = A ((extChartAt J p).symm y) (frame p y i)
  q_eq : ∀ y ∈ O ∩ range J, P.q y = q ((extChartAt J p).symm y)
  principal_nonzero : ∀ y ∈ O, P.invWgt y * P.a 0 0 y ≠ 0

theorem n7_weakDirichlet_pull_chartOp {g : Metric (m + 1) M} {μ : Measure M}
    (hμ : MetricVolume g μ) {A : Form (m + 1) M} {q : M → ℂ} {p : M}
    (C : N7ChartOp g A q p) {φ : E (m + 1) → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hs : tsupport φ ⊆ C.O) (hb : ∀ y, y 0 = 0 → φ y = 0) :
    WeakDirichlet g μ A q (pull p φ) (dform (pull p φ)) (pull p (C.P.app φ)) := by
  let e := extChartAt J p
  let B := e.target
  let D := C.O ∩ range J
  let u := pull p φ
  let F := pull p (C.P.app φ)
  have hφs : tsupport φ ∩ range J ⊆ B := (inter_subset_inter_left _ hs).trans C.target
  have hFsub := C.P.app_support φ
  have hu : ContMDiff J Cc ∞ u := contMDiff_pull_half p hφ hφc hφs
  have hFs : ContMDiff J Cc ∞ F := contMDiff_pull_half p (C.P.app_smooth hφ)
    (hφc.isCompact.of_isClosed_subset (isClosed_tsupport _) hFsub)
    ((inter_subset_inter_left _ hFsub).trans hφs)
  have hu0 : EqOn u 0 ((J).boundary M) := by
    intro x hx
    by_cases hxs : x ∈ e.source
    · rw [show u x = φ (e x) from pull_apply_of_mem p φ hxs]
      exact hb _ (G10a.frontier_range_zero (G2.extChart_boundary_mem_frontier p hxs hx))
    · exact indicator_of_notMem hxs _
  refine ⟨h1Zero_of_smooth hu hu0, fun v hv hv0 => ?_⟩
  have hμfin := hμ.isFiniteMeasure
  let w := v ∘ e.symm
  let dw (j : Fin (m + 1)) y := dform (n := m + 1) v (e.symm y) (frame p y j)
  obtain ⟨hL, hD, hby⟩ := h1Zero_of_smooth hv hv0 p
  have hBT : ∃ O, IsOpen O ∧ B = O ∩ range J := extChartAt_target_eq_inter p
  have hby' (j : Fin (m + 1)) : ByParts B j w (dw j) := by
    by_cases hj : j = 0
    · subst j
      exact hby
    · exact byParts_tangential hBT hj hL (hD j).1 (hD j).2
  let H (j : Fin (m + 1)) := C.P.flux φ j
  have hHsub (j : Fin (m + 1)) : tsupport (H j) ⊆ tsupport φ := C.P.flux_support φ j
  have hpair (j : Fin (m + 1)) := n7_complex_testPair hBT hL (hD j).1 (hby' j)
    (C.P.flux_smooth hφ j)
    (hφc.isCompact.of_isClosed_subset (isClosed_tsupport _) (hHsub j))
    ((inter_subset_inter_left _ (hHsub j)).trans hφs)
  have hext (x : M) (hx : x ∉ e.source) : gI g A q u (dform u) v x - F x * v x = 0 := by
    have hxu : x ∉ tsupport u := fun h => by
      obtain ⟨y, hy, rfl⟩ := pull_tsupport_half_image p hφc hφs h
      exact hx (e.map_target (hφs hy))
    have hd := complex_dform_eq_zero_of_notMem_support (m := m) hxu
    have hF0 : F x = 0 := indicator_of_notMem hx _
    simp [gI, image_eq_zero_of_notMem_tsupport hxu, hF0, hd]
  have hread (y : E (m + 1)) (hy : y ∈ B) :
      Real.sqrt (coeff g p y).det • (gI g A q u (dform u) v (e.symm y) -
        F (e.symm y) * v (e.symm y)) =
      ∑ j, (H j y * dw j y + n7D j (H j) y * w y) := by
    let x := e.symm y
    have hxs : x ∈ e.source := e.map_target hy
    have hex : e x = y := e.right_inv hy
    have huval : u x = φ y := by rw [show u x = φ (e x) from pull_apply_of_mem p φ hxs, hex]
    have hFval : F x = C.P.app φ y := by
      rw [show F x = C.P.app φ (e x) from pull_apply_of_mem p (C.P.app φ) hxs, hex]
    have hdu (i : Fin (m + 1)) : dform (n := m + 1) u x (frame p y i) = n7D i φ y := by
      have hh := dform_pull_fr p hφ hxs i
      change dform (n := m + 1) u x (frame p (e x) i) = n7D i φ (e x) at hh
      rwa [hex] at hh
    by_cases hyS : y ∈ tsupport φ
    · have hyD : y ∈ D := ⟨hs hyS, extChartAt_target_subset_range p hy⟩
      let U : TangentSpace J x →L[ℝ] ℂ := dform u x + (Complex.I * u x) • A x
      let V : TangentSpace J x →L[ℝ] ℂ := dform v x - (Complex.I * v x) • A x
      have hGram := gram_contraction_eq_coeff g p hy U V
      have hv₁ (i : Fin (m + 1)) : U (frame p y i) =
          n7D i φ y + Complex.I * C.P.α i y * φ y := by
        change dform (n := m + 1) u x (frame p y i) +
          (Complex.I * u x) * A x (frame p y i) = _
        rw [hdu, huval, C.α_eq y hyD]
        ring
      have hv₂ (j : Fin (m + 1)) : V (frame p y j) =
          dw j y - Complex.I * C.P.α j y * w y := by
        change dw j y - (Complex.I * w y) * A x (frame p y j) = _
        rw [C.α_eq y hyD]
        ring
      have hG :
          gI g A q u (dform u) v x =
          (∑ i, ∑ j, (((coeff g p y)⁻¹ i j : ℝ) : ℂ) *
            (n7D i φ y + Complex.I * C.P.α i y * φ y) *
            (dw j y - Complex.I * C.P.α j y * w y)) + C.P.q y * φ y * w y := by
        unfold gI
        have heq (i j : Fin (m + 1)) :
            (dform (n := m + 1) u x (basisAt x i) + Complex.I * A x (basisAt x i) * u x) *
              (dform (n := m + 1) v x (basisAt x j) - Complex.I * A x (basisAt x j) * v x) =
              U (basisAt x i) * V (basisAt x j) := by
          change _ = (dform (n := m + 1) u x (basisAt x i) +
            (Complex.I * u x) * A x (basisAt x i)) *
              (dform (n := m + 1) v x (basisAt x j) -
                (Complex.I * v x) * A x (basisAt x j))
          ring
        -- Replace the two contractions by their common value in the preferred frame.
        calc
          _ = (∑ i, ∑ j, (((gram g x)⁻¹ i j : ℝ) : ℂ) *
              U (basisAt x i) * V (basisAt x j)) + C.P.q y * φ y * w y := by
            congr 1
            · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              change ((↑((gram g x)⁻¹ i j) : ℂ) *
                (dform (n := m + 1) u x (basisAt x i) +
                  Complex.I * A x (basisAt x i) * u x) *
                (dform (n := m + 1) v x (basisAt x j) -
                  Complex.I * A x (basisAt x j) * v x)) = _
              rw [mul_assoc, heq, ← mul_assoc]
            · rw [huval, C.q_eq y hyD]
              rfl
          _ = _ := by rw [hGram]; simp only [hv₁, hv₂]
      rw [Complex.real_smul, ← C.wgt_eq y hyD, hG, hFval]
      have hA (j : Fin (m + 1)) :
          C.P.wgt y * (∑ i, (((coeff g p y)⁻¹ i j : ℝ) : ℂ) *
            (n7D i φ y + Complex.I * C.P.α i y * φ y) *
            (dw j y - Complex.I * C.P.α j y * w y)) =
          H j y * (dw j y - Complex.I * C.P.α j y * w y) := by
        change _ = C.P.flux φ j y * _
        rw [Finset.mul_sum, N7AmbientOp.flux, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [C.a_eq y hyD]
        ring
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), mul_sub, mul_add, Finset.mul_sum]
      simp_rw [hA]
      rw [N7AmbientOp.app]
      have hinv : C.P.wgt y * C.P.invWgt y = 1 := by rw [mul_comm, C.inv_eq y hyD]
      have hscalar (z : ℂ) : C.P.wgt y * (C.P.invWgt y * z * w y) = z * w y := by
        calc _ = (C.P.wgt y * C.P.invWgt y) * (z * w y) := by ring
             _ = _ := by rw [hinv, one_mul]
      change _ - C.P.wgt y * (C.P.invWgt y * _ * w y) = _
      rw [hscalar]
      change (∑ j, H j y * (dw j y - Complex.I * C.P.α j y * w y)) +
        C.P.wgt y * (C.P.q y * φ y * w y) -
        ((C.P.wgt y * C.P.q y * φ y - ∑ j, (n7D j (H j) y +
          Complex.I * C.P.α j y * H j y)) * w y) = _
      simp only [mul_sub, sub_mul, Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        add_mul]
      have hterm : (∑ j, H j y * (Complex.I * C.P.α j y * w y)) =
          ∑ j, (Complex.I * C.P.α j y * H j y) * w y := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [hterm]
      ring
    · have h0 : φ y = 0 := image_eq_zero_of_notMem_tsupport hyS
      have h0d (i : Fin (m + 1)) := image_eq_zero_of_notMem_tsupport
        (fun h => hyS (n7D_tsupport i φ h))
      have hH0 (j : Fin (m + 1)) : H j y = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hyS (hHsub j h))
      have hHd0 (j : Fin (m + 1)) : n7D j (H j) y = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hyS (hHsub j (n7D_tsupport _ _ h)))
      have hF0 : F x = 0 := hFval.trans (image_eq_zero_of_notMem_tsupport (fun h => hyS (hFsub h)))
      have hux : x ∉ tsupport u := fun h => by
        obtain ⟨z, hz, hzx⟩ := pull_tsupport_half_image p hφc hφs h
        have hzE := hφs hz
        have hzy : z = y := by
          rw [← e.right_inv hzE, hzx, hex]
        exact hyS (hzy ▸ hz.1)
      have hd0 := complex_dform_eq_zero_of_notMem_support (m := m) hux
      simp [gI, huval, h0, hF0, hd0, hH0, hHd0, x]
  have hGoff (x : M) (hx : x ∉ e.source) : gI g A q u (dform u) v x = 0 := by
    simpa only [show F x = 0 from indicator_of_notMem hx _, zero_mul, sub_zero] using hext x hx
  have hFoff (x : M) (hx : x ∉ e.source) : F x * v x = 0 := by
    rw [show F x = 0 from indicator_of_notMem hx _, zero_mul]
  rw [greenPair_eq_integral, hμ.integral_chart p hGoff, hμ.integral_chart p hFoff]
  let W (y : E (m + 1)) := ∑ j, (H j y * dw j y + n7D j (H j) y * w y)
  have hW : IntegrableOn W B := integrable_finsetSum _ fun j _ => (hpair j).1
  have hW0 : ∫ y in B, W y = 0 := by
    unfold W
    rw [integral_finsetSum _ fun j _ => (hpair j).1]
    exact Finset.sum_eq_zero fun j _ => (hpair j).2
  rw [← integral_sub_of_integral_zero hW hW0]
  apply setIntegral_congr_fun (measurableSet_extChartAt_target p)
  intro y hy
  have hh := hread y hy
  change _ = W y at hh
  rw [smul_sub] at hh
  change _ - W y = _
  rw [← hh, sub_sub_cancel]


theorem n7_exists_chartOp (g : Metric (m + 1) M)
    {A : Form (m + 1) M} (hA : SmoothForm A) {q : M → ℂ} (hq : ContMDiff J Cc ∞ q) (p : M) :
    Nonempty (N7ChartOp g A q p) := by
  let e := extChartAt J p
  let y := e p
  have hyT : y ∈ e.target := e.map_source (mem_extChartAt_source p)
  have hyJ : y ∈ range J := extChartAt_target_subset_range p hyT
  obtain ⟨O, hO, hOT⟩ := extChartAt_target_eq_inter (m := m) (M := M) p
  have hyO : y ∈ O := (hOT ▸ hyT).1
  let dw : E (m + 1) → ℝ := fun z => Real.sqrt (coeff g p z).det
  have hd : ContDiffOn ℝ ∞ dw e.target := G6.sqrtDet_contDiffOn g p
  have hpos (z : E (m + 1)) (hz : z ∈ e.target) : 0 < dw z :=
    Real.sqrt_pos.2 (coeff_det_pos g p hz)
  let F (z : E (m + 1)) : (ℂ × ℂ) ×
      ((Fin (m + 1) → Fin (m + 1) → ℂ) × ((Fin (m + 1) → ℂ) × ℂ)) :=
    ((↑(dw z), ↑((dw z)⁻¹ : ℝ)), ((fun i j => (dw z : ℂ) * (((coeff g p z)⁻¹ i j : ℝ) : ℂ)),
      ((fun i => A (e.symm z) (frame p z i)), q (e.symm z))))
  have hF : ContDiffOn ℝ ∞ F e.target := by
    have hcast {f : E (m + 1) → ℝ} (hf : ContDiffOn ℝ ∞ f e.target) :
        ContDiffOn ℝ ∞ (fun z => (f z : ℂ)) e.target :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn hf
    exact ((hcast hd).prodMk (hcast (hd.inv fun z hz => (hpos z hz).ne'))).prodMk
      ((contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j =>
        (hcast hd).mul (hcast (G6.coeffInv_contDiffOn g p i j))).prodMk
        ((contDiffOn_pi.2 fun i => hA p i).prodMk (contDiffOn_comp_symm hq p)))
  obtain ⟨G, r, hr, hB, hG, he⟩ :=
    Cap.exists_contDiff_extension_halfSpace (hOT ▸ hF) (hO.mem_nhds hyO)
  let P : N7AmbientOp (m + 1) :=
    ⟨fun z => (G z).1.1, fun z => (G z).1.2, fun i j z => (G z).2.1 i j,
      fun i z => (G z).2.2.1 i, fun z => (G z).2.2.2, hG.fst.fst, hG.fst.snd,
      fun i j => contDiff_pi.1 (contDiff_pi.1 hG.snd.fst i) j,
      fun i => contDiff_pi.1 hG.snd.snd.fst i, hG.snd.snd.snd⟩
  have hyB : y ∈ _root_.Metric.ball y r := _root_.Metric.mem_ball_self hr
  have hemp (z : E (m + 1)) (hz : z ∈ _root_.Metric.ball y r ∩ range J) :
      z ∈ e.target := hOT.ge ⟨hB hz.1, hz.2⟩
  have hPinv (z : E (m + 1)) (hz : z ∈ _root_.Metric.ball y r ∩ range J) :
      P.invWgt z * P.wgt z = 1 := by
    change (G z).1.2 * (G z).1.1 = 1
    rw [he hz]
    change (↑((dw z)⁻¹ : ℝ) : ℂ) * ↑(dw z) = 1
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (hpos z (hemp z hz)).ne']
    norm_num
  have hcoeff (z : E (m + 1)) (hz : z ∈ _root_.Metric.ball y r ∩ range J) (i j : Fin (m + 1)) :
      P.a i j z = P.wgt z * (((coeff g p z)⁻¹ i j : ℝ) : ℂ) := by
    change (G z).2.1 i j = (G z).1.1 * _
    rw [he hz]
  let N := {z : E (m + 1) | P.invWgt z * P.a 0 0 z ≠ 0}
  have hN : IsOpen N := isOpen_ne_fun (P.si.continuous.mul (P.sa 0 0).continuous) continuous_const
  have hyN : y ∈ N := by
    change P.invWgt y * P.a 0 0 y ≠ 0
    rw [hcoeff y ⟨hyB, hyJ⟩, ← mul_assoc, hPinv y ⟨hyB, hyJ⟩, one_mul]
    exact Complex.ofReal_ne_zero.2 (coeff_posDef g p hyT).inv.diag_pos.ne'
  let B := _root_.Metric.ball y r ∩ N
  have hsub : B ∩ range J ⊆ _root_.Metric.ball y r ∩ range J :=
    inter_subset_inter_left _ inter_subset_left
  refine ⟨⟨B, _root_.Metric.isOpen_ball.inter hN, ⟨hyB, hyN⟩,
    fun z hz => hemp z (hsub hz), P, ?_, ?_, ?_, ?_, ?_, fun z hz => hz.2⟩⟩
  · intro z hz
    change (G z).1.1 = _
    rw [he (hsub hz)]
  · exact fun z hz => hPinv z (hsub hz)
  · exact fun z hz => hcoeff z (hsub hz)
  · intro z hz i
    change (G z).2.2.1 i = _
    rw [he (hsub hz)]
  · intro z hz
    change (G z).2.2.2 = _
    rw [he (hsub hz)]

end WeakOperator

end LocalCalderon.Global

namespace LocalCalderon.Global
open Set Function Filter TopologicalSpace
open scoped ContDiff Topology Distributions NNReal

variable {n : ℕ} [NeZero n]

def n7Coordinate (y : E n) : ℂ := (y 0 : ℝ)

theorem n7Coordinate_smooth : ContDiff ℝ ∞ (n7Coordinate (n := n)) :=
  Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (0 : Fin n) : E n →L[ℝ] ℝ).contDiff

private def n7TestMul {K : Compacts (E n)} (g : E n → ℂ) (hg : ContDiff ℝ ∞ g)
    (φ : 𝓓_{K}(E n, ℂ)) : 𝓓_{K}(E n, ℂ) :=
  ContDiffMapSupportedIn.of_support_subset (hg.mul φ.contDiff)
    (subset_tsupport _ |>.trans (tsupport_mul_subset_right.trans φ.tsupport_subset))

private theorem n7_testMul_apply {K : Compacts (E n)} (g : E n → ℂ) (hg : ContDiff ℝ ∞ g)
    (φ : 𝓓_{K}(E n, ℂ)) (y : E n) : n7TestMul g hg φ y = g y * φ y := rfl

private theorem n7_exists_fixed_order {K : Compacts (E n)} (L : 𝓓_{K}(E n, ℂ) →L[ℂ] ℂ) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (φ : 𝓓_{K}(E n, ℂ)) M, 0 ≤ M →
      (∀ k ≤ N, ∀ y, ‖iteratedFDeriv ℝ k (φ : E n → ℂ) y‖ ≤ M) → ‖L φ‖ ≤ C * M := by
  let q := (normSeminorm ℂ ℂ).comp L.toLinearMap
  have hq : Continuous q := continuous_norm.comp L.continuous
  obtain ⟨s, C, -, hC⟩ :=
    Seminorm.bound_of_continuous (ContDiffMapSupportedIn.withSeminorms ℂ (E n) ℂ ⊤ K) q hq
  refine ⟨s.sup id, C, C.val_nonneg, fun φ M hM hφ => ?_⟩
  calc
    ‖L φ‖ = q φ := rfl
    _ ≤ (C • s.sup (ContDiffMapSupportedIn.seminorm ℂ (E n) ℂ ⊤ K)) φ := hC φ
    _ ≤ C * M := by
      rw [Seminorm.smul_apply, NNReal.smul_def, smul_eq_mul]
      gcongr
      refine Seminorm.finset_sup_apply_le hM fun i hi => ?_
      exact (ContDiffMapSupportedIn.seminorm_top_le_iff ℂ hM i φ).2
        (fun x _ => hφ i (Finset.le_sup (f := id) hi) x)

private theorem n7_shrinking_cutoff_bound (N : ℕ) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hcχ : HasCompactSupport χ) {K : Compacts (E n)} (φ : 𝓓_{K}(E n, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ (1 : ℝ), ∀ j ≤ N, ∀ y,
      ‖iteratedFDeriv ℝ j (fun x => (n7Coordinate x) ^ (N + 1) *
        (χ (t * x 0) : ℂ) * φ x) y‖ ≤ C / t := by
  let ell : E n →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin n)
  let b : ℝ → ℂ := fun x => (x : ℂ) ^ (N + 1) * (χ x : ℂ)
  let f := b ∘ ell
  let F (t : ℝ) (x : E n) := (t ^ (N + 1))⁻¹ • f (t • x)
  have hb : ContDiff ℝ ∞ b :=
    (Complex.ofRealCLM.contDiff.pow _).mul (Complex.ofRealCLM.contDiff.comp hχ)
  have hbc : HasCompactSupport b := by
    apply hcχ.isCompact.of_isClosed_subset (isClosed_tsupport _)
    exact closure_mono fun x hx hzero => hx (by simp [b, show χ x = 0 from hzero])
  have hf := hb.comp ell.contDiff
  obtain ⟨A, hA, hAb⟩ := hbc.exists_bound_iteratedFDeriv hb N
  obtain ⟨B, hB, hBφ⟩ := φ.hasCompactSupport.exists_bound_iteratedFDeriv φ.contDiff N
  let M := max 1 ‖ell‖
  have hM : 1 ≤ M := le_max_left _ _
  have hMf (j : ℕ) (hj : j ≤ N) (x : E n) :
      ‖iteratedFDeriv ℝ j f x‖ ≤ A * M ^ N := by
    rw [ell.iteratedFDeriv_comp_right hb x (by simp)]
    calc
      _ ≤ ‖iteratedFDeriv ℝ j b (ell x)‖ * ∏ _ : Fin j, ‖ell‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ A * M ^ N := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        gcongr
        · exact hAb j hj _
        · exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans (pow_le_pow_right₀ hM hj)
  have hFs (t : ℝ) : ContDiff ℝ ∞ (F t) :=
    (hf.comp (contDiff_id.const_smul t)).const_smul _
  have heq (t : ℝ) (ht : 0 < t) : F t =
      fun x => (n7Coordinate x) ^ (N + 1) * (χ (t * x 0) : ℂ) := by
    funext x
    have he : ell (t • x) = t * x 0 := rfl
    simp only [F, f, Function.comp_apply, b, he, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_pow, Complex.ofReal_mul, mul_pow, n7Coordinate]
    have ht' : (t : ℂ) ^ (N+1) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 ht.ne')
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ ht', one_mul]
  have hF (t : ℝ) (ht : 1 ≤ t) (j : ℕ) (hj : j ≤ N) (x : E n) :
      ‖iteratedFDeriv ℝ j (F t) x‖ ≤ A * M ^ N / t := by
    have htp : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have hlocal : ContDiffAt ℝ (j : ℕ∞ω) (fun z : E n => f (t • z)) x :=
      ((hf.comp (contDiff_id.const_smul t)).contDiffAt).of_le (by simp)
    unfold F
    rw [iteratedFDeriv_const_smul_apply' hlocal,
      congrFun (iteratedFDeriv_comp_const_smul t (f := f) (i := j) (hf.of_le (by simp))) x]
    simp only [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg htp.le, abs_pow]
    calc
      _ ≤ (t ^ (N+1))⁻¹ * (t ^ N * (A * M ^ N)) := by
        gcongr
        exact hMf j hj (t • x)
      _ = _ := by rw [pow_succ]; field_simp
  refine ⟨A * M ^ N * B * 2 ^ N, by positivity, fun t ht j hj y => ?_⟩
  change ‖iteratedFDeriv ℝ j ((fun x => n7Coordinate x ^ (N + 1) *
    (χ (t * x 0) : ℂ)) * (φ : E n → ℂ)) y‖ ≤ _
  rw [← heq t (lt_of_lt_of_le zero_lt_one ht)]
  apply (norm_iteratedFDeriv_mul_le (hFs t) φ.contDiff y (n := j) (by simp)).trans
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (A * M ^ N / t) * B := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      gcongr
      · exact hF t ht i (by omega) y
      · exact hBφ (j - i) (by omega) y
    _ = (2 : ℝ) ^ j * ((A * M ^ N / t) * B) := by
      simp_rw [mul_assoc]
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow]
      norm_num
    _ ≤ _ := by
      have hpow : (2 : ℝ) ^ j ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) hj
      calc
        _ ≤ (2 : ℝ) ^ N * (A * M ^ N / t * B) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = _ := by ring

/-- Vanishing away from the coordinate hyperplane and finite order force some
power of its defining coordinate to annihilate the functional. -/
private theorem n7_functional_killed_by_normal_power {K : Compacts (E n)}
    (L : 𝓓_{K}(E n, ℂ) →L[ℂ] ℂ)
    (hvan : ∀ φ : 𝓓_{K}(E n, ℂ), (∃ d > (0 : ℝ), ∀ y, |y 0| < d → φ y = 0) → L φ = 0) :
    ∃ k : ℕ, ∀ φ : 𝓓_{K}(E n, ℂ),
      L (n7TestMul (fun y => n7Coordinate y ^ k) (n7Coordinate_smooth.pow k) φ) = 0 := by
  obtain ⟨N, C, hC, hBound⟩ := n7_exists_fixed_order L
  refine ⟨N + 1, fun φ => ?_⟩
  let χ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let g (t : ℝ) (y : E n) := n7Coordinate y ^ (N + 1) * (χ (t * y 0) : ℂ)
  have hg (t : ℝ) : ContDiff ℝ ∞ (g t) :=
    (n7Coordinate_smooth.pow _).mul (Complex.ofRealCLM.contDiff.comp
      (χ.contDiff.comp (contDiff_const.mul (EuclideanSpace.proj (0 : Fin n) : E n →L[ℝ] ℝ).contDiff)))
  let ψ (t : ℝ) := n7TestMul (g t) (hg t) φ
  let f := n7TestMul (fun y => n7Coordinate y ^ (N + 1)) (n7Coordinate_smooth.pow _) φ
  have he (t : ℝ) (ht : 1 ≤ t) : L f = L (ψ t) := by
    rw [← sub_eq_zero, ← map_sub]
    apply hvan
    refine ⟨1 / (2 * t), by positivity, fun y hy => ?_⟩
    have ht' : 0 < t := zero_lt_one.trans_le ht
    have hy' : t * y 0 ∈ _root_.Metric.closedBall (0 : ℝ) (1 / 2) := by
      rw [_root_.Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_mul, abs_of_pos ht']
      rw [lt_div_iff₀ (by positivity : 0 < 2 * t)] at hy
      linarith
    change n7Coordinate y ^ (N + 1) * φ y -
      (n7Coordinate y ^ (N + 1) * (χ (t * y 0) : ℂ)) * φ y = 0
    rw [χ.one_of_mem_closedBall hy', Complex.ofReal_one, mul_one, sub_self]
  obtain ⟨B, hB, hEst⟩ := n7_shrinking_cutoff_bound N χ.contDiff χ.hasCompactSupport φ
  have hnorm : Tendsto (fun t : ℝ => ‖L (ψ t)‖) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds.div_atTop tendsto_id) : Tendsto (fun t : ℝ => (C * B) / t) atTop (𝓝 0))
    · exact Eventually.of_forall fun _ => norm_nonneg _
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      rw [mul_div_assoc]
      exact hBound (ψ t) (B / t) (by positivity) (hEst t ht)
  have hz : ‖L f‖ = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      exact congrArg norm (he t ht))) hnorm
  exact norm_eq_zero.mp hz


theorem n7D_mul {u v : E n → ℂ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (i : Fin n) (y : E n) :
    n7D i (fun z => u z * v z) y =
      n7D i u y * v y + u y * n7D i v y := by
  unfold n7D
  change fderiv ℝ (u * v) y (axis i) = _
  rw [((hu.differentiable (by simp) y).hasFDerivAt.mul
    (hv.differentiable (by simp) y).hasFDerivAt).fderiv]
  change u y * fderiv ℝ v y (axis i) + v y * fderiv ℝ u y (axis i) = _
  ring

theorem n7D_add {u v : E n → ℂ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (i : Fin n) (y : E n) :
    n7D i (fun z => u z + v z) y = n7D i u y + n7D i v y := by
  exact DFunLike.congr_fun (((hu.differentiable (by simp) y).hasFDerivAt.add
    (hv.differentiable (by simp) y).hasFDerivAt).fderiv) (axis i)

theorem n7D_coordinate (i : Fin n) (y : E n) :
    n7D i n7Coordinate y = if i = 0 then 1 else 0 := by
  let ell := Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin n) : E n →L[ℝ] ℝ)
  change fderiv ℝ ell y (axis i) = _
  rw [ell.fderiv]
  by_cases hi : i = 0 <;> simp [ell, axis, hi, eq_comm]

theorem n7D_power_mul {u : E n → ℂ} (hu : ContDiff ℝ ∞ u)
    (k : ℕ) (i : Fin n) (y : E n) :
    n7D i (fun z => n7Coordinate z ^ (k+1) * u z) y =
      (if i = 0 then 1 else 0) * (k+1 : ℕ) * n7Coordinate y ^ k * u y +
        n7Coordinate y ^ (k+1) * n7D i u y := by
  rw [n7D_mul (n7Coordinate_smooth.pow _) hu]
  have h := ((n7Coordinate_smooth.differentiable (by simp) y).hasFDerivAt.pow (k+1)).fderiv
  have he := DFunLike.congr_fun h (axis i)
  have hPow : n7D i (fun z => n7Coordinate z ^ (k+1)) y =
      (k+1 : ℕ) * n7Coordinate y ^ (k+1-1) * n7D i n7Coordinate y := by
    change fderiv ℝ (fun z => n7Coordinate z ^ (k+1)) y (axis i) = _
    rw [he]
    change ((k+1) • n7Coordinate y ^ (k+1-1)) * n7D i n7Coordinate y = _
    rw [nsmul_eq_mul]
  rw [hPow, n7D_coordinate, Nat.add_sub_cancel]
  ring

namespace N7AmbientOp

def normalCoeff (P : N7AmbientOp n) (k : ℕ) (y : E n) : ℂ :=
  -P.invWgt y * (k+1 : ℕ) * (k+2 : ℕ) * P.a 0 0 y

theorem normalCoeff_smooth (P : N7AmbientOp n) (k : ℕ) :
    ContDiff ℝ ∞ (P.normalCoeff k) :=
  ((P.si.neg.mul contDiff_const).mul contDiff_const).mul (P.sa 0 0)

theorem normalCoeff_ne_zero (P : N7AmbientOp n) (k : ℕ) {y : E n}
    (h : P.invWgt y * P.a 0 0 y ≠ 0) : P.normalCoeff k y ≠ 0 := by
  have he : P.normalCoeff k y =
      -(P.invWgt y * P.a 0 0 y) * (k + 1 : ℕ) * (k + 2 : ℕ) := by unfold normalCoeff; ring
  rw [he]
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 h) (Nat.cast_ne_zero.mpr (by omega)))
    (Nat.cast_ne_zero.mpr (by omega))

/-- The action on a normal power has one leading term two powers lower.
All the remaining terms are divisible by the next normal power. -/
theorem app_normal_power (P : N7AmbientOp n) (u : E n → ℂ) (hu : ContDiff ℝ ∞ u) (k : ℕ) :
    ∃ rem : E n → ℂ, ContDiff ℝ ∞ rem ∧ tsupport rem ⊆ tsupport u ∧
      ∀ y, P.app (fun z => n7Coordinate z ^ (k+2) * u z) y =
        n7Coordinate y ^ k * (P.normalCoeff k y * u y) +
          n7Coordinate y ^ (k+1) * rem y := by
  classical
  let s := n7Coordinate (n := n)
  let A (j : Fin n) (y : E n) := (k + 2 : ℕ) * P.a 0 j y * u y
  let U (j : Fin n) := P.flux u j
  have hA (j : Fin n) : ContDiff ℝ ∞ (A j) := (contDiff_const.mul (P.sa 0 j)).mul hu
  have hAs (j : Fin n) : tsupport (A j) ⊆ tsupport u := tsupport_mul_subset_right
  have hU (j : Fin n) := P.flux_smooth hu j
  have hUs (j : Fin n) := P.flux_support u j
  have hflux (j : Fin n) : P.flux (fun z => s z ^ (k+2) * u z) j =
      fun y => s y ^ (k+2) * U j y + s y ^ (k+1) * A j y := by
    funext y
    change (∑ i, P.a i j y *
      (n7D i (fun z => s z ^ (k+1+1) * u z) y + Complex.I * P.α i y *
        (s y ^ (k+1+1) * u y))) = _
    have hDer (i : Fin n) :
        n7D i (fun z => s z ^ (k+1+1) * u z) y =
          (if i = 0 then 1 else 0) * (k+1+1 : ℕ) * s y ^ (k+1) * u y +
            s y ^ (k+1+1) * n7D i u y := n7D_power_mul hu (k+1) i y
    simp_rw [hDer]
    have he (i : Fin n) : P.a i j y *
      ((if i = 0 then 1 else 0) * ↑(k + 1 + 1) * s y ^ (k + 1) * u y +
        s y ^ (k + 1 + 1) * n7D i u y + Complex.I * P.α i y * (s y ^ (k + 1 + 1) * u y)) =
        s y ^ (k + 2) * (P.a i j y * (n7D i u y + Complex.I * P.α i y * u y)) +
        (if i = 0 then s y ^ (k+1) * A j y else 0) := by
      by_cases hi : i = 0
      · subst i
        simp [A]
        ring
      · simp only [ite_eq_right hi, zero_mul, zero_add, add_zero]
        ring
    simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    rfl
  let R (j : Fin n) (y : E n) :=
    (if j = 0 then (k+2 : ℕ) else 0) * U j y +
      s y * n7D j (U j) y + n7D j (A j) y +
      Complex.I * P.α j y * (s y * U j y + A j y)
  have hR (j : Fin n) : ContDiff ℝ ∞ (R j) :=
    (((contDiff_const.mul (hU j)).add
      (n7Coordinate_smooth.mul (n7D_contDiff _ (hU j)))).add
      (n7D_contDiff _ (hA j))).add ((contDiff_const.mul (P.sα j)).mul
      ((n7Coordinate_smooth.mul (hU j)).add (hA j)))
  have hRs (j : Fin n) : tsupport (R j) ⊆ tsupport u := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro y hy
    by_contra hn
    apply hy
    have hzeroU : U j y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hn (hUs j h))
    have hzeroA : A j y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hn (hAs j h))
    have hzeroDU : n7D j (U j) y = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hn (hUs j (n7D_tsupport _ _ h)))
    have hzeroDA : n7D j (A j) y = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hn (hAs j (n7D_tsupport _ _ h)))
    simp [R, hzeroU, hzeroA, hzeroDU, hzeroDA]
  let rem (y : E n) := P.invWgt y *
    (P.wgt y * P.q y * (s y * u y) - ∑ j, R j y)
  have hrem : ContDiff ℝ ∞ rem :=
    P.si.mul (((P.sw.mul P.sq).mul (n7Coordinate_smooth.mul hu)).sub (ContDiff.sum fun j _ => hR j))
  have hremS : tsupport rem ⊆ tsupport u := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro y hy
    by_contra hn
    apply hy
    have hzeroU : u y = 0 := image_eq_zero_of_notMem_tsupport hn
    have hzeroR (j : Fin n) : R j y = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hn (hRs j h))
    simp [rem, hzeroU, hzeroR]
  refine ⟨rem, hrem, hremS, fun y => ?_⟩
  have hdiv (j : Fin n) :
      n7D j (P.flux (fun z => s z ^ (k+2) * u z) j) y +
        Complex.I * P.α j y * P.flux (fun z => s z ^ (k+2) * u z) j y =
      (if j = 0 then (k+1 : ℕ) * s y ^ k * A j y else 0) + s y ^ (k+1) * R j y := by
    rw [hflux, n7D_add ((n7Coordinate_smooth.pow (k+2)).mul (hU j))
      ((n7Coordinate_smooth.pow (k+1)).mul (hA j))]
    have e₁ := n7D_power_mul (hU j) (k+1) j y
    have e₂ := n7D_power_mul (hA j) k j y
    change n7D j (fun z => s z ^ (k+2) * U j z) y = _ at e₁
    change n7D j (fun z => s z ^ (k+1) * A j z) y = _ at e₂
    rw [e₁, e₂]
    by_cases hj : j = 0 <;> simp [hj, R, pow_succ] <;> ring
  change P.invWgt y * (P.wgt y * P.q y * (s y ^ (k+2) * u y) -
    ∑ j, (n7D j (P.flux (fun z => s z ^ (k+2) * u z) j) y +
      Complex.I * P.α j y * P.flux (fun z => s z ^ (k+2) * u z) j y)) = _
  simp_rw [hdiv, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ← Finset.mul_sum]
  unfold rem normalCoeff A
  simp only [pow_succ]
  ring

end N7AmbientOp


private def n7TestPow {K : Compacts (E n)} (k : ℕ) (φ : 𝓓_{K}(E n, ℂ)) :
    𝓓_{K}(E n, ℂ) :=
  n7TestMul (fun y => n7Coordinate y ^ k) (n7Coordinate_smooth.pow k) φ

private def n7TestApp {K : Compacts (E n)} (P : N7AmbientOp n) (φ : 𝓓_{K}(E n, ℂ)) :
    𝓓_{K}(E n, ℂ) :=
  ContDiffMapSupportedIn.of_support_subset (P.app_smooth φ.contDiff)
    ((subset_tsupport _).trans ((P.app_support φ).trans φ.tsupport_subset))

private theorem n7_testMul_surjective {K : Compacts (E n)} {O : Set (E n)}
    (hO : IsOpen O) (hK : (K : Set (E n)) ⊆ O) {g : E n → ℂ}
    (hg : ContDiff ℝ ∞ g) (hg₀ : ∀ y ∈ O, g y ≠ 0) :
    Function.Surjective (n7TestMul (K := K) g hg) := by
  intro φ
  obtain ⟨G, hG, _, _, _, hEq⟩ :=
    (hg.contDiffOn.inv hg₀).exists_contDiff_eventuallyEq_on_isCompact K.isCompact hO hK
  refine ⟨n7TestMul G hG φ, ContDiffMapSupportedIn.ext fun y => ?_⟩
  change g y * (G y * φ y) = φ y
  by_cases hy : y ∈ K
  · rw [(hEq y hy).eq_of_nhds, Pi.inv_apply, ← mul_assoc, mul_inv_cancel₀ (hg₀ y (hK hy)), one_mul]
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hy (φ.tsupport_subset h)), mul_zero, mul_zero]

/-- A functional supported on the coordinate face and satisfying transposition
against all Dirichlet tests with double normal vanishing is zero. -/
private theorem n7_face_functional_eq_zero {K : Compacts (E n)}
    (L : 𝓓_{K}(E n, ℂ) →L[ℂ] ℂ)
    (hvan : ∀ φ : 𝓓_{K}(E n, ℂ), (∃ d > (0 : ℝ), ∀ y, |y 0| < d → φ y = 0) → L φ = 0)
    (P : N7AmbientOp n) {O : Set (E n)} (hO : IsOpen O) (hK : (K : Set (E n)) ⊆ O)
    (hp : ∀ y ∈ O, P.invWgt y * P.a 0 0 y ≠ 0)
    (ht : ∀ (k : ℕ) (φ : 𝓓_{K}(E n, ℂ)), L (n7TestApp P (n7TestPow (k+2) φ)) = 0) :
    L = 0 := by
  obtain ⟨N, hN⟩ := n7_functional_killed_by_normal_power L hvan
  have hstep (k : ℕ) (hk : ∀ φ : 𝓓_{K}(E n, ℂ), L (n7TestPow (k+1) φ) = 0)
      (φ : 𝓓_{K}(E n, ℂ)) : L (n7TestPow k φ) = 0 := by
    obtain ⟨ψ, hψ⟩ := n7_testMul_surjective hO hK (P.normalCoeff_smooth k)
      (fun y hy => P.normalCoeff_ne_zero k (hp y hy)) φ
    obtain ⟨r, hr, hrS, hrE⟩ := P.app_normal_power ψ ψ.contDiff k
    let r' : 𝓓_{K}(E n, ℂ) :=
      ContDiffMapSupportedIn.of_support_subset hr
        ((subset_tsupport _).trans (hrS.trans ψ.tsupport_subset))
    have he : n7TestApp P (n7TestPow (k+2) ψ) = n7TestPow k φ + n7TestPow (k+1) r' := by
      apply ContDiffMapSupportedIn.ext
      intro y
      have eψ := congrArg (fun a : 𝓓_{K}(E n, ℂ) => a y) hψ
      change P.normalCoeff k y * ψ y = φ y at eψ
      change P.app (fun z => n7Coordinate z ^ (k+2) * ψ z) y =
        n7Coordinate y ^ k * φ y + n7Coordinate y ^ (k+1) * r y
      rw [hrE y, eψ]
    have h := ht k ψ
    rwa [he, map_add, hk r', add_zero] at h
  have h0 : ∀ φ : 𝓓_{K}(E n, ℂ), L (n7TestPow 0 φ) = 0 :=
    Nat.decreasingInduction (motive := fun k _ => ∀ φ : 𝓓_{K}(E n, ℂ), L (n7TestPow k φ) = 0)
      (fun k _ h => hstep k h) hN (Nat.zero_le N)
  ext φ
  have he : n7TestPow 0 φ = φ :=
    ContDiffMapSupportedIn.ext fun y => by change n7Coordinate y ^ 0 * φ y = _; simp
  change L φ = 0
  simpa only [he] using h0 φ

end LocalCalderon.Global

namespace LocalCalderon.Global
open Set Function Filter MeasureTheory TopologicalSpace SmoothDens
open scoped ContDiff Manifold Topology Distributions ENNReal NNReal

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

local notation "J" => 𝓡∂ (m + 1)
local notation "Cc" => 𝓘(ℝ, ℂ)

private def n7HalfPatchChart (p : M) {K : Compacts (E (m + 1))}
    (hK : (K : Set (E (m + 1))) ∩ range J ⊆ (extChartAt J p).target) :
    𝓓_{K}(E (m + 1), ℂ) →ₗ[ℂ] smoothScalars (m + 1) M where
  toFun φ := ⟨pull p φ, contMDiff_pull_half p φ.contDiff φ.hasCompactSupport
    ((inter_subset_inter_left _ φ.tsupport_subset).trans hK)⟩
  map_add' φ ψ := by
    apply Subtype.ext
    funext x
    change pull p (⇑φ + ⇑ψ) x = pull p φ x + pull p ψ x
    unfold pull
    by_cases h : x ∈ (extChartAt J p).source
    · rw [indicator_of_mem h, indicator_of_mem h, indicator_of_mem h]
      rfl
    · simp only [indicator_of_notMem h, add_zero]
  map_smul' z φ := by
    apply Subtype.ext
    funext x
    change pull p (z • ⇑φ) x = z * pull p φ x
    unfold pull
    by_cases h : x ∈ (extChartAt J p).source
    · rw [indicator_of_mem h, indicator_of_mem h]
      rfl
    · simp only [indicator_of_notMem h, mul_zero]

/-- Extension of compact chart tests is a continuous map into the global load space. -/
private theorem n7_exists_halfPatchChartLp {μ : Measure M} [IsFiniteMeasure μ] (p : M)
    {K : Compacts (E (m + 1))} (hK : (K : Set (E (m + 1))) ∩ range J ⊆ (extChartAt J p).target) :
    ∃ V : 𝓓_{K}(E (m + 1), ℂ) →L[ℂ] Lp ℂ 2 μ,
      ∀ f, (V f : M → ℂ) =ᵐ[μ] (n7HalfPatchChart p hK f : M → ℂ) := by
  let F := n7HalfPatchChart p hK
  let f0 (f : 𝓓_{K}(E (m + 1), ℂ)) := (F f : M → ℂ)
  have hf (f) : MemLp (f0 f) 2 μ :=
    (show ContMDiff J Cc ∞ (f0 f) from (F f).2).continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let V : 𝓓_{K}(E (m + 1), ℂ) →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := fun f => (hf f).toLp _
      map_add' := fun f g => by simp only [f0, map_add]; exact MemLp.toLp_add (hf f) (hf g)
      map_smul' := fun c f => by
        simp only [f0, map_smul, RingHom.id_apply]; exact MemLp.toLp_const_smul c (hf f) }
  let p0 := ContDiffMapSupportedIn.seminorm ℂ (E (m + 1)) ℂ ⊤ K 0
  let C : ℝ≥0 := ((μ univ) ^ ((2 : ℝ≥0∞).toReal)⁻¹).toNNReal
  have hbound (f : 𝓓_{K}(E (m + 1), ℂ)) : ‖V f‖ ≤ (C : ℝ) * p0 f := by
    have hb (x : M) : ‖f0 f x‖ ≤ p0 f := by
      change ‖pull p f x‖ ≤ _
      unfold pull
      by_cases hx : x ∈ (extChartAt J p).source
      · rw [indicator_of_mem hx]
        exact ContDiffMapSupportedIn.norm_apply_le_seminorm ℂ
      · rw [indicator_of_notMem hx, norm_zero]
        exact apply_nonneg p0 f
    have h := eLpNorm_le_of_ae_bound (μ := μ) (p := 2) (hf f).aestronglyMeasurable
      (Eventually.of_forall hb)
    change ‖(hf f).toLp (f0 f)‖ ≤ _
    dsimp only [C]
    rw [Lp.norm_toLp, ← ENNReal.toReal_ofReal (apply_nonneg p0 f), ENNReal.coe_toNNReal_eq_toReal,
      ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top ?_ ENNReal.ofReal_ne_top) h
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
  have hcont : Continuous V := by
    apply WithSeminorms.continuous_of_continuous_comp (norm_withSeminorms ℂ (Lp ℂ 2 μ))
    intro i
    apply Seminorm.continuous_of_le (q := C • p0)
    · exact ((ContDiffMapSupportedIn.withSeminorms ℂ (E (m + 1)) ℂ ⊤ K).continuous_seminorm 0).const_smul _
    · exact hbound
  exact ⟨⟨V, hcont⟩, fun f => (hf f).coeFn_toLp⟩



end LocalCalderon.Global

namespace LocalCalderon.Global

section HalfChartFunctional

open Set Function Filter TopologicalSpace SmoothDens MeasureTheory
open scoped ENNReal ContDiff Manifold Topology Distributions

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

local notation "J" => 𝓡∂ (m + 1)
local notation "Cc" => 𝓘(ℝ, ℂ)

private theorem n7_response_eq_of_weak {g : Metric (m + 1) M} {μ : Measure M}
    (hμ : MetricVolume g μ) {A : Form (m + 1) M} (hA : SmoothForm A)
    {q : M → ℂ} (hq : ContMDiff J Cc ∞ q) (hinj : DirichletInjective g μ A q)
    (R : smoothScalars (m + 1) M →ₗ[ℂ] smoothScalars (m + 1) M)
    (hR : ∀ F, WeakDirichlet g μ A q (R F : M → ℂ) (dform (R F : M → ℂ)) F)
    (F u : smoothScalars (m + 1) M) (hu : WeakDirichlet g μ A q (u : M → ℂ) (dform (u : M → ℂ)) F) :
    R F = u := by
  have : IsFiniteMeasure μ := hμ.isFiniteMeasure
  have : μ.IsOpenPosMeasure := ⟨fun V hV hne => (hμ.pos_of_isOpen hV hne).ne'⟩
  have hqLp : MemLp q ⊤ μ := hq.continuous.memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hF : MemLp (F : M → ℂ) 2 μ := F.2.continuous.memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  obtain ⟨S, hS⟩ := G11.exists_dirichletInverse hμ hA hqLp hinj
  have he := EventuallyEq.trans (hS F hF _ _ (hR F)).symm (hS F hF _ _ hu)
  exact Subtype.ext ((R F).2.continuous.ae_eq_iff_eq μ u.2.continuous |>.1 he)

private theorem n7_halfChart_functional_eq_zero {g : Metric (m + 1) M} {μ : Measure M}
    (hμ : MetricVolume g μ) {A : Form (m + 1) M} (hA : SmoothForm A)
    {q : M → ℂ} (hq : ContMDiff J Cc ∞ q) (hinj : DirichletInjective g μ A q)
    (R : smoothScalars (m + 1) M →ₗ[ℂ] smoothScalars (m + 1) M)
    (hR : ∀ F, WeakDirichlet g μ A q (R F : M → ℂ) (dform (R F : M → ℂ)) F)
    (s : Finset M) (T : N7RawData (n := m + 1) s →ₗ[ℂ] ℂ)
    (hvan : ∀ F : smoothScalars (m + 1) M, tsupport (F : M → ℂ) ⊆ (J).interior M →
      T (n7RawJetMap s (R F)) = 0)
    {p : M} (C : N7ChartOp g A q p) {K : Compacts (E (m + 1))} (hK : (K : Set (E (m + 1))) ⊆ C.O)
    (hsq : ∀ (k : ℕ) (φ : 𝓓_{K}(E (m + 1), ℂ)),
      let hK' := (inter_subset_inter_left _ hK).trans C.target
      T (n7RawJetMap s (n7HalfPatchChart p hK' (n7TestPow (k+2) φ))) = 0) :
    ∀ φ : 𝓓_{K}(E (m + 1), ℂ),
      T (n7RawJetMap s (R (n7HalfPatchChart p ((inter_subset_inter_left _ hK).trans C.target) φ))) = 0 := by
  let e := extChartAt J p
  let hK' := (inter_subset_inter_left _ hK).trans C.target
  let F := n7HalfPatchChart p hK'
  have : IsFiniteMeasure μ := hμ.isFiniteMeasure
  have : BaireSpace 𝓓_{K}(E (m + 1), ℂ) := ContDiffMapSupportedIn.instBaireSpace
  have : BarrelledSpace ℂ 𝓓_{K}(E (m + 1), ℂ) := BaireSpace.instBarrelledSpace
  obtain ⟨V, hV⟩ := n7_exists_halfPatchChartLp (μ := μ) p hK'
  obtain ⟨S, hS⟩ := exists_responseLpCLM hμ hA hq hinj R hR F V hV
  obtain ⟨Jmap, hJmap⟩ := n7_rawJet_controlled_by_lp hμ (R.comp F) S hS s
  let L := T.toContinuousLinearMap.comp Jmap
  have hL (φ : 𝓓_{K}(E (m + 1), ℂ)) : L φ = T (n7RawJetMap s (R (F φ))) :=
    congrArg T (hJmap φ)
  have hvan' (φ : 𝓓_{K}(E (m + 1), ℂ))
      (hface : ∃ d > (0 : ℝ), ∀ y, |y 0| < d → φ y = 0) : L φ = 0 := by
    rw [hL]
    apply hvan
    obtain ⟨d, hd, hd0⟩ := hface
    have ht : tsupport φ ⊆ {y | d ≤ |y 0|} :=
      closure_minimal (fun y hy => not_lt.mp (fun h => hy (hd0 y h)))
        (isClosed_le continuous_const ((EuclideanSpace.proj (0 : Fin (m + 1))).continuous.abs))
    intro x hx
    have htφ := (inter_subset_inter_left _ φ.tsupport_subset).trans hK'
    obtain ⟨y, hy, rfl⟩ := pull_tsupport_half_image p φ.hasCompactSupport htφ hx
    rw [← (J).compl_boundary]
    intro hb
    have hyT := htφ hy
    have hn := G10a.frontier_range_zero (G2.extChart_boundary_mem_frontier p (e.map_target hyT) hb)
    rw [e.right_inv hyT] at hn
    have he : d ≤ |y 0| := ht hy.1
    rw [show y 0 = 0 from hn, abs_zero] at he
    exact hd.not_ge he
  have htrans (k : ℕ) (φ : 𝓓_{K}(E (m + 1), ℂ)) :
      L (n7TestApp C.P (n7TestPow (k+2) φ)) = 0 := by
    let ψ := n7TestPow (k+2) φ
    have h := n7_weakDirichlet_pull_chartOp hμ C ψ.contDiff ψ.hasCompactSupport
      (ψ.tsupport_subset.trans hK) (fun y hy => by
        change n7Coordinate y ^ (k+2) * φ y = 0
        simp [n7Coordinate, hy, zero_pow (by omega : k + 2 ≠ 0)])
    have hEq : R (F (n7TestApp C.P ψ)) = F ψ :=
      n7_response_eq_of_weak hμ hA hq hinj R hR _ _ h
    rw [hL, hEq]
    exact hsq k φ
  have hzero := n7_face_functional_eq_zero L hvan' C.P C.open_O hK C.principal_nonzero htrans
  intro φ
  rw [← hL, hzero]
  rfl

end HalfChartFunctional


section FaceJets

open Set Function Filter TopologicalSpace SmoothDens MeasureTheory
open scoped ENNReal ContDiff Manifold Topology Distributions

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

local notation "J" => 𝓡∂ (m + 1)
local notation "Cc" => 𝓘(ℝ, ℂ)

open Classical in
private theorem n7_rawJetMap_eq_single_of_nearby_zero (s : Finset M)
    (p : {p // p ∈ s}) (u : smoothScalars (m + 1) M)
    (h : ∀ q : {q // q ∈ s}, q ≠ p → (u : M → ℂ) =ᶠ[𝓝 q.val] 0) :
    n7RawJetMap s u = Pi.single p (n7RawJetMap s u p) := by
  classical
  funext q
  by_cases hq : q = p
  · subst q
    rw [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hq]
    obtain ⟨h₁, h₂⟩ := n7_chart_jets_congr (n := m + 1) (h q hq)
    have he : n7RawJet s (u : M → ℂ) q = n7RawJet (n := m + 1) s 0 q := by
      by_cases hi : q.val ∈ (J).interior M
      · simp only [n7RawJet, ite_eq_left hi]
        exact Prod.ext (h q hq).eq_of_nhds (funext fun i => h₁ i.val)
      · simp only [n7RawJet, ite_eq_right hi]
        exact Prod.ext (h₁ 0) (funext fun i => h₂ 0 i.val)
    exact he.trans (congrFun ((n7RawJetMap s).map_zero) q)

private theorem n7_pull_chart_jets (p : M) {φ : E (m + 1) → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    (∀ i, n7ChartPartial (pull p φ) p i (extChartAt J p p) = n7D i φ (extChartAt J p p)) ∧
    (∀ i j, n7ChartSecond (pull p φ) p i j = n7D j (n7D i φ) (extChartAt J p p)) := by
  let e := extChartAt J p
  let y := e p
  have hyE : y ∈ e.target := e.map_source (mem_extChartAt_source p)
  have hyJ : y ∈ range J := extChartAt_target_subset_range p hyE
  obtain ⟨O, hO, hOT⟩ := extChartAt_target_eq_inter (m := m) (M := M) p
  have he : pull p φ ∘ e.symm =ᶠ[𝓝[range J] y] φ := by
    have hT : e.target ∈ 𝓝[range J] y := by
      rw [hOT]
      exact inter_mem (nhdsWithin_le_nhds (hO.mem_nhds (hOT ▸ hyE).1)) self_mem_nhdsWithin
    filter_upwards [hT] with z hz
    change pull p φ (e.symm z) = φ z
    rw [pull_apply_of_mem p φ (e.map_target hz), e.right_inv hz]
  have hD (i : Fin (m + 1)) :
      n7ChartPartial (pull p φ) p i =ᶠ[𝓝[range J] y] n7D i φ := by
    filter_upwards [he.fderivWithin (𝕜 := ℝ), self_mem_nhdsWithin] with z hzD hzJ
    change fderivWithin ℝ (pull p φ ∘ e.symm) (range J) z (axis i) = _
    rw [show fderivWithin ℝ (pull p φ ∘ e.symm) (range J) z =
      fderivWithin ℝ φ (range J) z from hzD]
    exact congrFun (congrArg DFunLike.coe
      ((hφ.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt.fderivWithin ((J).uniqueDiffOn z hzJ)))
      (axis i)
  refine ⟨fun i => (hD i).self_of_nhdsWithin hyJ, fun i j => ?_⟩
  change fderivWithin ℝ (n7ChartPartial (pull p φ) p i) (range J) y (axis j) = _
  rw [(hD i).fderivWithin_eq_of_mem hyJ]
  exact congrFun (congrArg DFunLike.coe
    (((n7D_contDiff i hφ).differentiable (by simp) y).hasFDerivAt.hasFDerivWithinAt.fderivWithin
      ((J).uniqueDiffOn y hyJ))) (axis j)

end FaceJets

section NormalPowers

open Set
open scoped ContDiff

variable {n : ℕ} [NeZero n]

private theorem n7_normal_power_raw_two {φ : E n → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (k : ℕ) {y : E n} (hy : y 0 = 0) :
    n7D 0 (fun z => n7Coordinate z ^ (k+2) * φ z) y = 0 ∧
    ∀ i : Fin n, i ≠ 0 → n7D i (n7D 0 (fun z => n7Coordinate z ^ (k+2) * φ z)) y = 0 := by
  have hs : n7Coordinate y = 0 := by simp [n7Coordinate, hy]
  have hder : n7D 0 (fun z => n7Coordinate z ^ (k+2) * φ z) = fun z =>
      n7Coordinate z ^ (k+1) * ((k+2 : ℕ) * φ z) + n7Coordinate z ^ (k+2) * n7D 0 φ z := by
    funext z
    rw [n7D_power_mul hφ (k+1)]
    simp
    ring
  constructor
  · rw [hder]
    simp [hs, zero_pow (by omega : k+1 ≠ 0), zero_pow (by omega : k+2 ≠ 0)]
  · intro i hi
    rw [hder, n7D_add ((n7Coordinate_smooth.pow (k+1)).mul (contDiff_const.mul hφ))
      ((n7Coordinate_smooth.pow (k+2)).mul (n7D_contDiff _ hφ)),
      n7D_power_mul (_ : ContDiff ℝ ∞ (fun z => (k+2 : ℕ) * φ z)) k,
      n7D_power_mul (n7D_contDiff _ hφ) (k+1)]
    · simp [hi, hs, zero_pow (by omega : k+1 ≠ 0), zero_pow (by omega : k+2 ≠ 0)]
    · exact contDiff_const.mul hφ

private theorem n7_normal_times_raw {φ : E n → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {y : E n} (hy : y 0 = 0) :
    n7D 0 (fun z => n7Coordinate z * φ z) y = φ y ∧
    ∀ i : Fin n, i ≠ 0 → n7D i (n7D 0 (fun z => n7Coordinate z * φ z)) y = n7D i φ y := by
  have hder : n7D 0 (fun z => n7Coordinate z * φ z) =
      fun z => φ z + n7Coordinate z * n7D 0 φ z := by
    funext z
    rw [n7D_mul n7Coordinate_smooth hφ, n7D_coordinate]
    simp
  have hs : n7Coordinate y = 0 := by simp [n7Coordinate, hy]
  constructor
  · simp [hder, hs]
  · intro i hi
    rw [hder, n7D_add hφ (n7Coordinate_smooth.mul (n7D_contDiff _ hφ)),
      n7D_mul n7Coordinate_smooth (n7D_contDiff _ hφ), n7D_coordinate]
    simp [hi, hs]

end NormalPowers


section PrescribeJet

open Set Function Filter TopologicalSpace
open scoped ContDiff Topology Distributions

variable {n : ℕ} [NeZero n]

private theorem n7_supported_ambient_firstJet {y : E n} {r : ℝ} (hr : 0 < r)
    (z : ℂ) (d : Fin n → ℂ) :
    ∃ φ : 𝓓_{⟨_root_.Metric.closedBall y r, ProperSpace.isCompact_closedBall _ _⟩}(E n, ℂ),
      φ y = z ∧ ∀ i, n7D i φ y = d i := by
  obtain ⟨χ, hχ, _, he, hc, hs⟩ := (isCompact_singleton (x := y)).exists_contDiff_cutoff_eventuallyEq_one
    _root_.Metric.isOpen_ball (singleton_subset_iff.mpr (_root_.Metric.mem_ball_self hr))
  let L : E n →L[ℝ] ℂ :=
    ∑ i, d i • (Complex.ofRealCLM.comp (EuclideanSpace.proj i : E n →L[ℝ] ℝ))
  have hL (i : Fin n) : L (axis i) = d i := by
    classical
    have hTerm (j : Fin n) :
        (d j • Complex.ofRealCLM.comp (EuclideanSpace.proj j : E n →L[ℝ] ℝ)) (axis i) =
          if j = i then d i else 0 := by
      change d j * ((axis i : E n) j : ℂ) = _
      by_cases h : j = i
      · subst j
        simp [axis]
      · simp [axis, h, Ne.symm h]
    simp [L, hTerm]
  let f (x : E n) := z + L (x - y)
  have hf : ContDiff ℝ ∞ f :=
    contDiff_const.add (L.contDiff.comp (contDiff_id.sub contDiff_const))
  have hfD : HasFDerivAt f L y := by
    simpa [f] using (L.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const y)).const_add z
  let g (x : E n) := (χ x : ℂ) * f x
  have hg : ContDiff ℝ ∞ g := (Complex.ofRealCLM.contDiff.comp hχ).mul hf
  have hG : tsupport g ⊆ _root_.Metric.closedBall y r := by
    have hχ' : tsupport (fun x => (χ x : ℂ)) ⊆ tsupport χ :=
      closure_mono fun x hx hx0 => hx (by simp [show χ x = 0 from hx0])
    exact tsupport_mul_subset_left.trans (hχ'.trans (hs.trans _root_.Metric.ball_subset_closedBall))
  let φ : 𝓓_{⟨_root_.Metric.closedBall y r, ProperSpace.isCompact_closedBall _ _⟩}(E n, ℂ) :=
    ContDiffMapSupportedIn.of_support_subset hg ((subset_tsupport _).trans hG)
  have heq : g =ᶠ[𝓝 y] f :=
    (he y (mem_singleton y)).mono fun x hx => by simp [g, show χ x = 1 from hx]
  refine ⟨φ, ?_, fun i => ?_⟩
  · change g y = z
    simp [heq.eq_of_nhds, f]
  · change fderiv ℝ g y (axis i) = _
    rw [heq.fderiv_eq, hfD.fderiv, hL]

end PrescribeJet

section FaceSample

open Set Function Filter TopologicalSpace SmoothDens MeasureTheory
open scoped ENNReal ContDiff Manifold Topology Distributions

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

local notation "J" => 𝓡∂ (m + 1)
local notation "Cc" => 𝓘(ℝ, ℂ)

open Classical in
private theorem n7_face_sample_vanishes {g : Metric (m + 1) M} {μ : Measure M}
    (hμ : MetricVolume g μ) {A : Form (m + 1) M} (hA : SmoothForm A)
    {q : M → ℂ} (hq : ContMDiff J Cc ∞ q) (hinj : DirichletInjective g μ A q)
    (R : smoothScalars (m + 1) M →ₗ[ℂ] smoothScalars (m + 1) M)
    (hR : ∀ F, WeakDirichlet g μ A q (R F : M → ℂ) (dform (R F : M → ℂ)) F)
    (s : Finset M) (T : N7RawData (n := m + 1) s →ₗ[ℂ] ℂ)
    (hvan : ∀ F : smoothScalars (m + 1) M, tsupport (F : M → ℂ) ⊆ (J).interior M →
      T (n7RawJetMap s (R F)) = 0)
    (p : {p // p ∈ s}) (hp : p.val ∈ (J).boundary M)
    (j : ℂ × (N7Directions (n := m + 1) p.val → ℂ)) :
    T (Pi.single p j) = 0 := by
  classical
  let e := extChartAt J p.val
  let y := e p.val
  have hy0 : y 0 = 0 := G10a.frontier_range_zero
    (G2.extChart_boundary_mem_frontier p.val (mem_extChartAt_source p.val) hp)
  have hpi : p.val ∉ (J).interior M := by
    rw [← (J).compl_boundary]
    exact not_not_intro hp
  obtain ⟨C⟩ := n7_exists_chartOp g hA hq p.val
  let V := ((s : Set M) \ {p.val})ᶜ
  have hV : IsOpen V := (s.finite_toSet.sdiff.isClosed).isOpen_compl
  have hv : p.val ∈ V := fun h => h.2 rfl
  have hpre : e.symm ⁻¹' V ∈ 𝓝 y :=
    (continuousAt_extChartAt_symm (I := J) p.val).preimage_mem_nhds (by
      change V ∈ 𝓝 (e.symm y)
      rw [e.left_inv (mem_extChartAt_source p.val)]
      exact hV.mem_nhds hv)
  obtain ⟨r, hr, hrsub⟩ := _root_.Metric.mem_nhds_iff.mp (inter_mem (C.open_O.mem_nhds C.mem_O) hpre)
  let K : Compacts (E (m + 1)) := ⟨_root_.Metric.closedBall y (r / 2), ProperSpace.isCompact_closedBall _ _⟩
  have hKsub : (K : Set (E (m + 1))) ⊆ C.O ∩ e.symm ⁻¹' V :=
    (_root_.Metric.closedBall_subset_ball (by linarith : r / 2 < r)).trans hrsub
  have hK : (K : Set (E (m + 1))) ⊆ C.O := hKsub.trans inter_subset_left
  let hK' : (K : Set (E (m + 1))) ∩ range J ⊆ e.target :=
    (inter_subset_inter_left _ hK).trans C.target
  let F := n7HalfPatchChart p.val hK'
  have hsep (φ : 𝓓_{K}(E (m + 1), ℂ)) : tsupport (F φ : M → ℂ) ⊆ V :=
    (pull_tsupport_half_image p.val φ.hasCompactSupport
      ((inter_subset_inter_left _ φ.tsupport_subset).trans hK')).trans
      (fun x ⟨z, hz, hx⟩ => hx ▸ (hKsub (φ.tsupport_subset hz.1)).2)
  have hsingle (φ : 𝓓_{K}(E (m + 1), ℂ)) :
      n7RawJetMap s (F φ) = Pi.single p (n7RawJetMap s (F φ) p) := by
    apply n7_rawJetMap_eq_single_of_nearby_zero
    intro t ht
    apply notMem_tsupport_iff_eventuallyEq.1
    intro h
    exact hsep φ h ⟨t.property, fun eq => ht (Subtype.ext eq)⟩
  have hAt (φ : 𝓓_{K}(E (m + 1), ℂ)) :
      n7RawJetMap s (F φ) p =
        (n7D 0 φ y, fun i => n7D i.val (n7D 0 φ) y) := by
    change n7RawJet s (pull p.val φ) p = _
    simp only [n7RawJet, ite_eq_right hpi]
    obtain ⟨h₁, h₂⟩ := n7_pull_chart_jets p.val φ.contDiff
    exact Prod.ext (h₁ 0) (funext fun i => h₂ 0 i.val)
  have hsq (k : ℕ) (φ : 𝓓_{K}(E (m + 1), ℂ)) :
      T (n7RawJetMap s (F (n7TestPow (k+2) φ))) = 0 := by
    rw [hsingle, hAt]
    obtain ⟨h₀, h₁⟩ := n7_normal_power_raw_two φ.contDiff k hy0
    have he : (n7D 0 (n7TestPow (k+2) φ) y,
        fun i : N7Directions (n := m + 1) p.val => n7D i.val (n7D 0 (n7TestPow (k+2) φ)) y) = 0 := by
      refine Prod.ext h₀ (funext fun i => ?_)
      exact h₁ i.val (i.2.resolve_right hpi)
    rw [he, Pi.single_zero, map_zero]
  have hzero := n7_halfChart_functional_eq_zero hμ hA hq hinj R hR s T hvan C hK hsq
  let d (i : Fin (m + 1)) := if hi : i ≠ 0 then j.2 ⟨i, Or.inl hi⟩ else 0
  obtain ⟨φ, hφ₀, hφ₁⟩ := n7_supported_ambient_firstJet (y := y)
    (r := r/2) (by positivity) j.1 d
  let ψ := n7TestPow 1 φ
  have hbc (z : E (m + 1)) (hz : z 0 = 0) : ψ z = 0 := by
    change n7Coordinate z ^ 1 * φ z = 0
    simp [n7Coordinate, hz]
  have h := n7_weakDirichlet_pull_chartOp hμ C ψ.contDiff ψ.hasCompactSupport
    (ψ.tsupport_subset.trans hK) hbc
  have hEq : R (F (n7TestApp C.P ψ)) = F ψ :=
    n7_response_eq_of_weak hμ hA hq hinj R hR _ _ h
  have hT := hzero (n7TestApp C.P ψ)
  change T (n7RawJetMap s (R (F (n7TestApp C.P ψ)))) = 0 at hT
  rw [hEq, hsingle, hAt] at hT
  obtain ⟨e₀, e₁⟩ := n7_normal_times_raw φ.contDiff hy0
  have hj : (n7D 0 ψ y, fun i : N7Directions (n := m + 1) p.val =>
      n7D i.val (n7D 0 ψ) y) = j := by
    have he : (ψ : E (m + 1) → ℂ) = fun z => n7Coordinate z * φ z :=
      funext fun z => by change n7Coordinate z ^ 1 * φ z = _; rw [pow_one]
    simp_rw [he]
    refine Prod.ext (e₀.trans hφ₀) (funext fun i => ?_)
    change n7D i.val (n7D 0 (fun z => n7Coordinate z * φ z)) y = j.2 i
    rw [e₁ _ (i.2.resolve_right hpi), hφ₁]
    have hi : i.val ≠ 0 := i.2.resolve_right hpi
    simp only [d, dite_eq_left hi]
  simpa only [hj] using hT

end FaceSample


section RawSurjectivity

open Set Function Filter TopologicalSpace MeasureTheory
open scoped ENNReal ContDiff Manifold Topology Distributions

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

local notation "J" => 𝓡∂ (m + 1)
local notation "Cc" => 𝓘(ℝ, ℂ)

theorem n7_raw_jet_interpolation_succ (hn : 2 ≤ m + 1) {g : Metric (m + 1) M} {μ : Measure M}
    (hμ : MetricVolume g μ) {A : Form (m + 1) M} (hA : SmoothForm A)
    {q : M → ℂ} (hq : ContMDiff J Cc ∞ q) (hinj : DirichletInjective g μ A q)
    (R : smoothScalars (m + 1) M →ₗ[ℂ] smoothScalars (m + 1) M)
    (hR : ∀ F, WeakDirichlet g μ A q (R F : M → ℂ) (dform (R F : M → ℂ)) F)
    (s : Finset M) {E₀ : Set M} (hE₀ : IsOpen E₀) (hne : E₀.Nonempty)
    (hEi : E₀ ⊆ (J).interior M) :
    Function.Surjective fun F : supportedSmoothScalars (m+1) M E₀ =>
      n7RawJetMap s (R F) := by
  classical
  let L := (n7RawJetMap s).comp (R.comp (supportedSmoothScalars (m + 1) M E₀).subtype)
  change Function.Surjective ⇑L
  refine surjective_of_trivial_annihilator (V := supportedSmoothScalars (m+1) M E₀)
    (W := N7RawData (n := m+1) s) L ?_
  intro T hT
  have hZ := n7_interior_localZeroSet hn hμ hA hq hinj R hR s T hE₀ hne hEi hT
  have hvan (F : smoothScalars (m + 1) M) (hF : tsupport (F : M → ℂ) ⊆ (J).interior M) :
      T (n7RawJetMap s (R F)) = 0 :=
    n7_localZeroSet_vanishes_on_supported (T.comp ((n7RawJetMap s).comp R)) F (hF.trans hZ)
  apply LinearMap.ext
  intro j
  change T j = 0
  rw [← Finset.univ_sum_single j, map_sum]
  apply Finset.sum_eq_zero
  intro p _
  by_cases hp : p.val ∈ (J).interior M
  · let V := ((s : Set M) \ {p.val})ᶜ
    have hV : IsOpen V := (s.finite_toSet.sdiff.isClosed).isOpen_compl
    have hpV : p.val ∈ V := fun h => h.2 rfl
    obtain ⟨c, hcp, -, hcV⟩ := GP.exists_patch hp hV hpV
    have hpC : p.val ∈ c.φ '' (c.U : Set (E (m + 1))) := ⟨0, c.zero_mem, hcp⟩
    obtain ⟨u, huS, hu₀, hu₁⟩ := exists_supported_firstJet c.isOpen_image hpC
      (j p).1 (fun i => (j p).2 ⟨i, Or.inr hp⟩)
    have hcol : n7RawJetMap s u = Pi.single p (j p) := by
      rw [n7_rawJetMap_eq_single_of_nearby_zero s p u (fun t ht => ?_)]
      · congr 1
        change n7RawJet s (u : M → ℂ) p = j p
        simp only [n7RawJet, ite_eq_left hp]
        refine Prod.ext hu₀ (funext fun i => ?_)
        change n7ChartPartial (u : M → ℂ) p.val i.val (extChartAt J p.val p.val) = (j p).2 i
        rw [n7_chartPartial_eq_dform u, hu₁]
      · apply notMem_tsupport_iff_eventuallyEq.1
        intro hh
        exact hcV (huS hh) ⟨t.property, fun e => ht (Subtype.ext e)⟩
    obtain ⟨φ, hφ⟩ := exists_pushPatchTest_eq c u huS
    have : IsFiniteMeasure μ := hμ.isFiniteMeasure
    have hqLp : MemLp q ⊤ μ := hq.continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    have hAdm := G11.patchOp_admissible hμ c hA hqLp
    let ψ := chartAppTest (patchOp c g A q) hAdm.1 hAdm.2.1 (patchOp_contDiffOn_c c g hA hq) φ
    let F := pushPatchTest c Subset.rfl (volumeTestCLM g c Subset.rfl ψ)
    have hF : tsupport (F : M → ℂ) ⊆ (J).interior M :=
      (tsupport_pushPatchTest_volumeTest_subset g c Subset.rfl ψ).trans
        ((image_mono ψ.tsupport_subset).trans c.image_interior)
    have h := hvan F hF
    change T (n7RawJetMap s (R (pushPatchTest c Subset.rfl (volumeTestCLM g c Subset.rfl ψ)))) = 0 at h
    rwa [n7_response_patch_operator hμ hA hq hinj R hR c Subset.rfl φ ψ rfl, hφ, hcol] at h
  · exact n7_face_sample_vanishes hμ hA hq hinj R hR s T hvan p
      (by rw [← (J).compl_interior]; exact hp) (j p)

end RawSurjectivity


section NormalizedJets

open Set Function Filter TopologicalSpace MeasureTheory
open scoped ENNReal ContDiff Manifold Topology

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

local notation "J" => 𝓡∂ (m + 1)
local notation "Cc" => 𝓘(ℝ, ℂ)
local notation "Rr" => 𝓘(ℝ, ℝ)

private theorem n7_exists_complex_chart_extension {u : M → ℂ} (hu : ContMDiff J Cc ∞ u) (p : M) :
    ∃ U : E (m + 1) → ℂ, ContDiff ℝ ∞ U ∧
      u ∘ (extChartAt J p).symm =ᶠ[𝓝[range J] (extChartAt J p p)] U := by
  let e := extChartAt J p
  let y := e p
  have hyT : y ∈ e.target := e.map_source (mem_extChartAt_source p)
  obtain ⟨O, hO, hOT⟩ := extChartAt_target_eq_inter (m := m) (M := M) p
  obtain ⟨U, r, hr, -, hU, he⟩ := Cap.exists_contDiff_extension_halfSpace
    (hOT ▸ contDiffOn_comp_symm hu p) (hO.mem_nhds (hOT ▸ hyT).1)
  refine ⟨U, hU, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (_root_.Metric.ball_mem_nhds y hr),
    self_mem_nhdsWithin] with x hx hxJ
  exact (he ⟨hx, hxJ⟩).symm

private theorem n7_chart_ambient_jets {u : M → ℂ} {p : M} {U : E (m + 1) → ℂ}
    (hUs : ContDiff ℝ ∞ U)
    (hU : u ∘ (extChartAt J p).symm =ᶠ[𝓝[range J] (extChartAt J p p)] U) :
    u p = U (extChartAt J p p) ∧
    (∀ i, n7ChartPartial u p i (extChartAt J p p) = n7D i U (extChartAt J p p)) ∧
    (∀ i j, n7ChartSecond u p i j = n7D j (n7D i U) (extChartAt J p p)) := by
  let e := extChartAt J p
  let y := e p
  have hyJ : y ∈ range J :=
    extChartAt_target_subset_range p (e.map_source (mem_extChartAt_source p))
  have hD (i : Fin (m + 1)) :
      n7ChartPartial u p i =ᶠ[𝓝[range J] y] n7D i U := by
    filter_upwards [hU.fderivWithin (𝕜 := ℝ), self_mem_nhdsWithin] with z hzD hzJ
    change fderivWithin ℝ (u ∘ e.symm) (range J) z (axis i) = _
    rw [show fderivWithin ℝ (u ∘ e.symm) (range J) z =
      fderivWithin ℝ U (range J) z from hzD]
    exact congrFun (congrArg DFunLike.coe
      ((hUs.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt.fderivWithin ((J).uniqueDiffOn z hzJ)))
      (axis i)
  have hv := hU.self_of_nhdsWithin hyJ
  change u (e.symm y) = U y at hv
  rw [e.left_inv (mem_extChartAt_source p)] at hv
  refine ⟨hv, fun i => (hD i).self_of_nhdsWithin hyJ, fun i j => ?_⟩
  change fderivWithin ℝ (n7ChartPartial u p i) (range J) y (axis j) = _
  rw [(hD i).fderivWithin_eq_of_mem hyJ]
  exact congrFun (congrArg DFunLike.coe
    (((n7D_contDiff i hUs).differentiable (by simp) y).hasFDerivAt.hasFDerivWithinAt.fderivWithin
      ((J).uniqueDiffOn y hyJ))) (axis j)

private theorem n7_division_raw_triangular (t : M → ℝ) (ht : ContMDiff J Rr ∞ t)
    (ht₀ : EqOn t 0 ((J).boundary M)) (htp : ∀ p ∈ (J).interior M, 0 < t p)
    (htd : ∀ p ∈ (J).boundary M, mfderiv J Rr t p ≠ 0)
    (s : Finset M) (p : {p // p ∈ s}) :
    ∃ (a : ℂ) (b : Fin (m + 1) → ℂ), a ≠ 0 ∧
      ∀ u r : smoothScalars (m + 1) M,
        (∀ x, (u : M → ℂ) x = (t x : ℂ) * (r : M → ℂ) x) →
        n7RawJetMap s u p =
          (a * (r : M → ℂ) p.val, fun i =>
            a * n7ChartPartial (r : M → ℂ) p.val i.val (extChartAt J p.val p.val) +
              b i.val * (r : M → ℂ) p.val) := by
  classical
  let e := extChartAt J p.val
  let y := e p.val
  have hyT : y ∈ e.target := e.map_source (mem_extChartAt_source p.val)
  have hyJ : y ∈ range J := extChartAt_target_subset_range p.val hyT
  let tC (x : M) := (t x : ℂ)
  have htC : ContMDiff J Cc ∞ tC := Complex.ofRealCLM.contDiff.contMDiff.comp ht
  by_cases hp : p.val ∈ (J).interior M
  · obtain ⟨B, hB, hb⟩ := n7_exists_complex_chart_extension htC p.val
    obtain ⟨hb₀, -, -⟩ := n7_chart_ambient_jets hB hb
    refine ⟨B y, fun i => n7D i B y, ?_, fun u r h => ?_⟩
    · exact hb₀ ▸ Complex.ofReal_ne_zero.2 (htp p.val hp).ne'
    · obtain ⟨V, hV, hv⟩ := n7_exists_complex_chart_extension r.2 p.val
      obtain ⟨hv₀, hv₁, -⟩ := n7_chart_ambient_jets hV hv
      have hu : (u : M → ℂ) ∘ e.symm =ᶠ[𝓝[range J] y] fun z => B z * V z := by
        filter_upwards [hb, hv] with z htz hrz
        change (u : M → ℂ) (e.symm z) = _
        rw [h (e.symm z)]
        exact congrArg₂ (· * ·) htz hrz
      obtain ⟨hu₀, hu₁, -⟩ := n7_chart_ambient_jets (hB.mul hV) hu
      change n7RawJet s (u : M → ℂ) p = _
      simp only [n7RawJet, ite_eq_left hp]
      refine Prod.ext (hu₀.trans (congrArg (B y * ·) hv₀.symm)) (funext fun i => ?_)
      change n7ChartPartial (u : M → ℂ) p.val i.val y =
        B y * n7ChartPartial (r : M → ℂ) p.val i.val y + n7D i.val B y * (r : M → ℂ) p.val
      rw [hu₁, hv₁, hv₀, n7D_mul hB hV]
      ring
  · have hpb : p.val ∈ (J).boundary M := by
      rw [← (J).compl_interior]
      exact hp
    have hy0 : y 0 = 0 := G10a.frontier_range_zero
      (G2.extChart_boundary_mem_frontier p.val (mem_extChartAt_source p.val) hpb)
    obtain ⟨B, d, hd, hB, -, hBmul, hBd⟩ := n7_chart_normal_factor ht ht₀ hpb
    let BC (z : E (m + 1)) := (B z : ℂ)
    have hBC : ContDiff ℝ ∞ BC := Complex.ofRealCLM.contDiff.comp hB
    have hB₀ : BC y ≠ 0 := by
      apply Complex.ofReal_ne_zero.2
      change B y ≠ 0
      rw [hBd]
      exact (T12.defining_chart_differential_at_face ht ht₀ p.val hyT hy0
        (by rw [e.left_inv (mem_extChartAt_source p.val)]; exact htd p.val hpb)).1
    have htn : tC ∘ e.symm =ᶠ[𝓝[range J] y] fun z => n7Coordinate z * BC z := by
      filter_upwards [nhdsWithin_le_nhds (_root_.Metric.ball_mem_nhds y hd),
        self_mem_nhdsWithin] with z hzd hzJ
      change (t (e.symm z) : ℂ) = (z 0 : ℂ) * (B z : ℂ)
      rw [← Complex.ofReal_mul]
      exact congrArg Complex.ofReal (hBmul z ⟨hzd, hzJ⟩)
    refine ⟨BC y, fun i => n7D i BC y, hB₀, fun u r h => ?_⟩
    obtain ⟨V, hV, hv⟩ := n7_exists_complex_chart_extension r.2 p.val
    obtain ⟨hv₀, hv₁, -⟩ := n7_chart_ambient_jets hV hv
    let G (z : E (m + 1)) := BC z * V z
    have hG : ContDiff ℝ ∞ G := hBC.mul hV
    have hu : (u : M → ℂ) ∘ e.symm =ᶠ[𝓝[range J] y] fun z => n7Coordinate z * G z := by
      filter_upwards [htn, hv] with z htz hrz
      change (u : M → ℂ) (e.symm z) = _
      rw [h (e.symm z)]
      change tC (e.symm z) * (r : M → ℂ) (e.symm z) = _
      rw [show tC (e.symm z) = n7Coordinate z * BC z from htz,
        show (r : M → ℂ) (e.symm z) = V z from hrz]
      ring
    obtain ⟨-, hu₁, hu₂⟩ := n7_chart_ambient_jets (n7Coordinate_smooth.mul hG) hu
    obtain ⟨hG₀, hG₁⟩ := n7_normal_times_raw hG hy0
    change n7RawJet s (u : M → ℂ) p = _
    simp only [n7RawJet, ite_eq_right hp]
    refine Prod.ext ((hu₁ 0).trans (hG₀.trans (congrArg (BC y * ·) hv₀.symm))) (funext fun i => ?_)
    change n7ChartSecond (u : M → ℂ) p.val 0 i.val =
      BC y * n7ChartPartial (r : M → ℂ) p.val i.val y + n7D i.val BC y * (r : M → ℂ) p.val
    rw [hu₂, hG₁ _ (i.2.resolve_right hp), hv₁, hv₀]
    change n7D i.val (fun z => BC z * V z) y = _
    rw [n7D_mul hBC hV]
    ring

theorem n7_mixed_divided_interpolation_succ (hn : 2 ≤ m + 1)
    {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form (m + 1) M} (hA : SmoothForm A) {q : M → ℂ} (hq : ContMDiff J Cc ∞ q)
    (hinj : DirichletInjective g μ A q) {E₀ : Set M} (hE₀ : IsOpen E₀)
    (hne : E₀.Nonempty) (hEi : E₀ ⊆ (J).interior M)
    (R : smoothScalars (m + 1) M →ₗ[ℂ] smoothScalars (m + 1) M)
    (hR : ∀ F, WeakDirichlet g μ A q (R F : M → ℂ) (dform (R F : M → ℂ)) F)
    (t : M → ℝ) (ht : ContMDiff J Rr ∞ t) (ht₀ : EqOn t 0 ((J).boundary M))
    (htp : ∀ p ∈ (J).interior M, 0 < t p)
    (htd : ∀ p ∈ (J).boundary M, mfderiv J Rr t p ≠ 0)
    (r : smoothScalars (m + 1) M → smoothScalars (m + 1) M)
    (hr : ∀ F x, (R F : M → ℂ) x = (t x : ℂ) * (r F : M → ℂ) x) :
    N7MixedJets (n := m + 1) (fun F : supportedSmoothScalars (m + 1) M E₀ => (r F : M → ℂ)) := by
  intro s val dval
  have hRaw := n7_raw_jet_interpolation_succ hn hμ hA hq hinj R hR s hE₀ hne hEi
  choose a b ha hTri using fun p => n7_division_raw_triangular t ht ht₀ htp htd s p
  let J₀ : N7RawData (n := m + 1) s := fun p =>
    (a p * val p.val, fun i => a p * dval p.val i.val + b p i.val * val p.val)
  obtain ⟨F, hF⟩ := hRaw J₀
  refine ⟨F, fun p hp => ?_⟩
  let x : {p // p ∈ s} := ⟨p, hp⟩
  have e := (hTri x (R F) (r F) (hr F)).symm.trans (congrFun hF x)
  have hv : (r F : M → ℂ) p = val p :=
    mul_left_cancel₀ (ha x) (congrArg Prod.fst e)
  refine ⟨hv, fun i hi => ?_⟩
  let k : N7Directions (n := m + 1) p := ⟨i, hi⟩
  have hd := congrFun (congrArg Prod.snd e) k
  change a x * n7ChartPartial (r F : M → ℂ) p i (extChartAt J p p) +
      b x i * (r F : M → ℂ) p = a x * dval p i + b x i * val p at hd
  rw [hv] at hd
  exact mul_left_cancel₀ (ha x) (add_right_cancel hd)

end NormalizedJets

end LocalCalderon.Global
