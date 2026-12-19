module
public import Proof.LocalCalderon.ENodeDefs
public import Proof.LocalCalderon.ENodeE6Scale
import Mathlib

/-! # E6 (ii): the linearized problem in case (ii) (TeX 1277–1303): uniform test bounds for all
`s` force `C = 0` near `0`. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Topology ENNReal
open LocalCalderon.Thm21
set_option linter.unusedVariables false
variable {n : ℕ}

namespace ENodeE6

theorem lintegral_enorm_sq_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (h : MemLp f 2 μ) : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ < ⊤ := by
  have := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (p := 2) (by norm_num) (by norm_num) h.eLpNorm_lt_top
  simpa using this

theorem locInt_of_L2Loc {n : ℕ} {U V : Set (E n)} (hV : IsOpen V) (hVU : V ⊆ U) {f : E n → ℂ}
    (hf : L2Loc U f) : LocallyIntegrableOn f V := by
  rw [locallyIntegrableOn_iff hV.isLocallyClosed]
  intro K hK hKc
  have h2 := (hf K (hK.trans hVU) hKc)
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hKc.measure_lt_top⟩
  exact h2.integrable (by norm_num)

/-- the linear coordinate `x ↦ (x a : ℂ)`. -/
def lin {n : ℕ} (a : Fin n) : E n →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj a)

theorem lin_axis {n : ℕ} (a j : Fin n) : lin a (axis j) = if a = j then 1 else 0 := by
  by_cases h : a = j
  · subst h; simp [lin, axis]
  · simp [lin, axis, h]

/-- the quadratic monomial `x_a x_b` -/
def quad {n : ℕ} (a b : Fin n) (x : E n) : ℂ := lin a x * lin b x

theorem d2_quad {n : ℕ} (a b i k : Fin n) (y : E n) :
    d2 (quad a b) i k y = (if a = i then 1 else 0) * (if b = k then 1 else 0) +
      (if b = i then 1 else 0) * (if a = k then 1 else 0) := by
  have h1 : ∀ z : E n, HasFDerivAt (quad a b) (lin a z • lin b + lin b z • lin a) z := by
    intro z
    exact (lin a).hasFDerivAt.mul (lin b).hasFDerivAt
  have h2 : (fun z => fderiv ℝ (quad a b) z (axis k)) =
      fun z => lin a z * lin b (axis k) + lin b z * lin a (axis k) := by
    funext z; rw [(h1 z).fderiv]; simp [mul_comm]
  unfold d2
  rw [h2]
  have : HasFDerivAt (fun z : E n => lin a z * lin b (axis k) + lin b z * lin a (axis k))
      (lin b (axis k) • lin a + lin a (axis k) • lin b) y := by
    have := ((lin a).hasFDerivAt (x := y)).mul_const (lin b (axis k)) |>.add
      (((lin b).hasFDerivAt (x := y)).mul_const (lin a (axis k)))
    convert this using 1
  rw [this.fderiv]
  simp [lin_axis]
  split_ifs <;> simp_all [lin_axis]

theorem mono_quad {n : ℕ} (a b : Fin n) :
    mono (Pi.single a 1 + Pi.single b 1 : Fin n → ℕ) = quad a b := by
  funext x
  simp only [mono, quad, lin, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  simp [Pi.single_apply, pow_ite,]

theorem sum_single_le {n : ℕ} (a b : Fin n) :
    ∑ i, (Pi.single a 1 + Pi.single b 1 : Fin n → ℕ) i ≤ 3 := by
  simp [Finset.sum_add_distrib]


end ENodeE6

theorem linearized_ii : LinIIStmt n := by
  intro hn K Kc
  refine ⟨1, fun m hm Cm' S hS Cd hB hL2 hW hsym hTB => ?_⟩
  have hstd := hS.cstd
  have hYΩ : S.C.Y ⊆ (S.C.Ω : Set (E n)) := by
    intro x hx
    rw [S.C.Y_def] at hx
    exact S.C.Ωc_sub hx.1
  have hYm : MeasurableSet S.C.Y := S.C.Y_compact.isClosed.measurableSet
  -- finiteness of the annulus functional
  have hmem : MemLp (Jsum Cd) 2 (volume.restrict S.C.Y) := by
    have h1 : ∀ i k, MemLp (fun y => ‖Cd y i k‖) 2 (volume.restrict S.C.Y) := fun i k =>
      (hL2 i k S.C.Y hYΩ S.C.Y_compact).norm
    have h2 : MemLp (fun y => ∑ i, ∑ k, ‖Cd y i k‖) 2 (volume.restrict S.C.Y) := by
      have := memLp_finsetSum (Finset.univ : Finset (Fin n)) (p := 2) (μ := volume.restrict S.C.Y)
        (f := fun i y => ∑ k, ‖Cd y i k‖) (fun i _ =>
          memLp_finsetSum (Finset.univ : Finset (Fin n)) (fun k _ => h1 i k))
      exact this
    exact h2.ofReal
  have hfin : ∫⁻ y in S.C.Y, (‖Jsum Cd y‖ₑ ^ 2 + ‖(0 : E n → ℂ) y‖ₑ ^ 2) ≠ ⊤ := by
    have := (ENodeE6.lintegral_enorm_sq_lt_top hmem).ne
    simpa using this
  have hvan : ∀ᵐ y ∂(volume.restrict S.C.Y), y ∈ S.C.W → Jsum Cd y = 0 ∧ (0 : E n → ℂ) y = 0 := by
    have : ∀ i k, ∀ᵐ y ∂(volume : Measure (E n)), y ∈ S.C.W → Cd y i k = 0 := by
      intro i k
      have := hW i k
      rw [Filter.EventuallyEq, ae_restrict_iff' S.C.W_open.measurableSet] at this
      exact this
    have hall : ∀ᵐ y ∂(volume : Measure (E n)), ∀ i k, y ∈ S.C.W → Cd y i k = 0 := by
      rw [ae_all_iff]; intro i
      rw [ae_all_iff]; intro k
      exact this i k
    refine ae_restrict_of_ae ?_
    filter_upwards [hall] with y hy hyW
    refine ⟨?_, rfl⟩
    simp [Jsum, hy _ _ hyW]
  obtain ⟨ρ, hρ, hball, hzero⟩ := ENodeE6.epair_eq_zero_near S hm (T := 0) (Sop := 0) (l := 1) (θ := 0)
    (Adom := S.C.Y) (J := Jsum Cd) (a := 0) (Cm' := Cm') (by positivity) (by simp)
    (by norm_num) subset_rfl hYm hfin hvan hstd hTB
  refine ⟨Metric.ball 0 ρ, Metric.ball_mem_nhds 0 hρ, fun a b => ?_⟩
  have hVΩ : Metric.ball (0 : E n) ρ ⊆ (S.C.Ω : Set (E n)) := fun x hx =>
    hYΩ (interior_subset (S.C.Y₀_sub (subset_closure (hball hx))))
  have hkey : ∀ a b : Fin n, ∀ᵐ x ∂(volume : Measure (E n)), x ∈ Metric.ball (0 : E n) ρ →
      Cd x a b + Cd x b a = 0 := by
    intro a b
    have hloc : LocallyIntegrableOn (fun x => Cd x a b + Cd x b a) (Metric.ball 0 ρ) := by
      exact (ENodeE6.locInt_of_L2Loc Metric.isOpen_ball hVΩ (hL2 a b)).add
        (ENodeE6.locInt_of_L2Loc Metric.isOpen_ball hVΩ (hL2 b a))
    refine Metric.isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc ?_ |>.mono
      (fun x hx hxb => by simpa using hx hxb)
    intro g hg hgc hgs
    have hφ : ContDiff ℝ ∞ (fun x => ((g x : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp hg
    have hφc : HasCompactSupport (fun x => ((g x : ℝ) : ℂ)) := hgc.comp_left (g := Complex.ofReal) (by simp)
    have hφs : tsupport (fun x => ((g x : ℝ) : ℂ)) ⊆ Metric.ball 0 ρ := by
      refine (closure_mono ?_).trans hgs
      intro x hx
      simp only [Function.mem_support] at hx ⊢
      intro h0; exact hx (by simp [h0])
    have h0 := hzero _ hφ hφc hφs (Pi.single a 1 + Pi.single b 1) (ENodeE6.sum_single_le a b)
    rw [ENodeE6.mono_quad] at h0
    simp only [Setting.Epair, Pi.zero_apply, zero_mul, mul_zero, integral_zero, add_zero, hB, ENodeE6.d2_quad] at h0
    have e : ∀ x, (-(∑ i, ∑ k, Cd x i k * ((if a = i then (1:ℂ) else 0) * (if b = k then 1 else 0) +
        (if b = i then 1 else 0) * (if a = k then 1 else 0)))) = -(Cd x a b + Cd x b a) := by
      intro x
      simp [mul_add, Finset.sum_add_distrib]
    simp only [e] at h0
    have h1 : ∫ x, g x • (Cd x a b + Cd x b a) = -∫ x, (-(Cd x a b + Cd x b a)) * ((g x : ℝ) : ℂ) := by
      rw [← integral_neg]
      congr 1; funext x
      simp [Complex.real_smul]; ring
    rw [h1, h0]; simp
  have hall : ∀ᵐ x ∂(volume : Measure (E n)), x ∈ Metric.ball (0 : E n) ρ → Cd x a b = 0 := by
    have hs' : ∀ᵐ x ∂(volume : Measure (E n)), x ∈ (S.C.Ω : Set (E n)) → (Cd x).transpose = Cd x := by
      have := hsym
      rwa [ae_restrict_iff' S.C.Ω.isOpen.measurableSet] at this
    filter_upwards [hkey a b, hs'] with x h1 h2 hx
    have h3 : Cd x b a = Cd x a b := by
      have := congrFun (congrFun (h2 (hVΩ hx)) a) b
      simpa [Matrix.transpose_apply] using this
    have := h1 hx
    rw [h3] at this
    linear_combination this / 2
  rw [Filter.EventuallyEq, ae_restrict_iff' Metric.isOpen_ball.measurableSet]
  filter_upwards [hall] with x hx hxb using hx hxb

end LocalCalderon.Thm21.Geom
