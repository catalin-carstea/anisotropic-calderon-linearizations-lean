module

public import Proof.LocalCalderon.CollarD4Comp
import Proof.LocalCalderon.CollarD1Elem
import Proof.LocalCalderon.CollarD1Radius
import Mathlib

/-! # D4: estimates along admissible curves ending at a point `y` -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.D4Local
open LocalCalderon.Thm21 Set Metric MeasureTheory
open scoped ContDiff ENNReal
variable {n : ℕ}

/-- The `g`-speed of a curve. -/
def Fg (C : Collar n) (c : ℝ → E n) (u : ℝ) : ℝ := gNorm C.g (c u) (deriv c u)

theorem Fg_nonneg (C : Collar n) (c : ℝ → E n) (u : ℝ) : 0 ≤ Fg C c u := Real.sqrt_nonneg _

theorem Fg_cont (C : Collar n) {c : ℝ → E n} {x y : E n}
    (hc : c ∈ Adm (C.Ω : Set (E n)) x y) : ContinuousOn (Fg C c) (Icc 0 1) :=
  Construct.curve_gNorm_continuousOn (BG.g_entries_continuousOn C) hc.1 hc.2.2.2

theorem Fg_int (C : Collar n) {c : ℝ → E n} {x y : E n}
    (hc : c ∈ Adm (C.Ω : Set (E n)) x y) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) : IntervalIntegrable (Fg C c) volume a b := by
  refine ((Fg_cont C hc).intervalIntegrable_of_Icc zero_le_one).mono_set ?_
  rw [uIcc_of_le zero_le_one]
  exact uIcc_subset_Icc ha hb

theorem curveLen_eq_Fg (C : Collar n) (c : ℝ → E n) :
    curveLen C.g c = ∫ u in (0 : ℝ)..1, Fg C c u := rfl

/-- Tail integrals are bounded by the total length. -/
theorem tail_le_len (C : Collar n) {c : ℝ → E n} {x y : E n}
    (hc : c ∈ Adm (C.Ω : Set (E n)) x y) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ∫ v in u..1, Fg C c v ≤ curveLen C.g c := by
  have h1 := Fg_int C hc ⟨le_rfl, zero_le_one⟩ hu
  have h2 := Fg_int C hc hu ⟨zero_le_one, le_rfl⟩
  have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have : 0 ≤ ∫ v in (0 : ℝ)..u, Fg C c v :=
    intervalIntegral.integral_nonneg hu.1 (fun v _ => Fg_nonneg C c v)
  rw [curveLen_eq_Fg, ← hadd]; linarith

/-- Euclidean displacement from the endpoint is controlled by the tail `g`-length. -/
theorem euclid_along (C : Collar n) {a : ℝ} (ha : 0 < a)
    (hell : ∀ x ∈ (C.Ω : Set (E n)), ∀ v : E n, a * ‖v‖ ^ 2 ≤ gIn C.g x v v)
    {c : ℝ → E n} {x y : E n} (hc : c ∈ Adm (C.Ω : Set (E n)) x y) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    Real.sqrt a * ‖c u - y‖ ≤ ∫ v in u..1, Fg C c v := by
  obtain ⟨hc1, h0, h1, hmem⟩ := hc
  have hd : Continuous (deriv c) := hc1.continuous_deriv le_rfl
  have hint1 : IntervalIntegrable (deriv c) MeasureTheory.volume u 1 := hd.intervalIntegrable _ _
  have hftc : ∫ t in u..1, deriv c t = c 1 - c u :=
    intervalIntegral.integral_deriv_eq_sub (fun t _ => (hc1.differentiable one_ne_zero) t) hint1
  have hnorm_int : IntervalIntegrable (fun t => ‖deriv c t‖) MeasureTheory.volume u 1 :=
    hd.norm.intervalIntegrable _ _
  have hgn_int : IntervalIntegrable (Fg C c) MeasureTheory.volume u 1 :=
    Fg_int C ⟨hc1, h0, h1, hmem⟩ hu ⟨zero_le_one, le_rfl⟩
  have hpt : ∀ t ∈ Icc u 1, Real.sqrt a * ‖deriv c t‖ ≤ Fg C c t := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨hu.1.trans ht.1, ht.2⟩
    unfold Fg gNorm
    have := Real.sqrt_le_sqrt (hell _ (hmem t ht') (deriv c t))
    rwa [Real.sqrt_mul ha.le, Real.sqrt_sq (norm_nonneg _)] at this
  have hmono : ∫ t in u..1, Real.sqrt a * ‖deriv c t‖ ≤ ∫ t in u..1, Fg C c t :=
    intervalIntegral.integral_mono_on hu.2 (hnorm_int.const_mul _) hgn_int hpt
  rw [intervalIntegral.integral_const_mul] at hmono
  have hnx : ‖c 1 - c u‖ ≤ ∫ t in u..1, ‖deriv c t‖ := by
    rw [← hftc]; exact intervalIntegral.norm_integral_le_integral_norm hu.2
  rw [h1, norm_sub_rev] at hnx
  nlinarith [mul_le_mul_of_nonneg_left hnx (Real.sqrt_nonneg a)]

/-- `t` moves by at most the tail `g`-length (eikonal). -/
theorem t_along (C : Collar n) {c : ℝ → E n} {x y : E n}
    (hc : c ∈ Adm (C.Ωc : Set (E n)) x y) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    |C.t (c u) - C.t y| ≤ ∫ v in u..1, Fg C c v := by
  obtain ⟨hc1, h0, h1, hmem⟩ := hc
  have hmemΩ : ∀ v ∈ Icc (0 : ℝ) 1, c v ∈ (C.Ω : Set (E n)) :=
    fun v hv => C.Ωc_sub (hmem v hv)
  have hcΩ : c ∈ Adm (C.Ω : Set (E n)) x y := ⟨hc1, h0, h1, hmemΩ⟩
  have hDc : ContinuousOn (fun v => fderiv ℝ C.ψ (c v) (deriv c v)) (Icc 0 1) := by
    have h1 := C.ψ_smooth.continuousOn_fderiv_of_isOpen C.Ωc.isOpen (by simp)
    exact (h1.comp hc1.continuous.continuousOn hmem).clm_apply
      (hc1.continuous_deriv le_rfl).continuousOn
  have hDle : ∀ v ∈ Icc (0 : ℝ) 1, |fderiv ℝ C.ψ (c v) (deriv c v)| ≤ Fg C c v := by
    intro v hv
    have hP := D1.posDef_g C (hmem v hv)
    have he : gInner C.g (c v) (gradVec C.g C.ψ (c v)) (gradVec C.g C.ψ (c v)) = 1 :=
      C.eikonal _ (hmem v hv)
    have := BG.sq_fderiv_le C.g C.ψ (c v) hP (deriv c v)
    rw [he, one_mul] at this
    exact Real.abs_le_sqrt this
  have hder : ∀ v ∈ uIcc u 1,
      HasDerivAt (C.ψ ∘ c) (fderiv ℝ C.ψ (c v) (deriv c v)) v := by
    intro v hv
    rw [uIcc_of_le hu.2] at hv
    have hv01 : v ∈ Icc (0 : ℝ) 1 := ⟨hu.1.trans hv.1, hv.2⟩
    have hψd : DifferentiableAt ℝ C.ψ (c v) :=
      (D1.contDiffAt_ψ C (hmem v hv01)).differentiableAt (by simp)
    exact hψd.hasFDerivAt.comp_hasDerivAt v ((hc1.differentiable one_ne_zero v).hasDerivAt)
  have hDI : IntervalIntegrable (fun v => fderiv ℝ C.ψ (c v) (deriv c v)) volume u 1 :=
    (hDc.mono (Icc_subset_Icc hu.1 le_rfl)).intervalIntegrable_of_Icc hu.2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hDI
  have habs : |∫ v in u..1, fderiv ℝ C.ψ (c v) (deriv c v)| ≤ ∫ v in u..1, Fg C c v :=
    (intervalIntegral.abs_integral_le_integral_abs hu.2).trans
      (intervalIntegral.integral_mono_on hu.2 hDI.abs
        (Fg_int C hcΩ hu ⟨zero_le_one, le_rfl⟩)
        fun v hv => hDle v ⟨hu.1.trans hv.1, hv.2⟩)
  rw [hftc] at habs
  simp only [Function.comp, h1] at habs
  have : |C.t (c u) - C.t y| = |C.ψ y - C.ψ (c u)| := by
    simp only [Collar.t]; rw [abs_sub_comm]; ring_nf
  rw [this]
  exact habs

end LocalCalderon.Thm21.Geom.D4Local
