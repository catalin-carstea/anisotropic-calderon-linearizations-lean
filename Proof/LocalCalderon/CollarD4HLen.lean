module

public import Proof.LocalCalderon.CollarD4Curve
import Mathlib

/-! # D4: `h`-length of curves versus `g`-length -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.D4Local
open LocalCalderon.Thm21 Set Metric MeasureTheory
open scoped ContDiff ENNReal
variable {n : ℕ}

theorem Fh_eq (C : Collar n) {m : ℕ} {s : ℝ} (hs : 0 < s) (c : ℝ → E n) (u : ℝ) :
    gNorm (C.h m s 0) (c u) (deriv c u) = Fg C c u / C.r m s (c u) := BG.gNorm_h C hs _ _

theorem Fh_cont (C : Collar n) {m : ℕ} {s : ℝ} (hs : 0 < s) {c : ℝ → E n} {x y : E n}
    (hc : c ∈ Adm (C.Ωc : Set (E n)) x y) :
    ContinuousOn (fun u => gNorm (C.h m s 0) (c u) (deriv c u)) (Icc 0 1) := by
  have hcΩ : c ∈ Adm (C.Ω : Set (E n)) x y :=
    ⟨hc.1, hc.2.1, hc.2.2.1, fun v hv => C.Ωc_sub (hc.2.2.2 v hv)⟩
  have hrc : ContinuousOn (fun u => C.r m s (c u)) (Icc 0 1) :=
    (BG.r_continuousOn C hs).comp hc.1.continuous.continuousOn hc.2.2.2
  exact ((Fg_cont C hcΩ).div hrc (fun u _ => (BG.Collar_r_pos C hs _).ne')).congr
    fun u _ => Fh_eq C hs c u

theorem Fh_int (C : Collar n) {m : ℕ} {s : ℝ} (hs : 0 < s) {c : ℝ → E n} {x y : E n}
    (hc : c ∈ Adm (C.Ωc : Set (E n)) x y) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun u => gNorm (C.h m s 0) (c u) (deriv c u)) volume a b := by
  refine ((Fh_cont C (m := m) hs hc).intervalIntegrable_of_Icc zero_le_one).mono_set ?_
  rw [uIcc_of_le zero_le_one]
  exact uIcc_subset_Icc ha hb

theorem h_len_lower (C : Collar n) {m : ℕ} {s : ℝ} (hs : 0 < s) {c : ℝ → E n} {x y : E n}
    (hc : c ∈ Adm (C.Ωc : Set (E n)) x y) {L₀ μ : ℝ} (hL0 : 0 ≤ L₀)
    (hL : L₀ ≤ curveLen C.g c) (hμ : 0 < μ)
    (hr : ∀ x', |C.t x' - C.t y| ≤ L₀ → C.r m s x' ≤ μ * C.r m s y) :
    L₀ / (μ * C.r m s y) ≤ curveLen (C.h m s 0) c := by
  have hcΩ : c ∈ Adm (C.Ω : Set (E n)) x y :=
    ⟨hc.1, hc.2.1, hc.2.2.1, fun v hv => C.Ωc_sub (hc.2.2.2 v hv)⟩
  have hFgI : IntegrableOn (Fg C c) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]; exact (Fg_cont C hcΩ).integrableOn_compact isCompact_Icc
  set G : ℝ → ℝ := fun τ => ∫ u in τ..1, Fg C c u with hGdef
  have hG : ContinuousOn G (Icc 0 1) := by
    have := intervalIntegral.continuousOn_primitive_interval_left hFgI
    rwa [uIcc_of_le zero_le_one] at this
  obtain ⟨τ, hτ, hGτ⟩ : ∃ τ ∈ Icc (0 : ℝ) 1, G τ = L₀ := by
    have := intermediate_value_Icc' zero_le_one hG
    exact this ⟨by simp [G]; exact hL0, by simpa [G, curveLen_eq_Fg] using hL⟩
  have hGle : ∀ u ∈ Icc τ 1, G u ≤ L₀ := by
    intro u hu
    have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.trans hu.1, hu.2⟩
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (Fg_int C hcΩ hτ hu01) (Fg_int C hcΩ hu01 ⟨zero_le_one, le_rfl⟩)
    have : 0 ≤ ∫ v in τ..u, Fg C c v :=
      intervalIntegral.integral_nonneg hu.1 (fun v _ => Fg_nonneg C c v)
    simp only [G] at hGτ ⊢; linarith
  have hr0 : 0 < C.r m s y := BG.Collar_r_pos C hs y
  have hlow : ∀ u ∈ Icc τ 1, Fg C c u / (μ * C.r m s y) ≤
      gNorm (C.h m s 0) (c u) (deriv c u) := by
    intro u hu
    have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.trans hu.1, hu.2⟩
    rw [Fh_eq C hs]
    have hrr := hr (c u) ((t_along C hc hu01).trans ((hGle u hu)))
    exact div_le_div_of_nonneg_left (Fg_nonneg C c u) (BG.Collar_r_pos C hs _) hrr
  have hτ1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (Fh_int C (m := m) hs hc ⟨le_rfl, zero_le_one⟩ hτ) (Fh_int C (m := m) hs hc hτ hτ1)
  have hnn0 : 0 ≤ ∫ u in (0 : ℝ)..τ, gNorm (C.h m s 0) (c u) (deriv c u) :=
    intervalIntegral.integral_nonneg hτ.1 fun u _ => Real.sqrt_nonneg _
  calc L₀ / (μ * C.r m s y) = (∫ u in τ..1, Fg C c u) / (μ * C.r m s y) := by rw [← hGτ]
    _ = ∫ u in τ..1, Fg C c u / (μ * C.r m s y) := (intervalIntegral.integral_div _ _).symm
    _ ≤ ∫ u in τ..1, gNorm (C.h m s 0) (c u) (deriv c u) :=
        intervalIntegral.integral_mono_on hτ.2 ((Fg_int C hcΩ hτ hτ1).div_const _)
          (Fh_int C (m := m) hs hc hτ hτ1) hlow
    _ ≤ ∫ u in (0 : ℝ)..1, gNorm (C.h m s 0) (c u) (deriv c u) := by linarith
    _ = curveLen (C.h m s 0) c := rfl

theorem h_len_upper (C : Collar n) {m : ℕ} {s : ℝ} (hs : 0 < s) {c : ℝ → E n} {x y : E n}
    (hc : c ∈ Adm (C.Ωc : Set (E n)) x y) {L μ : ℝ} (hμ : 0 < μ)
    (hL : curveLen C.g c ≤ L)
    (hr : ∀ x', |C.t x' - C.t y| ≤ L → μ * C.r m s y ≤ C.r m s x') :
    curveLen (C.h m s 0) c ≤ L / (μ * C.r m s y) := by
  have hcΩ : c ∈ Adm (C.Ω : Set (E n)) x y :=
    ⟨hc.1, hc.2.1, hc.2.2.1, fun v hv => C.Ωc_sub (hc.2.2.2 v hv)⟩
  have hr0 : 0 < C.r m s y := BG.Collar_r_pos C hs y
  have hb : ∀ u ∈ Icc (0 : ℝ) 1, gNorm (C.h m s 0) (c u) (deriv c u) ≤
      Fg C c u / (μ * C.r m s y) := by
    intro u hu
    rw [Fh_eq C hs]
    have hrr := hr (c u) ((t_along C hc hu).trans ((tail_le_len C hcΩ hu).trans hL))
    exact div_le_div_of_nonneg_left (Fg_nonneg C c u) (by positivity) hrr
  have h1 := intervalIntegral.integral_mono_on zero_le_one
    (Fh_int C (m := m) hs hc ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩)
    ((Fg_int C hcΩ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩).div_const _) hb
  rw [intervalIntegral.integral_div] at h1
  have hlen : curveLen C.g c / (μ * C.r m s y) ≤ L / (μ * C.r m s y) :=
    div_le_div_of_nonneg_right hL (by positivity)
  exact h1.trans (by rw [← curveLen_eq_Fg]; exact hlen)

end LocalCalderon.Thm21.Geom.D4Local
