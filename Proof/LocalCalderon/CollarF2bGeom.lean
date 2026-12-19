module
public import Proof.LocalCalderon.ENodeGlueMetric
import Mathlib
import Proof.LocalCalderon.CollarBG
import Proof.LocalCalderon.CollarD1Elem
import Proof.LocalCalderon.CollarD4Elliptic

/-! # F2b: Euclidean versus intrinsic distance at short scales

Two-sided ellipticity of `C.g` on `C.Ω` gives `ed ≥ √l ‖x - w‖` for all pairs, and, because the
`2R`-intrinsic neighbourhood of `y ∈ Y` lies in the compact `Kc ⊆ Ω`, a Euclidean ball around `y`
inside `Ω` on which `ed ≤ √Λ ‖x - w‖`. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.F2b
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Topology ENNReal
open LocalCalderon.Thm21
variable {n : ℕ}

theorem ed_ge_euc (C : Collar n) {l : ℝ} (hl0 : 0 < l)
    (hl : ∀ x ∈ C.Ω, ∀ v : E n, l * ‖v‖ ^ 2 ≤ gIn C.g x v v) (x w : E n) :
    ENNReal.ofReal (Real.sqrt l * ‖x - w‖) ≤ C.ed x w := by
  refine le_iInf₂ fun c hc => ?_
  obtain ⟨hcd, h0, h1, hΩ⟩ := hc
  apply ENNReal.ofReal_le_ofReal
  have hcdr : Continuous (deriv c) := hcd.continuous_deriv le_rfl
  have hF := Construct.curve_gNorm_continuousOn (BG.g_entries_continuousOn C) hcd hΩ
  have hFI : IntervalIntegrable (fun t => gNorm C.g (c t) (deriv c t)) volume 0 1 :=
    hF.intervalIntegrable_of_Icc zero_le_one
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, Real.sqrt l * ‖deriv c t‖ ≤ gNorm C.g (c t) (deriv c t) := by
    intro t ht
    have hh := Real.sqrt_le_sqrt (hl (c t) (hΩ t ht) (deriv c t))
    rw [Real.sqrt_mul hl0.le, Real.sqrt_sq (norm_nonneg _)] at hh
    exact hh
  have hftc : ∫ u in (0 : ℝ)..1, deriv c u = c 1 - c 0 :=
    intervalIntegral.integral_deriv_eq_sub (fun u _ => hcd.differentiable one_ne_zero u)
      (hcdr.intervalIntegrable _ _)
  have hnorm : ‖c 1 - c 0‖ ≤ ∫ u in (0 : ℝ)..1, ‖deriv c u‖ := by
    rw [← hftc]; exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
  have hmono : ∫ u in (0 : ℝ)..1, Real.sqrt l * ‖deriv c u‖ ≤
      ∫ u in (0 : ℝ)..1, gNorm C.g (c u) (deriv c u) :=
    intervalIntegral.integral_mono_on zero_le_one ((hcdr.norm.intervalIntegrable _ _).const_mul _)
      hFI hpt
  rw [intervalIntegral.integral_const_mul] at hmono
  have hxw : ‖x - w‖ = ‖c 1 - c 0‖ := by rw [h0, h1, norm_sub_rev]
  rw [hxw]
  calc Real.sqrt l * ‖c 1 - c 0‖ ≤ Real.sqrt l * ∫ u in (0 : ℝ)..1, ‖deriv c u‖ := by gcongr
    _ ≤ _ := hmono

/-- Straight segments inside `Ω` give the upper bound for `ed`. -/
theorem ed_le_euc_of_segment (C : Collar n) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hu : ∀ x ∈ C.Ω, ∀ v : E n, gIn C.g x v v ≤ Λ * ‖v‖ ^ 2) {x w : E n}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (w - x) ∈ (C.Ω : Set (E n))) :
    C.ed x w ≤ ENNReal.ofReal (Real.sqrt Λ * ‖x - w‖) := by
  let c : ℝ → E n := fun t => x + t • (w - x)
  have hc : ContDiff ℝ 1 c := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hder : ∀ t, deriv c t = w - x := by
    intro t
    have hd := ((hasDerivAt_id t).smul_const (w - x)).const_add x
    simpa [c] using hd.deriv
  have hadm : c ∈ Adm (C.Ω : Set (E n)) x w := by
    refine ⟨hc, ?_, ?_, hseg⟩ <;> simp [c]
  have hF := Construct.curve_gNorm_continuousOn (BG.g_entries_continuousOn C) hc hseg
  have hFI : IntervalIntegrable (fun t => gNorm C.g (c t) (deriv c t)) volume 0 1 :=
    hF.intervalIntegrable_of_Icc zero_le_one
  have hspeed : ∀ t ∈ Icc (0 : ℝ) 1, gNorm C.g (c t) (deriv c t) ≤ Real.sqrt Λ * ‖x - w‖ := by
    intro t ht
    have he := Real.sqrt_le_sqrt (hu (c t) (hseg t ht) (deriv c t))
    rw [Real.sqrt_mul hΛ, Real.sqrt_sq (norm_nonneg _), hder, norm_sub_rev] at he
    rw [gNorm, hder]; exact he
  have hlen : curveLen C.g c ≤ Real.sqrt Λ * ‖x - w‖ := by
    unfold curveLen
    calc (∫ t in (0 : ℝ)..1, gNorm C.g (c t) (deriv c t)) ≤
          ∫ _ in (0 : ℝ)..1, Real.sqrt Λ * ‖x - w‖ :=
            intervalIntegral.integral_mono_on zero_le_one hFI intervalIntegrable_const hspeed
      _ = _ := by simp
  exact (iInf₂_le c hadm).trans (ENNReal.ofReal_le_ofReal hlen)

/-- The Euclidean ball around `y ∈ Y` of radius `ρ` with `√Λ ρ < 2R` lies in `Ω`. -/
theorem ball_subset_Omega (C : Collar n) {Λ ρ : ℝ} (hΛ : 0 ≤ Λ)
    (hu : ∀ x ∈ C.Ω, ∀ v : E n, gIn C.g x v v ≤ Λ * ‖v‖ ^ 2) {y : E n} (hy : y ∈ C.Y)
    (hρ : Real.sqrt Λ * ρ < 2 * C.R) {x : E n} (hx : ‖x - y‖ < ρ) : x ∈ C.Ω := by
  obtain ⟨Kc, hKc, hKcΩc, hnear⟩ := C.near_collar
  have hyΩ : y ∈ (C.Ω : Set (E n)) := C.Ωc_sub (by rw [C.Y_def] at hy; exact hy.1)
  let q : ℝ → E n := fun t => y + t • (x - y)
  have hqc : Continuous q := by fun_prop
  have hq0 : q 0 = y := by simp [q]
  have hq1 : q 1 = x := by simp [q]
  set T : Set ℝ := {t | t ∈ Icc (0 : ℝ) 1 ∧ ∀ u ∈ Icc (0 : ℝ) t, q u ∈ (C.Ω : Set (E n))} with hT
  have h0T : (0 : ℝ) ∈ T := by
    refine ⟨⟨le_rfl, zero_le_one⟩, fun u hu0 => ?_⟩
    have : u = 0 := le_antisymm hu0.2 hu0.1
    rw [this, hq0]; exact hyΩ
  have hbdd : BddAbove T := ⟨1, fun t ht => ht.1.2⟩
  set t₁ := sSup T with ht₁
  have ht₁0 : 0 ≤ t₁ := le_csSup hbdd h0T
  have ht₁1 : t₁ ≤ 1 := csSup_le ⟨0, h0T⟩ (fun t ht => ht.1.2)
  have hxy : ‖x - y‖ ≥ 0 := norm_nonneg _
  have hbR : ENNReal.ofReal (Real.sqrt Λ * ‖x - y‖) < ENNReal.ofReal (2 * C.R) := by
    rw [ENNReal.ofReal_lt_ofReal_iff (by linarith [C.R_pos])]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hx.le (Real.sqrt_nonneg _)) hρ
  -- points before `t₁` lie in `Ω` and in `Kc`
  have hbefore : ∀ u, 0 ≤ u → u < t₁ → q u ∈ (C.Ω : Set (E n)) ∧ q u ∈ Kc := by
    intro u hu0 hut
    obtain ⟨t, htT, hut'⟩ := exists_lt_of_lt_csSup ⟨0, h0T⟩ hut
    have hqu : ∀ u' ∈ Icc (0 : ℝ) u, q u' ∈ (C.Ω : Set (E n)) :=
      fun u' hu' => htT.2 u' ⟨hu'.1, hu'.2.trans hut'.le⟩
    refine ⟨hqu u ⟨hu0, le_rfl⟩, ?_⟩
    have hseg : ∀ s ∈ Icc (0 : ℝ) 1, y + s • (q u - y) ∈ (C.Ω : Set (E n)) := by
      intro s hs
      have : y + s • (q u - y) = q (s * u) := by
        simp only [q]; rw [add_sub_cancel_left, smul_smul]
      rw [this]
      exact hqu _ ⟨mul_nonneg hs.1 hu0, by nlinarith [hs.2, hs.1]⟩
    have hedle := ed_le_euc_of_segment C hΛ hu hseg
    have hnorm : ‖y - q u‖ ≤ ‖x - y‖ := by
      have : y - q u = -(u • (x - y)) := by simp only [q]; abel
      rw [this, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hu0]
      have : u ≤ 1 := hut.le.trans ht₁1
      nlinarith [norm_nonneg (x - y)]
    have hlt : C.ed y (q u) < ENNReal.ofReal (2 * C.R) :=
      lt_of_le_of_lt hedle (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _))) hbR)
    exact (hnear y hy (q u) hlt).1
  have hlimΩ : q t₁ ∈ (C.Ω : Set (E n)) := by
    rcases eq_or_lt_of_le ht₁0 with h | h
    · rw [← h, hq0]; exact hyΩ
    · have hcl : t₁ ∈ closure (Ico (0 : ℝ) t₁) := by rw [closure_Ico h.ne]; exact ⟨ht₁0, le_rfl⟩
      have : q t₁ ∈ closure (q '' Ico (0 : ℝ) t₁) :=
        image_closure_subset_closure_image hqc ⟨t₁, hcl, rfl⟩
      have hsub : q '' Ico (0 : ℝ) t₁ ⊆ Kc := by
        rintro _ ⟨u, hu', rfl⟩; exact (hbefore u hu'.1 hu'.2).2
      exact C.Ωc_sub (hKcΩc (hKc.isClosed.closure_subset_iff.2 hsub this))
  have ht₁T : t₁ ∈ T := by
    refine ⟨⟨ht₁0, ht₁1⟩, fun u hu' => ?_⟩
    rcases eq_or_lt_of_le hu'.2 with h | h
    · rw [h]; exact hlimΩ
    · exact (hbefore u hu'.1 h).1
  have ht1 : t₁ = 1 := by
    by_contra hne
    have hlt1 : t₁ < 1 := lt_of_le_of_ne ht₁1 hne
    have hopen : IsOpen (q ⁻¹' (C.Ω : Set (E n))) := C.Ω.isOpen.preimage hqc
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen t₁ hlimΩ
    set δ := min (ε / 2) (1 - t₁) with hδ
    have hδpos : 0 < δ := lt_min (by linarith) (by linarith)
    have hmemT : t₁ + δ ∈ T := by
      refine ⟨⟨by linarith, by linarith [min_le_right (ε / 2) (1 - t₁)]⟩, fun u hu' => ?_⟩
      by_cases hut : u ≤ t₁
      · exact ht₁T.2 u ⟨hu'.1, hut⟩
      · apply hball
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor
        · linarith [not_le.1 hut]
        · linarith [hu'.2, min_le_left (ε / 2) (1 - t₁)]
    have := le_csSup hbdd hmemT
    linarith
  have := ht₁T.2 1 ⟨zero_le_one, ht1.symm.le⟩
  rwa [hq1] at this
