module
public import Proof.LocalCalderon.ENodeDefs
import Proof.LocalCalderon.CollarBG
import Proof.LocalCalderon.ENodeGlueMetric
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter
open scoped ENNReal ContDiff
variable {n : ℕ}

/-- A single threshold puts the error annuli strictly inside the inner tube. -/
theorem e3_radius_small (K : ℕ → ℝ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n, C.Bounded K →
      ∀ y ∈ C.Y, 3 * C.r m s y < C.R := by
  obtain ⟨m₀, hm₀, hscale⟩ := BG.scale_m0
  obtain ⟨j, hj⟩ := exists_nat_gt (K 0)
  refine ⟨m₀ + j, fun m hm s hs C hC y hy => ?_⟩
  have hmj : j ≤ m := by omega
  have hmpos : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hKm : K 0 < (m : ℝ) := hj.trans_le (by exact_mod_cast hmj)
  have hyψ : |C.ψ y| ≤ 3 * C.t₀ := by rw [C.Y_def] at hy; exact hy.2.2
  have ht : C.t y ≤ 1 / 16 := by
    unfold Collar.t
    linarith [(abs_le.mp hyψ).2, C.t₀_small]
  have hw := RadiusAux.wS_pos s (C.t y) hs.1
  have hwW := BG.wS_le_W0 hs.1 hs.2 ht
  have h := hscale m (by omega) _ hw hwW
  rw [← BG.Collar_r_eq C hs.1 y] at h
  change 10 * (m : ℝ) * C.z m s y ≤ _ at h
  have hK : 0 < K 0 := Metric.pos_of_mem_ball (hC.2.2.2.2.2.1 (C.Y_sub_Ω hy))
  have hR := hC.2.2.2.2.2.2.2.2.2.2.1
  have hr : 0 < C.r m s y := BG.Collar_r_pos C hs.1 y
  have hr1 : C.r m s y ≤ 1 := by
    rw [BG.Collar_r_eq C hs.1 y]
    exact pow_le_one₀ hw.le (hwW.trans BG.W0_lt_one.le)
  have hrz : C.r m s y ≤ C.z m s y := by
    unfold Collar.z
    simpa using Real.rpow_le_rpow_of_exponent_ge hr hr1
      (show (1 / 18 : ℝ) ≤ 1 by norm_num)
  have h1 : 3 * C.r m s y * K 0 < 1 := by
    nlinarith [BG.W0_lt_one, mul_nonneg hr.le (sub_nonneg.mpr hKm.le),
      mul_nonneg (sub_nonneg.mpr hrz) (show 0 ≤ (m : ℝ) by linarith)]
  apply lt_of_lt_of_le _ hR
  rw [← one_div]
  exact (lt_div_iff₀ hK).2 h1

/-- The commutator part of the second moment vanishes throughout the collar's exterior ball. -/
theorem e3_mom2_commutator_vanishes (S : Setting n) (θ₀ : ℝ → ℝ) (m : ℕ) (s Cc : ℝ)
    (H R₁ R₂ : P n → ℂ) (h : S.Errors θ₀ m s Cc H R₁ R₂)
    (hsmall : ∀ y ∈ S.C.Y, 3 * S.C.r m s y < S.C.R) :
    ∃ b : E n, ∃ ρ > (0 : ℝ), Metric.ball b ρ ⊆ S.C.Y₀ ∩ S.C.W ∧
      ∀ x ∈ Metric.ball b ρ, ∀ y, R₂ (x, y) = 0 := by
  obtain ⟨b, ρ, hρ, hb, hnear⟩ := S.C.near_W
  refine ⟨b, ρ, hρ, hb, ?_⟩
  intro x hx y
  by_contra hn
  obtain ⟨hy, hyW, -, hd⟩ := h.2.1 (x, y) hn
  have hlt : S.C.ed x y < ENNReal.ofReal (2 * S.C.R) :=
    hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith [S.C.R_pos])).2
      (by linarith [hsmall y (interior_subset hy), S.C.R_pos]))
  exact hyW (hnear x hx y hlt)

/-- The same exterior ball works for the full second moment when (B) is multiplication. -/
theorem e3_mom2_vanishes_mul (S : Setting n) (θ₀ : ℝ → ℝ) (m : ℕ) (s Cc : ℝ)
    (H R₁ R₂ : P n → ℂ) (h : S.Errors θ₀ m s Cc H R₁ R₂)
    (hsmall : ∀ y ∈ S.C.Y, 3 * S.C.r m s y < S.C.R)
    (c2 : E n → Matrix (Fin n) (Fin n) ℂ) (c1 : E n → Fin n → ℂ)
    (c0 b0 : E n → ℂ) (hB : S.BForm c2 c1 c0)
    (hmul : ∀ φ y, S.B φ y = b0 y * φ y) (u : E n → ℂ) :
    ∃ b : E n, ∃ ρ > (0 : ℝ), Metric.ball b ρ ⊆ S.C.Y₀ ∩ S.C.W ∧
      ∀ x ∈ Metric.ball b ρ, S.mom2 θ₀ m s R₂ u x = 0 := by
  have hc : b0 =ᵐ[volume.restrict S.C.W] 0 := by
    have he (y : E n) : b0 y = c0 y := by
      have h := hB.1 (fun _ => 1) contDiff_const y
      simpa [hmul, d1, d2] using h
    exact Filter.EventuallyEq.trans (ae_of_all _ he) hB.2.2.2.2.2.2
  obtain ⟨b, ρ, hρ, hb, hnear⟩ := S.C.near_W
  refine ⟨b, ρ, hρ, hb, fun x hx => ?_⟩
  have hdist (y : E n) (hy : y ∈ S.C.Y)
      (hd : S.C.ed x y ≤ ENNReal.ofReal (3 * S.C.r m s y)) : y ∈ S.C.W :=
    hnear x hx y (hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith [S.C.R_pos])).2
      (by linarith [hsmall y hy, S.C.R_pos])))
  have hR (y : E n) : R₂ (x, y) = 0 := by
    by_contra hn
    obtain ⟨hy, hyW, -, hd⟩ := h.2.1 (x, y) hn
    exact hyW (hdist y (interior_subset hy) hd)
  have hcz := (ae_restrict_iff' S.C.W_open.measurableSet).1 hc
  have hz : ∀ᵐ y ∂volume.restrict (interior S.C.Y),
      S.G (x, y) * S.B (fun y' =>
        (1 - (S.C.cut θ₀ m s (x, y') : ℂ)) * (S.C.χ y' : ℂ) * u y') y = 0 := by
    filter_upwards [ae_restrict_of_ae hcz, ae_restrict_mem isOpen_interior.measurableSet]
      with y hyW hy
    rw [hmul]
    by_cases hd : S.C.ed x y < ENNReal.ofReal (3 * S.C.r m s y)
    · simp [hyW (hdist y (interior_subset hy) hd.le)]
    · rw [show S.C.cut θ₀ m s (x, y) = 1 from if_neg hd]
      simp
  simp [Setting.mom2, hR, integral_eq_zero_of_ae hz]

end LocalCalderon.Thm21.Geom
