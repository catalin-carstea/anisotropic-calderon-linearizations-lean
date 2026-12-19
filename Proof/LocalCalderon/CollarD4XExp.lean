module

public import Proof.LocalCalderon.CollarD4XEnd
import Proof.LocalCalderon.CollarD4Scale
import Proof.LocalCalderon.CollarBGUMetric
import Mathlib

/-! # D4: `ell_expansions` and the eikonal part of `short_radial` -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.D4X
open LocalCalderon.Thm21 Set Filter Metric D4Local
open scoped ContDiff Topology ENNReal
variable {n : ℕ}

/-- Points of `Near` are in the rescaled regime of `pack`, for large `m`. -/
theorem near_pack (K : ℕ → ℝ) :
    ∃ (Λ : ℝ) (B : ℕ → ℝ) (ρ : ℝ) (Cj : ℕ → ℝ) (m₀ : ℕ), 0 < Λ ∧ 0 < ρ ∧ ρ ≤ 1 / 4 ∧
      ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n, C.Bounded K → ∀ p ∈ C.Near m s,
        m1 K ≤ m ∧ ScaledGeom C m s p.2 Λ B (bS K C m s p.2) ∧
        ‖aff p.2 (bS K C m s p.2) p.1‖ < ρ ∧
        0 < dB (kS K C m s p.2) (aff p.2 (bS K C m s p.2) p.1, 0) ∧
        BGAt (kS K C m s p.2) Cj (aff p.2 (bS K C m s p.2) p.1, 0) ∧
        BGAt (kS K C m s p.2) Cj (0, aff p.2 (bS K C m s p.2) p.1) ∧
        (C.ell m s =ᶠ[𝓝 p] fun q => (C.r m s p.2 * bS K C m s p.2)⁻¹ *
          dB (kS K C m s p.2) (aff p.2 (bS K C m s p.2) q.1, aff p.2 (bS K C m s p.2) q.2)) := by
  obtain ⟨Λ, B, ρ, Cj, hΛ, hρ, hρ4, hCj, H⟩ := pack (n := n) K
  have hL : 0 < Real.sqrt (Lg n K) := Real.sqrt_pos.mpr (by linarith [one_le_Lg' (n := n) K])
  obtain ⟨m₂, h2⟩ := near_scaled_small (n := n) K (ρ / Real.sqrt (Lg n K)) (by positivity)
  refine ⟨Λ, B, ρ, Cj, max (m1 K) m₂, hΛ, hρ, hρ4, fun m hm s hs C hC p hp => ?_⟩
  have hm1 : m1 K ≤ m := le_of_max_le_left hm
  have hm2 : m₂ ≤ m := le_of_max_le_right hm
  obtain ⟨G, HG⟩ := H C hC m hm1 s hs p.2 hp.1
  have hsm := h2 m hm2 s hs C hC p hp
  have hb := G.b_pos
  have hξ : ‖aff p.2 (bS K C m s p.2) p.1‖ < ρ := by
    have hβ : 0 ≤ C.β m s p.2 := by
      have : 0 < Real.sqrt (Lg n K) * C.β m s p.2 := hb
      exact (pos_of_mul_pos_right this hL.le).le
    rw [aff, norm_smul, Real.norm_of_nonneg hb.le]
    change Real.sqrt (Lg n K) * C.β m s p.2 * ‖p.1 - p.2‖ < ρ
    rw [lt_div_iff₀ hL] at hsm
    nlinarith
  obtain ⟨B1, B2, hgerm⟩ := HG p.1 hp.2.1 hξ
  refine ⟨hm1, G, hξ, ?_, B1, B2, hgerm⟩
  have happ := B1.2.2.1
  simp only [sub_zero] at happ
  have := dk_lower hΛ hCj G hξ happ
  have hξ0 : 0 < ‖aff p.2 (bS K C m s p.2) p.1‖ := by
    rw [norm_pos_iff]
    simp only [aff]
    exact smul_ne_zero hb.ne' (sub_ne_zero.mpr hp.2.1)
  have : 0 < Real.sqrt Λ⁻¹ * ‖aff p.2 (bS K C m s p.2) p.1‖ / 2 := by
    have := Real.sqrt_pos.mpr (inv_pos.mpr hΛ)
    positivity
  linarith

/-- Both endpoints: eikonal, Hessian of `ℓ²/2`, Laplacian of `ℓ`. -/
theorem ends (K : ℕ → ℝ) :
    ∃ (c₀ : ℝ) (m₀ : ℕ), ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n, C.Bounded K →
      ∀ p ∈ C.Near m s,
        let a := C.r m s p.2
        let b := bS K C m s p.2
        (∀ v : Fin n → ℝ, 0 ≤ gInner (C.h m s 0) p.1 v v ∧ 0 ≤ gInner (C.h m s 0) p.2 v v) ∧
        (gInner (C.h m s 0) p.1 (gradVec (C.h m s 0) (fun x => C.ell m s (x, p.2)) p.1)
          (gradVec (C.h m s 0) (fun x => C.ell m s (x, p.2)) p.1) = 1 ∧
        (∀ v : Fin n → ℝ, |covHess (C.h m s 0) (fun x => C.ell m s (x, p.2) ^ 2 / 2) p.1 v v -
          gInner (C.h m s 0) p.1 v v| ≤
            c₀ * (a * b * C.ell m s p) ^ 2 * gInner (C.h m s 0) p.1 v v) ∧
        |lap (C.h m s 0) (fun x => C.ell m s (x, p.2)) p.1 - (n - 1) / C.ell m s p| ≤
          n * c₀ * (a * b) ^ 2 * C.ell m s p) ∧
        (gInner (C.h m s 0) p.2 (gradVec (C.h m s 0) (fun y => C.ell m s (p.1, y)) p.2)
          (gradVec (C.h m s 0) (fun y => C.ell m s (p.1, y)) p.2) = 1 ∧
        (∀ v : Fin n → ℝ, |covHess (C.h m s 0) (fun y => C.ell m s (p.1, y) ^ 2 / 2) p.2 v v -
          gInner (C.h m s 0) p.2 v v| ≤
            c₀ * (a * b * C.ell m s p) ^ 2 * gInner (C.h m s 0) p.2 v v) ∧
        |lap (C.h m s 0) (fun y => C.ell m s (p.1, y)) p.2 - (n - 1) / C.ell m s p| ≤
          n * c₀ * (a * b) ^ 2 * C.ell m s p) := by
  obtain ⟨Λ, B, ρ, Cj, m₀, hΛ, hρ, hρ4, H⟩ := near_pack (n := n) K
  refine ⟨Cj 0, m₀, fun m hm s hs C hC p hp => ?_⟩
  obtain ⟨hm1, G, hξ, hpos, B1, B2, hgerm⟩ := H m hm s hs C hC p hp
  intro a b
  have ha : 0 < a := G.a_pos
  have hb : 0 < b := G.b_pos
  set k := kS K C m s p.2
  set ξ := aff p.2 b p.1 with hξ_def
  have hr : IsRescale (C.h m s 0) k p.2 a b := isRescale_kS K C m s p.2 ha.ne' hb.ne'
  have hball : ∀ η : E n, ‖η‖ < ρ → η ∈ Metric.ball (0 : E n) 1 := fun η hη =>
    mem_ball_zero_iff.mpr (by linarith)
  have hkd : ∀ η : E n, ‖η‖ < ρ → ∀ i l, DifferentiableAt ℝ (fun ζ => k ζ i l) η := by
    intro η hη i l
    exact ((G.smooth i l).contDiffAt (isOpen_ball.mem_nhds (hball η hη))).differentiableAt
      (by simp)
  have hkpd : ∀ η : E n, ‖η‖ < ρ → (k η).PosDef := fun η hη =>
    BG.metric_posDef_of_elliptic k η Λ⁻¹ (inv_pos.mpr hΛ) (G.symm η (hball η hη))
      (fun v => (G.ell η (hball η hη) v).1)
  have hgerm' : C.ell m s =ᶠ[𝓝 p] fun q => (a * b)⁻¹ * dB k (aff p.2 b q.1, aff p.2 b q.2) :=
    hgerm
  have hpair : Continuous fun x : E n => (x, p.2) := by fun_prop
  have hpair2 : Continuous fun y : E n => (p.1, y) := by fun_prop
  have hself : aff p.2 b p.2 = 0 := aff_self _ _
  have hellp : C.ell m s p = (a * b)⁻¹ * dB k (ξ, 0) := by
    have := hgerm'.self_of_nhds
    rw [this]
    show (a * b)⁻¹ * dB k (aff p.2 b p.1, aff p.2 b p.2) = _
    rw [hself]
  have hcomm : dB k (0, ξ) = dB k (ξ, 0) := dB_comm k 0 ξ
  have h2inf : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞) := by exact_mod_cast natCast_le_infty 2
  have hg : ∀ η : E n, ‖η‖ < ρ → ∀ v : Fin n → ℝ, 0 ≤ gInner k η v v := fun η hη v => by
    have := (G.ell η (hball η hη) (WithLp.toLp 2 v)).1
    exact le_trans (by positivity) this
  refine ⟨fun v => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [gInner_rescale hr]
    exact mul_nonneg (by positivity) (hg ξ hξ v)
  · rw [gInner_rescale hr, hself]
    exact mul_nonneg (by positivity) (hg 0 (by simpa using hρ) v)
  · -- `x` endpoint
    have hf : (fun x => C.ell m s (x, p.2)) =ᶠ[𝓝 p.1]
        fun z => (a * b)⁻¹ * (fun η => dB k (η, 0)) (aff p.2 b z) := by
      have : ∀ᶠ z in 𝓝 p.1, C.ell m s (z, p.2) =
          (a * b)⁻¹ * dB k (aff p.2 b z, aff p.2 b p.2) :=
        (hpair.tendsto p.1).eventually hgerm'
      filter_upwards [this] with z hz
      rw [hz]; simp [hself]
    have hD : ContDiffAt ℝ 2 (fun η => dB k (η, 0)) ξ :=
      ContDiffAt.comp (g := dB k) (f := fun η : E n => (η, (0 : E n))) ξ (B1.1.of_le h2inf)
        (by fun_prop)
    have R := endpoint_calc ha hb hr (hkd ξ hξ) (hkpd ξ hξ) hD hf hpos B1.2.2.2.2.1
      B1.2.2.2.2.2
    have hfx : C.ell m s (p.1, p.2) = C.ell m s p := rfl
    rw [hfx] at R
    exact R
  · -- `y` endpoint
    have h0 : ‖(0 : E n)‖ < ρ := by simpa using hρ
    have hf : (fun y => C.ell m s (p.1, y)) =ᶠ[𝓝 p.2]
        fun z => (a * b)⁻¹ * (fun η => dB k (η, ξ)) (aff p.2 b z) := by
      have : ∀ᶠ z in 𝓝 p.2, C.ell m s (p.1, z) =
          (a * b)⁻¹ * dB k (aff p.2 b p.1, aff p.2 b z) :=
        (hpair2.tendsto p.2).eventually hgerm'
      filter_upwards [this] with z hz
      rw [hz, dB_comm]
    have hD : ContDiffAt ℝ 2 (fun η => dB k (η, ξ)) (aff p.2 b p.2) := by
      rw [hself]
      exact ContDiffAt.comp (g := dB k) (f := fun η : E n => (η, ξ)) (0 : E n) (B2.1.of_le h2inf)
        (by fun_prop)
    have hpos' : 0 < (fun η => dB k (η, ξ)) (aff p.2 b p.2) := by
      simp only [hself]; rw [hcomm]; exact hpos
    have heik := B2.2.2.2.2.1
    have hhess := B2.2.2.2.2.2
    rw [← hself] at heik hhess
    have R := endpoint_calc ha hb hr (by rw [hself]; exact hkd 0 h0)
      (by rw [hself]; exact hkpd 0 h0) hD hf hpos' heik
      (c₀ := Cj 0) (by
        intro v
        have := hhess v
        simp only [hself] at this ⊢
        exact this)
    have hfx : C.ell m s (p.1, p.2) = C.ell m s p := rfl
    rw [hfx] at R
    exact R

end LocalCalderon.Thm21.Geom.D4X
