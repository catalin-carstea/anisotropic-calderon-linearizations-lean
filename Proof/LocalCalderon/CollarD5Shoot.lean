module

public import Proof.LocalCalderon.CollarD5Band
public import Proof.LocalCalderon.CollarD4Normal
public import Proof.LocalCalderon.CollarD4IdxFam
import Proof.LocalCalderon.CollarD4IdxShoot
import Mathlib

/-! Uniform parametric geodesic shooting for the reference collar metric. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set LocalCalderon.Thm21 D4X D4Local D1 Idx Construct
open scoped ContDiff
variable {n : ℕ}

/-- Recover the chart data independent of the final collar radius. -/
def Collar.core (C : Collar n) : Core n where
  Ω := C.Ω
  gm := C.gm
  vert := C.vert
  ε := C.ε
  W := C.W
  Ωc := C.Ωc
  ψ := C.ψ
  zp := C.zp
  t₀ := C.t₀
  R₀ := C.R₀
  cstar := C.cstar
  Y := C.Y
  Yh := C.Yh
  Y₀ := C.Y₀
  χ := C.χ
  ε_pos := C.ε_pos
  gm_smooth := C.gm_smooth
  gm_posDef := C.gm_posDef
  W_open := C.W_open
  W_sub := C.W_sub
  Ωc_sub := C.Ωc_sub
  ψ_smooth := C.ψ_smooth
  zp_smooth := C.zp_smooth
  eikonal := C.eikonal
  convex := C.convex
  cstar_pos := C.cstar_pos
  t₀_pos := C.t₀_pos
  t₀_small := C.t₀_small
  R₀_pos := C.R₀_pos
  Y_def := C.Y_def
  Yh_def := C.Yh_def
  Y_compact := C.Y_compact
  zero_mem := C.zero_mem
  outer := C.outer
  Y₀_open := C.Y₀_open
  Y₀_conn := C.Y₀_conn
  Yh_sub := C.Yh_sub
  Y₀_sub := C.Y₀_sub
  χ_smooth := C.χ_smooth
  χ_supp := C.χ_supp
  χ_range := C.χ_range
  χ_one := C.χ_one

theorem Collar.core_bounded {C : Collar n} {K : ℕ → ℝ} (hC : C.Bounded K) : C.core.Bd K := by
  obtain ⟨hgm, hell, hψ, hzp, hχ, hΩ, hε, hcstar, _, _, _, ht₀, hR₀⟩ := hC
  exact ⟨hgm, hell, hψ, hzp, hχ, hΩ, hε, hcstar, ht₀, hR₀⟩

/-- Small normal charts on a uniform scale. The velocity may vary with the
base point within each local chart. -/
theorem uniform_collar_shooting (K : ℕ → ℝ) (hK : 0 < K 0) :
    ∃ l > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ r > (0 : ℝ), ∃ Λ > (0 : ℝ),
      ∀ C : Collar n, C.Bounded K → ∀ y ∈ C.Y,
        Metric.ball y l ⊆ (C.Ωc : Set (E n)) ∧
        ∃ γ : (E n × E n) × ℝ → E n, ContDiff ℝ ∞ γ ∧
        let k := coreK C.core y l
        (∀ z ∈ Metric.ball 0 1, (k z).PosDef) ∧
        (∀ i j, ContDiffOn ℝ ∞ (fun z => k z i j) (Metric.ball 0 1)) ∧
        (∀ v w : E n, w ∈ Metric.ball 0 1 →
          Λ⁻¹ * ‖v‖ ^ 2 ≤ gIn k w v v ∧ gIn k w v v ≤ Λ * ‖v‖ ^ 2) ∧
        ShootClauses δ r k γ := by
  let Λg := Lg n K
  have hg : 0 < Λg := by linarith [one_le_Lg' (n := n) K]
  let l := min 1 ((K 0)⁻¹ / Real.sqrt Λg)
  have hl : 0 < l := lt_min one_pos (div_pos (inv_pos.mpr hK) (Real.sqrt_pos.mpr hg))
  obtain ⟨Λ, hΛ, B, hcore⟩ := core_bounds (n := n) K hK
  obtain ⟨δ, hδ, r, hr, hshoot⟩ := shoot_data (n := n) Λ B hΛ
  refine ⟨l, hl, δ, hδ, r, hr, Λ, hΛ, fun C hC y hy => ?_⟩
  have hR : (K 0)⁻¹ ≤ C.R := hC.2.2.2.2.2.2.2.2.2.2.1
  have hshort : Real.sqrt Λg * l < 2 * C.R := by
    calc
      _ ≤ Real.sqrt Λg * ((K 0)⁻¹ / Real.sqrt Λg) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.sqrt_nonneg _)
      _ = (K 0)⁻¹ := by field_simp [(Real.sqrt_pos.mpr hg).ne']
      _ < _ := by linarith [C.R_pos]
  have hball : Metric.ball y l ⊆ C.Ωc := fun x hx =>
    (euclid_ball_in_collar C hg (fun z hz => g_upper C hC hz) hy hl hshort x hx).1
  let k := coreK C.core y l
  obtain ⟨_, hks, hsym, hell, hj⟩ :=
    hcore C.core (Collar.core_bounded hC) y l hl (min_le_left _ _) (hball.trans C.Ωc_sub)
  obtain ⟨γ, hγ, hdata⟩ := hshoot k hks hsym hell hj
  refine ⟨hball, γ, hγ, ?_, hks, fun v w hw => hell w hw v, hdata⟩
  intro z hz
  exact BG.metric_posDef_of_elliptic k z Λ⁻¹ (inv_pos.mpr hΛ) (hsym z hz) (fun v => (hell z hz v).1)

end LocalCalderon.Thm21.Geom
