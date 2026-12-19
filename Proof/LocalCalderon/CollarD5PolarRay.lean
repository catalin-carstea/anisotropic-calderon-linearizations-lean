module

public import Proof.LocalCalderon.CollarD5Vertical
import Mathlib

/-! Polar fibres of the collar chart are precisely the prescribed reference rays. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set Filter LocalCalderon.Thm21 D4X D4Local D1 Construct
open scoped Topology ENNReal
variable {n : ℕ}

abbrev Horiz (n : ℕ) := E n × UnitDirections n

def Collar.horizontal (C : Collar n) : Set (Horiz n) := interior C.Y ×ˢ univ

theorem Collar.horizontal_open (C : Collar n) : IsOpen C.horizontal :=
  isOpen_interior.prod isOpen_univ

/-- For each horizontal direction, one reference-ray label works at all short radii. -/
theorem polar_inverse_ray {K : ℕ → ℝ} {C : Collar n} (hC : C.Bounded K)
    {a : ℝ} (haR : a < 2 * C.R) {e : OpenPartialHomeomorph (P n) (Horiz n × ℝ)}
    (es : e.source = C.logDomain a)
    (ev : ∀ p ∈ e.source, (e p).1.1 = p.2 ∧ (e p).2 = C.d p.1 p.2)
    (edir : ∀ p ∈ e.source, ((e p).1.2 : E n) = ‖C.velocityLog p‖⁻¹ • C.velocityLog p)
    (z : Horiz n) (hz : z ∈ C.horizontal) :
      ∃ u : E n, gIn C.g z.1 u u = 1 ∧
        ∀ τ ∈ Ioo (0 : ℝ) a, e.symm (z,τ) = (ray C z.1 u τ,z.1) := by
  let y := z.1
  let ξ : E n := z.2
  have hy : y ∈ C.Y := interior_subset hz.1
  have hξ : ‖ξ‖ = 1 := by
    have H := z.2.property
    change dist ξ 0 = 1 at H
    simpa only [dist_zero_right] using H
  have hξne : ξ ≠ 0 := norm_ne_zero_iff.mp (hξ ▸ one_ne_zero)
  let d := gNorm C.g y ξ
  have hd : 0 < d := velocity_norm_pos hz.1 hξne
  let v : E n := d⁻¹ • ξ
  have hv : gNorm C.g y v = 1 := by
    change gNorm C.g y (d⁻¹ • ξ) = 1
    rw [gNorm_smul_nonneg _ _ _ (inv_nonneg.mpr hd.le), show gNorm C.g y ξ = d from rfl,
      inv_mul_cancel₀ hd.ne']
  obtain ⟨u, hL⟩ := (normal_velocity_bijective hC hy).2 v
  have hu0 : gNorm C.g y u = 1 := by
    rw [← normal_velocity_norm hC hy u, hL, hv]
  have hpd := cc_gam_posDef C 0 (C.Ωc_sub ((C.Y_def ▸ hy) : _ ∧ _ ∧ _).1)
  have hnon : 0 ≤ gIn C.g y u u := by
    change 0 ≤ gInner (C.gam 0) y u.ofLp u.ofLp
    rw [PG.gInner_eq]
    exact hpd.posSemidef.dotProduct_mulVec_nonneg _
  have hu : gIn C.g y u u = 1 := by
    have h := congrArg (fun r : ℝ => r ^ 2) hu0
    rw [gNorm, Real.sq_sqrt hnon, one_pow] at h
    exact h
  refine ⟨u, hu, fun τ hτ => ?_⟩
  let p : P n := (ray C y u τ,y)
  have hτR := hτ.2.trans haR
  have hp : p ∈ e.source := by
    rw [es]
    have hfin : C.ed p.1 p.2 = ENNReal.ofReal τ := by
      change cedist C.g C.Ω (ray C y u τ) y = _
      rw [cedist_comm', ray_cedist C hy hu hτ.1.le hτR]
    exact ⟨hz.1, ray_ne C hy hu hτ.1 hτR, hfin ▸ (ENNReal.ofReal_lt_ofReal_iff (hτ.1.trans hτ.2)).2 hτ.2⟩
  have he := ev p hp
  have hvlog : C.velocityLog p = (τ * d⁻¹) • ξ := by
    rw [show p = (ray C y u τ,y) from rfl, velocityLog_ray C hy hu hτ.1.le hτR, ray_deriv_zero C hy,
      hL]
    exact smul_smul _ _ _
  have hdir := edir p hp
  rw [hvlog, norm_smul, Real.norm_of_nonneg (mul_pos hτ.1 (inv_pos.mpr hd)).le, hξ, mul_one, smul_smul,
    inv_mul_cancel₀ (mul_pos hτ.1 (inv_pos.mpr hd)).ne', one_smul] at hdir
  have heq : e p = (z,τ) := by
    refine Prod.ext (Prod.ext he.1 (Subtype.ext hdir)) ?_
    exact he.2.trans (ray_d_eq hy hu hτ.1.le hτR)
  rw [← heq, e.left_inv hp]

end LocalCalderon.Thm21.Geom
