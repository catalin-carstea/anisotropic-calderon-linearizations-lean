module

public import Proof.LocalCalderon.CollarD5UnitRay
import Mathlib

/-! The intrinsic logarithm in the physical initial-velocity coordinates. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set LocalCalderon.Thm21 D4X D4Local D1 Construct
open scoped ContDiff ENNReal
variable {n : ℕ}

def Collar.normalLabels (C : Collar n) (y : E n) : Set (E n) :=
  {v | gIn C.g y v v < (2 * C.R) ^ 2}

def Collar.normalLabel (C : Collar n) (y x : E n) : E n :=
  Function.invFunOn (C.ex y) (C.normalLabels y) x

/-- The physical velocity is independent of the label of a ray in `C.ex`. -/
def Collar.velocityLog (C : Collar n) (p : P n) : E n :=
  fderiv ℝ (C.ex p.2) 0 (C.normalLabel p.2 p.1)

theorem normalLabel_ray (C : Collar n) {y u : E n} (hy : y ∈ C.Y) (hu : gIn C.g y u u = 1)
    {τ : ℝ} (hτ : 0 ≤ τ) (hτR : τ < 2 * C.R) :
    C.normalLabel y (ray C y u τ) = τ • u := by
  have hτ' : |τ| < 2 * C.R := by rwa [abs_of_nonneg hτ]
  exact (normal_of C hy).2.2.1.leftInvOn_invFunOn (ray_mem C hu hτ')

theorem velocityLog_ray (C : Collar n) {y u : E n} (hy : y ∈ C.Y) (hu : gIn C.g y u u = 1)
    {τ : ℝ} (hτ : 0 ≤ τ) (hτR : τ < 2 * C.R) :
    C.velocityLog (ray C y u τ, y) = τ • deriv (ray C y u) 0 := by
  change fderiv ℝ (C.ex y) 0 (C.normalLabel y (ray C y u τ)) = _
  rw [normalLabel_ray C hy hu hτ hτR, map_smul, ray_deriv_zero C hy]

/-- Every short non-diagonal pair in the collar belongs to a reference ray at
the separation given by the metric distance. -/
theorem exists_unit_ray_of_ed (C : Collar n) {p : P n}
    (hy : p.2 ∈ C.Y) (hneq : p.1 ≠ p.2) (hshort : C.ed p.1 p.2 < ENNReal.ofReal (2 * C.R)) :
    ∃ u : E n, gIn C.g p.2 u u = 1 ∧ 0 < C.d p.1 p.2 ∧ C.d p.1 p.2 < 2 * C.R ∧
      ray C p.2 u (C.d p.1 p.2) = p.1 := by
  have hyΩ := C.Ωc_sub ((C.Y_def ▸ hy) : _ ∧ _ ∧ _).1
  obtain ⟨_, h0, _, _, hdist, hsurj⟩ := normal_of C hy
  have hp' : cedist C.g C.Ω p.2 p.1 < ENNReal.ofReal (2 * C.R) := by
    rw [cedist_comm']
    exact hshort
  obtain ⟨v, hv, he⟩ := hsurj p.1 hp'
  have hvne : v ≠ 0 := fun hv' => hneq (by rw [← he, hv', h0])
  have hpD : C.ed p.1 p.2 = ENNReal.ofReal (gNorm C.g p.2 v) := by
    unfold Collar.ed
    rw [cedist_comm', ← he]
    exact hdist v hv
  have hpd := cc_gam_posDef C 0 hyΩ
  have hvpos : 0 < gIn C.g p.2 v v := by
    change 0 < gInner (C.gam 0) p.2 v.ofLp v.ofLp
    rw [PG.gInner_eq]
    exact hpd.dotProduct_mulVec_pos (fun h => hvne (WithLp.ofLp_injective 2 h))
  let a := gNorm C.g p.2 v
  have ha : 0 < a := Real.sqrt_pos.mpr hvpos
  have hsq : a ^ 2 = gIn C.g p.2 v v := Real.sq_sqrt hvpos.le
  have hd : C.d p.1 p.2 = a := by
    change (C.ed p.1 p.2).toReal = a
    rw [hpD, ENNReal.toReal_ofReal ha.le]
  have hA : a < 2 * C.R := by
    rw [hpD, ENNReal.ofReal_lt_ofReal_iff (by linarith [C.R_pos])] at hshort
    exact hshort
  let u := a⁻¹ • v
  have hu : gIn C.g p.2 u u = 1 := by
    change gIn C.g p.2 (a⁻¹ • v) (a⁻¹ • v) = 1
    rw [gIn_smul_vectors, ← hsq, ← mul_pow, inv_mul_cancel₀ ha.ne', one_pow]
  refine ⟨u, hu, hd ▸ ha, hd ▸ hA, ?_⟩
  rw [hd]
  simpa only [ray, u, smul_smul, mul_inv_cancel₀ ha.ne', one_smul] using he

theorem velocityLog_norm {K : ℕ → ℝ} {C : Collar n} (hC : C.Bounded K) {p : P n}
    (hy : p.2 ∈ C.Y) (hneq : p.1 ≠ p.2) (hshort : C.ed p.1 p.2 < ENNReal.ofReal (2 * C.R)) :
    gNorm C.g p.2 (C.velocityLog p) = C.d p.1 p.2 := by
  obtain ⟨u, hu, hpos, hR, hx⟩ := exists_unit_ray_of_ed C hy hneq hshort
  let τ := C.d p.1 p.2
  have he : C.velocityLog p = τ • deriv (ray C p.2 u) 0 := by
    rw [← velocityLog_ray C hy hu hpos.le hR]
    congr 1
    exact Prod.ext hx.symm rfl
  rw [he, gNorm, gIn_smul_vectors, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpos.le, ← gNorm,
    ray_initial_unit_speed hC hy hu, mul_one]

end LocalCalderon.Thm21.Geom
