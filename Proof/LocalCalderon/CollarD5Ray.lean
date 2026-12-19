module

public import Proof.LocalCalderon.CollarD5LevelTest
public import Proof.LocalCalderon.CollarD4XRadial
import Mathlib

/-! Location and order of the moving front on the reference geodesic rays. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set LocalCalderon.Thm21 D4X D4Local D1
open scoped ContDiff ENNReal
variable {n : ℕ}

theorem ray_pair_near {C : Collar n} {m : ℕ} {s : ℝ} {y u : E n} (hy : y ∈ C.Y)
    (hu : gIn C.g y u u = 1) {τ : ℝ} (hτ : 0 < τ) (hτR : τ < 2 * C.R)
    (hτz : τ ≤ 10 * C.z m s y) :
    (ray C y u τ, y) ∈ C.Near m s := by
  refine ⟨hy, ray_ne C hy hu hτ hτR, ?_⟩
  change cedist C.g C.Ω (ray C y u τ) y ≤ _
  rw [cedist_comm', ray_cedist C hy hu hτ.le hτR]
  exact ENNReal.ofReal_le_ofReal hτz

theorem ray_d_eq {C : Collar n} {y u : E n} (hy : y ∈ C.Y) (hu : gIn C.g y u u = 1)
    {τ : ℝ} (hτ : 0 ≤ τ) (hτR : τ < 2 * C.R) : C.d (ray C y u τ) y = τ := by
  unfold Collar.d cdist
  rw [cedist_comm', ray_cedist C hy hu hτ hτR, ENNReal.toReal_ofReal hτ]

/-- Strict radial increase through the annuli where the short distance expansion applies. -/
theorem ray_ell_strict_mono (K : ℕ → ℝ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ (C : Collar n), C.Bounded K →
      ∀ y ∈ C.Y, ∀ u, gIn C.g y u u = 1 →
      StrictMonoOn (fun τ => C.ell m s (ray C y u τ, y))
        (Ioc 0 (10 * C.z m s y) ∩ Iio (2 * C.R)) := by
  obtain ⟨m₀, H⟩ := radial_deriv (n := n) K (1 / 2) (by norm_num)
  refine ⟨m₀, fun m hm s hs C hC y hy u hu => ?_⟩
  let f := fun τ => C.ell m s (ray C y u τ, y)
  let D := Ioc 0 (10 * C.z m s y) ∩ Iio (2 * C.R)
  have hconv : Convex ℝ D := (convex_Ioc _ _).inter (convex_Iio _)
  have hder (τ : ℝ) (hτ : τ ∈ D) :=
    H m hm s hs C hC y hy u hu τ hτ.1.1 hτ.1.2
  apply strictMonoOn_of_deriv_pos hconv (f := f)
    (fun τ hτ => (hder τ hτ).1.continuousAt.continuousWithinAt)
  intro τ hτ
  have hb := (abs_le.mp (hder τ (interior_subset hτ)).2).1
  have hpos := inv_pos.mpr (cc_r_pos C m hs.1 y)
  change -(1 / 2 * (C.r m s y)⁻¹) ≤ deriv f τ - (C.r m s y)⁻¹ at hb
  change 0 < deriv f τ
  linarith

/-- The moving level meets each reference ray once at short distance. Its radius
is between one third and two thirds of the local radius. -/
theorem ray_level_exists (K : ℕ → ℝ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ (C : Collar n), C.Bounded K →
      ∀ y ∈ C.Y, ∀ u, gIn C.g y u u = 1 →
      ∃ τ ∈ Ioo (C.r m s y / 3) (2 * C.r m s y / 3),
        C.ell m s (ray C y u τ, y) = 1 / 2 ∧
        ∀ τ' ∈ Ioc 0 (10 * C.z m s y) ∩ Iio (2 * C.R),
          C.ell m s (ray C y u τ', y) = 1 / 2 → τ' = τ := by
  obtain ⟨ms, hS⟩ := short_dist (n := n) K (1 / 8) (by norm_num)
  obtain ⟨md, hD⟩ := radial_deriv (n := n) K (1 / 2) (by norm_num)
  obtain ⟨mu, hU⟩ := ray_ell_strict_mono (n := n) K
  obtain ⟨mr, hR⟩ := radius_small_at_Y (n := n) zero_lt_one
  obtain ⟨mz, hZ⟩ := z_small (n := n) ((|K 0| + 1)⁻¹) (by positivity)
  refine ⟨ms + md + mu + mr + mz, fun m hm s hs C hC y hy u hu => ?_⟩
  let r := C.r m s y
  let z := C.z m s y
  let f := fun τ => C.ell m s (ray C y u τ, y)
  have hr : 0 < r := cc_r_pos C m hs.1 _
  have hz : r ≤ z := by
    change r ≤ r ^ (1 / 18 : ℝ)
    calc
      r = r ^ (1 : ℝ) := (Real.rpow_one r).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hr (hR m (by omega) s hs C y hy).le (by norm_num)
  have hK := cc_K0_pos C hC (C.Ωc_sub ((C.Y_def ▸ hy) : _ ∧ _ ∧ _).1)
  have hZ' := hZ m (by omega) s hs C y hy
  have hR' : 10 * z < 2 * C.R := by
    calc
      _ ≤ (|K 0| + 1)⁻¹ := hZ'
      _ < (K 0)⁻¹ := inv_strictAnti₀ hK (by linarith [le_abs_self (K 0)])
      _ ≤ C.R := hC.2.2.2.2.2.2.2.2.2.2.1
      _ < _ := by linarith [C.R_pos]
  have hI : Icc (r / 3) (2 * r / 3) ⊆ Ioc 0 (10 * z) ∩ Iio (2 * C.R) := by
    intro τ hτ
    have hτz : τ ≤ 10 * z := by linarith [hτ.2]
    exact ⟨⟨by linarith [hτ.1], hτz⟩, hτz.trans_lt hR'⟩
  have ha : r / 3 ∈ Icc (r / 3) (2 * r / 3) := ⟨le_rfl, by linarith⟩
  have hb : 2 * r / 3 ∈ Icc (r / 3) (2 * r / 3) := ⟨ha.2, le_rfl⟩
  have hbnd (τ : ℝ) (hτ : τ ∈ Icc (r / 3) (2 * r / 3)) :
      |f τ - τ / r| ≤ 1 / 8 * (τ / r) := by
    have H := hI hτ
    have h := hS m (by omega) s hs C hC (ray C y u τ, y)
      (ray_pair_near hy hu H.1.1 H.2 H.1.2)
    rw [ray_d_eq hy hu H.1.1.le H.2] at h
    exact h
  have hlow : f (r / 3) < 1 / 2 := by
    have h := (abs_le.mp (hbnd _ ha)).2
    rw [show (r / 3) / r = 1 / 3 by field_simp [hr.ne']] at h
    linarith
  have hhigh : 1 / 2 < f (2 * r / 3) := by
    have h := (abs_le.mp (hbnd _ hb)).1
    rw [show (2 * r / 3) / r = 2 / 3 by field_simp [hr.ne']] at h
    linarith
  have hcont : ContinuousOn f (Icc (r / 3) (2 * r / 3)) := by
    intro τ hτ
    have H := hI hτ
    exact (hD m (by omega) s hs C hC y hy u hu τ H.1.1 H.1.2).1.continuousAt.continuousWithinAt
  obtain ⟨τ, hτ, hτf⟩ := intermediate_value_Icc ha.2 hcont ⟨hlow.le, hhigh.le⟩
  have hτ' : τ ∈ Ioo (r / 3) (2 * r / 3) := by
    exact ⟨lt_of_le_of_ne hτ.1 (by intro h; rw [h, hτf] at hlow; exact (lt_irrefl _ hlow)),
      lt_of_le_of_ne hτ.2 (by intro h; rw [← h, hτf] at hhigh; exact (lt_irrefl _ hhigh))⟩
  refine ⟨τ, hτ', hτf, fun τ' hτ' hf' => ?_⟩
  exact (hU m (by omega) s hs C hC y hy u hu).injOn hτ' (hI hτ) (hf'.trans hτf.symm)

end LocalCalderon.Thm21.Geom
