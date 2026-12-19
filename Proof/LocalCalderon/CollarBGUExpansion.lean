module

public import Proof.LocalCalderon.CollarBGUEikonal
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.BG
open LocalCalderon.Thm21 Set Metric Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology
variable {n : ℕ}

/-- A bound on acceleration controls the deviation of a unit-time curve
from its initial affine approximation. -/
theorem norm_endpoint_sub_initial_velocity_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ → E) (A : ℝ) (hA : 0 ≤ A)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 c t)
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv (deriv c) t‖ ≤ A) :
    ‖c 1 - c 0 - deriv c 0‖ ≤ A := by
  have hd t (ht : t ∈ Icc (0 : ℝ) 1) : DifferentiableAt ℝ (deriv c) t :=
    (((hc t ht).fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const).differentiableAt (by norm_num)
  have hvel t (ht : t ∈ Ico (0 : ℝ) 1) : ‖deriv c t - deriv c 0‖ ≤ A := by
    have hh := norm_image_sub_le_of_norm_deriv_le_segment'
      (a := 0) (b := 1) (f := deriv c) (f' := deriv (deriv c))
      (fun z hz => (hd z hz).hasDerivAt.hasDerivWithinAt)
      (fun z hz => ha z ⟨hz.1, hz.2.le⟩) t ⟨ht.1, ht.2.le⟩
    exact hh.trans (mul_le_of_le_one_right hA (by simpa using ht.2.le))
  let e : ℝ → E := fun t => c t - t • deriv c 0
  have hde t (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt e (deriv c t - deriv c 0) (Icc 0 1) t := by
    have h' : HasDerivAt e (deriv c t - (1 : ℝ) • deriv c 0) t :=
      ((hc t ht).differentiableAt (by norm_num)).hasDerivAt.sub
        ((hasDerivAt_id t).smul_const (deriv c 0))
    simpa only [one_smul] using h'.hasDerivWithinAt
  have hh := norm_image_sub_le_of_norm_deriv_le_segment_01' hde hvel
  convert hh using 1
  simp only [e, one_smul, zero_smul, sub_zero]
  abel_nf

/-- A uniform quadratic approximation to the distance by the frozen norm.
The witnesses for minimization and the approximation use the same geodesic. -/
theorem uniform_distance_frozen_norm (Λ : ℝ) (B : ℕ → ℝ) (hΛ : 0 < Λ) :
    ∃ r > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ k : MetricField n,
      (∀ a b, ContDiffOn ℝ ∞ (fun x => k x a b) (ball 0 1)) →
      (∀ x ∈ ball (0 : E n) 1, (k x).IsSymm) →
      (∀ x ∈ ball (0 : E n) 1, ∀ v : E n,
        Λ⁻¹ * ‖v‖ ^ 2 ≤ gIn k x v v ∧ gIn k x v v ≤ Λ * ‖v‖ ^ 2) →
      (∀ j a b, ∀ x ∈ ball (0 : E n) 1, ‖iteratedFDeriv ℝ j (fun y => k y a b) x‖ ≤ B j) →
      ∀ x : E n, ‖x‖ ≤ 1 / 4 → ∀ y ∈ ball x r,
        |cdist k (ball 0 1) x y - gNorm k x (y - x)| ≤ C * ‖y - x‖ ^ 2 ∧
        (∃ c : ℝ → E n, IsGeod k c ∧ c 0 = x ∧ c 1 = y ∧
          (∀ t ∈ Icc (0 : ℝ) 1, c t ∈ ball 0 (1 / 2)) ∧ curveLen k c = cdist k (ball 0 1) x y) := by
  obtain ⟨δ, hδ, r, hr, _, _, H⟩ := uniform_minimizing_shooting (n := n) Λ B hΛ
  let A := |D1.ccΓB n (jetConstant Λ B)|
  let L := 2 * Real.sqrt Λ / Real.sqrt Λ⁻¹
  let K := (n : ℝ) ^ 3 * A * L ^ 2
  have hK : 0 ≤ K := by dsimp [K, A]; positivity
  refine ⟨r, hr, Real.sqrt Λ * K, mul_nonneg (Real.sqrt_nonneg _) hK, ?_⟩
  intro k hs hm he hb x hx y hy
  obtain ⟨G, γ, hG, hsm, -, hchart⟩ := H k hs hm he hb
  obtain ⟨w, -, hk, h0, h1, hstay, hlen, hd, -, hvel, -, hi⟩ := (hchart x hx).2.2 y hy
  let c : ℝ → E n := fun t => γ ((x, w), t)
  let v : E n := δ • w
  have hcp : ContDiff ℝ 1 c := (hsm.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  have heq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : G.g (c t) = k (c t) :=
    hG (ball_subset_ball (by norm_num) (hstay t ht))
  have hGx : G.g x = k x := h0 ▸ heq 0 (left_mem_Icc.mpr zero_le_one)
  have hx₁ : x ∈ ball (0 : E n) 1 := mem_ball_zero_iff.mpr (hx.trans_lt (by norm_num))
  have hKG : IsGeod G.g c := isGeod_congr_on k G.g isOpen_ball hG.symm c
    (fun t ht => ball_subset_ball (by norm_num) (hstay t ht)) hk
  have hconst (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      gNorm k (c t) (deriv c t) = gNorm k x v := by
    have hh := gNorm_geod_initial G hcp hKG h0 hi t ht
    simpa only [gNorm, gIn, gInner, heq t ht, hGx] using hh
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hspeed (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖deriv c t‖ ≤ L * ‖y - x‖ := by
    have hc₁ : c t ∈ ball (0 : E n) 1 := ball_subset_ball (by norm_num) (hstay t ht)
    have hh := Real.sqrt_le_sqrt (he (c t) hc₁ (deriv c t)).1
    rw [Real.sqrt_mul (inv_nonneg.mpr hΛ.le), Real.sqrt_sq (norm_nonneg _)] at hh
    change _ ≤ gNorm k (c t) (deriv c t) at hh
    rw [hconst t ht] at hh
    have hu := Real.sqrt_le_sqrt (he x hx₁ v).2
    rw [Real.sqrt_mul hΛ.le, Real.sqrt_sq (norm_nonneg _)] at hu
    have hprod := hh.trans (hu.trans (mul_le_mul_of_nonneg_left hvel (Real.sqrt_nonneg _)))
    -- Divide the speed estimate by the positive lower metric factor.
    calc
      ‖deriv c t‖ ≤ (Real.sqrt Λ * (2 * ‖y - x‖)) / Real.sqrt Λ⁻¹ :=
        (le_div_iff₀ (Real.sqrt_pos.mpr (inv_pos.mpr hΛ))).mpr (by simpa only [mul_comm (‖deriv c t‖)] using hprod)
      _ = L * ‖y - x‖ := by unfold L; ring
  have hacc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖deriv (deriv c) t‖ ≤ K * ‖y - x‖ ^ 2 := by
    have hct : c t ∈ ball (0 : E n) 1 := ball_subset_ball (by norm_num) (hstay t ht)
    have hΓ i j l :=
      (christoffel_bounds Λ B hΛ k hs hm (fun z hz u => (he z hz u).1) hb hct i j l l).1.trans
        (le_abs_self _)
    rw [eq_neg_of_add_eq_zero_left (hk t ht).2, norm_neg]
    refine (chr_norm_bound k (c t) (deriv c t) (deriv c t) A hΓ).trans ?_
    calc
      _ ≤ (n : ℝ) * ((n : ℝ) * ((n : ℝ) * (A * (L * ‖y - x‖) * (L * ‖y - x‖)))) := by gcongr <;> exact hspeed t ht
      _ = _ := by unfold K; ring
  change c 0 = x at h0
  change c 1 = y at h1
  change HasDerivAt c v 0 at hi
  have hend := norm_endpoint_sub_initial_velocity_le c (K * ‖y - x‖ ^ 2) (by positivity)
    (fun t ht => (hk t ht).1) hacc
  rw [h0, h1, hi.deriv, norm_sub_rev] at hend
  refine ⟨?_, ⟨c, hk, h0, h1, hstay, hlen⟩⟩
  rw [hd]
  let I := 𝓘(ℝ, E n)
  let p := WithMetric.toWithMetric G.riem x
  let u : TangentSpace I p := v
  let z : TangentSpace I p := y - x
  have hnorm (a : TangentSpace I p) : ‖a‖ = gNorm k x (a : E n) := by
    rw [withMetric_norm_eq_gNorm]
    simp only [gNorm, gIn, gInner, hGx]
  have htri : |gNorm k x v - gNorm k x (y - x)| ≤ gNorm k x (v - (y - x)) := by
    have hh := abs_norm_sub_norm_le u z
    rw [hnorm, hnorm, hnorm] at hh
    exact hh
  have hup := Real.sqrt_le_sqrt (he x hx₁ (v - (y - x))).2
  rw [Real.sqrt_mul hΛ.le, Real.sqrt_sq (norm_nonneg _)] at hup
  exact htri.trans (hup.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hend (Real.sqrt_nonneg _)))

end LocalCalderon.Thm21.Geom.BG
