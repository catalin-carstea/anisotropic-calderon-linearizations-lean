module

public import Proof.LocalCalderon.CollarBGUHessianForm
import Proof.LocalCalderon.CollarBGUHessianVanishing
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Eikonal
import TauCeti.Geometry.Manifold.Riemannian.Hessian.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Hessian.SquaredDistance
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.BG
open LocalCalderon.Thm21 Set Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology Matrix
variable {n : ℕ}

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 80000

/-- Coordinate vector representative of the gradient. -/
def coordinateGradient (G : GMetric n) (f : E n → ℝ) (y : E n) : E n :=
  WithLp.toLp 2 (gradVec G.g f y)

theorem coordinateGradient_contDiffAt (G : GMetric n) (f : E n → ℝ) (y : E n)
    (hf : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (coordinateGradient G f) y := by
  have he : coordinateGradient G f = fun z =>
      ∑ i, (∑ j, (G.g z)⁻¹ i j * d1 f j z) • (axis i : E n) := by
    funext z
    exact (D1.cc_sum_axis (coordinateGradient G f z)).symm
  rw [he]
  apply ContDiffAt.sum
  intro i hi
  apply ContDiffAt.smul_const
  apply ContDiffAt.sum
  intro j hj
  exact (contDiff_ginv G i j).contDiffAt.mul
    ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)

theorem gcl_coordinateGradient (G : GMetric n) (f : E n → ℝ) (y u : E n) :
    gcl G y u (coordinateGradient G f y) = fderiv ℝ f y u := by
  let d : Fin n → ℝ := fun j => d1 f j y
  have hm : (G.g y) *ᵥ gradVec G.g f y = d := by
    change (G.g y) *ᵥ ((G.g y)⁻¹ *ᵥ d) = d
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (G.posDef y).det_pos.ne'),
      Matrix.one_mulVec]
  rw [gcl_apply, gIn, D1.gInner_eq]
  change (fun i => u i) ⬝ᵥ ((G.g y) *ᵥ gradVec G.g f y) = _
  rw [hm, apply_eq_sum_axis]
  rfl

/-- At a critical point where the Hessian is twice the metric, the coordinate
gradient has derivative twice the identity. -/
theorem fderiv_coordinateGradient_eq_two_id (G : GMetric n) (f : E n → ℝ) (y : E n)
    (hf : ContDiffAt ℝ ∞ f y) (h₀ : fderiv ℝ f y = 0) (hH : hessDefect G f y = 0) :
    coordinateGradient G f y = 0 ∧
      fderiv ℝ (coordinateGradient G f) y = (2 : ℝ) • ContinuousLinearMap.id ℝ (E n) := by
  let W := coordinateGradient G f
  have hW₀ : W y = 0 := by
    ext i
    simp [W, coordinateGradient, gradVec, d1, h₀]
  refine ⟨hW₀, ?_⟩
  apply ContinuousLinearMap.ext
  intro u
  have hh v : gcl G y v (fderiv ℝ W y u) = fderiv ℝ (fderiv ℝ f) y u v := by
    have hleft :=
      (((contDiff_gcl G).differentiable (by simp) y).hasFDerivAt.clm_apply
        (hasFDerivAt_const v y)).clm_apply
          ((coordinateGradient_contDiffAt G f y hf).differentiableAt (by simp)).hasFDerivAt
    have hright :=
      ((hf.fderiv_right (m := 1) (by simp : (1 : ℕ∞ω) + 1 ≤ ∞)).differentiableAt
        (by norm_num)).hasFDerivAt.clm_apply (hasFDerivAt_const v y)
    have he : (fun z => gcl G z v (W z)) = fun z => fderiv ℝ f z v :=
      funext fun z => gcl_coordinateGradient G f z v
    rw [he] at hleft
    have hEq := DFunLike.congr_fun (hleft.unique hright) u
    have hz : coordinateGradient G f y = 0 := hW₀
    simpa [W, hz] using hEq
  have hH' v : fderiv ℝ (fderiv ℝ f) y u v = 2 * gcl G y u v := by
    have h := DFunLike.congr_fun (DFunLike.congr_fun hH u) v
    change fderiv ℝ (fderiv ℝ f) y u v -
      fderiv ℝ f y (christoffelSecondKind (gcl G) y u v) - 2 * gcl G y u v = 0 at h
    rw [h₀] at h
    change fderiv ℝ (fderiv ℝ f) y u v - 0 - 2 * gcl G y u v = 0 at h
    linarith
  change fderiv ℝ W y u = (2 : ℝ) • u
  let a := fderiv ℝ W y u - (2 : ℝ) • u
  have ha : gcl G y a a = 0 := by
    have h := hh a
    rw [hH' a, gcl_symm G y u a] at h
    change gcl G y a (fderiv ℝ W y u - (2 : ℝ) • u) = 0
    rw [map_sub, map_smul, smul_eq_mul, h, sub_self]
  exact sub_eq_zero.mp (by
    by_contra hne
    exact (gcl_self_pos G y hne).ne' ha)

/-- The squared-distance Hessian defect and its first derivative vanish at
the centre. The eikonal identity on the punctured neighbourhood gives the
radial annihilation needed for the first derivative. -/
theorem hessDefect_sq_distance_zero (G : GMetric n) (x : E n) {U : Set (E n)}
    (hU : IsOpen U) (hx : x ∈ U)
    (hs : ContDiffOn ℝ ∞ (fun y => shootingRiemDist G x (WithMetric.toWithMetric G.riem y) ^ 2) U)
    (hgrad : ∀ y ∈ U, y ≠ x → shootingRiemGradNorm G x y = 1) :
    let f := fun y => shootingRiemDist G x (WithMetric.toWithMetric G.riem y) ^ 2
    hessDefect G f x = 0 ∧ fderiv ℝ (hessDefect G f) x = 0 := by
  let I := 𝓘(ℝ, E n)
  let T := WithMetric.toWithMetric G.riem
  let M := WithMetric G.riem
  let p := T x
  let d := shootingRiemDist G x
  let f : E n → ℝ := fun y => d (T y) ^ 2
  let W := coordinateGradient G f
  have hf y (hy : y ∈ U) : ContDiffAt ℝ ∞ f y := hs.contDiffAt (hU.mem_nhds hy)
  let : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I _
  let : IsContMDiffRiemannianBundle I 1 (E n) (fun q : M => TangentSpace I q) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hd : d = fun q => dist p q := by
    funext q
    exact (IsRiemannianManifold.dist_eq_toReal_riemannianEDist I p q).symm
  have hF : f ∘ WithMetric.ofWithMetric = fun q => d q ^ 2 := by
    funext q
    change d (T q.ofWithMetric) ^ 2 = _
    rw [show T q.ofWithMetric = q from WithMetric.toWithMetric_ofWithMetric G.riem q]
  have hFm y (hy : y ∈ U) : ContMDiffAt I 𝓘(ℝ) 2 (fun q => d q ^ 2) (T y) := by
    rw [← hF]
    exact ((hf y hy).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contMDiffAt.comp _
      WithMetric.contMDiff_ofWithMetric.contMDiffAt
  have hform (y : E n) (hy : y ∈ U) (u v : E n) :
      hessDefect G f y u v =
        hessian I (fun q => d q ^ 2) (T y) u v -
          2 * @inner ℝ (TangentSpace I (T y)) inferInstance u v := by
    have hh := G.hessian_eq (((hf y hy).of_le (by simp : (2 : ℕ∞ω) ≤ ∞))) u v
    rw [hF] at hh
    have hin (a b : TangentSpace I (T y)) : inner ℝ a b = gIn G.g y a b := by
      rw [WithMetric.inner_def]
      simp only [WithMetric.mfderiv_ofWithMetric_apply]
      exact G.riem_inner y a b
    rw [hessDefect_apply G f ((hf y hy).of_le (by simp)) u v, ← hh, hin u v]
  have hH : hessDefect G f x = 0 := by
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    have hh := hessian_dist_sq_self (I := I) p ((tangentSpaceCastModel I p).symm u)
      ((tangentSpaceCastModel I p).symm v)
    rw [hform x hx, hd]
    exact (congrArg (fun a : ℝ => a - _) hh).trans (sub_self _)
  have h0 : fderiv ℝ f x = 0 := by
    have hmin : IsMinOn f univ x := by
      intro y hy
      change d (T x) ^ 2 ≤ d (T y) ^ 2
      rw [hd]
      change dist p p ^ 2 ≤ dist p (T y) ^ 2
      rw [dist_self, zero_pow (by norm_num)]
      exact sq_nonneg _
    exact (hmin.isLocalMin univ_mem).fderiv_eq_zero
  obtain ⟨hW₀, hW₁⟩ := fderiv_coordinateGradient_eq_two_id G f x (hf x hx) h0 hH
  refine ⟨hH, fderiv_bilinear_defect_eq_zero (by norm_num) ?_ ?_ hH hW₀ hW₁ ?_ ?_⟩
  · exact (hessDefect_contDiffAt G f x (hf x hx)).of_le (by simp)
  · exact (coordinateGradient_contDiffAt G f x (hf x hx)).of_le (by simp)
  · filter_upwards [hU.mem_nhds hx] with y hy
    intro u v
    rw [hform y hy, hform y hy]
    exact congrArg₂ (fun a b : ℝ => a - 2 * b) (hessian_symm _ (hFm y hy) u v)
      (real_inner_comm _ _)
  · filter_upwards [hU.mem_nhds hx] with y hy
    by_cases hyx : y = x
    · subst y
      rw [hH]
      rfl
    have hpos : 0 < d (T y) := by
      rw [hd]
      exact dist_pos.mpr (fun h => hyx (WithMetric.toWithMetric_injective G.riem h.symm))
    have hdpos : ContMDiffAt I 𝓘(ℝ) 2 d (T y) := by
      have hr : (fun q => Real.sqrt (d q ^ 2)) = d := by
        funext q
        rw [hd, Real.sqrt_sq dist_nonneg]
      have ht := (Real.contDiffAt_sqrt (sq_pos_of_pos hpos).ne' : ContDiffAt ℝ 2 Real.sqrt _)
      have hh := ht.contMDiffAt.comp (T y) (hFm y hy)
      change ContMDiffAt I 𝓘(ℝ) 2 (fun q => Real.sqrt (d q ^ 2)) (T y) at hh
      rwa [hr] at hh
    have hnear : ∀ᶠ q : M in 𝓝 (T y), ‖mgradient I d q‖ ^ 2 = (1 : ℝ) := by
      have hq : (WithMetric.ofWithMetric : M → E n) ⁻¹' (U \ {x}) ∈ 𝓝 (T y) :=
        ((hU.sdiff isClosed_singleton).preimage WithMetric.continuous_ofWithMetric).mem_nhds
          (show y ∈ U \ {x} from ⟨hy, hyx⟩)
      filter_upwards [hq] with q hq'
      have hnorm := hgrad q.ofWithMetric hq'.1 hq'.2
      change ‖mgradient I d (T q.ofWithMetric)‖ = 1 at hnorm
      rw [show T q.ofWithMetric = q from WithMetric.toWithMetric_ofWithMetric G.riem q] at hnorm
      simp [hnorm]
    let Z := mgradient I d (T y)
    have hZ : ‖Z‖ = 1 := hgrad y hy hyx
    have hgradF : (W y : TangentSpace I (T y)) = (2 * d (T y)) • Z := by
      have hh := withMetric_mgradient_coord G f y ((hf y hy).differentiableAt (by simp))
      rw [hF, (hdpos.mdifferentiableAt (by norm_num)).mgradient_sq_apply] at hh
      exact hh.symm
    apply ContinuousLinearMap.ext
    intro v
    change hessDefect G f y (W y) v = 0
    let w : TangentSpace I (T y) := W y
    let v' : TangentSpace I (T y) := v
    have hinnerZ : inner ℝ Z Z = 1 := by
      rw [real_inner_self_eq_norm_sq, hZ, one_pow]
    have hw : mvfderiv I d (T y) w = 2 * d (T y) := by
      change mvfderiv I d (T y) (W y) = _
      rw [hgradF, map_smul, ← inner_mgradient Z, hinnerZ, smul_eq_mul, mul_one]
    have hkill := hessian_mgradient_eq_zero_of_eventually_norm_sq_eq_const hdpos hnear v'
    have hhkill : hessian I d (T y) w v' = 0 := by
      change hessian I d (T y) (W y) v' = _
      rw [hgradF, I.hessian_eq_inner_leviCivitaConnection_mgradient, map_smul,
        real_inner_smul_left, ← I.hessian_eq_inner_leviCivitaConnection_mgradient]
      exact mul_eq_zero_of_right _ hkill
    calc
      _ = hessian I (fun q => d q ^ 2) (T y) w v' - 2 * inner ℝ w v' := hform y hy _ _
      _ = 0 := by
        rw [hessian_sq hdpos, hw, hhkill]
        have hin : inner ℝ w v' = (2 * d (T y)) * mvfderiv I d (T y) v' := by
          change @inner ℝ (TangentSpace I (T y)) inferInstance (W y) v' = _
          rw [hgradF, real_inner_smul_left, inner_mgradient]
        rw [hin]
        ring

end LocalCalderon.Thm21.Geom.BG
