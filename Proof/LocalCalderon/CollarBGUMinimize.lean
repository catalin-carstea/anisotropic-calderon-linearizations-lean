module

public import Proof.LocalCalderon.CollarBGULength
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.BG
open LocalCalderon.Thm21 Set Metric Filter Bundle TauCeti TauCeti.Manifold
open scoped Manifold ContDiff Topology ENNReal
variable {n : ℕ}

/-- The real-valued Riemannian distance on the global metric extension. -/
def shootingRiemDist (G : GMetric n) (x : E n) (q : WithMetric G.riem) : ℝ :=
  (Manifold.riemannianEDist 𝓘(ℝ, E n) (WithMetric.toWithMetric G.riem x) q).toReal

/-- Norm of the gradient of distance from a fixed centre on the global metric extension. -/
def shootingRiemGradNorm (G : GMetric n) (x y : E n) : ℝ :=
  ‖mgradient 𝓘(ℝ, E n) (shootingRiemDist G x) (WithMetric.toWithMetric G.riem y)‖

private theorem gNorm_bounds (k : MetricField n) (x v : E n) (a b : ℝ)
    (hl : a * ‖v‖ ^ 2 ≤ gIn k x v v) (hu : gIn k x v v ≤ b * ‖v‖ ^ 2) :
    Real.sqrt a * ‖v‖ ≤ gNorm k x v ∧ gNorm k x v ≤ Real.sqrt b * ‖v‖ := by
  constructor
  · simpa only [Real.sqrt_mul' _ (sq_nonneg ‖v‖), Real.sqrt_sq (norm_nonneg _), gNorm]
      using Real.sqrt_le_sqrt hl
  · simpa only [Real.sqrt_mul' _ (sq_nonneg ‖v‖), Real.sqrt_sq (norm_nonneg _), gNorm]
      using Real.sqrt_le_sqrt hu

/-- Short pairs admit a common smooth family of minimizing geodesics and a
normal-coordinate distance formula. All radii are uniform over the metric family. -/
theorem uniform_minimizing_shooting (Λ : ℝ) (B : ℕ → ℝ) (hΛ : 0 < Λ) :
    ∃ δ > (0 : ℝ), ∃ r > (0 : ℝ), ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧ ∀ k : MetricField n,
      (∀ a b, ContDiffOn ℝ ∞ (fun x => k x a b) (ball 0 1)) →
      (∀ x ∈ ball (0 : E n) 1, (k x).IsSymm) →
      (∀ x ∈ ball (0 : E n) 1, ∀ v : E n,
        Λ⁻¹ * ‖v‖ ^ 2 ≤ gIn k x v v ∧ gIn k x v v ≤ Λ * ‖v‖ ^ 2) →
      (∀ j a b, ∀ x ∈ ball (0 : E n) 1, ‖iteratedFDeriv ℝ j (fun y => k y a b) x‖ ≤ B j) →
      ∃ (G : GMetric n) (γ : (E n × E n) × ℝ → E n),
        EqOn G.g k (ball 0 (5 / 8)) ∧ ContDiff ℝ ∞ γ ∧
        (∀ j, 1 ≤ j → ∀ z ∈ ball (0 : E n) (1 / 4) ×ˢ ball (0 : E n) (1 / 4),
          ‖iteratedFDeriv ℝ j (fun q => γ (q, 1)) z‖ ≤ C j) ∧
        ∀ x : E n, ‖x‖ ≤ 1 / 4 →
          let s := ball (0 : E n) (1 / 4)
          let e := fun w => γ ((x, w), 1)
          (∀ w ∈ s, ∃ L : E n ≃L[ℝ] E n,
            (L : E n →L[ℝ] E n) = fderiv ℝ (fun z => δ⁻¹ • (e z - x)) w ∧
              ‖(L.symm : E n →L[ℝ] E n)‖ ≤ 2) ∧
          InjOn e s ∧
          ∀ y ∈ ball x r, ∃ w ∈ s,
            let c := fun t => γ ((x, w), t)
            IsGeod k c ∧ c 0 = x ∧ c 1 = y ∧
              (∀ t ∈ Icc (0 : ℝ) 1, c t ∈ ball 0 (1 / 2)) ∧
              curveLen k c = cdist k (ball 0 1) x y ∧
              cdist k (ball 0 1) x y = gNorm k x (δ • w) ∧
              cdist k (ball 0 1) x y = cdist G.g univ x y ∧
              ‖δ • w‖ ≤ 2 * ‖y - x‖ ∧
              (y ≠ x → shootingRiemGradNorm G x y = 1) ∧ HasDerivAt c (δ • w) 0 := by
  obtain ⟨δ, hδ, -, C, hC, hγ⟩ := uniform_smooth_shooting (n := n) Λ B hΛ
  let R := Real.sqrt Λ⁻¹ * (δ / 4)
  let r := min (δ / 16) (R / (4 * Real.sqrt Λ))
  have hRp : 0 < R := by dsimp [R]; positivity
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  refine ⟨δ, hδ, r, hr, C, hC, ?_⟩
  intro k hs hm hell hb
  have hlo x hx v := (hell x hx v).1
  have hp x hx := metric_posDef_of_elliptic k x Λ⁻¹ (inv_pos.mpr hΛ) (hm x hx) (hlo x hx)
  obtain ⟨G, hG, hGle⟩ := metric_extension k Λ⁻¹ (inv_pos.mpr hΛ) hs hp hlo
  obtain ⟨γ, hsm, hjet, hchart⟩ := hγ k hs hm hlo hb
  refine ⟨G, γ, hG, hsm, hjet, ?_⟩
  intro x hx
  let I := 𝓘(ℝ, E n)
  let T := WithMetric.toWithMetric G.riem
  let p := T x
  let S : Set (TangentSpace I p) := {v | (v : E n) ∈ ball (0 : E n) (δ / 4)}
  let : MetricSpace (WithMetric G.riem) :=
    TauCeti.MetricSpace.ofRiemannianMetric I _
  have hKx : x ∈ ball (0 : E n) 1 := mem_ball_zero_iff.mpr (hx.trans_lt (by norm_num))
  have hGx : G.g x = k x := hG (mem_ball_zero_iff.mpr (hx.trans_lt (by norm_num)))
  obtain ⟨htraj, hInv, hvelocity, hInj, himage⟩ := hchart x hx
  dsimp only at htraj hInv hvelocity hInj himage ⊢
  let e := fun w => γ ((x, w), 1)
  have hExp w (hw : w ∈ ball (0 : E n) (1 / 4)) :
      (δ • w : TangentSpace I p) ∈ expDomain I (WithMetric G.riem) p ∧
        riemannianExp I (WithMetric G.riem) p (δ • w) = T (e w) := by
    obtain ⟨hode, h0, hd, -⟩ := htraj w hw
    apply coord_geod_eq_exp G _ h0 hd
    intro t ht
    obtain ⟨hc, hode', ht'⟩ := hode t ht
    have hΓ (i j l : Fin n) := christoffel_eq_of_eventuallyEq
      (hG.eventuallyEq_of_mem (isOpen_ball.mem_nhds ht')) i j l
    exact ⟨hc, by simpa only [chr, hΓ] using hode'⟩
  have heC : ContDiff ℝ ∞ e := hsm.comp ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const)
  have hN : IsNormalDomain I (WithMetric G.riem) p S :=
    normalDomain_of_smooth_shooting G x δ hδ e heC hInj
      (fun w hw => by obtain ⟨L, hL, -⟩ := hInv w hw; exact ⟨L, hL⟩) hExp
  have hn (v : TangentSpace I p) : ‖v‖ = gNorm k x (v : E n) := by
    rw [withMetric_norm_eq_gNorm]
    simp only [gNorm, gIn, gInner, hGx]
  have hS : (ball 0 R : Set (TangentSpace I p)) ⊆ S := by
    intro v hv
    have h₁ := (gNorm_bounds k x v _ _ (hell x hKx v).1 (hell x hKx v).2).1
    have hh : ‖v‖ < R := mem_ball_zero_iff.mp hv
    rw [hn] at hh
    exact mem_ball_zero_iff.mpr
      (lt_of_mul_lt_mul_left (h₁.trans_lt hh) (Real.sqrt_nonneg _))
  refine ⟨hInv, hInj, ?_⟩
  intro y hy
  have hy' : y ∈ closedBall x (δ / 16) :=
    mem_closedBall.mpr ((mem_ball.mp hy).le.trans (min_le_left _ _))
  obtain ⟨w, hw, hend⟩ := himage hy'
  let c := fun t => γ ((x, w), t)
  have hc1 : c 1 = y := hend
  obtain ⟨hode, hc0, hd0, hstay⟩ := htraj w hw
  have hc : ContDiff ℝ 1 c :=
    (hsm.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  have hk : IsGeod k c := fun t ht =>
    have h := hode t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    ⟨h.1, h.2.1⟩
  have hunit : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ ball 0 1 := fun t ht =>
    ball_subset_ball (by norm_num) (hstay t ht)
  have hGstay : ∀ t ∈ Icc (0 : ℝ) 1, G.g (c t) = k (c t) := fun t ht =>
    hG (ball_subset_ball (by norm_num) (hstay t ht))
  have hg : IsGeod G.g c := isGeod_congr_on k G.g isOpen_ball hG.symm c
    (fun t ht => ball_subset_ball (by norm_num) (hstay t ht)) hk
  let v : TangentSpace I p := δ • w
  have hv : v ∈ ball 0 R := by
    apply mem_ball_zero_iff.mpr
    rw [hn]
    have hvb := (gNorm_bounds k x (δ • w) _ _ (hell x hKx (δ • w)).1
      (hell x hKx (δ • w)).2).2
    have hdist : ‖y - x‖ < R / (4 * Real.sqrt Λ) := by
      rw [← dist_eq_norm]
      exact (mem_ball.mp hy).trans_le (min_le_right _ _)
    have hvel : ‖δ • w‖ ≤ 2 * ‖y - x‖ := by simpa only [hend] using hvelocity w hw
    have hss : 0 < Real.sqrt Λ := Real.sqrt_pos.mpr hΛ
    have hdist' := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hss)).mp hdist
    refine hvb.trans_lt ((mul_le_mul_of_nonneg_left hvel hss.le).trans_lt ?_)
    nlinarith
  have hlenG : curveLen G.g c = gNorm G.g x (δ • w) :=
    curveLen_geod_initial G hc hg hc0 hd0
  have hexp : riemannianExp I (WithMetric G.riem) p v = T y :=
    (hExp w hw).2.trans (congrArg T hend)
  have hmin : cedist G.g univ x y = ENNReal.ofReal (curveLen G.g c) := by
    have hh := hN.edist_riemannianExp_eq_of_mem_ball hS hv
    rw [hexp, IsRiemannianManifold.out (I := I), riemannianEDist_eq_cedist] at hh
    rw [hlenG, ← withMetric_norm_eq_gNorm G x v, ofReal_norm]
    exact hh
  have hlen : curveLen G.g c = curveLen k c := by
    unfold curveLen
    apply intervalIntegral.integral_congr
    intro t ht
    have hh := hGstay t (by simpa [uIcc_of_le zero_le_one] using ht)
    simp only [gNorm, gIn, gInner, hh]
  have hcd := cdist_of_dominated_minimizer k G (fun i j => (hs i j).continuousOn) hGle
    (show c ∈ Adm (ball 0 1) x y from ⟨hc, hc0, hc1, hunit⟩) hGstay hmin
  refine ⟨w, hw, hk, hc0, hc1, hstay, hcd.symm, ?_, ?_, ?_, ?_, hd0⟩
  · rw [hcd, ← hlen, hlenG]
    simp only [gNorm, gIn, gInner, hGx]
  · change cdist k (ball 0 1) x y = (cedist G.g univ x y).toReal
    rw [hmin, ENNReal.toReal_ofReal, hlen, hcd]
    exact intervalIntegral.integral_nonneg zero_le_one fun _ _ => Real.sqrt_nonneg _
  · simpa only [hend] using hvelocity w hw
  · intro hne
    have hball : T y ∈ ball p R := by
      rw [← hN.image_riemannianExp_ball_eq_ball hS]
      exact ⟨v, hv, hexp⟩
    have hne' : T y ≠ p := fun hh => hne (WithMetric.toWithMetric_injective G.riem hh)
    have hD : (fun q : WithMetric G.riem => dist p q) = shootingRiemDist G x := by
      funext q
      exact IsRiemannianManifold.dist_eq_toReal_riemannianEDist I p q
    have hh := hN.norm_mgradient_dist hS hball hne'
    rw [hD] at hh
    exact hh

end LocalCalderon.Thm21.Geom.BG
