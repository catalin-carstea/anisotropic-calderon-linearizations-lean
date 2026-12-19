module

public import Proof.LocalCalderon.CollarBGUMinimize
import Mathlib

-- Adapted from Proof/LocalCalderon/CollarBGUMinimize.lean, CollarBGULength.lean and
-- CollarBGUExpBridge.lean (anisotropic-calderon-linearizations)

/-! # G4 helper: a uniform shooting chart at the origin with homogeneous rays and the exact
distance of every short ray endpoint -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.D4X
open LocalCalderon.Thm21 Set Metric Filter Bundle TauCeti TauCeti.Manifold
open scoped Manifold ContDiff Topology ENNReal
variable {n : ℕ}

theorem gNorm_bounds' (k : MetricField n) (x v : E n) (a b : ℝ)
    (hl : a * ‖v‖ ^ 2 ≤ gIn k x v v) (hu : gIn k x v v ≤ b * ‖v‖ ^ 2) :
    Real.sqrt a * ‖v‖ ≤ gNorm k x v ∧ gNorm k x v ≤ Real.sqrt b * ‖v‖ := by
  constructor
  · simpa only [Real.sqrt_mul' _ (sq_nonneg ‖v‖), Real.sqrt_sq (norm_nonneg _), gNorm]
      using Real.sqrt_le_sqrt hl
  · simpa only [Real.sqrt_mul' _ (sq_nonneg ‖v‖), Real.sqrt_sq (norm_nonneg _), gNorm]
      using Real.sqrt_le_sqrt hu

/-- `cdist_of_dominated_minimizer`, at the level of `cedist`. -/
theorem cedist_of_dominated_minimizer (k : MetricField n) (G : GMetric n)
    (hs : ∀ i j, ContinuousOn (fun x => k x i j) (ball 0 1))
    (hle : ∀ x ∈ ball (0 : E n) 1, ∀ v : E n, gIn G.g x v v ≤ gIn k x v v)
    {c : ℝ → E n} {x y : E n} (hc : c ∈ Adm (ball 0 1) x y)
    (he : ∀ t ∈ Icc (0 : ℝ) 1, G.g (c t) = k (c t))
    (hmin : cedist G.g univ x y = ENNReal.ofReal (curveLen G.g c)) :
    cedist k (ball 0 1) x y = ENNReal.ofReal (curveLen k c) := by
  have hlen : curveLen G.g c = curveLen k c := by
    unfold curveLen
    apply intervalIntegral.integral_congr
    intro t ht
    have h := he t (by simpa [uIcc_of_le zero_le_one] using ht)
    simp only [gNorm, gIn, gInner, h]
  apply le_antisymm (iInf₂_le c hc)
  apply le_iInf₂
  intro d hd
  have hG : cedist G.g univ x y ≤ ENNReal.ofReal (curveLen G.g d) :=
    iInf₂_le d ⟨hd.1, hd.2.1, hd.2.2.1, fun _ _ => trivial⟩
  rw [← hlen, ← hmin]
  refine hG.trans (ENNReal.ofReal_le_ofReal ?_)
  have hcont : ContinuousOn (fun t => gNorm k (d t) (deriv d t)) (Icc (0 : ℝ) 1) := by
    have hv (i : Fin n) : Continuous fun t => deriv d t i :=
      (EuclideanSpace.proj i : E n →L[ℝ] ℝ).continuous.comp
        (hd.1.continuous_deriv (by norm_num))
    unfold gNorm gIn gInner
    exact Real.continuous_sqrt.comp_continuousOn
      (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
        (((hs i j).comp hd.1.continuous.continuousOn hd.2.2.2).mul
          (hv i).continuousOn).mul (hv j).continuousOn)
  refine intervalIntegral.integral_mono_on zero_le_one
    ((BG.continuous_gNorm_deriv G hd.1).intervalIntegrable _ _) ?_ ?_
  · exact hcont.intervalIntegrable_of_Icc zero_le_one
  · intro t ht
    exact Real.sqrt_le_sqrt (hle (d t) (hd.2.2.2 t ht) (deriv d t))

/-- A coordinate geodesic on `(-1, 2)` is the exponential ray of its initial velocity. -/
theorem coord_geod_eq_exp_smul (G : GMetric n) {c : ℝ → E n} {x v : E n}
    (hc : ∀ t ∈ Ioo (-1 : ℝ) 2, ContDiffAt ℝ 2 c t ∧
      deriv (deriv c) t + chr G.g (c t) (deriv c t) (deriv c t) = 0)
    (h₀ : c 0 = x) (hv : HasDerivAt c v 0) :
    ∀ t ∈ Ioo (-1 : ℝ) 2,
      riemannianExp 𝓘(ℝ, E n) (WithMetric G.riem) (WithMetric.toWithMetric G.riem x)
        (t • (v : TangentSpace 𝓘(ℝ, E n) (WithMetric.toWithMetric G.riem x))) =
        WithMetric.toWithMetric G.riem (c t) := by
  let I := 𝓘(ℝ, E n)
  let p := WithMetric.toWithMetric G.riem x
  let d := WithMetric.toWithMetric G.riem ∘ c
  letI : IsContMDiffRiemannianBundle I 1 (E n)
      (fun y : WithMetric G.riem => TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let U := Ioo (-1 : ℝ) 2
  have hU : IsOpen U := isOpen_Ioo
  have hzero : (0 : ℝ) ∈ U := by norm_num [U]
  have hcd : ContDiffOn ℝ 2 c U := fun t ht => (hc t ht).1.contDiffWithinAt
  have hg : IsGeodesicCurveOn I d U := by
    apply (isGeodesicCurveOn_withMetric_iff G hU.uniqueDiffOn hcd).mpr
    refine ⟨hcd, fun t ht => ?_⟩
    obtain ⟨h1, h2⟩ := derivWithin_two_eq hU.uniqueDiffOn (fun t ht => (hc t ht).1) ht
    rw [h1, h2]
    exact (hc t ht).2
  have hd₀ : d 0 = p := congrArg (WithMetric.toWithMetric G.riem) h₀
  have hd := (WithMetric.hasMFDerivAt_toWithMetric (g := G.riem) (c 0)).comp 0
    (hv.hasFDerivAt.hasMFDerivAt)
  have hvel : curveVelocityWithin I d U 0 = v := by
    rw [curveVelocityWithin_apply,
      hd.hasMFDerivWithinAt.mfderivWithin (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr
        (hU.uniqueDiffOn 0 hzero))]
    change (1 : ℝ) • v = v
    exact one_smul ℝ v
  have hh : IsGeodesicCurveOnFrom I d U p v := by
    refine ⟨hg, hzero, ?_⟩
    exact TotalSpace.ext hd₀ (heq_of_eq hvel)
  intro t ht
  exact (riemannianExp_smul (I := I) p (v : TangentSpace I p) t).trans
    (hh.eqOn_maximalGeodesic ht)

/-- A uniform exponential chart at the origin: homogeneous rays, exact distances of short ray
endpoints, and every short point reached by a short ray. -/
theorem uniform_normal_shooting (Λ : ℝ) (B : ℕ → ℝ) (hΛ : 0 < Λ) :
    ∃ δ₀ > (0 : ℝ), ∃ r > (0 : ℝ), ∃ RT > (0 : ℝ), ∀ k : MetricField n,
      (∀ a b, ContDiffOn ℝ ∞ (fun x => k x a b) (ball 0 1)) →
      (∀ x ∈ ball (0 : E n) 1, (k x).IsSymm) →
      (∀ x ∈ ball (0 : E n) 1, ∀ v : E n,
        Λ⁻¹ * ‖v‖ ^ 2 ≤ gIn k x v v ∧ gIn k x v v ≤ Λ * ‖v‖ ^ 2) →
      (∀ j a b, ∀ x ∈ ball (0 : E n) 1, ‖iteratedFDeriv ℝ j (fun y => k y a b) x‖ ≤ B j) →
      ∃ γ : (E n × E n) × ℝ → E n, ContDiff ℝ ∞ γ ∧
        InjOn (fun w => γ ((0, w), 1)) (ball 0 (1 / 4)) ∧ γ ((0, 0), 1) = 0 ∧
        (∀ w ∈ ball (0 : E n) (1 / 8), ∀ t ∈ Ioo (-1 : ℝ) 2,
          γ ((0, t • w), 1) = γ ((0, w), t)) ∧
        (∀ w ∈ ball (0 : E n) (1 / 4), IsGeod k (fun t => γ ((0, w), t)) ∧
          γ ((0, w), 0) = 0 ∧ HasDerivAt (fun t => γ ((0, w), t)) (δ₀ • w) 0 ∧
          ∀ t ∈ Icc (0 : ℝ) 1, γ ((0, w), t) ∈ ball 0 (1 / 2)) ∧
        (∀ w ∈ ball (0 : E n) (1 / 4), gNorm k 0 (δ₀ • w) < RT →
          cedist k (ball 0 1) 0 (γ ((0, w), 1)) = ENNReal.ofReal (gNorm k 0 (δ₀ • w))) ∧
        (∀ ξ ∈ ball (0 : E n) r, ∃ w ∈ ball (0 : E n) (1 / 4),
          gNorm k 0 (δ₀ • w) < RT ∧ gNorm k 0 (δ₀ • w) ≤ 2 * Real.sqrt Λ * ‖ξ‖ ∧
            γ ((0, w), 1) = ξ) := by
  obtain ⟨δ, hδ, -, C, hC, hγ⟩ := BG.uniform_smooth_shooting (n := n) Λ B hΛ
  let R := Real.sqrt Λ⁻¹ * (δ / 4)
  let r := min (δ / 16) (R / (4 * Real.sqrt Λ))
  have hRp : 0 < R := by dsimp [R]; positivity
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  refine ⟨δ, hδ, r, hr, R, hRp, ?_⟩
  intro k hs hm hell hb
  have hlo x hx v := (hell x hx v).1
  have hp x hx := BG.metric_posDef_of_elliptic k x Λ⁻¹ (inv_pos.mpr hΛ) (hm x hx) (hlo x hx)
  obtain ⟨G, hG, hGle⟩ := BG.metric_extension k Λ⁻¹ (inv_pos.mpr hΛ) hs hp hlo
  obtain ⟨γ, hsm, -, hchart⟩ := hγ k hs hm hlo hb
  refine ⟨γ, hsm, ?_⟩
  let x : E n := 0
  have hx : ‖x‖ ≤ 1 / 4 := by simp [x]
  let I := 𝓘(ℝ, E n)
  let T := WithMetric.toWithMetric G.riem
  have hTinj : Function.Injective T := WithMetric.toWithMetric_injective G.riem
  let p := T x
  let S : Set (TangentSpace I p) := {v | (v : E n) ∈ ball (0 : E n) (δ / 4)}
  let : MetricSpace (WithMetric G.riem) :=
    TauCeti.MetricSpace.ofRiemannianMetric I _
  have hKx : x ∈ ball (0 : E n) 1 := mem_ball_zero_iff.mpr (hx.trans_lt (by norm_num))
  have hGx : G.g x = k x := hG (mem_ball_zero_iff.mpr (hx.trans_lt (by norm_num)))
  obtain ⟨htraj, hInv, hvelocity, hInj, himage⟩ := hchart x hx
  dsimp only at htraj hInv hvelocity hInj himage ⊢
  let e := fun w => γ ((x, w), 1)
  have hode' : ∀ w ∈ ball (0 : E n) (1 / 4), ∀ t ∈ Ioo (-1 : ℝ) 2,
      ContDiffAt ℝ 2 (fun r => γ ((x, w), r)) t ∧
        deriv (deriv (fun r => γ ((x, w), r))) t +
          chr G.g (γ ((x, w), t)) (deriv (fun r => γ ((x, w), r)) t)
            (deriv (fun r => γ ((x, w), r)) t) = 0 := by
    intro w hw t ht
    obtain ⟨hode, -, -, -⟩ := htraj w hw
    obtain ⟨hc, hode', ht'⟩ := hode t ht
    have hΓ (i j l : Fin n) := BG.christoffel_eq_of_eventuallyEq
      (hG.eventuallyEq_of_mem (isOpen_ball.mem_nhds ht')) i j l
    exact ⟨hc, by simpa only [chr, hΓ] using hode'⟩
  have hExp w (hw : w ∈ ball (0 : E n) (1 / 4)) :
      (δ • w : TangentSpace I p) ∈ expDomain I (WithMetric G.riem) p ∧
        riemannianExp I (WithMetric G.riem) p (δ • w) = T (e w) := by
    obtain ⟨-, h0, hd, -⟩ := htraj w hw
    exact BG.coord_geod_eq_exp G (hode' w hw) h0 hd
  have heC : ContDiff ℝ ∞ e := hsm.comp ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const)
  have hN : IsNormalDomain I (WithMetric G.riem) p S :=
    BG.normalDomain_of_smooth_shooting G x δ hδ e heC hInj
      (fun w hw => by obtain ⟨L, hL, -⟩ := hInv w hw; exact ⟨L, hL⟩) hExp
  have hn (v : TangentSpace I p) : ‖v‖ = gNorm k x (v : E n) := by
    rw [BG.withMetric_norm_eq_gNorm]
    simp only [gNorm, gIn, gInner, hGx]
  have hS : (ball 0 R : Set (TangentSpace I p)) ⊆ S := by
    intro v hv
    have h₁ := (gNorm_bounds' k x v _ _ (hell x hKx v).1 (hell x hKx v).2).1
    have hh : ‖v‖ < R := mem_ball_zero_iff.mp hv
    rw [hn] at hh
    exact mem_ball_zero_iff.mpr
      (lt_of_mul_lt_mul_left (h₁.trans_lt hh) (Real.sqrt_nonneg _))
  have h0s : (0 : E n) ∈ ball (0 : E n) (1 / 4) := mem_ball_self (by norm_num)
  refine ⟨hInj, ?_, ?_, ?_, ?_, ?_⟩
  · -- the centre
    apply hTinj
    have h := (hExp 0 h0s).2
    rw [smul_zero] at h
    rw [← h]
    exact riemannianExp_zero (I := I) p
  · -- homogeneity
    intro w hw t ht
    have hw4 : w ∈ ball (0 : E n) (1 / 4) :=
      ball_subset_ball (by norm_num) hw
    have htw : t • w ∈ ball (0 : E n) (1 / 4) := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]
      have h1 : |t| < 2 := abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩
      have h2 : ‖w‖ < 1 / 8 := mem_ball_zero_iff.mp hw
      calc |t| * ‖w‖ ≤ 2 * ‖w‖ := by gcongr
        _ < 1 / 4 := by linarith
    apply hTinj
    obtain ⟨-, h0, hd, -⟩ := htraj w hw4
    have h1 := (hExp (t • w) htw).2
    have h2 := coord_geod_eq_exp_smul G (hode' w hw4) h0 hd t ht
    rw [← h1]
    rw [show (δ • (t • w) : TangentSpace I p) = t • (δ • w : TangentSpace I p) from
      smul_comm δ t w]
    exact h2
  · -- per-ray data
    intro w hw
    obtain ⟨hode, hc0, hd0, hstay⟩ := htraj w hw
    refine ⟨fun t ht => ?_, hc0, hd0, hstay⟩
    have h := hode t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨h.1, h.2.1⟩
  · -- exact distances
    intro w hw hwR
    let c := fun t => γ ((x, w), t)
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
    have hg : IsGeod G.g c := BG.isGeod_congr_on k G.g isOpen_ball hG.symm c
      (fun t ht => ball_subset_ball (by norm_num) (hstay t ht)) hk
    let v : TangentSpace I p := δ • w
    have hv : v ∈ ball 0 R := by
      apply mem_ball_zero_iff.mpr
      rw [hn]
      exact hwR
    have hlenG : curveLen G.g c = gNorm G.g x (δ • w) :=
      BG.curveLen_geod_initial G hc hg hc0 hd0
    have hexp : riemannianExp I (WithMetric G.riem) p v = T (e w) := (hExp w hw).2
    have hmin : cedist G.g univ x (e w) = ENNReal.ofReal (curveLen G.g c) := by
      have hh := hN.edist_riemannianExp_eq_of_mem_ball hS hv
      rw [hexp, IsRiemannianManifold.out (I := I), BG.riemannianEDist_eq_cedist] at hh
      rw [hlenG, ← BG.withMetric_norm_eq_gNorm G x v, ofReal_norm]
      exact hh
    have hlen : curveLen G.g c = curveLen k c := by
      unfold curveLen
      apply intervalIntegral.integral_congr
      intro t ht
      have hh := hGstay t (by simpa [uIcc_of_le zero_le_one] using ht)
      simp only [gNorm, gIn, gInner, hh]
    have hcd := cedist_of_dominated_minimizer k G (fun i j => (hs i j).continuousOn) hGle
      (show c ∈ Adm (ball 0 1) x (e w) from ⟨hc, hc0, rfl, hunit⟩) hGstay hmin
    rw [hcd, ← hlen, hlenG]
    simp only [gNorm, gIn, gInner, hGx, x]
  · -- every short point is reached
    intro y hy
    have hyr : dist y x < r := by
      simp only [x, dist_zero_right]; exact mem_ball_zero_iff.mp hy
    have hy' : y ∈ closedBall x (δ / 16) :=
      mem_closedBall.mpr (hyr.le.trans (min_le_left _ _))
    obtain ⟨w, hw, hend⟩ := himage hy'
    have hvel0 : ‖δ • w‖ ≤ 2 * ‖y - x‖ := by simpa only [hend] using hvelocity w hw
    have hvb0 := (gNorm_bounds' k x (δ • w) _ _ (hell x hKx (δ • w)).1
      (hell x hKx (δ • w)).2).2
    have hbound : gNorm k 0 (δ • w) ≤ 2 * Real.sqrt Λ * ‖y‖ := by
      have hx0 : y - x = y := by simp [x]
      rw [hx0] at hvel0
      calc gNorm k 0 (δ • w) ≤ Real.sqrt Λ * ‖δ • w‖ := hvb0
        _ ≤ Real.sqrt Λ * (2 * ‖y‖) := mul_le_mul_of_nonneg_left hvel0 (Real.sqrt_nonneg _)
        _ = 2 * Real.sqrt Λ * ‖y‖ := by ring
    refine ⟨w, hw, ?_, hbound, hend⟩
    have hvb := (gNorm_bounds' k x (δ • w) _ _ (hell x hKx (δ • w)).1
      (hell x hKx (δ • w)).2).2
    have hdist : ‖y - x‖ < R / (4 * Real.sqrt Λ) := by
      rw [← dist_eq_norm]
      exact hyr.trans_le (min_le_right _ _)
    have hvel : ‖δ • w‖ ≤ 2 * ‖y - x‖ := by simpa only [hend] using hvelocity w hw
    have hss : 0 < Real.sqrt Λ := Real.sqrt_pos.mpr hΛ
    have hdist' := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hss)).mp hdist
    refine hvb.trans_lt ((mul_le_mul_of_nonneg_left hvel hss.le).trans_lt ?_)
    nlinarith

end LocalCalderon.Thm21.Geom.D4X
