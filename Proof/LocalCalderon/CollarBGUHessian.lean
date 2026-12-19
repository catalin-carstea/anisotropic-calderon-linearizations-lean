module

public import Proof.LocalCalderon.CollarBGUHessianTaylor
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.BG
open LocalCalderon.Thm21 Set Metric Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff Topology Manifold ENNReal
variable {n : ℕ}

attribute [local instance] hess_dual_normed hess_dual_space hess_form_normed hess_form_space
  hess_end_normed hess_end_space hess_gamma_normed hess_gamma_space

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1800000

theorem cdist_global_metric_comm (G : GMetric n) (x y : E n) :
    cdist G.g univ x y = cdist G.g univ y x := by
  unfold cdist
  rw [← riemannianEDist_eq_cedist, Manifold.riemannianEDist_comm, riemannianEDist_eq_cedist]

/-- Uniform quadratic error in the covariant Hessian of half the squared distance. -/
theorem uniform_distance_hessian (Λ : ℝ) (B : ℕ → ℝ) (hΛ : 0 < Λ) :
    ∃ ρ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ k : MetricField n,
      (∀ a b, ContDiffOn ℝ ∞ (fun x => k x a b) (ball 0 1)) →
      (∀ x ∈ ball (0 : E n) 1, (k x).IsSymm) →
      (∀ x ∈ ball (0 : E n) 1, ∀ v : E n,
        Λ⁻¹ * ‖v‖ ^ 2 ≤ gIn k x v v ∧ gIn k x v v ≤ Λ * ‖v‖ ^ 2) →
      (∀ j a b, ∀ x ∈ ball (0 : E n) 1, ‖iteratedFDeriv ℝ j (fun y => k y a b) x‖ ≤ B j) →
      ∀ p : E n × E n, p.1 ∈ ball (0 : E n) ρ → p.2 ∈ ball (0 : E n) ρ → p.1 ≠ p.2 →
        ∀ v : Fin n → ℝ,
          |covHess k (fun y => cdist k (ball 0 1) y p.2 ^ 2 / 2) p.1 v v -
              gInner k p.1 v v| ≤
            C * cdist k (ball 0 1) p.1 p.2 ^ 2 * gInner k p.1 v v := by
  obtain ⟨r, hr, _, _, H⟩ := uniform_smooth_distance_coordinates (n := n) Λ B hΛ
  obtain ⟨s, hs, A, hA, HQ⟩ := uniform_squared_distance_jets (n := n) Λ B hΛ
  obtain ⟨KΓ, hKΓ, HΓ⟩ := uniform_christoffel_operator_jets (n := n) Λ⁻¹ (inv_pos.mpr hΛ) B
  let a := ∑ j ∈ Finset.range 5, A j
  let b := ∑ j ∈ Finset.range 3, KΓ j
  let c := (∑ p : Fin n × Fin n, ‖metricBasis n p‖) * |B 2|
  have ha : 0 ≤ a := Finset.sum_nonneg fun i _ => hA i
  have hb : 0 ≤ b := Finset.sum_nonneg fun i _ => hKΓ i
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let M := a + 4 * a * b + 2 * c
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let R := min (1 / 4) (min r s)
  have hR : 0 < R := lt_min (by norm_num) (lt_min hr hs)
  let ρ := R / 2
  refine ⟨ρ, by positivity, (1 / 2) * M * Λ ^ 2, by positivity, ?_⟩
  intro k hsm hm he hj p hp₁ hp₂ hne v
  let x := p.2
  let y := p.1
  let Tset := ball x R
  have hsmall : ρ ≤ 1 / 4 := (div_le_self hR.le (by norm_num)).trans (min_le_left _ _)
  have hRr : R ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hRs : R ≤ s := (min_le_right _ _).trans (min_le_right _ _)
  have hx : x ∈ ball (0 : E n) (1 / 4) := ball_subset_ball hsmall hp₂
  have hy : y ∈ Tset := by
    apply mem_ball.mpr
    rw [dist_eq_norm]
    have h1 := mem_ball_zero_iff.mp hp₁
    have h2 := mem_ball_zero_iff.mp hp₂
    have h := norm_sub_le y x
    dsimp [ρ, x, y] at *
    linarith
  have hxT : x ∈ Tset := mem_ball_self hR
  have hPairR z (hz : z ∈ Tset) : (x, z) ∈ shortPairs n r :=
    ⟨hx, ball_subset_ball hRr hz⟩
  have hPairS z (hz : z ∈ Tset) : (x, z) ∈ shortPairs n s :=
    ⟨hx, ball_subset_ball hRs hz⟩
  have hLocal z (hz : z ∈ Tset) : z ∈ ball (0 : E n) (5 / 8) := by
    apply mem_ball_zero_iff.mpr
    have h := mem_ball.mp hz
    rw [dist_eq_norm] at h
    have hn : ‖z‖ ≤ ‖z - x‖ + ‖x‖ := by simpa only [sub_add_cancel] using norm_add_le (z - x) x
    linarith [mem_ball_zero_iff.mp hx, show R ≤ 1 / 4 from min_le_left _ _]
  obtain ⟨G, V, hG, hV, -, hdist⟩ := H k hsm hm he hj
  let f : E n → ℝ := fun z => shootingRiemDist G x (WithMetric.toWithMetric G.riem z) ^ 2
  let D : E n × E n → ℝ := fun q => cdist k (ball 0 1) q.1 q.2 ^ 2
  let L : E n →ᴬ[ℝ] E n × E n := (ContinuousLinearMap.inr ℝ (E n) (E n)).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ (E n) (x, 0)
  have hL z : L z = (x, z) := by
    change ((0 : E n), z) + (x, 0) = _
    simp
  have hLc : ContDiff ℝ ∞ L := by
    have hh : (L : E n → E n × E n) = fun z => (x, z) := funext hL
    rw [hh]
    exact contDiff_const.prodMk contDiff_id
  have hd (z : E n) :
      shootingRiemDist G x (WithMetric.toWithMetric G.riem z) = cdist G.g univ x z := by
    unfold shootingRiemDist
    rw [riemannianEDist_eq_cedist]
    rfl
  have hfe : EqOn f (D ∘ L) Tset := by
    intro z hz
    change shootingRiemDist G x (WithMetric.toWithMetric G.riem z) ^ 2 = D (L z)
    rw [hL, hd, ← (hdist _ (hPairR z hz)).2.1]
  obtain ⟨hDs, hDjet⟩ := HQ k hsm hm he hj
  have hfS : ContDiffOn ℝ ∞ f Tset :=
    (hDs.comp hLc.contDiffOn (fun z hz => hL z ▸ hPairS z hz)).congr hfe
  have hf z (hz : z ∈ Tset) : ContDiffAt ℝ ∞ f z :=
    hfS.contDiffAt (isOpen_ball.mem_nhds hz)
  have hFjet z (hz : z ∈ Tset) j (hj₁ : 1 ≤ j) (hj₄ : j ≤ 4) :
      ‖iteratedFDeriv ℝ j f z‖ ≤ a := by
    have hloc := hfe.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
    have hDL : ContDiffAt ℝ ∞ D (L z) :=
      hDs.contDiffAt ((isOpen_shortPairs n s).mem_nhds (hL z ▸ hPairS z hz))
    rw [(hloc.iteratedFDeriv (𝕜 := ℝ) j).self_of_nhds, L.iteratedFDeriv_comp_right hDL (by simp)]
    refine ((iteratedFDeriv ℝ j D (L z)).norm_compContinuousLinearMap_le _).trans ?_
    have hLn : ‖L.contLinear‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
      rw [show L.contLinear = ContinuousLinearMap.inr ℝ (E n) (E n) by
        simp [L, ContinuousAffineMap.add_contLinear]]
      change ‖((0 : E n), v)‖ ≤ 1 * ‖v‖
      simp
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hDd := hDjet j hj₁ (L z) (hL z ▸ hPairS z hz)
    have hh := mul_le_mul hDd (pow_le_one₀ (n := j) (norm_nonneg _) hLn)
      (pow_nonneg (norm_nonneg _) _) (hA j)
    refine (by simpa only [mul_one] using hh : _ ≤ A j).trans ?_
    exact Finset.single_le_sum (fun i _ => hA i) (Finset.mem_range.mpr (by omega))
  have hGjet z (hz : z ∈ Tset) : ‖iteratedFDeriv ℝ 2 (gcl G) z‖ ≤ c := by
    refine norm_metric_bilinear_jet_le G z 2 |B 2| ?_
    intro i j
    have hl : (fun w => G.g w i j) =ᶠ[𝓝 z] (fun w => k w i j) := (hG.eventuallyEq_of_mem (isOpen_ball.mem_nhds (hLocal z hz))).mono
      fun z' heq => congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) heq
    rw [(hl.iteratedFDeriv (𝕜 := ℝ) 2).self_of_nhds]
    exact (hj 2 i j z (ball_subset_ball (by norm_num) (hLocal z hz))).trans (le_abs_self _)
  have hΓjet z (hz : z ∈ Tset) j (hj₂ : j ≤ 2) :
      ‖iteratedFDeriv ℝ j (christoffelSecondKind (gcl G)) z‖ ≤ b :=
    (HΓ k G hG (fun z hz u => (he z hz u).1) hj j z (hLocal z hz)).trans
      (Finset.single_le_sum (fun i _ => hKΓ i) (Finset.mem_range.mpr (by omega)))
  obtain ⟨h0, h1⟩ := hessDefect_sq_distance_zero G x isOpen_ball hxT hfS
    (fun z hz hzx => (hdist (x, z) (hPairR z hz)).2.2.2.2 hzx)
  have hH := norm_le_mul_sq_of_second_jet_bound (hessDefect G f) x y R M hy hM
    (fun z hz => (hessDefect_contDiffAt G f z (hf z hz)).of_le (by simp))
    h0 h1 (fun z hz => hessDefect_second_jet_le G f z (hf z hz) a b c ha hb
      (hFjet z hz) (hΓjet z hz) (hGjet z hz))
  have hyx : y ≠ x := hne
  have hVne : V (x, y) ≠ 0 := fun h => hyx ((hdist (x, y) (hPairR y hy)).2.2.2.1 h)
  have hpos : 0 < cdist k (ball 0 1) x y := by
    rw [(hdist (x, y) (hPairR y hy)).1, gNorm]
    exact Real.sqrt_pos.mpr ((mul_pos (inv_pos.mpr hΛ) (sq_pos_of_pos (norm_pos_iff.mpr hVne))).trans_le
      (he x (ball_subset_ball (by norm_num) hx) (V (x, y))).1)
  have hfin : cedist k (ball 0 1) x y ≠ ⊤ := fun h => by simp [cdist, h] at hpos
  have hlower := chart_distance_lower k (inv_pos.mpr hΛ) (fun i j => (hsm i j).continuousOn)
    (fun z hz u => (he z hz u).1) x y hfin
  have hGgerm : G.g =ᶠ[𝓝 y] k := hG.eventuallyEq_of_mem (isOpen_ball.mem_nhds (hLocal y hy))
  have hSym : (fun z => cdist k (ball 0 1) z x) =ᶠ[𝓝 y] (fun z => cdist k (ball 0 1) x z) := by
    filter_upwards [isOpen_ball.mem_nhds hp₁, isOpen_ball.mem_nhds hy] with z hz hzT
    have hPair : (z, x) ∈ shortPairs n r := by
      refine ⟨ball_subset_ball hsmall hz, ?_⟩
      exact mem_ball.mpr (by rw [dist_comm]; exact mem_ball.mp (hPairR z hzT).2)
    rw [(hdist (z, x) hPair).2.1, (hdist (x, z) (hPairR z hzT)).2.1]
    exact cdist_global_metric_comm G z x
  have hfs : (fun z => cdist k (ball 0 1) z x ^ 2 / 2) =ᶠ[𝓝 y] fun z => (1 / 2 : ℝ) • f z := by
    filter_upwards [hSym, isOpen_ball.mem_nhds hy] with z hs' hz
    change cdist k (ball 0 1) z x ^ 2 / 2 =
      (1 / 2 : ℝ) * shootingRiemDist G x (WithMetric.toWithMetric G.riem z) ^ 2
    rw [hs', hd, (hdist (x, z) (hPairR z hz)).2.1]
    ring
  let u : E n := WithLp.toLp 2 v
  have hmetric : gIn G.g y u u = gInner k y v v := by
    simp only [gIn, gInner, hGgerm.self_of_nhds]
    rfl
  have hcov := covHess_congr_germs hGgerm.symm hfs v v
  have hscaled := covHess_const_smul G.g f (1 / 2) y ((hf y hy).of_le (by simp)) v v
  have hdef := hessDefect_apply G f ((hf y hy).of_le (by simp)) u u
  have habs : |covHess k (fun z => cdist k (ball 0 1) z x ^ 2 / 2) y v v -
      gInner k y v v| = (1 / 2 : ℝ) * ‖hessDefect G f y u u‖ := by
    rw [hcov, hscaled, Real.norm_eq_abs, hdef, hmetric]
    calc
      _ = |(1 / 2 : ℝ) * (covHess G.g f y v v - 2 * gInner k y v v)| := by
        congr 1
        ring
      _ = _ := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hdistxy : cdist k (ball 0 1) x y = cdist k (ball 0 1) y x :=
    hSym.self_of_nhds.symm
  have hu : ‖u‖ ^ 2 ≤ Λ * gInner k y v v := by
    have hh := (he y (ball_subset_ball (by norm_num) (hLocal y hy)) u).1
    have hi := mul_le_mul_of_nonneg_left hh hΛ.le
    rwa [← mul_assoc, mul_inv_cancel₀ hΛ.ne', one_mul] at hi
  have hdist2 : ‖y - x‖ ^ 2 ≤ Λ * cdist k (ball 0 1) x y ^ 2 := by
    have hh := sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hpos.le |>.2 hlower
    rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hΛ.le)] at hh
    have hh' := mul_le_mul_of_nonneg_left hh hΛ.le
    rwa [← mul_assoc, mul_inv_cancel₀ hΛ.ne', one_mul] at hh'
  change |covHess k (fun z => cdist k (ball 0 1) z x ^ 2 / 2) y v v - gInner k y v v| ≤
    _
  rw [habs, ← hdistxy]
  calc
    _ ≤ (1 / 2 : ℝ) * (‖hessDefect G f y‖ * ‖u‖ * ‖u‖) := by
      gcongr
      exact (hessDefect G f y).le_opNorm₂ u u
    _ ≤ (1 / 2 : ℝ) * (M * ‖y - x‖ ^ 2) * ‖u‖ ^ 2 := by
      have hbnd := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hH (by norm_num : (0 : ℝ) ≤ 1 / 2)) (sq_nonneg ‖u‖)
      convert hbnd using 1 <;> ring
    _ ≤ (1 / 2 : ℝ) * (M * (Λ * cdist k (ball 0 1) x y ^ 2)) *
          (Λ * gInner k y v v) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist2 hM) (by norm_num))
        hu (sq_nonneg _) (by positivity)
    _ = _ := by ring

end LocalCalderon.Thm21.Geom.BG
