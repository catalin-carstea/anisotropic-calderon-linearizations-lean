module

public import Proof.LocalCalderon.CollarBGUNormalDomain
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.BG
open LocalCalderon.Thm21 Set Metric Filter Bundle TauCeti TauCeti.Manifold
open scoped Manifold ContDiff Topology ENNReal
variable {n : ℕ}

/-- The Riemannian tangent norm is the corresponding coordinate norm. -/
theorem withMetric_norm_eq_gNorm (G : GMetric n) (x : E n)
    (v : TangentSpace 𝓘(ℝ, E n) (WithMetric.toWithMetric G.riem x)) :
    ‖v‖ = gNorm G.g x v := by
  rw [norm_eq_sqrt_real_inner, WithMetric.inner_def, WithMetric.mfderiv_ofWithMetric_apply]
  exact congrArg Real.sqrt (G.riem_inner x v v)

/-- The coordinate speed of a geodesic equals the norm of its initial velocity. -/
theorem gNorm_geod_initial (G : GMetric n) {c : ℝ → E n} {x v : E n}
    (hc : ContDiff ℝ 1 c) (hg : IsGeod G.g c) (h₀ : c 0 = x) (hv : HasDerivAt c v 0) :
    ∀ t ∈ Icc (0 : ℝ) 1, gNorm G.g (c t) (deriv c t) = gNorm G.g x v := by
  let I := 𝓘(ℝ, E n)
  let d := WithMetric.toWithMetric G.riem ∘ c
  let : IsContMDiffRiemannianBundle I 1 (E n)
      (fun y : WithMetric G.riem => TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hd : MDifferentiable 𝓘(ℝ, ℝ) I d :=
    (WithMetric.contMDiff_toWithMetric.comp hc.contMDiff).mdifferentiable (by norm_num)
  have hvel (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      curveVelocityWithin I d (Icc 0 1) t = curveVelocity I d t :=
    curveVelocityWithin_eq_of_hasMFDerivWithinAt
      (hasMFDerivAt_curveVelocity (hd t)).hasMFDerivWithinAt
      (uniqueDiffOn_Icc_zero_one t ht)
  have hgeo : IsGeodesicCurveOn I d (Icc 0 1) := G.isGeod_to hg
  intro t ht
  have h := hgeo.norm_curveVelocityWithin_eq isPreconnected_Icc ht
    (left_mem_Icc.mpr zero_le_one)
  rw [hvel _ ht, hvel _ (left_mem_Icc.mpr zero_le_one)] at h
  simpa only [I, d, norm_curveVelocity_toWithMetric_gNorm, h₀, hv.deriv] using h

/-- A unit-time geodesic has length equal to the norm of its initial velocity. -/
theorem curveLen_geod_initial (G : GMetric n) {c : ℝ → E n} {x v : E n}
    (hc : ContDiff ℝ 1 c) (hg : IsGeod G.g c) (h₀ : c 0 = x) (hv : HasDerivAt c v 0) :
    curveLen G.g c = gNorm G.g x v := by
  have hconst := gNorm_geod_initial G hc hg h₀ hv
  unfold curveLen
  rw [intervalIntegral.integral_congr (f := fun t => gNorm G.g (c t) (deriv c t))
    (g := fun _ => gNorm G.g x v) (fun t ht => hconst t (by simpa [uIcc_of_le zero_le_one] using ht))]
  simp

/-- A minimizer for a dominated global metric remains minimizing for the chart
metric whenever the two fields agree along that geodesic. -/
theorem cdist_of_dominated_minimizer (k : MetricField n) (G : GMetric n)
    (hs : ∀ i j, ContinuousOn (fun x => k x i j) (ball 0 1))
    (hle : ∀ x ∈ ball (0 : E n) 1, ∀ v : E n, gIn G.g x v v ≤ gIn k x v v)
    {c : ℝ → E n} {x y : E n} (hc : c ∈ Adm (ball 0 1) x y)
    (he : ∀ t ∈ Icc (0 : ℝ) 1, G.g (c t) = k (c t))
    (hmin : cedist G.g univ x y = ENNReal.ofReal (curveLen G.g c)) :
    cdist k (ball 0 1) x y = curveLen k c := by
  have hlen : curveLen G.g c = curveLen k c := by
    unfold curveLen
    apply intervalIntegral.integral_congr
    intro t ht
    have h := he t (by simpa [uIcc_of_le zero_le_one] using ht)
    simp only [gNorm, gIn, gInner, h]
  have hnon : 0 ≤ curveLen G.g c :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => Real.sqrt_nonneg _
  have hdist : cedist k (ball 0 1) x y = ENNReal.ofReal (curveLen k c) := by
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
      ((continuous_gNorm_deriv G hd.1).intervalIntegrable _ _) ?_ ?_
    · exact hcont.intervalIntegrable_of_Icc zero_le_one
    · intro t ht
      exact Real.sqrt_le_sqrt (hle (d t) (hd.2.2.2 t ht) (deriv d t))
  rw [cdist, hdist, ENNReal.toReal_ofReal (hlen ▸ hnon)]

end LocalCalderon.Thm21.Geom.BG
