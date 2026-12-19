module

public import Proof.LocalCalderon.CollarBGUNormalFlow
public import Proof.LocalCalderon.CollarBridge2
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.BG
open LocalCalderon.Thm21 Set Metric Filter TauCeti TauCeti.Manifold Bundle
open scoped Manifold ContDiff Topology
variable {n : ℕ}

/-- Transfer the geodesic equation to a metric with the same germ along the curve. -/
theorem isGeod_congr_on (k g : MetricField n) {s : Set (E n)} (hs : IsOpen s)
    (he : EqOn k g s) (c : ℝ → E n)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ s) (hg : IsGeod k c) :
    IsGeod g c := by
  intro t ht
  refine ⟨(hg t ht).1, ?_⟩
  have hΓ (i j l : Fin n) := christoffel_eq_of_eventuallyEq
    (he.eventuallyEq_of_mem (hs.mem_nhds (hc t ht))) i j l
  simpa only [chr, hΓ] using (hg t ht).2

/-- The endpoint of a coordinate geodesic is the value of the Riemannian
exponential at its initial velocity. The velocity belongs to the natural domain. -/
theorem coord_geod_eq_exp (G : GMetric n) {c : ℝ → E n} {x v : E n}
    (hc : ∀ t ∈ Ioo (-1 : ℝ) 2, ContDiffAt ℝ 2 c t ∧
      deriv (deriv c) t + chr G.g (c t) (deriv c t) (deriv c t) = 0)
    (h₀ : c 0 = x) (hv : HasDerivAt c v 0) :
    let p := WithMetric.toWithMetric G.riem x
    (v : TangentSpace 𝓘(ℝ, E n) p) ∈ expDomain 𝓘(ℝ, E n) (WithMetric G.riem) p ∧
      riemannianExp 𝓘(ℝ, E n) (WithMetric G.riem) p v =
        WithMetric.toWithMetric G.riem (c 1) := by
  dsimp only
  let I := 𝓘(ℝ, E n)
  let p := WithMetric.toWithMetric G.riem x
  let d := WithMetric.toWithMetric G.riem ∘ c
  letI : IsContMDiffRiemannianBundle I 1 (E n)
      (fun y : WithMetric G.riem => TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let U := Ioo (-1 : ℝ) 2
  have hU : IsOpen U := isOpen_Ioo
  have hzero : (0 : ℝ) ∈ U := by norm_num [U]
  have hone : (1 : ℝ) ∈ U := by norm_num [U]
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
  exact ⟨mem_expDomain_iff.mpr (hh.subset_geodesicInterval hone),
    (riemannianExp_def _ _).trans (hh.eqOn_maximalGeodesic hone)⟩

end LocalCalderon.Thm21.Geom.BG
