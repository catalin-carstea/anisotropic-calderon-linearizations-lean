module

public import Proof.LocalCalderon.CollarBGUExpBridge
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.BG
open LocalCalderon.Thm21 Set Metric Filter Bundle TauCeti TauCeti.Manifold
open scoped Manifold ContDiff Topology
variable {n : ℕ}

/-- Uniform short exponential chart in the Euclidean velocity coordinates. -/
theorem normalDomain_of_smooth_shooting (G : GMetric n) (x : E n) (δ : ℝ) (hδ : 0 < δ)
    (e : E n → E n) (hC : ContDiff ℝ ∞ e)
    (hI : InjOn e (ball 0 (1 / 4)))
    (hL : ∀ w ∈ ball (0 : E n) (1 / 4),
      (fderiv ℝ (fun z => δ⁻¹ • (e z - x)) w).IsInvertible)
    (hE : ∀ w ∈ ball (0 : E n) (1 / 4),
      let p := WithMetric.toWithMetric G.riem x
      (δ • w : TangentSpace 𝓘(ℝ, E n) p) ∈ expDomain 𝓘(ℝ, E n) (WithMetric G.riem) p ∧
        riemannianExp 𝓘(ℝ, E n) (WithMetric G.riem) p (δ • w) =
          WithMetric.toWithMetric G.riem (e w)) :
    let p := WithMetric.toWithMetric G.riem x
    IsNormalDomain 𝓘(ℝ, E n) (WithMetric G.riem) p
      {v | (v : E n) ∈ ball (0 : E n) (δ / 4)} := by
  dsimp only
  let I := 𝓘(ℝ, E n)
  let p := WithMetric.toWithMetric G.riem x
  let S : Set (TangentSpace I p) := {v | (v : E n) ∈ ball (0 : E n) (δ / 4)}
  let T := WithMetric.toWithMetric G.riem
  let f : E n → E n := fun w => δ⁻¹ • (e w - x)
  let Ephys : E n → E n := fun v => e (δ⁻¹ • v)
  have hS : IsOpen S := isOpen_ball (x := (0 : E n))
  have hS₀ : 0 ∈ S := mem_ball_self (x := (0 : E n)) (by positivity)
  have hstar : StarConvex ℝ 0 S :=
    (convex_ball (0 : E n) (δ / 4)).starConvex hS₀
  have hsmall (v : E n) (hv : v ∈ S) : δ⁻¹ • v ∈ ball (0 : E n) (1 / 4) := by
    apply mem_ball_zero_iff.mpr
    have hh : ‖(v : E n)‖ < δ / 4 := mem_ball_zero_iff.mp hv
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ)]
    refine (mul_lt_mul_of_pos_left hh (inv_pos.mpr hδ)).trans_le ?_
    field_simp
    exact le_rfl
  have hSM (v : E n) (hv : v ∈ S) :
      v ∈ expDomain I (WithMetric G.riem) p ∧
        riemannianExp I (WithMetric G.riem) p v = T (Ephys v) := by
    have h := hE (δ⁻¹ • v) (hsmall v hv)
    simpa only [p, T, Ephys, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul] using h
  have hEC : ContDiff ℝ ∞ Ephys := hC.comp (contDiff_id.const_smul _)
  let A := tangentSpaceCastModel I p
  have hmC := (contMDiffOn_riemannianExp (I := I) (M := WithMetric G.riem) p).mono
    (fun v hv => (hSM v hv).1)
  let J := 𝓘(ℝ, TangentSpace I p)
  refine ⟨hS, hS₀, hstar, fun v hv => (hSM v hv).1, ?_, ?_⟩
  · intro u hu v hv huv
    have hh : δ⁻¹ • u = δ⁻¹ • v := hI (hsmall u hu) (hsmall v hv)
      (WithMetric.toWithMetric_injective G.riem ((hSM u hu).2.symm.trans
        (huv.trans (hSM v hv).2)))
    have he := congrArg (fun w : E n => δ • w) hh
    change δ • δ⁻¹ • (u : E n) = δ • δ⁻¹ • (v : E n) at he
    simpa only [smul_smul, mul_inv_cancel₀ hδ.ne', one_smul] using he
  · rintro ⟨v, hv⟩
    have hfv : DifferentiableAt ℝ f (δ⁻¹ • (v : E n)) :=
      (((hC.sub (contDiff_const (c := x))).const_smul δ⁻¹).differentiable (by simp)).differentiableAt
    have hdf := hfv.hasFDerivAt.comp (v : E n) ((hasFDerivAt_id (v : E n)).const_smul δ⁻¹)
    have hdE : HasFDerivAt Ephys (fderiv ℝ f (δ⁻¹ • v)) v := by
      have hraw := (hdf.const_smul δ).const_add x
      have hfun : (fun y : E n => x + δ • f (δ⁻¹ • y)) = Ephys := by
        funext y
        simp only [f, Ephys, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul, add_sub_cancel]
      have hlin : δ • ((fderiv ℝ f (δ⁻¹ • v)).comp
          (δ⁻¹ • ContinuousLinearMap.id ℝ (E n))) = fderiv ℝ f (δ⁻¹ • v) := by
        apply ContinuousLinearMap.ext
        intro y
        change δ • (fderiv ℝ f (δ⁻¹ • (v : E n))) (δ⁻¹ • y) = _
        simp only [map_smul, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
      have hh : HasFDerivAt (fun y : E n => x + δ • f (δ⁻¹ • y))
        (δ • (fderiv ℝ f (δ⁻¹ • (v : E n))).comp
          (δ⁻¹ • ContinuousLinearMap.id ℝ (E n))) (v : E n) := hraw
      rwa [hfun, hlin] at hh
    have hD : HasMFDerivAt I I (T ∘ Ephys) (A v) (fderiv ℝ f (δ⁻¹ • (v : E n))) :=
      (WithMetric.hasMFDerivAt_toWithMetric (g := G.riem) (Ephys (A v))).comp (A v)
        hdE.hasMFDerivAt
    have hA : HasMFDerivAt J I A v A.toContinuousLinearMap :=
      A.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt
    have hDA := hD.comp v hA
    have hderiv : mfderiv J I (riemannianExp I (WithMetric G.riem) p) v =
        (fderiv ℝ f (δ⁻¹ • (v : E n))).comp A.toContinuousLinearMap := by
      have heq : EqOn (riemannianExp I (WithMetric G.riem) p) ((T ∘ Ephys) ∘ A) S :=
        fun q hq => (hSM q hq).2
      have he := heq.eventuallyEq_of_mem (hS.mem_nhds hv)
      exact (hDA.congr_of_eventuallyEq_abuse he).mfderiv
    obtain ⟨L, hL'⟩ := hL (δ⁻¹ • (v : E n)) (hsmall v hv)
    let L' : TangentSpace I p ≃L[ℝ] TangentSpace I (riemannianExp I (WithMetric G.riem) p v) :=
      A.trans (L.trans (tangentSpaceCastModel I (riemannianExp I (WithMetric G.riem) p v)).symm)
    apply TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq hmC hS hv BoundarylessManifold.isInteriorPoint (by simp) (e := L')
    rw [hderiv, ← hL']
    rfl

end LocalCalderon.Thm21.Geom.BG
