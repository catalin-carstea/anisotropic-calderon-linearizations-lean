module

public import Proof.LocalCalderon.CollarBGUSquared
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.BG
open LocalCalderon.Thm21 Set Metric Filter Bundle TauCeti TauCeti.Manifold
open scoped Manifold ContDiff Topology Matrix
variable {n : ℕ}

/-- In coordinates, the ambient Riemannian gradient is given by the inverse metric matrix. -/
theorem withMetric_mgradient_coord (G : GMetric n) (f : E n → ℝ) (y : E n)
    (hf : DifferentiableAt ℝ f y) :
    mgradient 𝓘(ℝ, E n) (f ∘ WithMetric.ofWithMetric) (WithMetric.toWithMetric G.riem y) =
      (WithLp.toLp 2 (gradVec G.g f y) : E n) := by
  let I := 𝓘(ℝ, E n)
  let q := WithMetric.toWithMetric G.riem y
  let v : TangentSpace I q := WithLp.toLp 2 (gradVec G.g f y)
  have hd : HasMFDerivAt I 𝓘(ℝ, ℝ) (f ∘ WithMetric.ofWithMetric) q (fderiv ℝ f y) :=
    hf.hasFDerivAt.hasMFDerivAt.comp q (WithMetric.hasMFDerivAt_ofWithMetric q)
  change mgradient I (f ∘ WithMetric.ofWithMetric) q = v
  apply ext_inner_left ℝ
  intro u
  rw [inner_mgradient_right,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, hd.mfderiv, WithMetric.inner_def]
  simp only [WithMetric.mfderiv_ofWithMetric_apply]
  have hinner :
      G.riem.inner y u v = gInner G.g y (fun i => (tangentSpaceCastModel I q u) i) (gradVec G.g f y) :=
    G.riem_inner y u v
  rw [hinner]
  change (fderiv ℝ f y) (tangentSpaceCastModel I q u) = gInner G.g y (fun i => (tangentSpaceCastModel I q u) i) (gradVec G.g f y)
  let d : Fin n → ℝ := fun i => d1 f i y
  have hmat : (G.g y) *ᵥ gradVec G.g f y = d := by
    change (G.g y) *ᵥ ((G.g y)⁻¹ *ᵥ d) = d
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (G.posDef y).det_pos.ne'),
      Matrix.one_mulVec]
  have hdot (a b : Fin n → ℝ) : gInner G.g y a b = a ⬝ᵥ (G.g y *ᵥ b) := by
    simp only [gInner, Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hdot, hmat, apply_eq_sum_axis]
  rfl

/-- A coordinate function agreeing locally with the Riemannian distance satisfies
the coordinate eikonal identity. -/
theorem eikonal_of_riemannian_germ (G : GMetric n) (k : MetricField n)
    (f : E n → ℝ) (x y : E n) (hf : DifferentiableAt ℝ f y)
    (hG : G.g y = k y)
    (he : f =ᶠ[𝓝 y] fun z => shootingRiemDist G x (WithMetric.toWithMetric G.riem z))
    (hn : shootingRiemGradNorm G x y = 1) :
    gInner k y (gradVec k f y) (gradVec k f y) = 1 := by
  let I := 𝓘(ℝ, E n)
  let q := WithMetric.toWithMetric G.riem y
  have he' : f ∘ WithMetric.ofWithMetric =ᶠ[𝓝 q] shootingRiemDist G x := by
    have hh := WithMetric.continuous_ofWithMetric.continuousAt (x := q)
    filter_upwards [hh.eventually he] with z hz
    exact hz
  have hm : mgradient I (f ∘ WithMetric.ofWithMetric) q =
      mgradient I (shootingRiemDist G x) q := by
    rw [mgradient_def, mgradient_def, he'.mvfderiv_eq]
  have hv := withMetric_mgradient_coord G f y hf
  let v : TangentSpace I q := WithLp.toLp 2 (gradVec G.g f y)
  have hv' : ‖v‖ = 1 := by
    change mgradient I (f ∘ WithMetric.ofWithMetric) q = v at hv
    change ‖mgradient I (shootingRiemDist G x) q‖ = 1 at hn
    rw [← hv, hm, hn]
  have hI : inner ℝ v v = gInner G.g y (gradVec G.g f y) (gradVec G.g f y) := by
    rw [WithMetric.inner_def]
    simp only [WithMetric.mfderiv_ofWithMetric_apply]
    exact G.riem_inner y v v
  rw [real_inner_self_eq_norm_sq, hv', one_pow] at hI
  simpa only [gInner, gradVec, hG] using hI.symm

/-- Uniform off-diagonal smoothness and the eikonal equation in the first endpoint. -/
theorem uniform_distance_eikonal (Λ : ℝ) (B : ℕ → ℝ) (hΛ : 0 < Λ) :
    ∃ ρ > (0 : ℝ), ∀ k : MetricField n,
      (∀ a b, ContDiffOn ℝ ∞ (fun x => k x a b) (ball 0 1)) →
      (∀ x ∈ ball (0 : E n) 1, (k x).IsSymm) →
      (∀ x ∈ ball (0 : E n) 1, ∀ v : E n,
        Λ⁻¹ * ‖v‖ ^ 2 ≤ gIn k x v v ∧ gIn k x v v ≤ Λ * ‖v‖ ^ 2) →
      (∀ j a b, ∀ x ∈ ball (0 : E n) 1, ‖iteratedFDeriv ℝ j (fun y => k y a b) x‖ ≤ B j) →
      ∀ p : E n × E n, p.1 ∈ ball (0 : E n) ρ → p.2 ∈ ball (0 : E n) ρ → p.1 ≠ p.2 →
        let d := fun q : E n × E n => cdist k (ball 0 1) q.1 q.2
        ContDiffAt ℝ ∞ d p ∧
        gInner k p.1 (gradVec k (fun z => d (z, p.2)) p.1)
          (gradVec k (fun z => d (z, p.2)) p.1) = 1 := by
  obtain ⟨r, hr, _, _, H⟩ := uniform_smooth_distance_coordinates (n := n) Λ B hΛ
  let ρ : ℝ := min (1 / 4) (r / 2)
  have hρ : 0 < ρ := lt_min (by norm_num) (by positivity)
  refine ⟨ρ, hρ, ?_⟩
  intro k hs hm he hb p h1 h2 hne
  obtain ⟨G, V, hG, hV, -, hd⟩ := H k hs hm he hb
  have hpair (x y : E n) (hx : x ∈ ball (0 : E n) ρ) (hy : y ∈ ball (0 : E n) ρ) :
      (x, y) ∈ shortPairs n r := by
    refine ⟨ball_subset_ball (min_le_left _ _) hx, ?_⟩
    have hx' := (mem_ball_zero_iff.mp hx).trans_le (min_le_right (1 / 4 : ℝ) (r / 2))
    have hy' := (mem_ball_zero_iff.mp hy).trans_le (min_le_right (1 / 4 : ℝ) (r / 2))
    apply mem_ball.mpr
    rw [dist_eq_norm]
    have hh := norm_sub_le y x
    linarith
  have hp : p ∈ shortPairs n r := hpair p.1 p.2 h1 h2
  have hv : V p ≠ 0 := fun hh => hne ((hd p hp).2.2.2.1 hh).symm
  have hsm := distance_contDiffAt_of_coordinates k hs Λ⁻¹ (inv_pos.mpr hΛ)
    (fun x hx v => (he x hx v).1) V hV (fun q hq => (hd q hq).1) hp hv
  refine ⟨hsm, ?_⟩
  let f : E n → ℝ := fun z => cdist k (ball 0 1) z p.2
  have hinc : DifferentiableAt ℝ (fun z : E n => (z, p.2)) p.1 :=
    differentiableAt_id.prodMk (differentiableAt_const _)
  have hf : DifferentiableAt ℝ f p.1 := by
    change DifferentiableAt ℝ
      ((fun q : E n × E n => cdist k (ball 0 1) q.1 q.2) ∘ (fun z => (z, p.2))) p.1
    exact (hsm.differentiableAt (by simp)).comp p.1 hinc
  have heq : f =ᶠ[𝓝 p.1] fun z => shootingRiemDist G p.2 (WithMetric.toWithMetric G.riem z) := by
    filter_upwards [isOpen_ball.mem_nhds h1] with z hz
    change cdist k (ball 0 1) z p.2 = _
    rw [(hd (z, p.2) (hpair z p.2 hz h2)).2.1]
    unfold shootingRiemDist
    rw [Manifold.riemannianEDist_comm, riemannianEDist_eq_cedist]
    rfl
  refine eikonal_of_riemannian_germ G k f p.2 p.1 hf (hG ?_) heq
    ((hd (p.2, p.1) (hpair p.2 p.1 h2 h1)).2.2.2.2 hne)
  exact ball_subset_ball ((min_le_left _ _).trans (by norm_num)) h1

end LocalCalderon.Thm21.Geom.BG
