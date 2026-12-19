module

public import Proof.LocalCalderon.CollarBGUExpansion
import TauCeti.Analysis.Calculus.FDeriv.Prod
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.BG
open LocalCalderon.Thm21 Set Metric Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff Topology Manifold
variable {n : ℕ}

private theorem norm_fderiv_of_eikonal (k : MetricField n) (f : E n → ℝ) (x : E n)
    (Λ : ℝ) (hΛ : 0 < Λ) (hp : (k x).PosDef)
    (hupper : ∀ v : E n, gIn k x v v ≤ Λ * ‖v‖ ^ 2)
    (heik : gInner k x (gradVec k f x) (gradVec k f x) = 1) :
    ‖fderiv ℝ f x‖ ≤ Real.sqrt Λ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro v
  have hh : (fderiv ℝ f x v) ^ 2 ≤ Λ * ‖v‖ ^ 2 := (sq_fderiv_le k f x hp v).trans (by rw [heik, one_mul]; exact hupper v)
  have hroot := Real.sqrt_le_sqrt hh
  simpa only [Real.sqrt_mul hΛ.le, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs,
    Real.norm_eq_abs] using hroot

/-- Uniform bound for the first joint derivative of distance off the diagonal. -/
theorem uniform_distance_first_jet (Λ : ℝ) (B : ℕ → ℝ) (hΛ : 0 < Λ) :
    ∃ ρ > (0 : ℝ), ∀ k : MetricField n,
      (∀ a b, ContDiffOn ℝ ∞ (fun x => k x a b) (ball 0 1)) →
      (∀ x ∈ ball (0 : E n) 1, (k x).IsSymm) →
      (∀ x ∈ ball (0 : E n) 1, ∀ v : E n,
        Λ⁻¹ * ‖v‖ ^ 2 ≤ gIn k x v v ∧ gIn k x v v ≤ Λ * ‖v‖ ^ 2) →
      (∀ j a b, ∀ x ∈ ball (0 : E n) 1, ‖iteratedFDeriv ℝ j (fun y => k y a b) x‖ ≤ B j) →
      ∀ p : E n × E n, p.1 ∈ ball (0 : E n) ρ → p.2 ∈ ball (0 : E n) ρ → p.1 ≠ p.2 →
        ‖iteratedFDeriv ℝ 1 (fun q : E n × E n => cdist k (ball 0 1) q.1 q.2) p‖ ≤
          2 * Real.sqrt Λ := by
  obtain ⟨r, hr, _, _, H⟩ := uniform_smooth_distance_coordinates (n := n) Λ B hΛ
  let ρ : ℝ := min (1 / 4) (r / 2)
  refine ⟨ρ, lt_min (by norm_num) (by positivity), ?_⟩
  intro k hs hm he hb p h1 h2 hne
  obtain ⟨G, V, hG, hV, -, hd⟩ := H k hs hm he hb
  have hpair (x y : E n) (hx : x ∈ ball (0 : E n) ρ) (hy : y ∈ ball (0 : E n) ρ) :
      (x, y) ∈ shortPairs n r := by
    refine ⟨ball_subset_ball (min_le_left _ _) hx, ?_⟩
    have hx' := (mem_ball_zero_iff.mp hx).trans_le (min_le_right (1 / 4 : ℝ) (r / 2))
    have hy' := (mem_ball_zero_iff.mp hy).trans_le (min_le_right (1 / 4 : ℝ) (r / 2))
    apply mem_ball.mpr
    rw [dist_eq_norm]
    linarith [norm_sub_le y x]
  have hp : p ∈ shortPairs n r := hpair p.1 p.2 h1 h2
  let f : E n × E n → ℝ := fun q => cdist k (ball 0 1) q.1 q.2
  have hf : DifferentiableAt ℝ f p :=
    (distance_contDiffAt_of_coordinates k hs Λ⁻¹ (inv_pos.mpr hΛ)
      (fun x hx v => (he x hx v).1) V hV (fun q hq => (hd q hq).1) hp
      (fun hh => hne ((hd p hp).2.2.2.1 hh).symm)).differentiableAt (by simp)
  let f₁ : E n → ℝ := f ∘ fun x => (x, p.2)
  let f₂ : E n → ℝ := f ∘ fun y => (p.1, y)
  have hf₁ : DifferentiableAt ℝ f₁ p.1 :=
    hf.comp p.1 (differentiableAt_id.prodMk (differentiableAt_const _))
  have hf₂ : DifferentiableAt ℝ f₂ p.2 :=
    hf.comp p.2 ((differentiableAt_const _).prodMk differentiableAt_id)
  have heq₁ : f₁ =ᶠ[𝓝 p.1] fun z => shootingRiemDist G p.2 (WithMetric.toWithMetric G.riem z) := by
    filter_upwards [isOpen_ball.mem_nhds h1] with z hz
    change cdist k (ball 0 1) z p.2 = _
    rw [(hd (z, p.2) (hpair z p.2 hz h2)).2.1]
    unfold shootingRiemDist
    rw [Manifold.riemannianEDist_comm, riemannianEDist_eq_cedist]
    rfl
  have heq₂ : f₂ =ᶠ[𝓝 p.2] fun z => shootingRiemDist G p.1 (WithMetric.toWithMetric G.riem z) := by
    filter_upwards [isOpen_ball.mem_nhds h2] with z hz
    change cdist k (ball 0 1) p.1 z = _
    rw [(hd (p.1, z) (hpair p.1 z h1 hz)).2.1]
    unfold shootingRiemDist
    rw [riemannianEDist_eq_cedist]
    rfl
  have hsmall (x : E n) (hx : x ∈ ball (0 : E n) ρ) : x ∈ ball (0 : E n) (5 / 8) :=
    ball_subset_ball ((min_le_left _ _).trans (by norm_num)) hx
  have hlo (x : E n) (hx : x ∈ ball (0 : E n) ρ) : x ∈ ball (0 : E n) 1 :=
    ball_subset_ball (by norm_num) (hsmall x hx)
  have hbound₁ : ‖fderiv ℝ f₁ p.1‖ ≤ Real.sqrt Λ :=
    norm_fderiv_of_eikonal k f₁ p.1 Λ hΛ
      (metric_posDef_of_elliptic k p.1 Λ⁻¹ (inv_pos.mpr hΛ) (hm p.1 (hlo _ h1))
        (fun v => (he p.1 (hlo _ h1) v).1))
      (fun v => (he p.1 (hlo _ h1) v).2)
      (eikonal_of_riemannian_germ G k f₁ p.2 p.1 hf₁ (hG (hsmall _ h1)) heq₁
        ((hd (p.2, p.1) (hpair p.2 p.1 h2 h1)).2.2.2.2 hne))
  have hbound₂ : ‖fderiv ℝ f₂ p.2‖ ≤ Real.sqrt Λ :=
    norm_fderiv_of_eikonal k f₂ p.2 Λ hΛ
      (metric_posDef_of_elliptic k p.2 Λ⁻¹ (inv_pos.mpr hΛ) (hm p.2 (hlo _ h2))
        (fun v => (he p.2 (hlo _ h2) v).1))
      (fun v => (he p.2 (hlo _ h2) v).2)
      (eikonal_of_riemannian_germ G k f₂ p.1 p.2 hf₂ (hG (hsmall _ h2)) heq₂
        ((hd p hp).2.2.2.2 (Ne.symm hne)))
  change ‖iteratedFDeriv ℝ 1 f p‖ ≤ _
  rw [norm_iteratedFDeriv_one]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  have hf' : DifferentiableAt ℝ f (p.1, p.2) := hf
  rw [show p = (p.1, p.2) from rfl, fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hf' u]
  change ‖fderiv ℝ f₁ p.1 u.1 + fderiv ℝ f₂ p.2 u.2‖ ≤ _
  calc
    _ ≤ ‖fderiv ℝ f₁ p.1 u.1‖ + ‖fderiv ℝ f₂ p.2 u.2‖ := norm_add_le _ _
    _ ≤ ‖fderiv ℝ f₁ p.1‖ * ‖u.1‖ + ‖fderiv ℝ f₂ p.2‖ * ‖u.2‖ :=
      add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
    _ ≤ Real.sqrt Λ * ‖u‖ + Real.sqrt Λ * ‖u‖ := by
      exact add_le_add (mul_le_mul hbound₁ (norm_fst_le u) (norm_nonneg _) (Real.sqrt_nonneg _))
        (mul_le_mul hbound₂ (norm_snd_le u) (norm_nonneg _) (Real.sqrt_nonneg _))
    _ = _ := by ring

end LocalCalderon.Thm21.Geom.BG
