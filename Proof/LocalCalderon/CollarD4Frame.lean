module

public import Proof.LocalCalderon.CollarD4XFrame
import Proof.LocalCalderon.CollarBGUMetric
import Mathlib

/-! # D4 `index_frame_exists` -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal
open LocalCalderon.Thm21
variable {n : ℕ}

/-- Existence of the data quantified in `index_bound`: a minimizing `h`-geodesic from `y` to
`x` in the collar, and parallel fields along it with any prescribed value at `x`.  Keeps
`index_bound` from being vacuous. -/
theorem index_frame_exists (K : ℕ → ℝ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n, C.Bounded K →
      ∀ p ∈ C.Near m s, ∃ c : ℝ → E n, IsGeod (C.h m s 0) c ∧ c 0 = p.2 ∧ c 1 = p.1 ∧
        (∀ t ∈ Icc (0 : ℝ) 1, c t ∈ C.Ωc) ∧ curveLen (C.h m s 0) c = C.ell m s p ∧
        ∀ U : E n, ∃ Z : ℝ → E n, IsPar (C.h m s 0) c Z ∧ Z 1 = U := by
  obtain ⟨Λ, B, ρ, Cj, m₀, hΛ, hρ, hρ4, H⟩ := D4X.near_pack (n := n) K
  refine ⟨m₀, fun m hm s hs C hC p hp => ?_⟩
  obtain ⟨-, G, -, -, B1, -, hgerm⟩ := H m hm s hs C hC p hp
  set a := C.r m s p.2
  set b := D4X.bS K C m s p.2
  set k := D4X.kS K C m s p.2
  have ha : 0 < a := G.a_pos
  have hb : 0 < b := G.b_pos
  obtain ⟨c, hcg, hc0, hc1, hcb, hcl⟩ := B1.2.2.2.1
  have hcb' : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ Metric.ball (0 : E n) 1 := fun t ht =>
    Metric.ball_subset_ball (by norm_num) (hcb t ht)
  have hk : SmoothElliptic (Metric.ball (0 : E n) 1) k :=
    ⟨G.smooth, fun x hx => BG.metric_posDef_of_elliptic k x Λ⁻¹ (inv_pos.mpr hΛ) (G.symm x hx)
      (fun v => (G.ell x hx v).1)⟩
  have hr := D4X.isRescale_kS K C m s p.2 ha.ne' hb.ne'
  obtain ⟨hgeo, hlen, hpar⟩ := D4X.frame_of_rescale ha hb hr hk hcg hcb'
  refine ⟨fun t => p.2 + b⁻¹ • c t, hgeo, ?_, ?_, ?_, ?_, hpar⟩
  · simp [hc0]
  · simp only [hc1, D4X.aff, smul_smul, inv_mul_cancel₀ hb.ne', one_smul]
    abel
  · intro t ht
    exact G.sub (hcb' t ht)
  · rw [hlen, hcl, hgerm.self_of_nhds]
    simp only [D4X.aff_self]

end LocalCalderon.Thm21.Geom
