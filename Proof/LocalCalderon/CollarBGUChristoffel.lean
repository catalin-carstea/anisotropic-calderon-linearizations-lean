module

public import Proof.LocalCalderon.CollarCurvJet
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.BG
open Set
open scoped ContDiff Matrix
open LocalCalderon.Thm21
variable {n : ℕ}

/-- A single positive constant bounding the metric's first two coordinate jets and inverse. -/
def jetConstant (Λ : ℝ) (B : ℕ → ℝ) : ℝ :=
  1 + |Λ| + |B 0| + |B 1| + |B 2|

/-- Ellipticity yields the existing pointwise jet interface, including an inverse-entry bound. -/
theorem metric_jet_bound (Λ : ℝ) (B : ℕ → ℝ) (hΛ : 0 < Λ) (k : MetricField n)
    (hsmooth : ∀ a b, ContDiffOn ℝ ∞ (fun ξ => k ξ a b) (Metric.ball 0 1))
    (hsymm : ∀ ξ ∈ Metric.ball (0 : E n) 1, (k ξ).IsSymm)
    (hell : ∀ ξ ∈ Metric.ball (0 : E n) 1, ∀ v : E n,
      Λ⁻¹ * ‖v‖ ^ 2 ≤ gIn k ξ v v)
    (hbound : ∀ j a b, ∀ ξ ∈ Metric.ball (0 : E n) 1,
      ‖iteratedFDeriv ℝ j (fun ξ => k ξ a b) ξ‖ ≤ B j)
    {x : E n} (hx : x ∈ Metric.ball (0 : E n) 1) :
    D1.ccJet k x (jetConstant Λ B) := by
  have hpos : (k x).PosDef := by
    apply Matrix.posDef_iff_dotProduct_mulVec.mpr
    constructor
    · exact Matrix.isHermitian_iff_isSymm.mpr (hsymm x hx)
    · intro v hv
      let w : E n := WithLp.toLp 2 v
      have hw : w ≠ 0 := by
        intro he
        apply hv
        funext i
        have hi := congrArg (fun z : E n => z i) he
        simpa [w] using hi
      have hp : 0 < Λ⁻¹ * ‖w‖ ^ 2 := mul_pos (inv_pos.mpr hΛ) (sq_pos_of_pos (norm_pos_iff.mpr hw))
      have he := hell x hx w
      have hg : gIn k x w w = star v ⬝ᵥ ((k x).mulVec v) := by
        simp only [gIn, gInner, dotProduct, Matrix.mulVec, Finset.mul_sum, star_trivial, w,
          PiLp.toLp_apply]
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        ring
      rw [← hg]
      exact hp.trans_le he
  have hQ0 : B 0 ≤ jetConstant Λ B := by unfold jetConstant; linarith [le_abs_self (B 0), abs_nonneg Λ, abs_nonneg (B 1), abs_nonneg (B 2)]
  have hQ1 : B 1 ≤ jetConstant Λ B := by unfold jetConstant; linarith [le_abs_self (B 1), abs_nonneg Λ, abs_nonneg (B 0), abs_nonneg (B 2)]
  have hQ2 : B 2 ≤ jetConstant Λ B := by unfold jetConstant; linarith [le_abs_self (B 2), abs_nonneg Λ, abs_nonneg (B 0), abs_nonneg (B 1)]
  have hQL : Λ ≤ jetConstant Λ B := by unfold jetConstant; linarith [le_abs_self Λ, abs_nonneg (B 0), abs_nonneg (B 1), abs_nonneg (B 2)]
  have hC : ∀ a b, ContDiffAt ℝ 2 (fun z => k z a b) x := fun a b =>
    ((hsmooth a b).contDiffAt (Metric.isOpen_ball.mem_nhds hx)).of_le (by norm_cast)
  refine ⟨hC, hpos.det_pos.ne', ?_, ?_, ?_, ?_⟩
  · intro a b
    have h := hbound 0 a b x hx
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    exact h.trans hQ0
  · intro a b
    have h := D1.cc_inv_entry_bound (k x) hpos.det_pos.ne' (inv_pos.mpr hΛ)
      (fun v => hell x hx v) a b
    rw [inv_inv] at h
    exact h.trans hQL
  · intro a b c
    exact ((D1.cc_abs_d1_le_one _ x c).trans (hbound 1 a b x hx)).trans hQ1
  · intro a b c e
    exact ((D1.cc_abs_d1d1_le _ x c e (hC a b)).trans (hbound 2 a b x hx)).trans hQ2

/-- Uniform coordinate bounds for Christoffel symbols and their first derivatives. -/
theorem christoffel_bounds (Λ : ℝ) (B : ℕ → ℝ) (hΛ : 0 < Λ) (k : MetricField n)
    (hsmooth : ∀ a b, ContDiffOn ℝ ∞ (fun ξ => k ξ a b) (Metric.ball 0 1))
    (hsymm : ∀ ξ ∈ Metric.ball (0 : E n) 1, (k ξ).IsSymm)
    (hell : ∀ ξ ∈ Metric.ball (0 : E n) 1, ∀ v : E n, Λ⁻¹ * ‖v‖ ^ 2 ≤ gIn k ξ v v)
    (hbound : ∀ j a b, ∀ ξ ∈ Metric.ball (0 : E n) 1,
      ‖iteratedFDeriv ℝ j (fun ξ => k ξ a b) ξ‖ ≤ B j)
    {x : E n} (hx : x ∈ Metric.ball (0 : E n) 1) (i j l c : Fin n) :
    |christoffel k x i j l| ≤ D1.ccΓB n (jetConstant Λ B) ∧
    |d1 (fun z => christoffel k z i j l) c x| ≤ D1.ccDΓB n (jetConstant Λ B) := by
  have h := metric_jet_bound Λ B hΛ k hsmooth hsymm hell hbound hx
  exact ⟨D1.cc_christoffel_bound h i j l, D1.cc_d1_christoffel_bound h i j l c⟩

end LocalCalderon.Thm21.Geom.BG
