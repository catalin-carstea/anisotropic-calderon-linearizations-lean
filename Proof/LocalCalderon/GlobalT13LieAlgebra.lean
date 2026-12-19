module

public import Proof.LocalCalderon.GlobalT13Sobolev
import Mathlib

/-! # T13: naturality of the Lie derivative in coordinates -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.Cap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The Hessian terms in the pullback of a Lie derivative cancel by symmetry. The input
identities are the first jets of the metric and vector-field transformation laws. -/
theorem lie_pullback_at
    (A : V →L[ℝ] V) (H : V →L[ℝ] V →L[ℝ] V)
    (g g' : V →L[ℝ] V →L[ℝ] ℝ)
    (dg dg' : V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ)
    (D D' : V →L[ℝ] V) (X u v : V)
    (hg : ∀ a b, g a b = g' (A a) (A b))
    (hdg : dg X u v = dg' (A X) (A u) (A v) +
      g' (H X u) (A v) + g' (A u) (H X v))
    (hDu : D' (A u) = A (D u) + H u X)
    (hDv : D' (A v) = A (D v) + H v X)
    (hH : ∀ a b, H a b = H b a) :
    dg X u v + g (D u) v + g u (D v) =
      dg' (A X) (A u) (A v) + g' (D' (A u)) (A v) + g' (A u) (D' (A v)) := by
  rw [hg, hg, hdg, hDu, hDv, hH u X, hH v X]
  simp only [map_add, _root_.add_apply]
  ring

end LocalCalderon.Global.Cap
