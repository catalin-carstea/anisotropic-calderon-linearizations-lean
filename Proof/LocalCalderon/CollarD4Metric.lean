module

public import Proof.LocalCalderon.CollarD4Uniform
public import Proof.LocalCalderon.CollarD4Scale
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.D4Local
open LocalCalderon.Thm21 Set
open scoped ContDiff ENNReal
variable {n : ℕ}

/-- The rescaled collar metric is the original metric times the squared radius ratio. -/
theorem scaled_collar_metric (C : Collar n) (m : ℕ) (s : ℝ) (y ξ : E n) :
    scaledMetric (C.h m s 0) y (C.r m s y) (C.β m s y) ξ =
      (C.r m s y / C.r m s (y + (C.β m s y)⁻¹ • ξ)) ^ 2 •
        C.g (y + (C.β m s y)⁻¹ • ξ) := by
  simp only [scaledMetric, Collar.h, Collar.g, smul_smul, div_eq_mul_inv, mul_pow, inv_pow]

end LocalCalderon.Thm21.Geom.D4Local
