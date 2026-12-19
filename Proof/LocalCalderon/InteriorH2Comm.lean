module

public import Proof.LocalCalderon.InteriorH2Ibp
import Mathlib

/-! Commuting first order derivatives of smooth functions. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.IH
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

variable {n : ℕ}

theorem d1_comm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E n → F}
    (hf : ContDiff ℝ ∞ f) (a b : Fin n) (x : E n) : d1 (d1 f a) b x = d1 (d1 f b) a x := by
  have hs : IsSymmSndFDerivAt ℝ f x :=
    (hf.contDiffAt).isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; first | simp | norm_num | exact_mod_cast (show ((2:ℕ∞)) ≤ ∞ from by simp))
  have h2 : ∀ c d : Fin n, d1 (d1 f c) d x = fderiv ℝ (fderiv ℝ f) x (axis d) (axis c) := by
    intro c d
    unfold d1
    have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
      ((hf.fderiv_right (m := ∞) le_rfl).differentiable (by simp)) x
    have := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (axis c) x)).fderiv
    rw [this]; simp
  rw [h2, h2]
  exact (hs (axis a) (axis b)).symm

end LocalCalderon.Thm21.IH
