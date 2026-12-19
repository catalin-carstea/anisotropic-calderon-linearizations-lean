module

public import Proof.LocalCalderon.TransportGhost
public import Proof.LocalCalderon.TransportZT
public import Proof.LocalCalderon.TransportExt
import Mathlib
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.MeasureTheory.Function.Jacobian

/-! The weak chain rule along the coordinate axes and the `L²` change of variables, in the form
used for the local transport of zero-trace data. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon
open Set MeasureTheory Filter TopologicalSpace _root_.Metric
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} [NeZero n]

/-- The coordinate basis of `E n`, with `b k = axis k`. -/
def axisBasis (n : ℕ) : Module.Basis (Fin n) ℝ (E n) := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

theorem axisBasis_apply (k : Fin n) : axisBasis n k = (axis k : E n) := by
  simp [axisBasis, axis]

/-- **Weak chain rule along the coordinate axes.** If `F k` is the weak derivative of `f` in the
direction `axis k` on `V`, and `g` is smooth with invertible derivative on the open set `U` and
maps `U` into `V`, then `f ∘ g` has weak derivative `∑ₖ (Dg ∂ᵢ)ₖ (F k ∘ g)` in direction `axis i`. -/
theorem hasWeakLineDerivOn_comp_axes {V U : Opens (E n)} {f : E n → ℂ} {F : Fin n → E n → ℂ}
    (hF : ∀ k, TauCeti.HasWeakLineDerivOn volume V f (F k) (axis k)) {g : E n → E n}
    (hg : ContDiff ℝ ∞ g) (hdet : ∀ y ∈ (U : Set (E n)), (fderiv ℝ g y).det ≠ 0)
    (hmaps : MapsTo g U V) (i : Fin n) :
    TauCeti.HasWeakLineDerivOn volume U (fun y => f (g y))
      (fun y => ∑ k, ((fderiv ℝ g y (axis i)) k) • F k (g y)) (axis i) := by
  have hF' : ∀ k, TauCeti.HasWeakLineDerivOn volume V f (F k) (axisBasis n k) := fun k => by
    rw [axisBasis_apply]; exact hF k
  have hfd := (axisBasis n).hasWeakFDerivOn_sum_smulRight (μ := volume) (hF 0).locallyIntegrableOn
    hF'
  have hc := hfd.comp_contDiffOn_diffeo (U := U) (Φ := g) (hg.contDiffOn.of_le (by simp))
    hdet hmaps
  have hi := hc.hasWeakLineDerivOn (axis i)
  refine hi.congr_ae_deriv (Eventually.of_forall fun y => ?_)
  simp only [ContinuousLinearMap.comp_apply]
  simp [_root_.sum_apply, axisBasis]

/-- `L²` is preserved by precomposition with a smooth map with invertible derivative, on a
compact set. -/
theorem memLp_comp_compact {T K : Set (E n)} {f : E n → ℂ} (hf : LocalL2 T f) {g : E n → E n}
    (hg : ContDiff ℝ ∞ g) (hdet : ∀ y ∈ K, (fderiv ℝ g y).det ≠ 0) (hK : IsCompact K)
    (hmaps : MapsTo g K T) : MemLp (fun y => f (g y)) 2 (volume.restrict K) := by
  have himg : IsCompact (g '' K) := hK.image hg.continuous
  have hu : MemLp f 2 (volume.restrict (g '' K)) := hf _ hmaps.image_subset himg
  exact hu.comp_restrict_of_isCompact isOpen_univ (hg.contDiffOn.of_le (by simp)) hdet hK
    (subset_univ _)

theorem localL2_comp {T S : Set (E n)} {f : E n → ℂ} (hf : LocalL2 T f) {g : E n → E n}
    (hg : ContDiff ℝ ∞ g) (hdet : ∀ y ∈ S, (fderiv ℝ g y).det ≠ 0)
    (hmaps : MapsTo g S T) : LocalL2 S (fun y => f (g y)) := fun K hKS hK =>
  memLp_comp_compact hf hg (fun y hy => hdet y (hKS hy)) hK (hmaps.mono_left hKS)

end LocalCalderon
