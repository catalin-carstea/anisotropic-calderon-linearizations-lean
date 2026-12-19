module

public import Proof.LocalCalderon.Thm21Defs
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB.SM

open MeasureTheory TopologicalSpace Metric Set Filter
open scoped ContDiff

variable {n : ℕ}

/-- Rescaling bound for the derivatives of an affine pullback. -/
theorem norm_iteratedFDeriv_affine_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E n → F} {Ω : Set (E n)} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) (a : ℝ) (c : E n)
    (j : ℕ) {z : E n} (hz : a • z + c ∈ Ω) :
    ‖iteratedFDeriv ℝ j (fun y => f (a • y + c)) z‖ ≤ |a| ^ j * ‖iteratedFDeriv ℝ j f (a • z + c)‖ := by
  let s : Set (E n) := (fun y => y + c) ⁻¹' Ω
  have hs : IsOpen s := hΩ.preimage (continuous_id.add continuous_const)
  let f' : E n → F := fun y => f (y + c)
  have hf' : ContDiffOn ℝ ∞ f' s :=
    hf.comp (contDiff_id.add contDiff_const).contDiffOn (fun y hy => hy)
  let g : E n →L[ℝ] E n := a • ContinuousLinearMap.id ℝ (E n)
  have hgz : g z ∈ s := by simpa [g, s] using hz
  have hgs : IsOpen (g ⁻¹' s) := hs.preimage g.continuous
  have key := g.iteratedFDerivWithin_comp_right hf' hs.uniqueDiffOn hgs.uniqueDiffOn hgz
    (i := j) (n := ∞) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen j hgs (show z ∈ g ⁻¹' s from hgz),
    iteratedFDerivWithin_of_isOpen j hs hgz] at key
  have hfun : (fun y => f (a • y + c)) = f' ∘ g := by
    funext y; simp [f', g]
  rw [hfun, key]
  have h1 : iteratedFDeriv ℝ j f' (g z) = iteratedFDeriv ℝ j f (a • z + c) := by
    have := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := f) j c (g z)
    simpa [g, f'] using this
  rw [h1]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hg : ‖g‖ ≤ |a| := by
    refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg a) fun v => ?_
    simp [g, norm_smul]
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact pow_le_pow_left₀ (norm_nonneg _) hg j

/-- Chain rule bound for the composition with a continuous linear map. -/
theorem norm_iteratedFDeriv_clm_comp_le {G H F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : G →L[ℝ] H) {f : H → F} {s : Set H} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {z : G}
    (hz : g z ∈ s) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (f ∘ g) z‖ ≤ ‖iteratedFDeriv ℝ j f (g z)‖ * ‖g‖ ^ j := by
  have hgs : IsOpen (g ⁻¹' s) := hs.preimage g.continuous
  have key := g.iteratedFDerivWithin_comp_right hf hs.uniqueDiffOn hgs.uniqueDiffOn hz
    (i := j) (n := ∞) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen j hgs (show z ∈ g ⁻¹' s from hz),
    iteratedFDerivWithin_of_isOpen j hs hz] at key
  rw [key]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact le_rfl

end LocalCalderon.Thm21.GB.SM
