module

public import Proof.LocalCalderon.CollarD4Comp
import Mathlib

/-! # D4: iterated derivatives under affine dilation -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.D4Local
open LocalCalderon.Thm21 Set Metric
open scoped ContDiff
variable {n : ℕ}

theorem natCast_le_infty (u : ℕ) : ((u : ℕ) : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (u : ℕ∞) ≤ ⊤)

/-- Iterated derivatives of a function composed with an affine dilation `ξ ↦ y + c ξ`. -/
theorem norm_iteratedFDeriv_affine_le {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : Set X} (hT : IsOpen T) {f : X → F} (j : ℕ) (hf : ContDiffOn ℝ (j : ℕ∞ω) f T) (y : X)
    {c : ℝ} (hc : 0 ≤ c) {ξ : X} (hξ : y + c • ξ ∈ T) :
    ‖iteratedFDeriv ℝ j (fun ξ => f (y + c • ξ)) ξ‖ ≤
      c ^ j * ‖iteratedFDeriv ℝ j f (y + c • ξ)‖ := by
  let g : X →L[ℝ] X := c • ContinuousLinearMap.id ℝ X
  let S : Set X := {z | y + z ∈ T}
  have hS : IsOpen S := hT.preimage (by fun_prop)
  have hf₁ : ContDiffOn ℝ (j : ℕ∞ω) (fun z => f (y + z)) S :=
    hf.comp (contDiffOn_const.add contDiffOn_id) (fun z hz => hz)
  have hgS : IsOpen (g ⁻¹' S) := hS.preimage g.continuous
  have hgξ : g ξ ∈ S := by simpa [g, S] using hξ
  have hmain := ContinuousLinearMap.iteratedFDerivWithin_comp_right (n := (j : ℕ∞ω)) g hf₁
    hS.uniqueDiffOn hgS.uniqueDiffOn hgξ (i := j) le_rfl
  have e1 : iteratedFDeriv ℝ j (fun ξ => f (y + c • ξ)) ξ =
      iteratedFDerivWithin ℝ j ((fun z => f (y + z)) ∘ g) (g ⁻¹' S) ξ := by
    rw [iteratedFDerivWithin_of_isOpen j hgS (show ξ ∈ g ⁻¹' S from hgξ)]
    rfl
  have e2 : iteratedFDerivWithin ℝ j (fun z => f (y + z)) S (g ξ) =
      iteratedFDeriv ℝ j f (y + c • ξ) := by
    rw [iteratedFDerivWithin_of_isOpen j hS hgξ, iteratedFDeriv_comp_add_left]
    rfl
  rw [e1, hmain, e2]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hg : ‖g‖ ≤ c := by
    refine (norm_smul_le (c : ℝ) (ContinuousLinearMap.id ℝ X)).trans ?_
    rw [Real.norm_of_nonneg hc]
    simpa using mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := X)) hc
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [mul_comm]
  gcongr


/-- The same, assuming only smoothness at the point. -/
theorem norm_iteratedFDeriv_affine_le' {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X → F} (y : X) {c : ℝ} (hc : 0 ≤ c) (j : ℕ) {ξ : X}
    (hf : ContDiffAt ℝ (j : ℕ∞ω) f (y + c • ξ)) :
    ‖iteratedFDeriv ℝ j (fun ξ => f (y + c • ξ)) ξ‖ ≤
      c ^ j * ‖iteratedFDeriv ℝ j f (y + c • ξ)‖ := by
  obtain ⟨T, hT, hTo, hxT⟩ := _root_.eventually_nhds_iff.mp
    (hf.eventually (by exact_mod_cast ENat.natCast_ne_top j))
  exact norm_iteratedFDeriv_affine_le hTo j (fun z hz => (hT z hz).contDiffWithinAt) y hc hxT


theorem iteratedFDeriv_congr_nhds {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : X → F} {x : X}
    (h : f =ᶠ[nhds x] g) (n : ℕ) : iteratedFDeriv ℝ n f x = iteratedFDeriv ℝ n g x := by
  rw [← iteratedFDerivWithin_univ, ← iteratedFDerivWithin_univ]
  exact Filter.EventuallyEq.iteratedFDerivWithin_eq (by simpa [nhdsWithin_univ] using h)
    h.self_of_nhds n

end LocalCalderon.Thm21.Geom.D4Local
