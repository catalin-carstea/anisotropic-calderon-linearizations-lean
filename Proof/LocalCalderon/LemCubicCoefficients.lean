module

public import Proof.LocalCalderon.LemCubicCalculus
public import Proof.LocalCalderon.LemCubicKernel
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Filter Set Matrix
open scoped ContDiff Topology

variable {n : ℕ}

private theorem cubic_contDiff_det (u : (Fin n → Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hu : ∀ i j, ContDiff ℝ 2 (fun y => u y i j)) :
    ContDiff ℝ 2 (fun y => (u y).det) := by
  simp only [Matrix.det_apply']
  apply ContDiff.sum
  intro σ hσ
  apply contDiff_const.mul
  exact contDiff_prod fun i _ => hu (σ i) i

private theorem cubic_contDiff_inv_entry (i j : Fin n) :
    ContDiffOn ℝ 2 (fun y : Fin n → Fin n → ℝ => ((Matrix.of y)⁻¹) i j)
      {y | (Matrix.of y).det ≠ 0} := by
  have hdet := cubic_contDiff_det (n := n) Matrix.of (fun i j =>
    (contDiff_apply ℝ _ j).comp (contDiff_apply ℝ _ i))
  have hadj : ContDiff ℝ 2 (fun y : Fin n → Fin n → ℝ =>
      (Matrix.updateRow (Matrix.of y) j (Pi.single i 1)).det) := by
    apply cubic_contDiff_det
    intro a b
    by_cases ha : a = j
    · subst a
      simpa using (contDiff_const (c := (Pi.single i 1 : Fin n → ℝ) b))
    · simp only [Matrix.updateRow_ne ha, Matrix.of_apply]
      exact
        ((contDiff_apply ℝ _ b).comp (contDiff_apply ℝ _ a) :
          ContDiff ℝ 2 (fun y : Fin n → Fin n → ℝ => y a b))
  intro y hy
  have hiy := hdet.contDiffAt.inv hy
  exact (hiy.mul hadj.contDiffAt).contDiffWithinAt.congr
    (fun z hz => by simp [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_apply]) (by
      simp [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_apply])

private theorem cubic_comp_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S U : Set F) (hS : IsCompact S) (hU : IsOpen U) (hSU : S ⊆ U)
    (a : F → ℝ) (ha : ContDiffOn ℝ 2 a U) (D : ℝ) (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : E n → F) (x : E n), g x ∈ S →
      CubicJetBound x g D → CubicJetBound x (a ∘ g) C := by
  have hb (q : ℕ) (hq : q ≤ 2) : ∃ B : ℝ, ∀ y ∈ S,
      ‖iteratedFDerivWithin ℝ q a U y‖ ≤ B := by
    have hq' : (q : ℕ∞ω) ≤ 2 := by exact_mod_cast hq
    exact hS.exists_bound_of_continuousOn
      ((ha.continuousOn_iteratedFDerivWithin hq' hU.uniqueDiffOn).mono hSU)
  obtain ⟨B₀, h₀⟩ := hb 0 (by omega)
  obtain ⟨B₁, h₁⟩ := hb 1 (by omega)
  obtain ⟨B₂, h₂⟩ := hb 2 (by omega)
  let B := max 0 (max B₀ (max B₁ B₂))
  have hB : 0 ≤ B := le_max_left _ _
  have hbAll (q : ℕ) (hq : q ≤ 2) (y : F) (hy : y ∈ S) :
      ‖iteratedFDerivWithin ℝ q a U y‖ ≤ B := by
    have hcases : q = 0 ∨ q = 1 ∨ q = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact (h₀ y hy).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (h₁ y hy).trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    · exact (h₂ y hy).trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  refine ⟨2 * B * D ^ 2, by positivity, ?_⟩
  intro g x hx hg
  have hmem : ∀ᶠ y in 𝓝 x, g y ∈ U := hg.1.continuousAt (hU.mem_nhds (hSU hx))
  obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.mp ((hg.1.eventually (by simp)).and hmem)
  have hgV : ContDiffOn ℝ 2 g V := fun y hy => (hVU hy).1.contDiffWithinAt
  refine ⟨(ha.contDiffAt (hU.mem_nhds (hSU hx))).comp x hg.1, fun q hq => ?_⟩
  have hq' : (q : ℕ∞ω) ≤ 2 := by exact_mod_cast hq
  have hinner (i : ℕ) (hi : 1 ≤ i) (hiq : i ≤ q) :
      ‖iteratedFDerivWithin ℝ i g V x‖ ≤ D ^ i := by
    rw [iteratedFDerivWithin_of_isOpen i hV hxV]
    exact (hg.2 i (hiq.trans hq)).trans
      (by simpa using pow_le_pow_right₀ hD hi)
  have he := norm_iteratedFDerivWithin_comp_le ha hgV hq' hU.uniqueDiffOn
    hV.uniqueDiffOn (fun y hy => (hVU hy).2) hxV
    (fun i hi => hbAll i (hi.trans hq) _ hx) hinner
  rw [iteratedFDerivWithin_of_isOpen q hV hxV] at he
  refine he.trans ?_
  have hcases : q = 0 ∨ q = 1 ∨ q = 2 := by omega
  rcases hcases with rfl | rfl | rfl <;> norm_num [Nat.factorial] <;>
    nlinarith [mul_nonneg hB (sub_nonneg.mpr hD),
      mul_nonneg hB (mul_nonneg (sub_nonneg.mpr hD) (show 0 ≤ D by linarith))]

private theorem cubic_matrix_jet {g : E n → Matrix (Fin n) (Fin n) ℝ} {x : E n} {D : ℝ}
    (hD : 0 ≤ D) (hg : ∀ i j, CubicJetBound x (fun y => g y i j) D) :
    CubicJetBound x (fun (y : E n) (i j : Fin n) => g y i j) D := by
  have hdiff : ContDiffAt ℝ 2 (fun (y : E n) (i j : Fin n) => g y i j) x :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => (hg i j).1
  refine ⟨hdiff, fun q hq => ?_⟩
  have hq' : (q : ℕ∞ω) ≤ 2 := by exact_mod_cast hq
  unfold cubicJetNorm
  apply ContinuousMultilinearMap.opNorm_le_bound hD
  intro v
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hD (Finset.prod_nonneg fun _ _ => norm_nonneg _))).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hD (Finset.prod_nonneg fun _ _ => norm_nonneg _))).mpr
  intro j
  let L : (Fin n → Fin n → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin n → ℝ) i)
  have hL := congrArg (fun F : E n [×q]→L[ℝ] ℝ => F v)
    (L.iteratedFDeriv_comp_left hdiff hq')
  change iteratedFDeriv ℝ q (fun y => g y i j) x v =
    iteratedFDeriv ℝ q (fun (y : E n) (i j : Fin n) => g y i j) x v i j at hL
  rw [← hL]
  exact ((iteratedFDeriv ℝ q (fun y => g y i j) x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right ((hg i j).2 q hq) (Finset.prod_nonneg fun _ _ => norm_nonneg _))

/-- Uniform second-order bounds for the inverse metric entries on the elliptic family. -/
theorem cubic_inverse_jet_bound (R c D : ℝ) (hc : 0 < c) (hD : 1 ≤ D) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (g : E n → Matrix (Fin n) (Fin n) ℝ) (x : E n),
      g x ∈ cubicMetricFamily R c →
      (∀ i j, CubicJetBound x (fun y => g y i j) D) →
      ∀ i j, CubicJetBound x (fun y => ((g y)⁻¹ i j : ℝ)) B := by
  let U : Set (Fin n → Fin n → ℝ) := {y | (Matrix.of y).det ≠ 0}
  have hdet := cubic_contDiff_det (n := n) Matrix.of (fun i j =>
    (contDiff_apply ℝ _ j).comp (contDiff_apply ℝ _ i))
  have hU : IsOpen U := isOpen_ne.preimage hdet.continuous
  have hSU : cubicMetricFamily (n := n) R c ⊆ U := fun G hG =>
    ((Matrix.isUnit_iff_isUnit_det _).mp (cubicMetricFamily_isUnit R c hc G hG)).ne_zero
  have hb (ij : Fin n × Fin n) := cubic_comp_bound (n := n)
    (cubicMetricFamily R c) U (cubicMetricFamily_compact R c) hU hSU _
    (cubic_contDiff_inv_entry ij.1 ij.2) D hD
  choose B hB hb using hb
  refine ⟨∑ ij, B ij, Finset.sum_nonneg fun ij _ => hB ij, ?_⟩
  intro g x hx hg i j
  exact (hb (i,j) _ x hx (cubic_matrix_jet (by linarith) hg)).mono
    (Finset.single_le_sum (fun ij _ => hB ij) (Finset.mem_univ (i,j)))

end LocalCalderon.Thm21.Geom
