module

public import Proof.LocalCalderon.GreenBdMorrey
public import Proof.LocalCalderon.GreenBdChain
import TauCeti.MeasureTheory.Measure.OpenPos
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open MeasureTheory Filter TopologicalSpace Set TauCeti TauCeti.MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem norm_le_re_im (z : ℂ) : ‖z‖ ≤ ‖z.re‖ + ‖z.im‖ := by
  conv_lhs => rw [← Complex.re_add_im z]
  simpa [norm_mul] using norm_add_le (z.re : ℂ) ((z.im : ℂ) * Complex.I)

/-- Morrey evaluation for a complex function using its two real representatives. -/
theorem complex_morrey_of_components (hn : 0 < n) (hp : (n : ℝ≥0∞) < p)
    {Ω : Opens (E n)} {K : Set (E n)} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C > (0 : ℝ), ∀ {g : E n → ℂ}, ContDiffOn ℝ 1 g Ω →
      ∀ (w : Bool → Wkp (volume : Measure (E n)) Ω p 2),
      ((Wkp.value 2 (w false) : E n → ℝ) =ᵐ[volume.restrict (Ω : Set (E n))] fun y => (g y).re) →
      ((Wkp.value 2 (w true) : E n → ℝ) =ᵐ[volume.restrict (Ω : Set (E n))] fun y => (g y).im) →
      ∀ x ∈ K, ‖g x‖ + ‖fderiv ℝ g x‖ ≤ C * (‖w false‖ + ‖w true‖) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial (E n) := inferInstance
  have hp' : (Module.finrank ℝ (E n) : ℝ≥0∞) < p := by rwa [finrank_euclideanSpace_fin]
  obtain ⟨C, hC, hbound⟩ := norm_first_jet_le_wkp hn hp hK hKΩ
  refine ⟨C, hC, ?_⟩
  intro g hg w hr hi x hx
  let sf := fun k : Bool => if k then Complex.imCLM else Complex.reCLM
  let pr := fun k : Bool => preciseRepresentative volume (Wkp.value 2 (w k))
  have hEquality k : EqOn (pr k) (fun y => sf k (g y)) (Ω : Set (E n)) := by
    apply Measure.eqOn_open_of_ae_eq (μ := (volume : Measure (E n))) _ Ω.isOpen
    · exact (Wkp.contDiffOn_preciseRepresentative hp' 1 (w k)).continuousOn
    · exact (sf k).continuous.comp_continuousOn hg.continuousOn
    · refine (Wkp.ae_eq_preciseRepresentative 2 (w k)).symm.trans ?_
      cases k
      · exact hr
      · exact hi
  have hgx := (hg.contDiffAt (Ω.isOpen.mem_nhds (hKΩ hx))).differentiableAt one_ne_zero
  have hD k : fderiv ℝ (pr k) x = (sf k).comp (fderiv ℝ g x) := by
    have he := (Ω.isOpen.mem_nhds (hKΩ hx))
    rw [(show pr k =ᶠ[nhds x] fun y => sf k (g y) from Filter.eventually_of_mem he (hEquality k)).fderiv_eq]
    exact ((sf k).hasFDerivAt.comp x hgx.hasFDerivAt).fderiv
  have hN : ‖fderiv ℝ g x‖ ≤ ‖fderiv ℝ (pr false) x‖ + ‖fderiv ℝ (pr true) x‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    rw [add_mul]
    apply (norm_le_re_im _).trans
    have hop (k : Bool) : ‖sf k (fderiv ℝ g x v)‖ ≤ ‖fderiv ℝ (pr k) x‖ * ‖v‖ := by
      rw [hD k, ← ContinuousLinearMap.comp_apply]
      exact ((sf k).comp (fderiv ℝ g x)).le_opNorm v
    exact add_le_add (hop false) (hop true)
  have hv := norm_le_re_im (g x)
  have hv' : ‖g x‖ ≤ ‖pr false x‖ + ‖pr true x‖ := by
    rw [hEquality false (hKΩ hx), hEquality true (hKΩ hx)]
    exact hv
  have h₁ := hbound (w false) x hx
  have h₂ := hbound (w true) x hx
  change ‖pr false x‖ + ‖fderiv ℝ (pr false) x‖ ≤ _ at h₁
  change ‖pr true x‖ + ‖fderiv ℝ (pr true) x‖ ≤ _ at h₂
  linarith only [hN, hv', h₁, h₂]

end LocalCalderon.Thm21.GB
