module

public import Proof.LocalCalderon.CollarF1LocalCurrent
public import Proof.LocalCalderon.CollarF1SmoothMetrics
import Proof.LocalCalderon.ProductUCPEquiv
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import Mathlib

public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Energy

open LocalCalderon.Thm21 Set MeasureTheory Filter
open scoped ContDiff Topology
variable {n : ℕ}

theorem integrableOn_supported_near {S U K : Set (P n)} {F : P n → ℝ}
    (hS : MeasurableSet S) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ∩ closure S ⊆ U)
    (hF : ContinuousOn F U) (hFz : ∀ x ∉ K, F x = 0) : IntegrableOn F S := by
  obtain ⟨χ, hχ, _, hOne, hχc, hχU⟩ :=
    (hK.inter_right (isClosed_closure (s := S))).exists_contDiff_cutoff_eventuallyEq_one hU hKU
  let G := χ * F
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun x => by
    by_cases hx : x ∈ tsupport χ
    · exact hχ.continuous.continuousAt.mul ((hF x (hχU hx)).continuousAt (hU.mem_nhds (hχU hx)))
    · apply (continuousAt_const (y := (0 : ℝ))).congr
      exact (notMem_tsupport_iff_eventuallyEq.1 hx).mono fun y hy => by simp [G, hy]
  have hG : Integrable G := hGc.integrable_of_hasCompactSupport hχc.mul_right
  apply hG.integrableOn.congr
  filter_upwards [ae_restrict_mem hS] with x hx
  by_cases hxK : x ∈ K
  · simp [G, (hOne x ⟨hxK, subset_closure hx⟩).self_of_nhds]
  · simp [G, hFz x hxK]

/-- Pull a flat-coordinate current back to the product collar, retaining
the local support needed for the inner-level calculation. -/
theorem collar_coordDiv_integral {C : Collar n} {m : ℕ} {s : ℝ} {u : P n → ℝ}
    (hc : HasCompactSupport u) (hcu : tsupport u ⊆ energyOuter C m s)
    (hS : IsOpen (C.Ωs m s))
    (hSd : closure (C.Ωs m s) ∩ (energyOuter C m s : Set (P n)) ⊆ energyIntegrationDomain C m s)
    (hG : ∀ p ∈ energyIntegrationDomain C m s,
      (p ∈ C.Ωs m s ↔ 1 < C.ell m s p) ∧ ContDiffAt ℝ 1 (C.ell m s) p)
    {V : E (n + n) → Fin (n + n) → ℝ}
    (hV : ∀ i, ContDiffOn ℝ 1 (fun q => V q i) ((PU.pe n).symm ⁻¹' energyIntegrationDomain C m s))
    (hVz : ∀ q, (PU.pe n).symm q ∉ tsupport u → V q = 0) :
    let l := C.ell m s ∘ (PU.pe n).symm
    let U := (PU.pe n).symm ⁻¹' energyIntegrationDomain C m s
    let S := C.Ωs m s
    IntegrableOn (fun p => coordDiv V (PU.pe n p)) S ∧
    ((∀ q ∈ U, 0 ≤ coordDot (fun i => d1 l i q) (V q)) →
      (∫ p in S, coordDiv V (PU.pe n p)) ≤ 0) ∧
    (∀ F : E (n + n) → ℝ, ContinuousOn F U →
      (∀ q ∈ U, coordDot (fun i => d1 l i q) (V q) = (l q - 1) * F q) →
      (∫ p in S, coordDiv V (PU.pe n p)) = 0) := by
  dsimp only
  let e := PU.pe n
  let S' := e.symm ⁻¹' C.Ωs m s
  let U' := e.symm ⁻¹' energyIntegrationDomain C m s
  let K' := e.symm ⁻¹' tsupport u
  let l' := C.ell m s ∘ e.symm
  have hS' : MeasurableSet S' := (hS.preimage e.symm.continuous).measurableSet
  have hU' : IsOpen U' := (isOpen_energyIntegrationDomain C m s).preimage e.symm.continuous
  have hK' : IsCompact K' := e.symm.toHomeomorph.isCompact_preimage.mpr hc
  have hkU : K' ∩ closure S' ⊆ U' := by
    rintro q ⟨hqK, hqS⟩
    have hk : e.symm q ∈ closure (C.Ωs m s) := by
      change q ∈ closure (e.symm.toHomeomorph ⁻¹' C.Ωs m s) at hqS
      rwa [← e.symm.toHomeomorph.preimage_closure] at hqS
    exact hSd ⟨hk, hcu hqK⟩
  have hl : ContDiffOn ℝ 1 l' U' := fun q hq => by
    have hh := (hG (e.symm q) hq).2
    have hh' := hh.comp q e.symm.contDiff.contDiffAt
    exact hh'.contDiffWithinAt
  have hSl : ∀ q ∈ U', q ∈ S' ↔ 1 < l' q := fun q hq => (hG (e.symm q) hq).1
  have hz (q : E (n + n)) (hq : q ∉ K') : V q = 0 := hVz q hq
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hmp := (PU.pe_measurePreserving (n := n)).restrict_preimage_emb hemb S'
  have hepre : e ⁻¹' S' = C.Ωs m s := by ext p; simp [S', e]
  rw [hepre] at hmp
  have hi := hmp.integral_comp hemb (coordDiv V)
  obtain ⟨l₁, V₁, χ, -, -, -, -, -, -, -, hI, _⟩ :=
    localize_level_current hS' hU' hK' hkU hSl hl hV hz
  refine ⟨(hmp.integrable_comp_emb hemb).2 hI, ?_, ?_⟩
  · intro hflux
    exact hi.trans_le (local_integral_coordDiv_le_zero hS' hU' hK' hkU hSl hl hV hz hflux)
  · intro F hF hflux
    exact hi.trans (local_integral_coordDiv_eq_zero_of_factor hS' hU' hK' hkU hSl hl hV hz hF hflux)

end LocalCalderon.Thm21.Geom.Energy
