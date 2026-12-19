module

public import Proof.LocalCalderon.ENodeSetupIIIScale
public import Proof.LocalCalderon.ENodeGlue
import Mathlib

@[expose] public section
noncomputable section

namespace LocalCalderon.Thm21.Geom
open Set TopologicalSpace MeasureTheory Filter
open scoped ContDiff Topology ENNReal
open C8

variable {n : ℕ}

/-- One compact region in the root coordinates bounds all rescaled coefficient
jets used by E1 and E5. -/
theorem coeff_jets_atScale {L : Op n} {U : Opens (E n)} (hL : L.Admissible U)
    {Q : Set (E n)} (hQ : IsCompact Q) (hQU : Q ⊆ U) :
    ∃ M ≥ (0 : ℝ), ∀ a r, 0 < r → r ≤ 1 → ∀ z,
      GB.affine a r z ∈ Q → ∀ i k,
        let N := opAtScale L a r
        ‖N.a z i k‖ ≤ M ∧ ‖fderiv ℝ (fun x => N.a x i k) z‖ ≤ M ∧
        ‖N.b z i‖ ≤ M ∧ ‖fderiv ℝ (fun x => N.b x i) z‖ ≤ M ∧
        ‖iteratedFDeriv ℝ 2 (fun x => N.a x i k) z‖ ≤ M := by
  let f : (Fin n × Fin n ⊕ Fin n) × Fin 3 → E n → ℂ := fun j =>
    match j.1 with
    | .inl (i,k) => fun x => L.a x i k
    | .inr i => fun x => L.b x i
  have hf : ∀ j, ContDiffOn ℝ ∞ (f j) U := by
    rintro ⟨⟨i,k⟩ | i, u⟩
    · exact hL.1 _ _
    · exact hL.2.1 _
  obtain ⟨M, hM, hjet⟩ := finite_jet_bounds_atScale hQ hQU hf (fun j => j.2.val)
  refine ⟨M, hM, fun a r hr hr1 z hz i k => ?_⟩
  let Fa := fun x => L.a (GB.affine a r x) i k
  let Fb := fun x => L.b (GB.affine a r x) i
  have hjet' : ∀ j, ‖iteratedFDeriv ℝ j.2.val (f j ∘ GB.affine a r) z‖ ≤ M :=
    fun j => hjet j a r hr.le hr1 z hz
  have ha0 : ‖Fa z‖ ≤ M := by
    rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
    exact hjet' (Sum.inl (i,k), (0 : Fin 3))
  have ha1 : ‖fderiv ℝ Fa z‖ ≤ M := by
    rw [← norm_iteratedFDeriv_one Fa]
    exact hjet' (Sum.inl (i,k), (1 : Fin 3))
  have ha2 : ‖iteratedFDeriv ℝ 2 Fa z‖ ≤ M := hjet' (Sum.inl (i,k), (2 : Fin 3))
  have hb0 : ‖Fb z‖ ≤ M := by
    rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
    exact hjet' (Sum.inr i, (0 : Fin 3))
  have hb1 : ‖fderiv ℝ Fb z‖ ≤ M := by
    rw [← norm_iteratedFDeriv_one Fb]
    exact hjet' (Sum.inr i, (1 : Fin 3))
  have hdiff : DifferentiableAt ℝ Fb z :=
    (((hL.2.1 i).contDiffAt (U.isOpen.mem_nhds (hQU hz))).differentiableAt (by simp)).comp
      z ((GB.affine_contDiff a r).differentiable (by simp) z)
  refine ⟨ha0, ha1, ?_, ?_, ha2⟩
  · change ‖(r : ℂ) * Fb z‖ ≤ M
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr1).trans hb0
  · change ‖fderiv ℝ ((r : ℂ) • Fb) z‖ ≤ M
    rw [fderiv_const_smul hdiff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr1).trans hb1

/-- The essentially bounded zeroth coefficient has a scale-independent bound
on the preimage of the fixed compact region. -/
theorem coeff_c_atScale {L : Op n} {U : Opens (E n)} (hL : L.Admissible U)
    {Q : Set (E n)} (hQ : IsCompact Q) (hQU : Q ⊆ U) :
    ∃ M ≥ (0 : ℝ), ∀ a r, 0 < r → r ≤ 1 →
      ∀ᵐ z ∂(volume.restrict (GB.affine a r ⁻¹' Q)), ‖(opAtScale L a r).c z‖ ≤ M := by
  have hc := hL.2.2.1 Q hQU hQ
  let M := (eLpNorm L.c ⊤ (volume.restrict Q)).toReal
  have hbound : ∀ᵐ x ∂(volume.restrict Q), ‖L.c x‖ ≤ M := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup L.c (volume.restrict Q)] with x hx
    rw [← eLpNorm_exponent_top hc.aestronglyMeasurable] at hx
    exact ENNReal.toReal_mono hc.eLpNorm_lt_top.ne hx
  refine ⟨M, ENNReal.toReal_nonneg, fun a r hr hr1 => ?_⟩
  filter_upwards [GB.affine_ae_pullback (x := a) hr hbound] with z hz
  change ‖(r : ℂ)^2 * L.c (GB.affine a r z)‖ ≤ M
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr.le hr1)).trans hz

/-- Assemble the two uniform coefficient fields of case (iii) on any collar
whose dilated image stays in the same compact root region. -/
theorem Setting.coeffBounds_of_scale {L₀ L₁ : Op n} {U : Opens (E n)}
    (hL₀ : L₀.Admissible U) (hL₁ : L₁.Admissible U)
    {Q : Set (E n)} (hQ : IsCompact Q) (hQU : Q ⊆ U) :
    ∃ Kc ≥ (0 : ℝ), ∀ (S : Setting n) (a : E n) (r : ℝ), 0 < r → r ≤ 1 →
      (∀ z ∈ S.C.Ω, GB.affine a r z ∈ Q) →
      (∀ z ∈ S.C.Ω, S.L₁.a z = (opAtScale L₀ a r).a z ∧
        S.L₁.b z = (opAtScale L₀ a r).b z ∧ S.L₁.c z = (opAtScale L₀ a r).c z) →
      (∀ z ∈ S.C.Ω, S.L₂.a z = (opAtScale L₁ a r).a z ∧
        S.L₂.b z = (opAtScale L₁ a r).b z ∧ S.L₂.c z = (opAtScale L₁ a r).c z) →
      S.CoeffBound Kc ∧ S.CoeffBound2 Kc := by
  obtain ⟨M₀, hM₀, hjet₀⟩ := coeff_jets_atScale hL₀ hQ hQU
  obtain ⟨M₁, _, hjet₁⟩ := coeff_jets_atScale hL₁ hQ hQU
  obtain ⟨C₀, _, hc₀⟩ := coeff_c_atScale hL₀ hQ hQU
  obtain ⟨C₁, _, hc₁⟩ := coeff_c_atScale hL₁ hQ hQU
  let Kc := max (max M₀ M₁) (max C₀ C₁)
  have hM₀K : M₀ ≤ Kc := (le_max_left _ _).trans (le_max_left _ _)
  have hM₁K : M₁ ≤ Kc := (le_max_right _ _).trans (le_max_left _ _)
  have hC₀K : C₀ ≤ Kc := (le_max_left _ _).trans (le_max_right _ _)
  have hC₁K : C₁ ≤ Kc := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨Kc, hM₀.trans hM₀K, fun S a r hr hr1 hmap he₀ he₁ => ?_⟩
  let N₀ := opAtScale L₀ a r
  let N₁ := opAtScale L₁ a r
  have hA₀ {z} (hz : z ∈ S.C.Ω) (i k : Fin n) :
      (fun x => S.L₁.a x i k) =ᶠ[𝓝 z] (fun x => N₀.a x i k) :=
    (show ∀ᶠ x in 𝓝 z, x ∈ S.C.Ω from S.C.Ω.isOpen.mem_nhds hz).mono fun x hx => congrArg (fun D : Matrix (Fin n) (Fin n) ℂ => D i k) (he₀ x hx).1
  have hA₁ {z} (hz : z ∈ S.C.Ω) (i k : Fin n) :
      (fun x => S.L₂.a x i k) =ᶠ[𝓝 z] (fun x => N₁.a x i k) :=
    (show ∀ᶠ x in 𝓝 z, x ∈ S.C.Ω from S.C.Ω.isOpen.mem_nhds hz).mono fun x hx => congrArg (fun D : Matrix (Fin n) (Fin n) ℂ => D i k) (he₁ x hx).1
  have hB₀ {z} (hz : z ∈ S.C.Ω) (i : Fin n) :
      (fun x => S.L₁.b x i) =ᶠ[𝓝 z] (fun x => N₀.b x i) :=
    (show ∀ᶠ x in 𝓝 z, x ∈ S.C.Ω from S.C.Ω.isOpen.mem_nhds hz).mono fun x hx => congrFun (he₀ x hx).2.1 i
  constructor
  · intro z hz i k
    obtain ⟨a₀, da₀, b₀, _, _⟩ := hjet₀ a r hr hr1 z (hmap z hz) i k
    obtain ⟨a₁, da₁, b₁, _, _⟩ := hjet₁ a r hr hr1 z (hmap z hz) i k
    rw [(he₀ z hz).1, (he₀ z hz).2.1, (he₁ z hz).1, (he₁ z hz).2.1,
      (hA₀ hz i k).fderiv_eq, (hA₁ hz i k).fderiv_eq]
    exact ⟨a₀.trans hM₀K, da₀.trans hM₀K, b₀.trans hM₀K,
      a₁.trans hM₁K, da₁.trans hM₁K, b₁.trans hM₁K⟩
  · constructor
    · have hm : S.C.Y ⊆ GB.affine a r ⁻¹' Q := S.C.Y_sub_Ω.trans hmap
      have h₀ := (ae_mono (Measure.restrict_mono hm le_rfl)) (hc₀ a r hr hr1)
      have h₁ := (ae_mono (Measure.restrict_mono hm le_rfl)) (hc₁ a r hr hr1)
      filter_upwards [h₀, h₁, ae_restrict_mem S.C.Y_compact.measurableSet] with z hz₀ hz₁ hz
      rw [(he₀ z (S.C.Y_sub_Ω hz)).2.2, (he₁ z (S.C.Y_sub_Ω hz)).2.2]
      exact ⟨hz₀.trans hC₀K, hz₁.trans hC₁K⟩
    · intro z hz i k
      change ‖fderiv ℝ (fun x => S.L₁.b x i) z‖ ≤ Kc ∧
        ‖iteratedFDeriv ℝ 2 (fun x => S.L₁.a x i k) z‖ ≤ Kc
      have hzΩ := S.C.Y_sub_Ω hz
      obtain ⟨_, _, _, db, d2a⟩ := hjet₀ a r hr hr1 z (hmap z hzΩ) i k
      rw [(hB₀ hzΩ i).fderiv_eq, D4Local.iteratedFDeriv_congr_nhds (hA₀ hzΩ i k)]
      exact ⟨db.trans hM₀K, d2a.trans hM₀K⟩

end LocalCalderon.Thm21.Geom
