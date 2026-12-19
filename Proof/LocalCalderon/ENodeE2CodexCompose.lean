module

public import Proof.LocalCalderon.ENodeE2CodexComm
import Proof.LocalCalderon.InhomCurry
import Mathlib

@[expose] public section
noncomputable section

namespace LocalCalderon.Thm21.E2Codex

open Set MeasureTheory Filter TopologicalSpace
open LocalCalderon.Thm21.Geom
open scoped ENNReal

section Abstract

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]

def innerSwap : (X × Y) × X ≃ᵐ X × (X × Y) :=
  MeasurableEquiv.prodAssoc.trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl X) MeasurableEquiv.prodComm)

theorem innerSwap_preserving :
    MeasurePreserving (innerSwap (X := X) (Y := Y)) ((μ.prod ν).prod μ) (μ.prod (μ.prod ν)) := by
  have h : MeasurePreserving (Prod.map id Prod.swap : X × (Y × X) → X × (X × Y))
      (μ.prod (ν.prod μ)) (μ.prod (μ.prod ν)) := by
    refine ⟨measurable_id.prodMap measurable_swap, ?_⟩
    rw [← Measure.map_prod_map _ _ measurable_id measurable_swap, Measure.map_id, Measure.prod_swap]
  exact h.comp (measurePreserving_prodAssoc μ ν μ)

theorem compose_kernel_bounds {G : X × X → ℂ} {R : X × Y → ℂ}
    (hG : AEStronglyMeasurable G (μ.prod μ)) (hR : MemLp R 2 (μ.prod ν))
    {A : ℝ≥0∞} (hA : A ≠ ⊤)
    (hOp : ∀ g : X → ℝ≥0∞, AEMeasurable g μ →
      ∫⁻ x, (∫⁻ w, ‖G (x, w)‖ₑ * g w ∂μ) ^ 2 ∂μ ≤ A * A * ∫⁻ w, g w ^ 2 ∂μ) :
    MemLp (fun p : X × Y => ∫ w, G (p.1, w) * R (w, p.2) ∂μ) 2 (μ.prod ν) ∧
    Integrable (fun z : X × (X × Y) => G (z.1, z.2.1) * R z.2) (μ.prod (μ.prod ν)) := by
  let W : X × (X × Y) → ℂ := fun z => G (z.1, z.2.1) * R z.2
  let W' : (X × Y) × X → ℂ := fun z => G (z.1.1, z.2) * R (z.2, z.1.2)
  have hpr : QuasiMeasurePreserving (Prod.map id (Prod.fst : X × Y → X))
      (μ.prod (μ.prod ν)) (μ.prod μ) :=
    (MeasurePreserving.id μ).quasiMeasurePreserving.prodMap Measure.quasiMeasurePreserving_fst
  have hW : AEStronglyMeasurable W (μ.prod (μ.prod ν)) :=
    (hG.comp_quasiMeasurePreserving hpr).mul hR.aestronglyMeasurable.comp_snd
  have hMp := innerSwap_preserving μ ν
  have hW' : AEStronglyMeasurable W' ((μ.prod ν).prod μ) :=
    hW.comp_measurePreserving hMp
  let L : X × Y → ℝ≥0∞ := fun p => ∫⁻ w, ‖W' (p, w)‖ₑ ∂μ
  have hL : AEMeasurable L (μ.prod ν) := hW'.eNorm.lintegral_prod_right'
  have hRs : ∀ᵐ y ∂ν, AEMeasurable (fun w => ‖R (w, y)‖ₑ) μ :=
    (MemLp.ae_memLp_prod_right (f := fun z : Y × X => R (z.2, z.1))
      (hR.comp_measurePreserving (Measure.measurePreserving_swap (μ := ν) (ν := μ)))).mono
      fun y hy => hy.aestronglyMeasurable.eNorm
  have hL2 : (∫⁻ p, L p ^ 2 ∂μ.prod ν) ≤ A * A * ∫⁻ p, ‖R p‖ₑ ^ 2 ∂μ.prod ν := by
    rw [lintegral_prod_symm _ (hL.pow_const 2),
      lintegral_prod_symm _ (hR.aestronglyMeasurable.eNorm.pow_const 2)]
    refine (lintegral_mono_ae (g := fun y => A * A * ∫⁻ w, ‖R (w, y)‖ₑ ^ 2 ∂μ) (hRs.mono fun y hy => ?_)).trans_eq ?_
    · simpa only [L, W', eNorm_mul] using hOp (fun w => ‖R (w, y)‖ₑ) hy
    · exact lintegral_const_mul' _ _ (ENNReal.mul_ne_top hA hA)
  have hR2 : (∫⁻ p, ‖R p‖ₑ ^ 2 ∂μ.prod ν) ≠ ⊤ := by
    rw [e3_lint_sq hR.aestronglyMeasurable]
    exact ENNReal.pow_ne_top hR.eLpNorm_ne_top
  have hL2fin := ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hA hA) hR2) hL2
  have hI : Integrable W' ((μ.prod ν).prod μ) := by
    refine ⟨hW', hasFiniteIntegral_iff_eNorm.2 (lt_top_iff_ne_top.2 ?_)⟩
    rw [lintegral_prod _ hW'.eNorm]
    change (∫⁻ p, L p ∂μ.prod ν) ≠ ⊤
    have hcs := e3_cs hL (aemeasurable_const (b := (1 : ℝ≥0∞)))
    simp only [mul_one, one_pow, lintegral_const, one_mul] at hcs
    exact e3_lint_ne_top_of_sq (ENNReal.mul_ne_top hL2fin (measure_ne_top _ _)) hcs
  refine ⟨?_, (hMp.integrable_comp_emb (innerSwap (X := X) (Y := Y)).measurableEmbedding).1 hI⟩
  apply e3_memLp_iff_lint hW'.integral_prod_right'
  refine ne_top_of_le_ne_top hL2fin (lintegral_mono fun p => ?_)
  gcongr
  exact eNorm_integral_le_lintegral_eNorm _

end Abstract

variable {n : ℕ}

def repKernel (S : Setting n) (R₁ : P n → ℂ) (p : P n) : ℂ :=
  ∫ w, S.G (p.1, w) * R₁ (w, p.2)

theorem rep_kernel_data (hn : 2 ≤ n) (S : Setting n) {θ₀ : ℝ → ℝ} {m : ℕ} {s Cc : ℝ}
    {H R₁ R₂ : P n → ℂ} (hE : S.Errors θ₀ m s Cc H R₁ R₂)
    (hsmall : ∀ y ∈ S.C.Y, 3 * S.C.r m s y < S.C.R)
    {D Q : Set (E n)} (hD : IsCompact D) (hDΩ : D ⊆ S.C.Ω) (hQ : IsCompact Q)
    (hQY : Q ⊆ interior S.C.Y) :
    ∃ K : Set (E n), IsCompact K ∧ K ⊆ S.C.Ω ∧ D ⊆ K ∧ Q ⊆ K ∧
      (∀ y ∈ Q, ∀ w ∉ K, R₁ (w, y) = 0) ∧
      MemLp R₁ 2 ((volume.restrict K).prod (volume.restrict Q)) ∧
      MemLp (repKernel S R₁) 2 ((volume.restrict K).prod (volume.restrict Q)) ∧
      Integrable (fun z : E n × (E n × E n) => S.G (z.1, z.2.1) * R₁ z.2)
        ((volume.restrict K).prod ((volume.restrict K).prod (volume.restrict Q))) := by
  obtain ⟨W, hW, hWΩ, hfar⟩ := E12.e12_far S.C
  let K := D ∪ Q ∪ W
  have hK : IsCompact K := (hD.union hQ).union hW
  have hKΩ : K ⊆ S.C.Ω :=
    union_subset (union_subset hDΩ (hQY.trans (interior_subset.trans S.C.Y_sub_Ω))) hWΩ
  have hDK : D ⊆ K := subset_union_left.trans subset_union_left
  have hQK : Q ⊆ K := subset_union_right.trans subset_union_left
  let Z := filledBand S.C m s Q
  have hZ : IsCompact Z := filledBand_compact S.C hsmall hQ (hQY.trans interior_subset)
  have hZT : Z ⊆ S.C.innerTube := filledBand_subset S.C hsmall hQY
  have hrZ (y : E n) (hy : y ∈ Q) (w : E n) (h : R₁ (w, y) ≠ 0) : (w, y) ∈ Z :=
    ⟨hy, (hE.1 (w, y) h).2.2.2⟩
  have hr0 (y : E n) (hy : y ∈ Q) (w : E n) (hw : w ∉ K) : R₁ (w, y) = 0 := by
    by_contra h
    have ht := hZT (hrZ y hy w h)
    exact hw (Or.inr (hfar y (interior_subset ht.1) w
      (ht.2.trans ((ENNReal.ofReal_lt_ofReal_iff (by linarith [S.C.R_pos])).2
        (by linarith [S.C.R_pos])))))
  have hr : MemLp R₁ 2 ((volume.restrict K).prod (volume.restrict Q)) := by
    rw [← Cross.volume_restrict_rect]
    exact e3_memLp_of_support hZ.measurableSet (hE.2.2.1 Z hZT hZ)
      (fun p hp h => hrZ p.2 hp.2 p.1 h) (hK.prod hQ).measurableSet
  obtain ⟨A, hA, hG, -, hOp, -⟩ := e3_green_pack hn S.adm₁ S.green hK hKΩ
  have hGm : AEStronglyMeasurable S.G ((volume.restrict K).prod (volume.restrict K)) := by
    rw [← Cross.volume_restrict_rect]
    exact hG.mono_measure (Measure.restrict_mono (prod_mono hKΩ hKΩ) le_rfl)
  let : IsFiniteMeasure ((volume : Measure (E n)).restrict K) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  let : IsFiniteMeasure ((volume : Measure (E n)).restrict Q) :=
    isFiniteMeasure_restrict.2 hQ.measure_lt_top.ne
  obtain ⟨hL, hI⟩ := compose_kernel_bounds _ _ hGm hr hA hOp
  have hLc : MemLp (repKernel S R₁) 2 ((volume.restrict K).prod (volume.restrict Q)) := by
    refine hL.ae_eq ?_
    rw [← Cross.volume_restrict_rect]
    filter_upwards [ae_restrict_mem (hK.prod hQ).measurableSet] with p hp
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun w hw => by simp [hr0 p.2 hp.2 w hw])
  exact ⟨K, hK, hKΩ, hDK, hQK, hr0, hr, hLc, hI⟩

theorem rep_kernel_L2 (hn : 2 ≤ n) (S : Setting n) {θ₀ : ℝ → ℝ} {m : ℕ} {s Cc : ℝ}
    {H R₁ R₂ : P n → ℂ} (hE : S.Errors θ₀ m s Cc H R₁ R₂)
    (hsmall : ∀ y ∈ S.C.Y, 3 * S.C.r m s y < S.C.R) :
    L2LocOn S.C.innerTube (repKernel S R₁) := by
  intro T hT hTc
  let D := Prod.fst '' T
  let Q := Prod.snd '' T
  have hDΩ : D ⊆ S.C.Ω := by
    rintro _ ⟨p, hp, rfl⟩
    exact (E12.e12_innerTube_ΩΩ S.C (hT hp)).1
  have hQY : Q ⊆ interior S.C.Y := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hT hp).1
  obtain ⟨K, -, -, hDK, -, -, -, hKR, -⟩ :=
    rep_kernel_data hn S hE hsmall (hTc.image continuous_fst) hDΩ (hTc.image continuous_snd) hQY
  rw [← Cross.volume_restrict_rect] at hKR
  exact hKR.mono_measure (Measure.restrict_mono (s := T) (s' := K ×ˢ Q) (fun p hp =>
    ⟨hDK ⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩) le_rfl)

#print axioms rep_kernel_L2

end LocalCalderon.Thm21.E2Codex
