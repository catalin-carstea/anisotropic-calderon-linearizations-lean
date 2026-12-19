module

public import Proof.LocalCalderon.ENodeC8Cross
public import Proof.LocalCalderon.ENodeC8WeakScale
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.C8
open Set Filter Topology MeasureTheory TopologicalSpace Function
open scoped ENNReal
open LocalCalderon LocalCalderon.Thm21 Src
variable {n : ℕ}

theorem pairAffine_ae_iff {a : E n} {r : ℝ} (hr : 0 < r) {D : Set (P n)} {P : P n → Prop} :
    (∀ᵐ p ∂volume.restrict (pairAffine a r ⁻¹' D), P (pairAffine a r p)) ↔
      ∀ᵐ p ∂volume.restrict D, P p := by
  rw [← (pairAffine_measurableEmbedding a hr.ne').ae_map_iff, pairAffine_map_restrict a hr]
  have hpos : ENNReal.ofReal ((r ^ (2*n))⁻¹) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr (pow_pos hr _))
  exact ⟨fun h => (Measure.absolutelyContinuous_smul hpos).ae_le h,
    fun h => Measure.smul_absolutelyContinuous.ae_le h⟩

theorem pairAffine_injective (a : E n) {r : ℝ} (hr : r ≠ 0) : Injective (pairAffine a r) :=
  (pairAffine_measurableEmbedding a hr).injective

theorem pairAffine_image_open (a : E n) {r : ℝ} (hr : r ≠ 0) :
    IsOpenMap (pairAffine a r) :=
  ((Homeomorph.smul (isUnit_iff_ne_zero.mpr hr).unit).trans (Homeomorph.addRight (a,a))).isOpenMap

theorem pairAffine_preimage_UU {U : Opens (E n)} (a : E n) {r : ℝ} (hr : r ≠ 0) :
    pairAffine a r ⁻¹' UU U =
      UU (⟨GB.affine a r ⁻¹' U, U.isOpen.preimage (GB.affine_contDiff a r).continuous⟩ : Opens (E n)) := by
  ext p
  change ((GB.affine a r p.1 ∈ U ∧ GB.affine a r p.2 ∈ U) ∧
    GB.affine a r p.1 ≠ GB.affine a r p.2) ↔
      (GB.affine a r p.1 ∈ U ∧ GB.affine a r p.2 ∈ U) ∧ p.1 ≠ p.2
  rw [(GB.affine_measurableEmbedding a hr).injective.ne_iff]

theorem CrossPlan.run_rescaled (X : CrossPlan n) {L₁ L₂ : Op n} {U : Opens (E n)}
    {src : P n → ℂ} (h₁ : L₁.Admissible U) (h₂ : L₂.Admissible U)
    (a : E n) {r : ℝ} (hr : 0 < r)
    (hΩ : pairAffine a r '' (X.Ω₁ ×ˢ X.Ω₂) ⊆ UU U)
    (hΩ₁ : GB.affine a r '' X.Ω₁ ⊆ U) (hΩ₂ : GB.affine a r '' X.Ω₂ ⊆ U)
    {σ₁ σ₂ : ℝ} (hσ₁ : σ₁ ∈ Ioo (0 : ℝ) 1) (hσ₂ : σ₂ ∈ Ioo (0 : ℝ) 1)
    (hσ : 1 < σ₁ + σ₂)
    (hI₁ : Interp (opAtScale L₁ a r).appT X.Ω₁ X.S₁ X.O₁ σ₁)
    (hI₂ : Interp (opAtScale L₂ a r).app X.Ω₂ X.S₂ X.O₂ σ₂)
    {P₀ F : P n → ℂ}
    (hP : WeakSrc L₁ L₂ src (pairAffine a r '' (X.Ω₁ ×ˢ X.Ω₂)) P₀)
    (hPLp : MemLp P₀ 2 (volume.restrict (pairAffine a r '' (X.Ω₁ ×ˢ X.Ω₂))))
    {C : Set (P n)} (hC : IsCompact C) (hinput : X.input ⊆ C)
    {D : Set (P n)} (hDo : IsOpen D) (hDU : D ⊆ UU U)
    (hCD : pairAffine a r '' C ⊆ D) (hF : WeakSrc L₁ L₂ src D F) :
    ∃ F' : P n → ℂ, WeakSrc L₁ L₂ src (pairAffine a r '' X.output) F' ∧
      F' =ᵐ[volume.restrict (pairAffine a r '' (X.output ∩ X.input))] F := by
  let A := pairAffine a r
  let B := pairAffine (inverseCentre a r) r⁻¹
  let U' : Opens (E n) := ⟨GB.affine a r ⁻¹' U, U.isOpen.preimage (GB.affine_contDiff a r).continuous⟩
  have h₁' : (opAtScale L₁ a r).Admissible U' := admissible_opAtScale h₁ a hr
  have h₂' : (opAtScale L₂ a r).Admissible U' := admissible_opAtScale h₂ a hr
  have hsep : X.Ω₁ ×ˢ X.Ω₂ ⊆ UU U' := by
    rw [← pairAffine_preimage_UU a hr.ne']
    exact image_subset_iff.mp hΩ
  let src' : P n → ℂ := fun p => (r : ℂ) ^ 2 * src (A p)
  have hpreΩ : A ⁻¹' (A '' (X.Ω₁ ×ˢ X.Ω₂)) = X.Ω₁ ×ˢ X.Ω₂ :=
    preimage_image_eq _ (pairAffine_injective a hr.ne')
  have hP' : WeakSrc (opAtScale L₁ a r) (opAtScale L₂ a r) src' (X.Ω₁ ×ˢ X.Ω₂) (P₀ ∘ A) := by
    have h := weakSrc_scale h₁ (hΩ.trans (UU_sub U))
      (pairAffine_image_open a hr.ne' _ (X.open₁.prod X.open₂)) hP a hr
    rwa [hpreΩ] at h
  have hpLp : MemLp (P₀ ∘ A) 2 (volume.restrict (X.Ω₁ ×ˢ X.Ω₂)) := by
    have h := pairAffine_memLp (a := a) hr hPLp
    rwa [hpreΩ] at h
  have hF' := weakSrc_scale h₁ (hDU.trans (UU_sub U)) hDo hF a hr
  obtain ⟨Q,hQ,hQeq⟩ := X.run h₁' h₂' (image_subset_iff.mp hΩ₁) (image_subset_iff.mp hΩ₂) hsep
    hσ₁ hσ₂ hσ hI₁ hI₂ hP' hC hinput hpLp (image_subset_iff.mp hCD) hF'
  let F' := Q ∘ B
  have hBA (q : P n) : B (A q) = q := pairAffine_inverse_left a hr.ne' q
  have hApre (S : Set (P n)) : A ⁻¹' (A '' S) = S := preimage_image_eq _ (pairAffine_injective a hr.ne')
  have hF'A : F' ∘ A = Q := funext fun q => congrArg Q (hBA q)
  have hY : A '' X.output ⊆ UU U := (image_mono (prod_mono X.oSub₁ X.oSub₂)).trans hΩ
  have hYo := pairAffine_image_open a hr.ne' _ (X.oOpen₁.prod X.oOpen₂)
  refine ⟨F', (weakSrc_scale_iff h₁ (hY.trans (UU_sub U)) hYo a hr).1 ?_, ?_⟩
  · rw [hApre, hF'A]
    exact hQ
  · apply (pairAffine_ae_iff (a := a) hr).1
    rw [hApre]
    filter_upwards [hQeq] with p hp
    exact congrFun hF'A p |>.trans hp


theorem pairAffine_image_prod (a : E n) (r : ℝ) (A B : Set (E n)) :
    pairAffine a r '' (A ×ˢ B) = ((GB.affine a r '' A) ×ˢ (GB.affine a r '' B)) := by
  ext p
  constructor
  · rintro ⟨q,⟨hq₁,hq₂⟩,rfl⟩
    exact ⟨⟨_,hq₁,rfl⟩,⟨_,hq₂,rfl⟩⟩
  · rintro ⟨⟨x,hx,hxe⟩,⟨y,hy,hye⟩⟩
    exact ⟨(x,y),⟨hx,hy⟩, Prod.ext hxe hye⟩

theorem affine_homeomorph_image_closure (a : E n) {r : ℝ} (hr : r ≠ 0) (S : Set (E n)) :
    closure (GB.affine a r '' S) = GB.affine a r '' closure S := by
  let e : E n ≃ₜ E n :=
    (Homeomorph.smul (isUnit_iff_ne_zero.mpr hr).unit).trans (Homeomorph.addRight a)
  change closure (e '' S) = e '' closure S
  exact (e.image_closure S).symm

/-- Rescaled crossing with a particular solution constructed on the physical
domains, where the coercivity radius and source compatibility are stated. -/
theorem CrossPlan.run_physical (i₀ : Fin n) {L₁ L₂ : Op n}
    {U : Opens (E n)} {src : P n → ℂ} (h₁ : L₁.Admissible U) (h₂ : L₂.Admissible U)
    {K : Set (E n)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hs : L2LocOn (UU U) src)
    (hsA : ∀ φ, TestOn (UU U) φ → ∫ p, src p * inX L₁.appT φ p = 0) :
    ∃ r₀ > 0, ∀ (X : CrossPlan n) (a : E n), a ∈ K → ∀ r > 0,
      GB.affine a r '' closure X.Ω₁ ⊆ K →
      GB.affine a r '' closure X.Ω₂ ⊆ K →
      (∃ R ∈ Ioo 0 r₀, GB.affine a r '' X.Ω₂ ⊆ Metric.ball a R) →
      closure X.Ω₁ ×ˢ closure X.Ω₂ ⊆ offDiag →
      ∀ σ₁ σ₂ : ℝ, σ₁ ∈ Ioo (0 : ℝ) 1 → σ₂ ∈ Ioo (0 : ℝ) 1 → 1 < σ₁ + σ₂ →
      Interp (opAtScale L₁ a r).appT X.Ω₁ X.S₁ X.O₁ σ₁ →
      Interp (opAtScale L₂ a r).app X.Ω₂ X.S₂ X.O₂ σ₂ →
      ∀ (C : Set (P n)), IsCompact C → X.input ⊆ C →
      ∀ D : Set (P n), IsOpen D → D ⊆ UU U → pairAffine a r '' C ⊆ D →
      ∀ F : P n → ℂ, WeakSrc L₁ L₂ src D F →
      ∃ F' : P n → ℂ, WeakSrc L₁ L₂ src (pairAffine a r '' X.output) F' ∧
        F' =ᵐ[volume.restrict (pairAffine a r '' (X.output ∩ X.input))] F := by
  obtain ⟨r₀,hr₀,particular⟩ := particular_subball i₀ h₁ h₂ hK hKU hs hsA
  refine ⟨r₀,hr₀,?_⟩
  intro X a ha r hr hΩ₁ hΩ₂ hR hsep σ₁ σ₂ hσ₁ hσ₂ hσ hI₁ hI₂ C hC hinput D hDo hDU hCD F hF
  obtain ⟨R,hR,hball⟩ := hR
  let A := GB.affine a r '' X.Ω₁
  let B := GB.affine a r '' X.Ω₂
  have hA : IsOpen A := ((Homeomorph.smul (isUnit_iff_ne_zero.mpr hr.ne').unit).trans
    (Homeomorph.addRight a)).isOpenMap _ X.open₁
  have hB : IsOpen B := ((Homeomorph.smul (isUnit_iff_ne_zero.mpr hr.ne').unit).trans
    (Homeomorph.addRight a)).isOpenMap _ X.open₂
  have hAK : closure A ⊆ K := by
    unfold A
    rwa [affine_homeomorph_image_closure a hr.ne']
  have hBK : closure B ⊆ K := by
    unfold B
    rwa [affine_homeomorph_image_closure a hr.ne']
  have hAB : closure A ×ˢ closure B ⊆ UU U := by
    intro q hq
    refine ⟨⟨hKU (hAK hq.1), hKU (hBK hq.2)⟩, ?_⟩
    have hq' := hq
    change q ∈ closure (GB.affine a r '' X.Ω₁) ×ˢ closure (GB.affine a r '' X.Ω₂) at hq'
    rw [affine_homeomorph_image_closure a hr.ne', affine_homeomorph_image_closure a hr.ne',
      ← pairAffine_image_prod] at hq'
    obtain ⟨p,hp,hpq⟩ := hq'
    have hpNe : p.1 ≠ p.2 := hsep hp
    have ht := (GB.affine_measurableEmbedding a hr.ne').injective.ne hpNe
    rwa [← hpq]
  obtain ⟨P₀,hPLp,hP⟩ := particular a ha R hR A B hA hB hAK hball hAB
  have hAB' : A ×ˢ B ⊆ UU U := (Set.prod_mono subset_closure subset_closure).trans hAB
  have hΩ : pairAffine a r '' (X.Ω₁ ×ˢ X.Ω₂) ⊆ UU U := by rwa [pairAffine_image_prod]
  rw [← pairAffine_image_prod a r X.Ω₁ X.Ω₂] at hP hPLp
  exact X.run_rescaled h₁ h₂ a hr hΩ
    ((subset_closure.trans hAK).trans hKU) ((subset_closure.trans hBK).trans hKU)
    hσ₁ hσ₂ hσ hI₁ hI₂ hP hPLp hC hinput hDo hDU hCD hF

end LocalCalderon.Thm21.Geom.C8
