module

public import Proof.LocalCalderon.ENodeC8OpScale
public import Proof.LocalCalderon.ENodeC8Src
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import Proof.LocalCalderon.Thm21CrossOps
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.C8
open Set Filter Topology MeasureTheory TopologicalSpace TauCeti
open scoped ContDiff ENNReal
open LocalCalderon.Thm21 Src
variable {n : ℕ}

/-- The same dilation is applied to each argument. -/
def pairAffine (a : E n) (r : ℝ) (p : P n) : P n :=
  (GB.affine a r p.1, GB.affine a r p.2)

theorem pairAffine_smooth (a : E n) (r : ℝ) : ContDiff ℝ ∞ (pairAffine a r) :=
  ((GB.affine_contDiff a r).comp contDiff_fst).prodMk
    ((GB.affine_contDiff a r).comp contDiff_snd)

theorem pairAffine_measurableEmbedding (a : E n) {r : ℝ} (hr : r ≠ 0) :
    MeasurableEmbedding (pairAffine a r) :=
  ((Homeomorph.smul (isUnit_iff_ne_zero.mpr hr).unit).trans
    (Homeomorph.addRight (a,a))).measurableEmbedding

theorem pairAffine_map_volume (a : E n) {r : ℝ} (hr : 0 < r) :
    Measure.map (pairAffine a r) volume = ENNReal.ofReal ((r ^ (2 * n))⁻¹) • volume := by
  have hM := (GB.affine_measurableEmbedding a hr.ne').measurable
  change Measure.map (Prod.map (GB.affine a r) (GB.affine a r)) (volume.prod volume) = _
  rw [← Measure.map_prod_map volume volume hM hM, GB.map_volume_affine a hr,
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hr.le _)), two_mul, pow_add, mul_inv]
  rfl

theorem pairAffine_map_restrict (a : E n) {r : ℝ} (hr : 0 < r) (X : Set (P n)) :
    Measure.map (pairAffine a r) (volume.restrict (pairAffine a r ⁻¹' X)) =
      ENNReal.ofReal ((r ^ (2 * n))⁻¹) • volume.restrict X := by
  rw [← (pairAffine_measurableEmbedding a hr.ne').restrict_map,
    pairAffine_map_volume a hr, Measure.restrict_smul]

theorem pairAffine_memLp {F : Type*} [NormedAddCommGroup F] {f : P n → F}
    {a : E n} {r : ℝ} (hr : 0 < r) {D : Set (P n)} {p : ℝ≥0∞}
    (hf : MemLp f p (volume.restrict D)) :
    MemLp (f ∘ pairAffine a r) p (volume.restrict (pairAffine a r ⁻¹' D)) := by
  apply MemLp.comp_of_map _ (pairAffine_measurableEmbedding a hr.ne').measurable.aemeasurable
  rw [pairAffine_map_restrict a hr]
  exact hf.smul_measure (by simp)

theorem pairAffine_l2Loc {f : P n → ℂ} {a : E n} {r : ℝ} (hr : 0 < r) {D : Set (P n)}
    (hf : L2LocOn D f) : L2LocOn (pairAffine a r ⁻¹' D) (f ∘ pairAffine a r) := by
  intro K hKU hK
  have hLp := pairAffine_memLp (a := a) hr
    (hf _ (image_subset_iff.mpr hKU) (hK.image (pairAffine_smooth a r).continuous))
  exact hLp.mono_measure (Measure.restrict_mono (subset_preimage_image _ _) le_rfl)

def inverseCentre (a : E n) (r : ℝ) : E n := -(r⁻¹ • a)

theorem affine_inverse_left (a : E n) {r : ℝ} (hr : r ≠ 0) (z : E n) :
    GB.affine (inverseCentre a r) r⁻¹ (GB.affine a r z) = z := by
  simp [GB.affine, inverseCentre, smul_add, smul_smul, hr]

theorem affine_inverse_right (a : E n) {r : ℝ} (hr : r ≠ 0) (z : E n) :
    GB.affine a r (GB.affine (inverseCentre a r) r⁻¹ z) = z := by
  simp [GB.affine, inverseCentre, smul_add, smul_smul, hr]

theorem pairAffine_inverse_left (a : E n) {r : ℝ} (hr : r ≠ 0) (z : P n) :
    pairAffine (inverseCentre a r) r⁻¹ (pairAffine a r z) = z := by
  ext i <;> simp [pairAffine, affine_inverse_left, hr]

theorem pairAffine_inverse_right (a : E n) {r : ℝ} (hr : r ≠ 0) (z : P n) :
    pairAffine a r (pairAffine (inverseCentre a r) r⁻¹ z) = z := by
  ext i <;> simp [pairAffine, affine_inverse_right, hr]

theorem inverseCentre_inverse (a : E n) {r : ℝ} (hr : r ≠ 0) :
    inverseCentre (inverseCentre a r) r⁻¹ = a := by
  simp [inverseCentre, smul_smul, hr]

theorem opAtScale_inverse (L : Op n) (a : E n) {r : ℝ} (hr : r ≠ 0) :
    opAtScale (opAtScale L a r) (inverseCentre a r) r⁻¹ = L := by
  have hc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  cases L
  unfold opAtScale
  congr <;> funext z
  · simp [affine_inverse_right, hr]
  · funext i
    simp [affine_inverse_right, hr, Pi.smul_apply, smul_eq_mul, Complex.ofReal_inv, Complex.real_smul, hc]
  · simp [affine_inverse_right, hr, Complex.ofReal_inv, hc]


theorem pairAffine_tsupport {a : E n} {r : ℝ} (hr : r ≠ 0) (φ : P n → ℂ) :
    tsupport (φ ∘ pairAffine a r) = pairAffine a r ⁻¹' tsupport φ := by
  let e : P n ≃ₜ P n := (Homeomorph.smul (isUnit_iff_ne_zero.mpr hr).unit).trans
    (Homeomorph.addRight (a,a))
  change closure (e ⁻¹' Function.support φ) = e ⁻¹' closure (Function.support φ)
  exact (e.preimage_closure _).symm

theorem pairAffine_test {a : E n} {r : ℝ} (hr : r ≠ 0) {D : Set (P n)} {φ : P n → ℂ}
    (hφ : TestOn D φ) : TestOn (pairAffine a r ⁻¹' D) (φ ∘ pairAffine a r) := by
  refine ⟨hφ.1.comp (pairAffine_smooth a r), ?_, ?_⟩
  · unfold HasCompactSupport
    rw [pairAffine_tsupport hr]
    have he : pairAffine a r ⁻¹' tsupport φ =
        pairAffine (inverseCentre a r) r⁻¹ '' tsupport φ := by
      ext p
      constructor
      · intro hp
        exact ⟨_, hp, pairAffine_inverse_left a hr p⟩
      · rintro ⟨q,hq,rfl⟩
        simpa [pairAffine_inverse_right a hr] using hq
    rw [he]
    exact hφ.2.1.image (pairAffine_smooth _ _).continuous
  · rw [pairAffine_tsupport hr]
    exact preimage_mono hφ.2.2

set_option maxHeartbeats 700000 in
theorem inX_scale {L : Op n} {U : Opens (E n)} (hL : L.Admissible U)
    (a : E n) (r : ℝ) (p : P n) (hp : GB.affine a r p.1 ∈ U)
    {φ : P n → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    inX (opAtScale L a r).appT (φ ∘ pairAffine a r) p =
      (r : ℂ) ^ 2 * inX L.appT φ (pairAffine a r p) := by
  let f : E n → ℂ := fun x => φ (x, GB.affine a r p.2)
  have hf : ContDiff ℝ ∞ f := hφ.comp (contDiff_id.prodMk contDiff_const)
  have hN := U.isOpen.mem_nhds hp
  change (opAtScale L a r).appT (f ∘ GB.affine a r) p.1 =
    (r : ℂ) ^ 2 * L.appT f (GB.affine a r p.1)
  exact opAtScale_appT (a := a) (r := r) (z := p.1) (f := f)
    (fun i j => ((hL.1 i j).contDiffAt hN).of_le (by simp))
    (fun i => ((hL.2.1 i).contDiffAt hN).differentiableAt (by simp))
    (hf.contDiffAt.of_le (by simp))

set_option maxHeartbeats 700000 in
theorem inY_scale {L : Op n} (a : E n) (r : ℝ) (p : P n)
    {φ : P n → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    inY (opAtScale L a r).app (φ ∘ pairAffine a r) p =
      (r : ℂ) ^ 2 * inY L.app φ (pairAffine a r p) := by
  let f : E n → ℂ := fun y => φ (GB.affine a r p.1, y)
  have hf : ContDiff ℝ ∞ f := hφ.comp (contDiff_const.prodMk contDiff_id)
  change (opAtScale L a r).app (f ∘ GB.affine a r) p.2 =
    (r : ℂ) ^ 2 * L.app f (GB.affine a r p.2)
  exact opAtScale_app (a := a) (r := r) (z := p.2) (f := f) (hf.contDiffAt.of_le (by simp))

set_option maxHeartbeats 700000 in
/-- Transport a source-bearing distributional solution under a common affine dilation. -/
theorem weakSrc_scale {L₁ L₂ : Op n} {U : Opens (E n)} (h₁ : L₁.Admissible U)
    {D : Set (P n)} (hD : D ⊆ (U : Set (E n)) ×ˢ (U : Set (E n))) (hDo : IsOpen D)
    {F src : P n → ℂ} (hF : WeakSrc L₁ L₂ src D F) (a : E n) {r : ℝ} (hr : 0 < r) :
    WeakSrc (opAtScale L₁ a r) (opAtScale L₂ a r)
      (fun z => (r : ℂ) ^ 2 * src (pairAffine a r z)) (pairAffine a r ⁻¹' D)
      (F ∘ pairAffine a r) := by
  let A := pairAffine a r
  let B := pairAffine (inverseCentre a r) r⁻¹
  let m := ENNReal.ofReal ((r ^ (2 * n))⁻¹)
  have hAB (z : P n) : A (B z) = z := pairAffine_inverse_right a hr.ne' z
  have hBA (z : P n) : B (A z) = z := pairAffine_inverse_left a hr.ne' z
  refine ⟨pairAffine_l2Loc hr hF.1, fun φ hφ => ?_⟩
  let ψ := φ ∘ B
  have hψ : TestOn D ψ := by
    have ht := pairAffine_test (a := inverseCentre a r) (inv_ne_zero hr.ne') hφ
    have he : B ⁻¹' (A ⁻¹' D) = D := by
      ext z
      change A (B z) ∈ D ↔ z ∈ D
      rw [hAB]
    exact he ▸ ht
  have hψA : ψ ∘ A = φ := funext fun z => congrArg φ (hBA z)
  have hmap : Measure.map A (volume.restrict (A ⁻¹' D)) = m • volume.restrict D :=
    pairAffine_map_restrict a hr D
  have hcv (f : P n → ℂ) : (∫ p in A ⁻¹' D, f (A p)) = m.toReal • ∫ p in D, f p := by
    rw [← (pairAffine_measurableEmbedding a hr.ne').integral_map, hmap, integral_smul_measure]
  have ⟨heq₁, heq₂⟩ := hF.2 ψ hψ
  have origX : (∫ p in D, F p * inX L₁.appT ψ p) = ∫ p, F p * inX L₁.appT ψ p :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => mul_eq_zero_of_right _
      (Cross.appT_local L₁ (Cross.ev_slice_x (fun hs => hp (hψ.2.2 hs))))
  have origY : (∫ p in D, F p * inY L₂.app ψ p) = ∫ p, F p * inY L₂.app ψ p :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => mul_eq_zero_of_right _
      (Cross.app_local L₂ (Cross.ev_slice_y (fun hs => hp (hψ.2.2 hs))))
  have origSrc : (∫ p in D, src p * ψ p) = ∫ p, src p * ψ p :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => mul_eq_zero_of_right _
      (image_eq_zero_of_notMem_tsupport (fun hs => hp (hψ.2.2 hs)))
  have scaleX : (∫ p, (F ∘ A) p * inX (opAtScale L₁ a r).appT φ p) =
      (r : ℂ) ^ 2 * (m.toReal • ∫ p in D, F p * inX L₁.appT ψ p) := by
    have hglobal : (∫ p in A ⁻¹' D, (F ∘ A) p * inX (opAtScale L₁ a r).appT φ p) =
        ∫ p, (F ∘ A) p * inX (opAtScale L₁ a r).appT φ p :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => mul_eq_zero_of_right _
        (Cross.appT_local (opAtScale L₁ a r) (Cross.ev_slice_x (fun hs => hp (hφ.2.2 hs)))))
    rw [← hglobal]
    calc
      _ = ∫ p in A ⁻¹' D, (r : ℂ) ^ 2 * (F (A p) * inX L₁.appT ψ (A p)) := by
        apply setIntegral_congr_fun (hDo.preimage (pairAffine_smooth a r).continuous).measurableSet
        intro p hp
        have ht := inX_scale h₁ a r p (hD hp).1 hψ.1
        rw [show ψ ∘ pairAffine a r = φ from hψA] at ht
        change F (A p) * inX (opAtScale L₁ a r).appT φ p =
          (r : ℂ) ^ 2 * (F (A p) * inX L₁.appT ψ (A p))
        convert congrArg (fun z : ℂ => F (A p) * z) ht using 1
        ring
      _ = _ := by rw [integral_const_mul, hcv (fun p => F p * inX L₁.appT ψ p)]
  have scaleY : (∫ p, (F ∘ A) p * inY (opAtScale L₂ a r).app φ p) =
      (r : ℂ) ^ 2 * (m.toReal • ∫ p in D, F p * inY L₂.app ψ p) := by
    have hglobal : (∫ p in A ⁻¹' D, (F ∘ A) p * inY (opAtScale L₂ a r).app φ p) =
        ∫ p, (F ∘ A) p * inY (opAtScale L₂ a r).app φ p :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => mul_eq_zero_of_right _
        (Cross.app_local (opAtScale L₂ a r) (Cross.ev_slice_y (fun hs => hp (hφ.2.2 hs)))))
    rw [← hglobal]
    have ht (p : P n) := inY_scale (L := L₂) a r p hψ.1
    simp_rw [show ψ ∘ pairAffine a r = φ from hψA] at ht
    simp_rw [ht, Function.comp_apply, show ∀ x y : ℂ, x * ((r : ℂ) ^ 2 * y) =
      (r : ℂ) ^ 2 * (x * y) from fun x y => by ring]
    rw [integral_const_mul, hcv (fun p => F p * inY L₂.app ψ p)]
  have scaleSrc : (∫ p, ((r : ℂ) ^ 2 * src (A p)) * φ p) =
      (r : ℂ) ^ 2 * (m.toReal • ∫ p in D, src p * ψ p) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := A ⁻¹' D) (fun p hp => mul_eq_zero_of_right _
        (image_eq_zero_of_notMem_tsupport (fun hs => hp (hφ.2.2 hs))))]
    nth_rw 1 [← hψA]
    simp only [Function.comp_apply, mul_assoc]
    rw [integral_const_mul, hcv (fun p => src p * ψ p)]
  exact ⟨by rw [scaleX, origX, heq₁, smul_zero, mul_zero],
    by rw [scaleY, scaleSrc, origY, origSrc, heq₂]⟩


theorem weakSrc_scale_iff {L₁ L₂ : Op n} {U : Opens (E n)} (h₁ : L₁.Admissible U)
    {D : Set (P n)} (hD : D ⊆ (U : Set (E n)) ×ˢ (U : Set (E n))) (hDo : IsOpen D)
    {F src : P n → ℂ} (a : E n) {r : ℝ} (hr : 0 < r) :
    WeakSrc (opAtScale L₁ a r) (opAtScale L₂ a r)
      (fun z => (r : ℂ) ^ 2 * src (pairAffine a r z)) (pairAffine a r ⁻¹' D)
      (F ∘ pairAffine a r) ↔ WeakSrc L₁ L₂ src D F := by
  refine ⟨fun h => ?_, fun h => weakSrc_scale h₁ hD hDo h a hr⟩
  let U' : Opens (E n) := ⟨GB.affine a r ⁻¹' U, U.isOpen.preimage (GB.affine_contDiff a r).continuous⟩
  have h₁' : (opAtScale L₁ a r).Admissible U' := admissible_opAtScale h₁ a hr
  have hD' : pairAffine a r ⁻¹' D ⊆ (U' : Set (E n)) ×ˢ (U' : Set (E n)) :=
    fun p hp => hD hp
  have hD'o := hDo.preimage (pairAffine_smooth a r).continuous
  have h' := weakSrc_scale h₁' hD' hD'o h (inverseCentre a r) (inv_pos.mpr hr)
  rw [opAtScale_inverse L₁ a hr.ne', opAtScale_inverse L₂ a hr.ne'] at h'
  have hset : pairAffine (inverseCentre a r) r⁻¹ ⁻¹' (pairAffine a r ⁻¹' D) = D := by
    ext z
    change pairAffine a r (pairAffine (inverseCentre a r) r⁻¹ z) ∈ D ↔ z ∈ D
    rw [pairAffine_inverse_right a hr.ne']
  have hfun : (F ∘ pairAffine a r) ∘ pairAffine (inverseCentre a r) r⁻¹ = F := by
    funext z
    simp [Function.comp_def, pairAffine_inverse_right a hr.ne']
  have hsrc : (fun z => ((r⁻¹ : ℝ) : ℂ) ^ 2 *
      ((r : ℂ) ^ 2 * src (pairAffine a r (pairAffine (inverseCentre a r) r⁻¹ z)))) = src := by
    have hc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    funext z
    rw [pairAffine_inverse_right a hr.ne', Complex.ofReal_inv, ← mul_assoc, ← mul_pow,
      inv_mul_cancel₀ hc, one_pow, one_mul]
  rwa [hset, hfun, hsrc] at h'

end LocalCalderon.Thm21.Geom.C8
