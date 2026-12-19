module

public import Proof.LocalCalderon.ENodeC8CrossRunScale
import Proof.LocalCalderon.GreenBdAffine
import Mathlib

@[expose] public section
noncomputable section

namespace LocalCalderon.Thm21.Geom
open Set TopologicalSpace MeasureTheory Filter
open scoped ContDiff ENNReal
open C8

variable {n : ℕ}

private theorem affine_norm_two {a : E n} {r : ℝ} (hr : 0 < r) (Q : Set (E n))
    (u : E n → ℂ) :
    eLpNorm (u ∘ GB.affine a r) 2 (volume.restrict (GB.affine a r ⁻¹' Q)) =
      ENNReal.ofReal ((r ^ n)⁻¹) ^ (1 / 2 : ℝ) * eLpNorm u 2 (volume.restrict Q) := by
  rw [← (GB.affine_measurableEmbedding a hr.ne').eLpNorm_map_measure, GB.map_restrict_affine a hr,
    eLpNorm_smul_measure_of_ne_zero_of_ne_top (by norm_num) (by norm_num)]
  norm_num [smul_eq_mul]

private theorem affine_test_support {a : E n} {r : ℝ} (hr : r ≠ 0) (u : E n → ℂ) :
    tsupport (u ∘ GB.affine a r) = GB.affine a r ⁻¹' tsupport u := by
  let e : E n ≃ₜ E n :=
    (Homeomorph.smul (isUnit_iff_ne_zero.mpr hr).unit).trans (Homeomorph.addRight a)
  change closure (e ⁻¹' Function.support u) = e ⁻¹' closure (Function.support u)
  exact (e.preimage_closure _).symm

private theorem affine_test_compact {a : E n} {r : ℝ} (hr : r ≠ 0)
    {u : E n → ℂ} (hu : HasCompactSupport u) : HasCompactSupport (u ∘ GB.affine a r) := by
  let e : E n ≃ₜ E n :=
    (Homeomorph.smul (isUnit_iff_ne_zero.mpr hr).unit).trans (Homeomorph.addRight a)
  exact hu.comp_homeomorph e

/-- Affine transport of the two-sided Green inverse, with the Jacobian and
operator scaling both included in the kernel normalization. -/
theorem greenKernel_atScale {U : Opens (E n)} {L : Op n} (hL : L.Admissible U)
    {G : P n → ℂ} (hG : GreenKernel L U G) (a : E n) {r : ℝ} (hr : 0 < r) :
    GreenKernel (opAtScale L a r)
      ⟨GB.affine a r ⁻¹' (U : Set (E n)), U.isOpen.preimage (GB.affine_contDiff a r).continuous⟩
      (fun p => ((r ^ n * (r ^ 2)⁻¹ : ℝ) : ℂ) * G (pairAffine a r p)) := by
  let A := GB.affine a r
  let B := GB.affine (inverseCentre a r) r⁻¹
  let V : Opens (E n) := ⟨A ⁻¹' (U : Set (E n)), U.isOpen.preimage (GB.affine_contDiff a r).continuous⟩
  let N := opAtScale L a r
  let c : ℂ := ((r ^ n * (r ^ 2)⁻¹ : ℝ) : ℂ)
  let d : ℂ := (r : ℂ)⁻¹ ^ 2
  let Gd := fun p => c * G (pairAffine a r p)
  change GreenKernel N V Gd
  have hAB : ∀ x, A (B x) = x := affine_inverse_right a hr.ne'
  have hBA : ∀ x, B (A x) = x := affine_inverse_left a hr.ne'
  have hAinj := (GB.affine_measurableEmbedding a hr.ne').injective
  have hBmap : MapsTo B U V := fun x hx => by
    change A (B x) ∈ U
    rwa [hAB]
  have hVeq : B ⁻¹' (V : Set (E n)) = U := by
    ext x
    change A (B x) ∈ U ↔ x ∈ U
    rw [hAB]
  have cv {Q : Set (E n)} (g : E n → ℂ) :
      (∫ x in A ⁻¹' Q, g (A x)) = ((r ^ n)⁻¹ : ℝ) • ∫ x in Q, g x := by
    rw [← (GB.affine_measurableEmbedding a hr.ne').integral_map,
      GB.map_restrict_affine a hr, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]
  have hdc : ((r ^ n)⁻¹ : ℝ) • c = d := by
    simp only [c, d, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_pow]
    field_simp
  have hd_r : d * (r : ℂ)^2 = 1 := by
    dsimp [d]
    field_simp
  have kernel (f : E n → ℂ) (x : E n) :
      kernelOp V Gd f x = d * kernelOp U G (f ∘ B) (A x) := by
    change (∫ y in A ⁻¹' (U : Set (E n)), (c * G (A x, A y)) * f y) = _
    simp only [mul_assoc, integral_const_mul]
    have h := cv (Q := (U : Set (E n))) (fun y => G (A x,y) * f (B y))
    simp only [hBA] at h
    rw [h]
    change c * (((r ^ n)⁻¹ : ℝ) • _) = _
    rw [Complex.real_smul, ← mul_assoc, mul_comm c, ← Complex.real_smul, hdc]
    rfl
  have c_mem : ENNReal.ofReal ((r ^ n)⁻¹) ≠ ⊤ := ENNReal.ofReal_ne_top
  have Bmem {f : E n → ℂ} (hf : MemLp f 2 volume) : MemLp (f ∘ B) 2 volume := by
    have h := GB.affine_memLp_pullback (x := inverseCentre a r) (inv_pos.mpr hr)
      (S := (univ : Set (E n))) (by simpa using hf)
    simpa only [preimage_univ, Measure.restrict_univ] using h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Q hQ hQc
    let Q' := A '' Q
    have hQ' : Q' ⊆ U := image_subset_iff.mpr hQ
    have hQ'c : IsCompact Q' := hQc.image (GB.affine_contDiff a r).continuous
    obtain ⟨C, hC⟩ := hG.bounded Q' hQ' hQ'c
    let D : ENNReal := ‖d‖ₑ * ENNReal.ofReal ((r ^ n)⁻¹) ^ (1 / 2 : ℝ) *
      ENNReal.ofReal C * ENNReal.ofReal (((r⁻¹) ^ n)⁻¹) ^ (1 / 2 : ℝ)
    have hD : D ≠ ⊤ := by
      apply ne_of_lt
      dsimp [D]
      repeat' apply ENNReal.mul_lt_top
      all_goals first | exact ENNReal.ofReal_lt_top | exact eNorm_lt_top |
        exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
    refine ⟨D.toReal, fun f hf hfs => ?_⟩
    have hf' : ∀ x ∉ Q', (f ∘ B) x = 0 := fun x hx =>
      hfs (B x) (fun h => hx ⟨B x, h, hAB x⟩)
    obtain ⟨hi, hb⟩ := hC (f ∘ B) (Bmem hf) hf'
    have hpre : A ⁻¹' Q' = Q := hAinj.preimage_image Q
    constructor
    · have hi' := GB.affine_ae_pullback (x := a) hr hi
      rw [hpre] at hi'
      filter_upwards [hi'] with x hx
      have hcomp := (GB.affine_measurableEmbedding a hr.ne').integrable_map_iff.mp
        (show Integrable (fun y => G (A x,y) * f (B y)) (Measure.map A (volume.restrict V)) by
          change Integrable _ (Measure.map (GB.affine a r)
            (volume.restrict (GB.affine a r ⁻¹' (U : Set (E n)))))
          rw [GB.map_restrict_affine a hr]
          exact hx.smul_measure c_mem)
      have hh : ∀ y, B (GB.affine a r y) = y := hBA
      simpa only [Gd, pairAffine, ← mul_assoc, Function.comp_apply, hh] using hcomp.const_mul c
    · have h₁ := affine_norm_two (a := a) hr Q' (kernelOp U G (f ∘ B))
      rw [show GB.affine a r ⁻¹' Q' = Q from hpre] at h₁
      have h₂ := affine_norm_two (a := inverseCentre a r) (inv_pos.mpr hr) (univ : Set (E n)) f
      simp only [preimage_univ, Measure.restrict_univ] at h₂
      rw [show kernelOp V Gd f = d • ((kernelOp U G (f ∘ B)) ∘ A) from funext (kernel f),
        eLpNorm_const_smul, h₁, ENNReal.ofReal_toReal hD]
      calc
        _ ≤ ‖d‖ₑ * (ENNReal.ofReal ((r ^ n)⁻¹) ^ (1 / 2 : ℝ) *
            (ENNReal.ofReal C * eLpNorm (f ∘ B) 2 volume)) := by gcongr
        _ = _ := by rw [show eLpNorm (f ∘ B) 2 volume = _ from h₂]; simp only [D, mul_assoc]
  · intro f hf hfc hfs φ hφ hφc hφs
    let ψ := φ ∘ B
    have hψ : ContDiff ℝ ∞ ψ := hφ.comp (GB.affine_contDiff _ _)
    have hψc : HasCompactSupport ψ := affine_test_compact (inv_ne_zero hr.ne') hφc
    have hψs : tsupport ψ ⊆ U := by
      rw [show tsupport ψ = B ⁻¹' tsupport φ from affine_test_support (inv_ne_zero hr.ne') φ, ← hVeq]
      exact preimage_mono hφs
    have hfs' : tsupport (f ∘ B) ⊆ U := by
      rw [show tsupport (f ∘ B) = B ⁻¹' tsupport f from affine_test_support (inv_ne_zero hr.ne') f, ← hVeq]
      exact preimage_mono hfs
    have hright := hG.right_inv (f ∘ B) (Bmem hf) (affine_test_compact (inv_ne_zero hr.ne') hfc)
      hfs' ψ hψ hψc hψs
    have htest : ψ ∘ A = φ := funext fun x => congrArg φ (hBA x)
    have ht (x : E n) (hx : x ∈ V) :
        N.appT φ x = (r : ℂ)^2 * L.appT ψ (A x) := by
      rw [← htest]
      have hx' : A x ∈ U := hx
      exact opAtScale_appT
        (fun i j => ((hL.1 i j).contDiffAt (U.isOpen.mem_nhds hx')).of_le (by simp))
        (fun i => ((hL.2.1 i).contDiffAt (U.isOpen.mem_nhds hx')).differentiableAt (by simp))
        ((hψ.contDiffAt).of_le (by simp))
    have hz {P : Op n} {u : E n → ℂ} {W : Set (E n)} (hus : tsupport u ⊆ W)
        (x : E n) (hx : x ∉ W) : P.appT u x = 0 :=
      Cross.appT_local P (notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hus h)))
    have hglob₁ : (∫ x in (V : Set (E n)), kernelOp V Gd f x * N.appT φ x) =
        ∫ x, kernelOp V Gd f x * N.appT φ x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hz (P := N) hφs x hx, mul_zero])
    have hglob₂ : (∫ x in (V : Set (E n)), f x * φ x) = ∫ x, f x * φ x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφs h)), mul_zero])
    rw [← hglob₁, ← hglob₂]
    have hel : ∫ x in (V : Set (E n)), kernelOp V Gd f x * N.appT φ x =
        ∫ x in (V : Set (E n)), kernelOp U G (f ∘ B) (A x) * L.appT ψ (A x) := by
      apply setIntegral_congr_fun V.isOpen.measurableSet
      intro x hx
      dsimp only
      rw [kernel, ht x hx]
      linear_combination (kernelOp U G (f ∘ B) (A x) * L.appT ψ (A x)) * hd_r
    rw [hel]
    change (∫ x in A ⁻¹' (U : Set (E n)), kernelOp U G (f ∘ B) (A x) * L.appT ψ (A x)) =
      ∫ x in A ⁻¹' (U : Set (E n)), f x * φ x
    rw [cv (fun x => kernelOp U G (f ∘ B) x * L.appT ψ x)]
    have heq₁ := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := (U : Set (E n)))
      (fun x hx => show kernelOp U G (f ∘ B) x * L.appT ψ x = 0 by rw [hz hψs x hx, mul_zero])
    have heq₂ := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := (U : Set (E n)))
      (fun x hx => show (f ∘ B) x * ψ x = 0 by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hψs h)), mul_zero])
    rw [heq₁, hright, ← heq₂, ← cv (fun x => (f ∘ B) x * ψ x)]
    simp only [Function.comp_apply, hBA, ψ]
  · intro u Du D2u hu huc hus
    let w := u ∘ B
    let Dw := fun x => r⁻¹ • Du (B x)
    let D2w := fun x => (r⁻¹)^2 • D2u (B x)
    have hw : H2Loc U w Dw D2w := GB.affine_h2 (inv_pos.mpr hr) hBmap hu
    have hws : tsupport w ⊆ U := by
      rw [show tsupport w = B ⁻¹' tsupport u from affine_test_support (inv_ne_zero hr.ne') u, ← hVeq]
      exact preimage_mono hus
    have hinv := hG.left_inv w Dw D2w hw (affine_test_compact (inv_ne_zero hr.ne') huc) hws
    have hp := GB.affine_ae_pullback (x := a) hr hinv
    have hj : (N.jet u Du D2u) ∘ B = fun x => (r : ℂ)^2 * L.jet w Dw D2w x := by
      funext x
      have ha : ∀ y, GB.affine a r (B y) = y := hAB
      have ca : (r : ℂ)^2 * (r : ℂ)⁻¹ ^ 2 = 1 := by
        field_simp
      have cb : (r : ℂ)^2 * (r : ℂ)⁻¹ = (r : ℂ) := by
        field_simp
      simp only [N, Op.jet, opAtScale, Function.comp_apply, ha, Pi.smul_apply,
        smul_eq_mul, Dw, D2w, w, Finset.mul_sum, mul_add, mul_neg, mul_assoc]
      congr 1
      · congr 1
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro k _
        change L.a x i k * D2u (B x) (axis i) (axis k) =
          (r : ℂ)^2 * (L.a x i k * ((r⁻¹)^2 • (D2u (B x) (axis i) (axis k))))
        simp only [Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_inv]
        linear_combination -(L.a x i k * D2u (B x) (axis i) (axis k)) * ca
        apply Finset.sum_congr rfl
        intro i _
        change (r : ℂ) * (L.b x i * Du (B x) (axis i)) =
          (r : ℂ)^2 * (L.b x i * (r⁻¹ • (Du (B x) (axis i))))
        simp only [Complex.real_smul, Complex.ofReal_inv]
        linear_combination -(L.b x i * Du (B x) (axis i)) * cb
    change kernelOp V Gd (N.jet u Du D2u) =ᵐ[volume.restrict V] u
    filter_upwards [hp] with x hx
    rw [kernel, hj]
    change d * (∫ y in (U : Set (E n)), G (A x,y) * ((r : ℂ)^2 * L.jet w Dw D2w y)) = u x
    simp_rw [mul_left_comm (G _)]
    rw [integral_const_mul, ← mul_assoc, hd_r, one_mul]
    exact hx.trans (congrArg u (hBA x))
  · have he : pairAffine a r ⁻¹' (((U : Set (E n)) ×ˢ U) ∩ offDiag) =
        (((V : Set (E n)) ×ˢ V) ∩ offDiag) := pairAffine_preimage_UU a hr.ne' (U := U)
    intro Q hQ hQc
    have h := pairAffine_l2Loc (a := a) hr hG.offDiag_l2 Q (he.symm ▸ hQ) hQc
    exact h.const_mul c

end LocalCalderon.Thm21.Geom
