module

public import Proof.LocalCalderon.GlobalT12NormalSobolev
public import Proof.LocalCalderon.GlobalT12KornLocal
import TauCeti.Analysis.Sobolev.WeakDeriv.IntegrationByParts
import TauCeti.Analysis.Sobolev.Leibniz
import Proof.LocalCalderon.CollarD1Tools
import Mathlib

/-! # T12: square integrability of the tangential derivatives of the field -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.T12

open Filter MeasureTheory Matrix Set TopologicalSpace
open scoped Topology ContDiff
open LocalCalderon.Thm21.Geom.Construct

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
private theorem memLp_of_coordinate_memLp {μ : Measure (E n)} {v : E n → E n}
    (h : ∀ i, MemLp (fun x => v x i) 2 μ) : MemLp v 2 μ := by
  have he : v = fun x => ∑ i, v x i • (axis i : E n) := by
    funext x
    ext i
    simp [axis, Pi.single_apply]
  rw [he]
  exact memLp_finsetSum _ fun i _ =>
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (axis i : E n)).comp_memLp' (h i)

/-- The tangential strain in the Lie equation gives the missing derivatives inside the
cutoff. The output is membership of the actual weak derivatives of the original components. -/
theorem memLp_tangentialDerivatives_of_lie
    {Ω A B : Set (E n)} (hΩ : IsOpen Ω) (hA : IsOpen A) (hAΩ : A ⊆ Ω)
    (hSB : Ω ∩ {x | 0 < x 0} ⊆ B) (hB : IsCompact B)
    {G K : E n → Matrix (Fin n) (Fin n) ℝ}
    {V : Fin n → E n → ℝ} {D : Fin n → Fin n → E n → ℝ}
    {χ : E n → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχΩ : tsupport χ ⊆ Ω) (hχA : EqOn χ 1 A)
    (hG : ∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) (hdet : ∀ x ∈ B, (G x).det ≠ 0)
    (hWeak : ∀ i a, TauCeti.HasWeakLineDerivOn volume
      ⟨Ω ∩ {x | 0 < x 0}, hΩ.inter (isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous)⟩
      (V a) (D i a) (axis i))
    (hV : ∀ a, MemLp (V a) 2 (volume.restrict (Ω ∩ {x | 0 < x 0})))
    (hD₀ : ∀ i, MemLp (D i 0) 2 (volume.restrict (Ω ∩ {x | 0 < x 0})))
    (hK : ∀ i j, MemLp (fun x => K x i j) 2 (volume.restrict (Ω ∩ {x | 0 < x 0})))
    (horth : ∀ᵐ x ∂volume.restrict (Ω ∩ {x | 0 < x 0}), ∀ a ≠ 0, G x 0 a = 0)
    (horthD : ∀ᵐ x ∂volume.restrict (Ω ∩ {x | 0 < x 0}), ∀ a ≠ 0, ∀ i,
      partialD i (fun y => G y 0 a) x = 0)
    (hSym : ∀ᵐ x ∂volume.restrict (Ω ∩ {x | 0 < x 0}), ∀ i j, G x i j = G x j i)
    (hLie : ∀ᵐ x ∂volume.restrict (Ω ∩ {x | 0 < x 0}), ∀ i j, K x i j = ∑ a,
      (V a x * partialD a (fun y => G y i j) x + G x a j * D i a x + G x i a * D j a x)) :
    ∀ i ≠ 0, ∀ j, MemLp (D i j) 2 (volume.restrict (A ∩ {x | 0 < x 0})) := by
  let H := {x : E n | 0 < x 0}
  have hH : IsOpen H := isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous
  let S : Opens (E n) := ⟨Ω ∩ H, hΩ.inter hH⟩
  let S' : Opens (E n) := ⟨A ∩ H, hA.inter hH⟩
  have hSS : S' ≤ S := inter_subset_inter_left _ hAΩ
  have hB' : (S' : Set (E n)) ⊆ B := Set.Subset.trans hSS hSB
  let μ := volume.restrict (S : Set (E n))
  let μ' := volume.restrict (S' : Set (E n))
  let cov : E n → E n := fun x => WithLp.toLp 2 (fun j => ∑ a, G x j a * V a x)
  let Dc (i j : Fin n) (x : E n) :=
    ∑ a, (partialD i (fun y => G y j a) x * V a x + G x j a * D i a x)
  let e (i j : Fin n) (x : E n) := K x i j +
    ∑ a, (partialD i (fun y => G y j a) x + partialD j (fun y => G y i a) x -
      partialD a (fun y => G y i j) x) * V a x
  have hGd (i j a : Fin n) : Continuous (partialD i (fun y => G y j a)) :=
    ((hG j a).continuous_fderiv (by simp)).clm_apply continuous_const
  have hcov : MemLp cov 2 μ := by
    refine memLp_of_coordinate_memLp fun j => ?_
    change MemLp (fun x => ∑ a, G x j a * V a x) 2 μ
    exact memLp_finsetSum Finset.univ fun a _ =>
      memLp_mul_on_subset_of_compact hSB hB (hV a) (hG j a).continuous.continuousOn
  have he (i j : Fin n) : MemLp (e i j) 2 μ :=
    (hK i j).add (memLp_finsetSum _ fun a _ => memLp_mul_on_subset_of_compact hSB hB (hV a)
      (((hGd i j a).add (hGd j i a)).sub (hGd a i j)).continuousOn)
  have hDc (i j : Fin n) :
      TauCeti.HasWeakLineDerivOn volume S (fun x => cov x j) (Dc i j) (axis i) := by
    change TauCeti.HasWeakLineDerivOn volume S (fun x => ∑ a, G x j a * V a x)
      (fun x => ∑ a, (partialD i (fun y => G y j a) x * V a x + G x j a * D i a x)) (axis i)
    exact TauCeti.HasWeakLineDerivOn.sum Finset.univ fun a _ => by
      simpa only [partialD, smul_eq_mul, add_comm] using
        (hWeak i a).contDiffOn_smul (hG j a).contDiffOn
  have hstrain (i j : Fin n) : (fun x => Dc i j x + Dc j i x) =ᵐ[μ] e i j := by
    filter_upwards [hLie, hSym] with x hl hx
    exact symmetric_covariant_derivative_from_lie (hl i j) hx
  let s := Finset.univ.filter (fun i : Fin n => i ≠ 0)
  have hs₀ : (0 : Fin n) ∉ s := by simp [s]
  have htangential (i j : Fin n) (hi : i ≠ 0) (hj : j ≠ 0) : MemLp (Dc i j) 2 μ' := by
    have hSreal (a b : Fin n) (φ : E n → ℝ) (hφ : ContDiff ℝ ∞ φ)
        (hφc : HasCompactSupport φ) (hφS : tsupport φ ⊆ S) :
        (∫ x, φ x * e a b x ∂μ) =
          -((∫ x, partialD a φ x * cov x b ∂μ) + ∫ x, partialD b φ x * cov x a ∂μ) := by
      have ha := (hDc a b).setIntegral_fderiv_mul_eq_neg (hφ.of_le (by simp)) hφc hφS
      have hb := (hDc b a).setIntegral_fderiv_mul_eq_neg (hφ.of_le (by simp)) hφc hφS
      have h₁ : Integrable (fun x => φ x * Dc a b x) μ := by
        simpa only [smul_eq_mul] using
          ((hDc a b).integrable_smul hφ.continuous hφc hφS).restrict
      have h₂ : Integrable (fun x => φ x * Dc b a x) μ := by
        simpa only [smul_eq_mul] using
          ((hDc b a).integrable_smul hφ.continuous hφc hφS).restrict
      have hsplit : (∫ x, φ x * e a b x ∂μ) =
          (∫ x, φ x * Dc a b x ∂μ) + ∫ x, φ x * Dc b a x ∂μ := by
        rw [← integral_add h₁ h₂]
        exact integral_congr_ae ((hstrain a b).mono fun x hx => by
          change φ x * e a b x = φ x * Dc a b x + φ x * Dc b a x
          rw [← hx, mul_add])
      rw [hsplit]
      change (∫ x, partialD a φ x * cov x b ∂μ) = _ at ha
      change (∫ x, partialD b φ x * cov x a ∂μ) = _ at hb
      rw [ha, hb]
      ring
    obtain ⟨f, hf, hweak⟩ := exists_weak_tangentialDerivative_local hΩ s hs₀ hχ hχc hχΩ
      hcov (fun a _ b _ => he a b) (fun a _ b _ => hSreal a b)
      (show i ∈ s by simp [s, hi]) (show j ∈ s by simp [s, hj])
    have hEq : (fun x => ((S : Set (E n)).indicator (fun y => χ y • cov y) x) j) =ᵐ[μ']
        (fun x => cov x j) := by
      filter_upwards [ae_restrict_mem S'.isOpen.measurableSet] with x hx
      rw [indicator_of_mem (hSS hx), hχA hx.1]
      simp
    have hweak' := (hweak.mono (show S' ≤ ⊤ from le_top)).congr_ae hEq
    exact (hf.restrict (S' : Set (E n))).ae_eq (hweak'.ae_eq ((hDc i j).mono hSS))
  have hCov₀ (i : Fin n) : MemLp (Dc i 0) 2 μ := by
    have h := (memLp_mul_on_subset_of_compact hSB hB (hV 0) (hGd i 0 0).continuousOn).add
      (memLp_mul_on_subset_of_compact hSB hB (hD₀ i) (hG 0 0).continuous.continuousOn)
    refine h.ae_eq ?_
    filter_upwards [horth, horthD] with x h₁ h₂
    symm
    exact Finset.sum_eq_single 0 (fun a _ ha => by
      simp only [h₁ a ha, h₂ a ha, zero_mul, add_zero])
      (fun h => False.elim (h (Finset.mem_univ _)))
  intro i hi j
  let W (a : Fin n) (x : E n) := Dc i a x - ∑ b, partialD i (fun y => G y a b) x * V b x
  have hW (a : Fin n) : MemLp (W a) 2 μ' := by
    have ha : MemLp (Dc i a) 2 μ' := by
      by_cases ha : a = 0
      · subst a
        exact (hCov₀ i).mono_measure (Measure.restrict_mono hSS le_rfl)
      · exact htangential i a hi ha
    have hm := ha.sub (memLp_finsetSum Finset.univ fun b _ =>
      memLp_mul_on_subset_of_compact hB' hB
        ((hV b).mono_measure (Measure.restrict_mono hSS le_rfl)) (hGd i a b).continuousOn)
    convert hm using 1
  have hsol : MemLp (fun x => ∑ a, (G x)⁻¹ j a * W a x) 2 μ' :=
    memLp_finsetSum _ fun a _ => memLp_mul_on_subset_of_compact hB' hB (hW a)
      (contDiffOn_inv_entry (fun a b => (hG a b).contDiffOn) hdet j a).continuousOn
  refine hsol.ae_eq ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hB' (ae_restrict_mem hB.isClosed.measurableSet)]
    with x hx
  have hEq : G x *ᵥ (fun a => D i a x) = fun a => W a x := by
    funext a
    change (∑ b, G x a b * D i b x) = W a x
    simp [W, Dc, Finset.sum_add_distrib]
  have h := congrArg (fun v => ((G x)⁻¹ *ᵥ v) j) hEq
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((isUnit_iff_ne_zero).2 (hdet x hx)),
    Matrix.one_mulVec] at h
  exact h.symm

end LocalCalderon.Global.T12
