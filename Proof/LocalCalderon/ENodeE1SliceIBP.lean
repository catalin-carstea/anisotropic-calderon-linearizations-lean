module
public import Proof.LocalCalderon.ENodeE1Sphere
import TauCeti.Analysis.Sobolev.WeakDeriv.IntegrationByParts
import Mathlib

/-! # E1: integration by parts on one slice

For `u` weakly differentiable on `U` with derivatives `u' k` along the axes, coefficients `w k`
(`C¹` near a compact `K ⊆ U`, locally zero off `K`, with `∂ₖ wₖ = dwₖ`) and `v`, and `φ` `C¹`
near `K`:
`∫ (-∑ wₖ u'ₖ - (∑ dwₖ + v) u) φ = ∫ (∑ wₖ ∂ₖφ - v φ) u` (`e12_slice_ibp`), and the right side
is bounded by the coefficient bounds on the set where the coefficients live (`e12_slice_est`). -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.E12
open Set MeasureTheory Filter TopologicalSpace LocalCalderon.Thm21 LocalCalderon.Thm21.Geom
  LocalCalderon.Thm21.PU
open scoped ContDiff Topology ENNReal

variable {n : ℕ}

theorem e12_int_K {U : Set (E n)} {K : Set (E n)} (hK : IsCompact K) (hKU : K ⊆ U)
    {g f : E n → ℂ} (hg : ContinuousOn g K) (hg0 : ∀ z ∉ K, g z = 0)
    (hf : LocallyIntegrableOn f U) : Integrable (fun z => g z * f z) :=
  ((hf.integrableOn_compact_subset hKU hK).continuousOn_mul hg hK).integrable_of_forall_notMem_eq_zero
    (fun z hz => by simp [hg0 z hz])

theorem e12_slice_ibp {U : Opens (E n)} {u : E n → ℂ} {u' : Fin n → E n → ℂ}
    (hu : LocallyIntegrableOn u U)
    (hw : ∀ k, TauCeti.HasWeakLineDerivOn volume U u (u' k) (axis k))
    {K : Set (E n)} (hK : IsCompact K) (hKU : K ⊆ U)
    {w dw : Fin n → E n → ℂ} {v : E n → ℂ}
    {φ : E n → ℂ}
    (hw0 : ∀ k, ∀ z ∉ K, (fun z => w k z * φ z) =ᶠ[𝓝 z] fun _ => 0)
    (hdw0 : ∀ k, ∀ z ∉ K, dw k z * φ z = 0)
    (hwφ0 : ∀ k, ∀ z ∉ K, w k z * fderiv ℝ φ z (axis k) = 0)
    (hv0 : ∀ z ∉ K, v z * φ z = 0)
    (hwC : ∀ k, ∀ z ∈ K, ContDiffAt ℝ 1 (w k) z)
    (hdw : ∀ k, ∀ z ∈ K, fderiv ℝ (w k) z (axis k) = dw k z)
    (hdwC : ∀ k, ContinuousOn (dw k) K) (hvC : ContinuousOn v K)
    (hφ : ∀ z ∈ K, ContDiffAt ℝ 1 φ z) :
    ∫ z, (-(∑ k, w k z * u' k z) - (∑ k, dw k z + v z) * u z) * φ z =
      ∫ z, (∑ k, w k z * fderiv ℝ φ z (axis k) - v z * φ z) * u z := by
  have hKc : IsClosed K := hK.isClosed
  let ψ : Fin n → E n → ℂ := fun k z => w k z * φ z
  have hψev : ∀ k, ∀ z ∉ K, ψ k =ᶠ[𝓝 z] fun _ => 0 := hw0
  have hψsupp : ∀ k, ∀ z ∉ K, ψ k z = 0 := fun k z hz => (hψev k z hz).self_of_nhds
  have hψC : ∀ k, ContDiff ℝ 1 (ψ k) := fun k => contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ K
    · exact (hwC k z hz).mul (hφ z hz)
    · exact contDiffAt_const.congr_of_eventuallyEq (hψev k z hz)
  have hψc : ∀ k, HasCompactSupport (ψ k) := fun k => HasCompactSupport.intro hK (hψsupp k)
  have hψK : ∀ k, tsupport (ψ k) ⊆ K := fun k =>
    closure_minimal (fun z hz => by_contra fun h => hz (hψsupp k z h)) hKc
  have hder : ∀ k z, fderiv ℝ (ψ k) z (axis k) =
      dw k z * φ z + w k z * fderiv ℝ φ z (axis k) := by
    intro k z
    by_cases hz : z ∈ K
    · have h1 := (hwC k z hz).differentiableAt one_ne_zero
      have h2 := (hφ z hz).differentiableAt one_ne_zero
      rw [show ψ k = fun z => w k z * φ z from rfl, fderiv_fun_mul h1 h2]
      have e := hdw k z hz
      have hl : ∀ (a b : ℂ) (L M : E n →L[ℝ] ℂ) (x : E n), (a • L + b • M) x = a * L x + b * M x :=
        fun _ _ _ _ _ => rfl
      rw [hl, e]; ring
    · rw [(hψev k z hz).fderiv_eq, hdw0 k z hz, hwφ0 k z hz]; simp
  have hibp : ∀ k, ∫ z, fderiv ℝ (ψ k) z (axis k) * u z = -∫ z, ψ k z * u' k z := by
    intro k
    have := (hw k).integral_bilin_fderiv_eq_neg (ContinuousLinearMap.mul ℝ ℂ) (hψC k) (hψc k)
      ((hψK k).trans hKU)
    simpa using this
  have hφK : ContinuousOn φ K := fun z hz => (hφ z hz).continuousAt.continuousWithinAt
  have i1 : ∀ k, Integrable (fun z => ψ k z * u' k z) := fun k =>
    e12_int_K hK hKU (hψC k).continuous.continuousOn (hψsupp k) (hw k).locallyIntegrableOn_deriv
  have i2 : ∀ k, Integrable (fun z => (dw k z * φ z) * u z) := fun k =>
    e12_int_K hK hKU ((hdwC k).mul hφK) (fun z hz => hdw0 k z hz) hu
  have i3 : Integrable (fun z => (v z * φ z) * u z) :=
    e12_int_K hK hKU (hvC.mul hφK) (fun z hz => hv0 z hz) hu
  have i4 : ∀ k, Integrable (fun z => fderiv ℝ (ψ k) z (axis k) * u z) := fun k =>
    e12_int_K hK hKU
      (((hψC k).continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
      (fun z hz => by rw [hder, hdw0 k z hz, hwφ0 k z hz]; simp) hu
  have eL : ∀ z, (-(∑ k, w k z * u' k z) - (∑ k, dw k z + v z) * u z) * φ z =
      (∑ k, (-(ψ k z * u' k z) - (dw k z * φ z) * u z)) - (v z * φ z) * u z := by
    intro z
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    simp only [ψ]
    rw [show (∑ k, w k z * φ z * u' k z) = (∑ k, w k z * u' k z) * φ z by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring,
      show (∑ k, dw k z * φ z * u z) = (∑ k, dw k z) * u z * φ z by
        rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring]
    ring
  have eR : ∀ z, (∑ k, w k z * fderiv ℝ φ z (axis k) - v z * φ z) * u z =
      (∑ k, (fderiv ℝ (ψ k) z (axis k) * u z - (dw k z * φ z) * u z)) - (v z * φ z) * u z := by
    intro z
    simp only [hder]
    rw [Finset.sum_sub_distrib, sub_mul, Finset.sum_mul]
    have : ∀ k, (dw k z * φ z + w k z * fderiv ℝ φ z (axis k)) * u z - dw k z * φ z * u z =
        w k z * fderiv ℝ φ z (axis k) * u z := fun k => by ring
    rw [← Finset.sum_sub_distrib]
    simp only [this]
  have j1 : ∀ k, Integrable (fun z => -(ψ k z * u' k z) - (dw k z * φ z) * u z) := fun k =>
    (i1 k).neg.sub (i2 k)
  have j2 : ∀ k, Integrable (fun z => fderiv ℝ (ψ k) z (axis k) * u z - (dw k z * φ z) * u z) :=
    fun k => (i4 k).sub (i2 k)
  simp_rw [eL, eR]
  rw [integral_sub (integrable_finsetSum _ fun k _ => j1 k) i3,
    integral_sub (integrable_finsetSum _ fun k _ => j2 k) i3,
    integral_finsetSum _ fun k _ => j1 k, integral_finsetSum _ fun k _ => j2 k]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_sub (f := fun z => -(ψ k z * u' k z)) (i1 k).neg (i2 k), integral_sub (i4 k) (i2 k), integral_neg, hibp k]

/-- The estimate of the integrated-by-parts pairing on one slice. -/
theorem e12_slice_est {u φ v : E n → ℂ} {w : Fin n → E n → ℂ} {A : Set (E n)}
    {cW cV : E n → ℝ}
    (hoff : ∀ᵐ z, z ∉ A → (∀ k, w k z * fderiv ℝ φ z (axis k) = 0) ∧ v z * φ z = 0)
    (hb : ∀ z ∈ A, (∀ k, ‖w k z‖ ≤ cW z) ∧ ‖v z‖ ≤ cV z) :
    ‖∫ z, (∑ k, w k z * fderiv ℝ φ z (axis k) - v z * φ z) * u z‖ₑ ≤
      ∫⁻ z, A.indicator (fun z => ‖u z‖ₑ * ENNReal.ofReal
        (cW z * (∑ k, ‖fderiv ℝ φ z (axis k)‖) + cV z * ‖φ z‖)) z := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [hoff] with z hz
  by_cases hzA : z ∈ A
  · rw [indicator_of_mem hzA, eNorm_mul, mul_comm]
    refine mul_le_mul_right ?_ _
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    obtain ⟨hw, hv⟩ := hb z hzA
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hw k) (norm_nonneg _)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hv (norm_nonneg _)
  · rw [indicator_of_notMem hzA]
    obtain ⟨hw, hv⟩ := hz hzA
    simp [hw, hv]

end LocalCalderon.Thm21.E12
