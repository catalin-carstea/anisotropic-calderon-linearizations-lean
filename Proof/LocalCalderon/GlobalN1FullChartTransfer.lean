module

public import Proof.LocalCalderon.GlobalN1FullBoundaryLayer
public import Proof.LocalCalderon.GlobalN1TrialLimits

public section
noncomputable section
namespace LocalCalderon.GlobalN1

open Set MeasureTheory Filter FinAtlas
open LocalCalderon.Global.ElectricCap LocalCalderon.Global.Cap
open CalderonPatch.BoundaryLayer
open scoped ContDiff Manifold Topology

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [ChartedSpace (EuclideanHalfSpace (d + 1)) M]
  [IsManifold (𝓡∂ (d + 1)) ∞ M]
variable {D : ProductBoundaryChart (d + 1) M} {g : Metric (d + 1) M}
  {A : Form (d + 1) M} {q : M → ℂ} {y₀ : E (d + 1)}
  (S : SignedMagneticReads D g A q y₀)

namespace SignedMagneticReads

@[expose] def fullTrial {ξ : Fin d → ℝ} (hξ : ξ ≠ 0)
    {K : Set (E d)} (hK : IsCompact K) (a : E d → ℂ)
    (η : ContDiffBump (0 : ℝ)) (order : ℕ) (h : ℝ) : E (d + 1) → ℂ :=
  (S.principalLayerCoeffs hξ).fullWave S.isOpen_signedFaceDomain hK.isClosed
    (normalTaylorCoeff S.splitPotential)
    (normalTaylorCoeff_smooth S.isOpen_signedLayerDomain S.splitPotential_smooth.contDiffOn
      (fun _ h => h)) a η order h ∘ (euclideanCollar d).symm

set_option linter.defProp false in
private def fullTrial_data {ξ : Fin d → ℝ} (hξ : ξ ≠ 0)
    {K : Set (E d)} (hK : IsCompact K) (hKU : K ⊆ S.signedFaceDomain)
    (a : E d → ℂ) (ha : ContDiffOn ℝ ∞ a S.signedFaceDomain) (ha₀ : ∀ y ∉ K, a y = 0)
    (η : ContDiffBump (0 : ℝ)) (hrect : K ×ˢ tsupport η ⊆ S.signedLayerDomain)
    (order : ℕ) :=
  exists_full_boundaryLayer_with_potential S.splitInverse S.splitNormalDrift
    S.splitTangentDrift S.splitPotential hξ S.isOpen_signedLayerDomain S.isOpen_signedFaceDomain
    (fun _ h => h) (fun i j => (S.splitInverse_smooth i j).contDiffOn)
    S.splitNormalDrift_smooth.contDiffOn (fun i => (S.splitTangentDrift_smooth i).contDiffOn)
    S.splitPotential_smooth.contDiffOn
    (fun p _ i j => S.inverse_symm (euclideanCollar d p) i.succ j.succ)
    S.signedFace_posDef hK hKU a ha ha₀ η
    (fun p hp => hrect ⟨hp.1, by
      rw [η.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg hp.2.1]
      exact hp.2.2⟩) order

theorem fullTrial_support {ξ : Fin d → ℝ} (hξ : ξ ≠ 0)
    {K : Set (E d)} (hK : IsCompact K) (hKU : K ⊆ S.signedFaceDomain)
    (a : E d → ℂ) (ha : ContDiffOn ℝ ∞ a S.signedFaceDomain) (ha₀ : ∀ y ∉ K, a y = 0)
    (η : ContDiffBump (0 : ℝ)) (hrect : K ×ˢ tsupport η ⊆ S.signedLayerDomain)
    (order : ℕ) (h : ℝ) :
    ContDiff ℝ ∞ (S.fullTrial hξ hK a η order h) ∧
    HasCompactSupport (S.fullTrial hξ hK a η order h) ∧
    tsupport (S.fullTrial hξ hK a η order h) ⊆ euclideanCollar d '' (K ×ˢ tsupport η) ∧
    (∀ y, S.fullTrial hξ hK a η order h (euclideanCollar d (y, 0)) =
      tangentialWave ξ h y * a y) := by
  obtain ⟨hs, hsup, hface⟩ := (S.fullTrial_data hξ hK hKU a ha ha₀ η hrect order).1 h
  have hc : tsupport (S.fullTrial hξ hK a η order h) ⊆
      euclideanCollar d '' (K ×ˢ tsupport η) := by
    intro y hy
    refine ⟨(euclideanCollar d).symm y, ?_, (euclideanCollar d).apply_symm_apply _⟩
    exact hsup (tsupport_comp_subset_preimage _ (euclideanCollar d).symm.continuous hy)
  exact ⟨hs.comp (euclideanCollar d).symm.contDiff,
    ((hK.prod η.hasCompactSupport).image (euclideanCollar d).continuous).of_isClosed_subset
      (isClosed_tsupport _) hc, hc, fun y => by
        simp only [fullTrial, Function.comp_apply,
        ContinuousLinearEquiv.symm_apply_apply]
        exact hface y⟩

theorem fullWave_residual_bound {ξ : Fin d → ℝ} (hξ : ξ ≠ 0)
    {K : Set (E d)} (hK : IsCompact K) (hKU : K ⊆ S.signedFaceDomain)
    (a : E d → ℂ) (ha : ContDiffOn ℝ ∞ a S.signedFaceDomain) (ha₀ : ∀ y ∉ K, a y = 0)
    (η : ContDiffBump (0 : ℝ)) (hrect : K ×ˢ tsupport η ⊆ S.signedLayerDomain)
    (hN : ∀ y ∈ modelChartTarget D, modelChartGramWithin g D y 0 0 = 1)
    (hOrth : ∀ y ∈ modelChartTarget D, ∀ i : Fin (d + 1), i ≠ 0 →
      modelChartGramWithin g D y 0 i = 0)
    (order : ℕ) (ho : 1 ≤ order) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ y ∈ (G9.up : Set (E (d + 1))),
      ‖S.residual (S.fullTrial hξ hK a η order h) y‖ ≤ C * h ^ (order - 1) := by
  obtain ⟨C, hC, hb⟩ := (S.fullTrial_data hξ hK hKU a ha ha₀ η hrect order).2.2.2
  refine ⟨C, hC, fun h hh hh1 y hy => ?_⟩
  obtain ⟨hs, _, hsup, _⟩ := S.fullTrial_support hξ hK hKU a ha ha₀ η hrect order h
  by_cases hy' : y ∈ tsupport (S.fullTrial hξ hK a η order h)
  · obtain ⟨p, hp, rfl⟩ := hsup hy'
    have hp0 : 0 ≤ p.2 := (show 0 < p.2 from hy).le
    have hpt : p.2 ∈ Icc (0 : ℝ) η.rOut := ⟨hp0, by
      have h := hp.2
      rw [η.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg hp0] at h
      exact h⟩
    have H := hb p hp.1 hpt h hh hh1
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh] at H
    apply le_of_mul_le_mul_left _ (pow_pos hh 2)
    rw [S.residual_eq_split hN hOrth hs p ⟨hrect hp, hp0⟩]
    have he : S.fullTrial hξ hK a η order h ∘ euclideanCollar d =
        (S.principalLayerCoeffs hξ).fullWave S.isOpen_signedFaceDomain hK.isClosed
          (normalTaylorCoeff S.splitPotential)
          (normalTaylorCoeff_smooth S.isOpen_signedLayerDomain S.splitPotential_smooth.contDiffOn
            (fun _ h => h)) a η order h := by
      funext z
      simp only [fullTrial, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
    rw [he, ← mul_assoc, mul_comm (h ^ 2) C, mul_assoc, ← pow_add,
      show 2 + (order - 1) = order + 1 by omega]
    exact H
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hy' (S.residual_tsupport_subset _ h)), norm_zero]
    positivity

end SignedMagneticReads
end LocalCalderon.GlobalN1
