module

public import Proof.LocalCalderon.GlobalG6Main
import Mathlib
import TauCeti.Analysis.Sobolev.WeakDeriv.IntegrationByParts

@[expose] public section
namespace LocalCalderon.G8
open Set MeasureTheory Filter
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n]

/-- Identify the divergence in a flattened chart with its weak partials. -/
theorem divergence_ae
    {O : Set (E n)} (hO : IsOpen O)
    {H : Fin n → Fin n → E n → ℂ} {W : Fin n → Fin n → E n → ℂ} {G : E n → ℂ}
    (hW : ∀ i j, WeakPartial (O ∩ range (𝓡∂ n)) i (H i j) (W i j))
    (hG : LocalL2 (O ∩ range (𝓡∂ n)) G)
    (heq : ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ O ∩ {y | 0 < y 0} →
      (∫ y, ∑ i, ∑ j, fderiv ℝ φ y (axis i) • H i j y) = ∫ y, φ y • G y) :
    ∀ᵐ y ∂volume.restrict (O ∩ {y : E n | 0 < y 0}), (∑ i, ∑ j, W i j y) = -G y := by
  let V := O ∩ {y : E n | 0 < y 0}
  have hV : IsOpen V := hO.inter (G6.Hn n).isOpen
  have hi : interior (O ∩ range (𝓡∂ n)) = V := interior_inter_range hO
  have hVT : V ⊆ O ∩ range (𝓡∂ n) := hi ▸ interior_subset
  let Z : E n → ℂ := fun y => (∑ i, ∑ j, W i j y) + G y
  have hZ : LocalL2 (O ∩ range (𝓡∂ n)) Z :=
    (LocalL2.sum Finset.univ fun i _ => LocalL2.sum Finset.univ fun j _ => (hW i j).1).add hG
  have hloc : LocallyIntegrableOn Z V volume := by
    apply (locallyIntegrableOn_iff hV.isLocallyClosed).2
    intro K hKV hK
    have : IsFiniteMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    exact (hZ K (hKV.trans hVT) hK).integrable (by norm_num)
  have hz := hV.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun φ hφ hc hs => by
    have hs' : tsupport φ ⊆ interior (O ∩ range (𝓡∂ n)) := hi ▸ hs
    have hd : ∀ i j, Integrable (fun y => fderiv ℝ φ y (axis i) • H i j y) := fun i j =>
      (hW i j).2.integrable_fderiv_smul (hφ.of_le (by simp)) hc hs'
    have hw : ∀ i j, Integrable (fun y => φ y • W i j y) := fun i j =>
      (hW i j).2.integrable_smul hφ.continuous hc hs'
    have hg : Integrable (fun y => φ y • G y) :=
      G6.integrable_of_memLp_compact hc.isCompact
        (LocalL2.smul_continuousOn hφ.continuous.continuousOn hG _ (hs.trans hVT) hc.isCompact)
        (fun y hy => by rw [image_eq_zero_of_notMem_tsupport hy, zero_smul])
    have hsum : Integrable (fun y => ∑ i, ∑ j, φ y • W i j y) :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hw i j
    have e := heq φ hφ hc hs
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hd i j)] at e
    simp_rw [integral_finsetSum _ (fun j _ => hd _ j),
      (hW _ _).2.integral_fderiv_smul_eq_neg_integral_smul (hφ.of_le (by simp)) hc hs',
      Finset.sum_neg_distrib] at e
    simp only [Z, smul_add, Finset.smul_sum]
    rw [integral_add hsum hg,
      integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hw i j)]
    simp_rw [integral_finsetSum _ (fun j _ => hw _ j)]
    rw [← e, add_neg_cancel]
  refine (ae_restrict_iff' hV.measurableSet).2 (hz.mono fun y hy hyV => ?_)
  exact eq_neg_of_add_eq_zero_left (hy hyV)

/-- Put the weak principal equation into trace form on the open side of the chart. -/
theorem principal_ae
    {O : Set (E n)} (hO : IsOpen O)
    {a : Fin n → Fin n → E n → ℂ}
    {D : Fin n → E n → ℂ} {w : Fin n → Fin n → E n → ℂ} {G : E n → ℂ}
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) (O ∩ range (𝓡∂ n)))
    (hD : ∀ j, LocalL2 (O ∩ range (𝓡∂ n)) (D j))
    (hw : ∀ j i, WeakPartial (O ∩ range (𝓡∂ n)) i (D j) (w j i))
    (hG : LocalL2 (O ∩ range (𝓡∂ n)) G)
    (heq : ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ O ∩ {y | 0 < y 0} →
      (∫ y, ∑ i, ∑ j, a i j y * ((fderiv ℝ φ y (axis i) : ℂ) * D j y)) =
        ∫ y, G y * (φ y : ℂ)) :
    ∀ᵐ y ∂volume.restrict (O ∩ {y : E n | 0 < y 0}),
      (∑ i, ∑ j, a i j y * w j i y) =
        -G y - (∑ i, ∑ j, dpart i (a i j) y * D j y) := by
  have h := divergence_ae hO
    (fun i j => weakPartial_mul ⟨O, hO, rfl⟩ (ha i j) (hD j) (hw j i)) hG
    (fun φ hφ hc hs => by
      simpa only [Complex.real_smul, mul_assoc, mul_left_comm, mul_comm] using heq φ hφ hc hs)
  filter_upwards [h] with y hy
  apply eq_sub_of_add_eq
  simpa only [Finset.sum_add_distrib] using hy

end LocalCalderon.G8
