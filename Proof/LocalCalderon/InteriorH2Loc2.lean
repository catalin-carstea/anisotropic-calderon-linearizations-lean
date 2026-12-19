module

public import Proof.LocalCalderon.InteriorH2Bound
import Mathlib

/-! Second stage: `L²` regularity of the gradient of the first derivatives. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.IH
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

variable {n : ℕ}

theorem memLp_cmul {K : Set (E n)} (hK : IsCompact K) {c w : E n → ℂ} (hc : Continuous c)
    (hw : MemLp w 2 (volume.restrict K)) : MemLp (fun x => c x * w x) 2 (volume.restrict K) :=
  (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).1 (memLp_ind_mul hK hc hw)
    |> fun h => by
      refine h.ae_eq ?_
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      simp [hx]

theorem memLp_mulc {K : Set (E n)} (hK : IsCompact K) {c w : E n → ℂ} (hc : Continuous c)
    (hw : MemLp w 2 (volume.restrict K)) : MemLp (fun x => w x * c x) 2 (volume.restrict K) := by
  simpa only [mul_comm] using memLp_cmul hK hc hw

theorem memLp_G2 {zt : Fin n → E n → ℂ}
    (hz : ∀ i, ContDiff ℝ ∞ (zt i)) {T : Set (E n)} (hT : IsCompact T) {w : Fin n → E n → ℂ}
    (hw : ∀ i, MemLp (w i) 2 (volume.restrict T)) (l : Fin n) :
    MemLp (G2 zt w l) 2 (volume.restrict T) := by
  unfold G2
  refine MemLp.sub ?_ (memLp_finsetSum _ fun i _ => ?_)
  · exact memLp_cmul hT (continuous_finsetSum _ fun i _ => (contDiff_d1_top (hz i) i).continuous)
      (hw l)
  · exact memLp_mulc hT (contDiff_d1_top (hz i) l).continuous (hw i)

theorem memLp_H2 {m : E n → Matrix (Fin n) (Fin n) ℝ} (hm : MCoef m) {zt : Fin n → E n → ℂ}
    (hz : ∀ i, ContDiff ℝ ∞ (zt i)) {T : Set (E n)} (hT : IsCompact T) {w : Fin n → E n → ℂ}
    (hw : ∀ i, MemLp (w i) 2 (volume.restrict T)) {g : E n → ℂ}
    (hg : MemLp g 2 (volume.restrict T)) (l k : Fin n) :
    MemLp (H2 m zt g w l k) 2 (volume.restrict T) := by
  unfold H2
  refine MemLp.add (MemLp.sub ?_ ?_) (memLp_finsetSum _ fun i _ => ?_)
  · by_cases hk : k = l
    · simpa [hk] using hg
    · simpa [hk] using (MemLp.zero : MemLp (0 : E n → ℂ) 2 (volume.restrict T))
  · exact memLp_mulc hT (hz k).continuous (hw l)
  · exact memLp_mulc hT (Complex.continuous_ofReal.comp (contDiff_d1_top (hm.smooth i k) l).continuous)
      (hw i)

theorem stage2_abs {m : E n → Matrix (Fin n) (Fin n) ℝ} (hm : MCoef m)
    {zt : Fin n → E n → ℂ} (hz : ∀ i, ContDiff ℝ ∞ (zt i)) {O : Set (E n)} (hO : IsOpen O)
    {K S T : Set (E n)} (hK : IsCompact K) (hS : IsCompact S) (hT : IsCompact T)
    (hKS : K ⊆ interior S) (hSO : S ⊆ O) (hOT : O ⊆ T) (hpd : ∀ x ∈ S, (m x).PosDef) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u g : E n → ℂ) (w : Fin n → E n → ℂ), MemLp g 2 volume →
      (∀ i, MemLp (w i) 2 (volume.restrict T)) →
      TauCeti.HasWeakFDerivOn volume ⟨O, hO⟩ u (fun x => ofCoords fun k => w k x) →
      (∀ ψ : E n → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ O →
        ∫ x, u x * (-(Zt m ψ x) - ∑ i, d1 (fun z => zt i z * ψ z) i x) = ∫ x, g x * ψ x) →
      ∃ gg : Fin n → Fin n → E n → ℂ, (∀ i a, MemLp (gg i a) 2 (volume.restrict K)) ∧
        (∀ i, ∀ V : TopologicalSpace.Opens (E n), (V : Set (E n)) ⊆ K →
          TauCeti.HasWeakFDerivOn volume V (w i) (fun x => ofCoords fun a => gg i a x)) ∧
        ∫ x in K, ∑ i, ∑ a, ‖gg i a x‖ ^ 2 ≤
          C * ∫ x in S, ((∑ i, ‖w i x‖ ^ 2) + ‖g x‖ ^ 2) := by
  obtain ⟨C1, hC1, H⟩ := h1_reg hm hO hK hS hKS hSO hpd
  obtain ⟨B, hB0, hB⟩ := bound2 hm hz hS
  refine ⟨n * C1 * B, by positivity, ?_⟩
  intro u g w hg hw hweak hrel
  have hgl : LocallyIntegrableOn g O volume :=
    (hg.locallyIntegrable (by norm_num)).locallyIntegrableOn _
  have hST : S ⊆ T := hSO.trans hOT
  have hKO : K ⊆ O := (hKS.trans interior_subset).trans hSO
  have hone : ∀ l, ∃ gl : Fin n → E n → ℂ, (∀ k, MemLp (gl k) 2 (volume.restrict K)) ∧
      (∀ V : TopologicalSpace.Opens (E n), (V : Set (E n)) ⊆ K →
        TauCeti.HasWeakFDerivOn volume V (w l) (fun x => ofCoords fun a => gl a x)) ∧
      ∫ x in K, ∑ k, ‖gl k x‖ ^ 2 ≤
        C1 * B * ∫ x in S, ((∑ i, ‖w i x‖ ^ 2) + ‖g x‖ ^ 2) := by
    intro l
    have hT1 : T1Hyp m (T.indicator (w l)) (T.indicator (G2 zt w l))
        (fun k => T.indicator (H2 m zt g w l k)) O :=
      { hm := hm
        hv := memLp_ind hT (hw l)
        hG := memLp_ind hT (memLp_G2 hz hT hw l)
        hH := fun k => memLp_ind hT (memLp_H2 hm hz hT hw (hg.restrict T) l k)
        weak := fun ψ hψ hψc hψO => weakAt_indicator (hψO.trans hOT)
          (stage2_weak hm hz hweak hgl hrel l hψ hψc hψO) }
    obtain ⟨gl, hgl1, hgl2, hgl3⟩ := H _ _ _ hT1
    refine ⟨gl, hgl1, fun V hV => ?_, ?_⟩
    · refine (hgl2 V hV).congr_ae ?_
      refine (ae_restrict_iff' V.isOpen.measurableSet).2 (Eventually.of_forall fun x hx => ?_)
      have : x ∈ T := hOT (hKO (hV hx))
      simp [this]
    · refine hgl3.trans ?_
      have iR : Integrable (fun x => ‖T.indicator (w l) x‖ ^ 2 + ‖T.indicator (G2 zt w l) x‖ ^ 2 +
          ∑ k, ‖T.indicator (H2 m zt g w l k) x‖ ^ 2) (volume.restrict S) :=
        (((hT1.hv.norm.integrable_sq).add (hT1.hG.norm.integrable_sq)).add
          (integrable_finsetSum _ fun k _ => (hT1.hH k).norm.integrable_sq)).integrableOn
      have iQ : Integrable (fun x => (∑ i, ‖w i x‖ ^ 2) + ‖g x‖ ^ 2) (volume.restrict S) := by
        refine (integrable_finsetSum _ fun i _ => ?_).add ?_
        · exact ((hw i).mono_measure (Measure.restrict_mono hST le_rfl)).norm.integrable_sq
        · exact (hg.restrict S).norm.integrable_sq
      have : ∫ x in S, (‖T.indicator (w l) x‖ ^ 2 + ‖T.indicator (G2 zt w l) x‖ ^ 2 +
          ∑ k, ‖T.indicator (H2 m zt g w l k) x‖ ^ 2) ≤
          B * ∫ x in S, ((∑ i, ‖w i x‖ ^ 2) + ‖g x‖ ^ 2) := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on iR (iQ.const_mul B) hS.measurableSet fun x hx => ?_
        have hxT : x ∈ T := hST hx
        simp only [Set.indicator_of_mem hxT]
        exact hB l w g x hx
      calc C1 * _ ≤ C1 * (B * ∫ x in S, ((∑ i, ‖w i x‖ ^ 2) + ‖g x‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left this hC1
        _ = _ := by ring
  choose gg hgg1 hgg2 hgg3 using hone
  refine ⟨gg, fun i a => hgg1 i a, hgg2, ?_⟩
  have iK : ∀ i a, Integrable (fun x => ‖gg i a x‖ ^ 2) (volume.restrict K) := fun i a =>
    (hgg1 i a).norm.integrable_sq
  have e : ∫ x in K, ∑ i, ∑ a, ‖gg i a x‖ ^ 2 = ∑ i, ∫ x in K, ∑ a, ‖gg i a x‖ ^ 2 := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun a _ => iK i a]
  rw [e]
  calc ∑ i, ∫ x in K, ∑ a, ‖gg i a x‖ ^ 2
      ≤ ∑ _i : Fin n, C1 * B * ∫ x in S, ((∑ i, ‖w i x‖ ^ 2) + ‖g x‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => hgg3 i
    _ = _ := by simp; ring

end LocalCalderon.Thm21.IH
