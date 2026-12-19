module

public import Proof.LocalCalderon.InteriorH2Limit
import Mathlib

/-! The core `H¹` regularity theorem: existence of the `L²` limit of mollified gradients. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.IH
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

variable {n : ℕ}
variable {m : E n → Matrix (Fin n) (Fin n) ℝ} {v G : E n → ℂ} {H : Fin n → E n → ℂ} {O : Set (E n)}

theorem setInt_le_cutoff {ζ : E n → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    {K : Set (E n)} (hK : IsCompact K) (hζK : ∀ x ∈ K, ζ x = 1) {h : E n → ℝ}
    (hcont : Continuous h) (hnn : ∀ x, 0 ≤ h x) :
    ∫ x in K, h x ≤ ∫ x, ζ x ^ 2 * h x := by
  rw [← integral_indicator hK.measurableSet]
  have i1 : Integrable (K.indicator h) volume :=
    (hcont.continuousOn.integrableOn_compact hK).integrable_indicator hK.measurableSet
  have i2 : Integrable (fun x => ζ x ^ 2 * h x) volume :=
    ((hζ.continuous.pow 2).mul hcont).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hζc.isCompact fun x hx => by
        simp [image_eq_zero_of_notMem_tsupport hx])
  refine integral_mono i1 i2 fun x => ?_
  by_cases hx : x ∈ K
  · simp [Set.indicator_of_mem hx, hζK x hx]
  · simp only [Set.indicator_of_notMem hx]
    exact mul_nonneg (sq_nonneg _) (hnn x)

theorem d1_mol_sub (H1 : T1Hyp m v G H O) {δ : ℝ} (hδ : 0 < δ) (j l : ℕ) (k : Fin n) :
    (fun x => d1 (mol (kern δ hδ j) v) k x - d1 (mol (kern δ hδ l) v) k x) =
      fun x => d1 (fun z => mol (kern δ hδ j) v z - mol (kern δ hδ l) v z) k x := by
  have hvl : LocallyIntegrable v volume := H1.hv.locallyIntegrable (by norm_num)
  have hwj := contDiff_mol (kern_compact (n := n) δ hδ j) (kern_smooth δ hδ j) hvl
  have hwl := contDiff_mol (kern_compact (n := n) δ hδ l) (kern_smooth δ hδ l) hvl
  funext x
  rw [d1_sub ((hwj.differentiable (by simp)) x) ((hwl.differentiable (by simp)) x)]

theorem exists_grad_limit (H1 : T1Hyp m v G H O) {δ : ℝ} (hδ : 0 < δ) {ζ : E n → ℝ}
    (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ) {M Bz B1 lam : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x i k, |m x i k| ≤ M) (hBz : 0 ≤ Bz) (hB1 : 0 ≤ B1) (hz : ∀ x, |ζ x| ≤ Bz)
    (hdz : ∀ x i, |d1 ζ i x| ≤ B1) (hlam : 0 < lam)
    (hc : ∀ x ∈ tsupport ζ, ∀ ξ : Fin n → ℝ, lam * ∑ k, ξ k ^ 2 ≤ qf m x ξ)
    (hO : ∀ x ∈ tsupport ζ, Metric.closedBall x δ ⊆ O) {K : Set (E n)} (hK : IsCompact K)
    (hζK : ∀ x ∈ K, ζ x = 1) :
    ∃ g : Fin n → E n → ℂ, (∀ k, MemLp (g k) 2 (volume.restrict K)) ∧ ∀ k,
      Tendsto (fun j => eLpNorm (fun x => d1 (mol (kern δ hδ j) v) k x - g k x) 2
        (volume.restrict K)) atTop (𝓝 0) := by
  have hvl : LocallyIntegrable v volume := H1.hv.locallyIntegrable (by norm_num)
  have hw : ∀ j, ContDiff ℝ ∞ (mol (kern (n := n) δ hδ j) v) := fun j =>
    contDiff_mol (kern_compact (n := n) δ hδ j) (kern_smooth δ hδ j) hvl
  have hfm : ∀ k j, MemLp (d1 (mol (kern δ hδ j) v) k) 2 (volume.restrict K) := fun k j =>
    memLp_cont_restrict (contDiff_d1_top (hw j) k).continuous hK
  set c := 4 * pwC n lam M Bz B1 / (3 * lam) with hcdef
  have hc0 : 0 ≤ c := by rw [hcdef]; unfold pwC; positivity
  have hS : IsCompact (tsupport ζ) := hζc.isCompact
  have hlim := tendsto_qd H1 hδ hS
  have hE : ∀ j, 0 ≤ ∫ x in tsupport ζ, qd m v G H δ hδ j x := fun j =>
    setIntegral_nonneg hS.measurableSet fun x _ => by unfold qd; positivity
  have hex : ∀ k, ∃ g : E n → ℂ, MemLp g 2 (volume.restrict K) ∧
      Tendsto (fun j => eLpNorm (d1 (mol (kern δ hδ j) v) k - g) 2 (volume.restrict K)) atTop (𝓝 0) := by
    intro k
    refine exists_L2_limit (fun j => hfm k j) fun ε hε => ?_
    set η := ε ^ 2 / (4 * c + 1) with hη
    have hηpos : 0 < η := by rw [hη]; positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim η hηpos
    have hN' : ∀ j ≥ N, ∫ x in tsupport ζ, qd m v G H δ hδ j x < η := fun j hj => by
      have := hN j hj
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hE j)] at this
      exact this
    refine ⟨N, fun j hj l hl => ?_⟩
    have hmem : MemLp (fun x => d1 (fun z => mol (kern δ hδ j) v z - mol (kern δ hδ l) v z) k x) 2
        (volume.restrict K) := by
      rw [← d1_mol_sub H1 hδ j l k]
      exact (hfm k j).sub (hfm k l)
    have hfun : (d1 (mol (kern δ hδ j) v) k - d1 (mol (kern δ hδ l) v) k) =
        fun x => d1 (fun z => mol (kern δ hδ j) v z - mol (kern δ hδ l) v z) k x := d1_mol_sub H1 hδ j l k
    rw [hfun]
    set Φ : E n → ℝ := fun x => ∑ k', ‖d1 (fun z => mol (kern δ hδ j) v z - mol (kern δ hδ l) v z) k' x‖ ^ 2
      with hΦ
    have hdiff : ContDiff ℝ ∞ (fun z => mol (kern (n := n) δ hδ j) v z - mol (kern δ hδ l) v z) :=
      (hw j).sub (hw l)
    have hΦc : Continuous Φ := continuous_finsetSum _ fun k' _ =>
      (contDiff_d1_top hdiff k').continuous.norm.pow 2
    have hΦ0 : ∀ x, 0 ≤ Φ x := fun x => Finset.sum_nonneg fun k' _ => by positivity
    have s1 : ((eLpNorm (fun x => d1 (fun z => mol (kern δ hδ j) v z - mol (kern δ hδ l) v z) k x) 2
        (volume.restrict K)).toReal) ^ 2 ≤ ∫ x, ζ x ^ 2 * Φ x := by
      rw [← int_sq_eq hmem]
      refine le_trans ?_ (setInt_le_cutoff hζ hζc hK hζK hΦc hΦ0)
      refine integral_mono (hmem.norm.integrable_sq) (hΦc.continuousOn.integrableOn_compact hK) fun x => ?_
      exact Finset.single_le_sum (f := fun k' => ‖d1 (fun z => mol (kern δ hδ j) v z -
        mol (kern δ hδ l) v z) k' x‖ ^ 2) (fun k' _ => by positivity) (Finset.mem_univ k)
    have s2 := cauchy_bound H1 hδ hζ hζc hM0 hM hBz hB1 hz hdz hlam hc hO j l
    have s3 : c * (2 * (∫ x in tsupport ζ, qd m v G H δ hδ j x) +
        2 * ∫ x in tsupport ζ, qd m v G H δ hδ l x) < ε ^ 2 := by
      have a1 := hN' j hj
      have a2 := hN' l hl
      have h4 : 2 * (∫ x in tsupport ζ, qd m v G H δ hδ j x) +
        2 * (∫ x in tsupport ζ, qd m v G H δ hδ l x) < 4 * η := by linarith
      calc c * _ ≤ c * (4 * η) := mul_le_mul_of_nonneg_left h4.le hc0
        _ < ε ^ 2 := by
          rw [hη, show c * (4 * (ε ^ 2 / (4 * c + 1))) = ε ^ 2 * (4 * c / (4 * c + 1)) by ring]
          have : 4 * c / (4 * c + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
          nlinarith [pow_pos hε 2]
    have : (eLpNorm (fun x => d1 (fun z => mol (kern δ hδ j) v z - mol (kern δ hδ l) v z) k x) 2
        (volume.restrict K)).toReal ^ 2 < ε ^ 2 := lt_of_le_of_lt (s1.trans s2) s3
    exact lt_of_pow_lt_pow_left₀ 2 hε.le this
  choose g hg1 hg2 using hex
  exact ⟨g, hg1, hg2⟩

theorem single_estimate (H1 : T1Hyp m v G H O) {δ : ℝ} (hδ : 0 < δ) {ζ : E n → ℝ}
    (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ) {M Bz B1 lam : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x i k, |m x i k| ≤ M) (hBz : 0 ≤ Bz) (hB1 : 0 ≤ B1) (hz : ∀ x, |ζ x| ≤ Bz)
    (hdz : ∀ x i, |d1 ζ i x| ≤ B1) (hlam : 0 < lam)
    (hc : ∀ x ∈ tsupport ζ, ∀ ξ : Fin n → ℝ, lam * ∑ k, ξ k ^ 2 ≤ qf m x ξ)
    (hO : ∀ x ∈ tsupport ζ, Metric.closedBall x δ ⊆ O) (j : ℕ) :
    ∫ x, ζ x ^ 2 * ∑ k, ‖d1 (mol (kern δ hδ j) v) k x‖ ^ 2 ≤
      (4 * pwC n lam M Bz B1 / (3 * lam)) * ∫ x in tsupport ζ,
        (‖mol (kern δ hδ j) v x‖ ^ 2 + ‖mol (kern δ hδ j) G x‖ ^ 2 +
          ∑ i, ‖Hmol m (kern δ hδ j) v H i x‖ ^ 2) := by
  have hm := H1.hm
  have hvl : LocallyIntegrable v volume := H1.hv.locallyIntegrable (by norm_num)
  have hGl : LocallyIntegrable G volume := H1.hG.locallyIntegrable (by norm_num)
  have hwj := contDiff_mol (kern_compact (n := n) δ hδ j) (kern_smooth δ hδ j) hvl
  have hGj := contDiff_mol (kern_compact (n := n) δ hδ j) (kern_smooth δ hδ j) hGl
  have hHj := contDiff_Hmol hm (kern_compact (n := n) δ hδ j) (kern_smooth δ hδ j) H1.hv H1.hH
  exact energy_estimate hm hM0 hM hζ hζc hBz hB1 hz hdz hlam hc
    (w := mol (kern δ hδ j) v) (G' := mol (kern δ hδ j) G) (H' := Hmol m (kern δ hδ j) v H)
    hwj hGj.continuous hHj fun x hx => identity_kern H1 hδ j (hO x hx)

theorem tendsto_R (H1 : T1Hyp m v G H O) {δ : ℝ} (hδ : 0 < δ) {S : Set (E n)} (hS : IsCompact S) :
    Tendsto (fun j => ∫ x in S, (‖mol (kern δ hδ j) v x‖ ^ 2 + ‖mol (kern δ hδ j) G x‖ ^ 2 +
        ∑ i, ‖Hmol m (kern δ hδ j) v H i x‖ ^ 2)) atTop
      (𝓝 (∫ x in S, (‖v x‖ ^ 2 + ‖G x‖ ^ 2 + ∑ i, ‖H i x‖ ^ 2))) := by
  have hvl : LocallyIntegrable v volume := H1.hv.locallyIntegrable (by norm_num)
  have hGl : LocallyIntegrable G volume := H1.hG.locallyIntegrable (by norm_num)
  have mv : ∀ j, MemLp (mol (kern δ hδ j) v) 2 (volume.restrict S) := fun j =>
    memLp_cont_restrict (contDiff_mol (kern_compact δ hδ j) (kern_smooth δ hδ j) hvl).continuous hS
  have mG : ∀ j, MemLp (mol (kern δ hδ j) G) 2 (volume.restrict S) := fun j =>
    memLp_cont_restrict (contDiff_mol (kern_compact δ hδ j) (kern_smooth δ hδ j) hGl).continuous hS
  have mH : ∀ i j, MemLp (Hmol m (kern δ hδ j) v H i) 2 (volume.restrict S) := fun i j =>
    memLp_cont_restrict (contDiff_Hmol H1.hm (kern_compact δ hδ j) (kern_smooth δ hδ j) H1.hv H1.hH i).continuous hS
  have t1 := tendsto_int_sq (μ := volume.restrict S) (f := fun j => mol (kern δ hδ j) v) (g := v) mv
    (memLp_restrict H1.hv S) (tendsto_restrict (tendsto_mol hδ H1.hv) S)
  have t2 := tendsto_int_sq (μ := volume.restrict S) (f := fun j => mol (kern δ hδ j) G) (g := G) mG
    (memLp_restrict H1.hG S) (tendsto_restrict (tendsto_mol hδ H1.hG) S)
  have t3 : ∀ i, Tendsto (fun j => ∫ x in S, ‖Hmol m (kern δ hδ j) v H i x‖ ^ 2) atTop
      (𝓝 (∫ x in S, ‖H i x‖ ^ 2)) := fun i =>
    tendsto_int_sq (μ := volume.restrict S) (f := fun j => Hmol m (kern δ hδ j) v H i) (g := H i)
      (fun j => mH i j) (memLp_restrict (H1.hH i) S) (tendsto_restrict (tendsto_Hmol H1.hm hδ H1.hv H1.hH i) S)
  have split : ∀ (a b : E n → ℂ) (c : Fin n → E n → ℂ), MemLp a 2 (volume.restrict S) →
      MemLp b 2 (volume.restrict S) → (∀ i, MemLp (c i) 2 (volume.restrict S)) →
      ∫ x in S, (‖a x‖ ^ 2 + ‖b x‖ ^ 2 + ∑ i, ‖c i x‖ ^ 2) =
        (∫ x in S, ‖a x‖ ^ 2) + (∫ x in S, ‖b x‖ ^ 2) + ∑ i, ∫ x in S, ‖c i x‖ ^ 2 := by
    intro a b c ha hb hc
    have i1 := ha.norm.integrable_sq
    have i2 := hb.norm.integrable_sq
    have i3 : ∀ i ∈ Finset.univ, Integrable (fun x => ‖c i x‖ ^ 2) (volume.restrict S) :=
      fun i _ => (hc i).norm.integrable_sq
    have i12 : Integrable (fun x => ‖a x‖ ^ 2 + ‖b x‖ ^ 2) (volume.restrict S) := i1.add i2
    have i3' : Integrable (fun x => ∑ i, ‖c i x‖ ^ 2) (volume.restrict S) := integrable_finsetSum _ i3
    rw [integral_add i12 i3', integral_add i1 i2, integral_finsetSum _ i3]
  rw [split v G H (memLp_restrict H1.hv S) (memLp_restrict H1.hG S) fun i => memLp_restrict (H1.hH i) S]
  simp_rw [split _ _ _ (mv _) (mG _) (fun i => mH i _)]
  exact (t1.add t2).add (tendsto_finsetSum Finset.univ fun i _ => t3 i)

theorem grad_limit_estimate (H1 : T1Hyp m v G H O) {δ : ℝ} (hδ : 0 < δ) {ζ : E n → ℝ}
    (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ) {M Bz B1 lam : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x i k, |m x i k| ≤ M) (hBz : 0 ≤ Bz) (hB1 : 0 ≤ B1) (hz : ∀ x, |ζ x| ≤ Bz)
    (hdz : ∀ x i, |d1 ζ i x| ≤ B1) (hlam : 0 < lam)
    (hc : ∀ x ∈ tsupport ζ, ∀ ξ : Fin n → ℝ, lam * ∑ k, ξ k ^ 2 ≤ qf m x ξ)
    (hO : ∀ x ∈ tsupport ζ, Metric.closedBall x δ ⊆ O) {K : Set (E n)} (hK : IsCompact K)
    (hζK : ∀ x ∈ K, ζ x = 1) {g : Fin n → E n → ℂ} (hg : ∀ k, MemLp (g k) 2 (volume.restrict K))
    (hgl : ∀ k, Tendsto (fun j => eLpNorm (fun x => d1 (mol (kern δ hδ j) v) k x - g k x) 2
        (volume.restrict K)) atTop (𝓝 0)) :
    ∫ x in K, ∑ k, ‖g k x‖ ^ 2 ≤ (4 * pwC n lam M Bz B1 / (3 * lam)) *
      ∫ x in tsupport ζ, (‖v x‖ ^ 2 + ‖G x‖ ^ 2 + ∑ i, ‖H i x‖ ^ 2) := by
  have hvl : LocallyIntegrable v volume := H1.hv.locallyIntegrable (by norm_num)
  have hw : ∀ j, ContDiff ℝ ∞ (mol (kern (n := n) δ hδ j) v) := fun j =>
    contDiff_mol (kern_compact (n := n) δ hδ j) (kern_smooth δ hδ j) hvl
  have hfm : ∀ k j, MemLp (d1 (mol (kern δ hδ j) v) k) 2 (volume.restrict K) := fun k j =>
    memLp_cont_restrict (contDiff_d1_top (hw j) k).continuous hK
  have t : ∀ k, Tendsto (fun j => ∫ x in K, ‖d1 (mol (kern δ hδ j) v) k x‖ ^ 2) atTop
      (𝓝 (∫ x in K, ‖g k x‖ ^ 2)) := fun k =>
    tendsto_int_sq (μ := volume.restrict K) (f := fun j => d1 (mol (kern δ hδ j) v) k) (g := g k)
      (fun j => hfm k j) (hg k) (hgl k)
  have tsum := tendsto_finsetSum Finset.univ fun k _ => t k
  have e1 : ∀ j, ∫ x in K, ∑ k, ‖d1 (mol (kern δ hδ j) v) k x‖ ^ 2 =
      ∑ k, ∫ x in K, ‖d1 (mol (kern δ hδ j) v) k x‖ ^ 2 := fun j =>
    integral_finsetSum _ fun k _ => (hfm k j).norm.integrable_sq
  have e2 : ∫ x in K, ∑ k, ‖g k x‖ ^ 2 = ∑ k, ∫ x in K, ‖g k x‖ ^ 2 :=
    integral_finsetSum _ fun k _ => (hg k).norm.integrable_sq
  rw [e2]
  have tR := (tendsto_R H1 hδ hζc.isCompact).const_mul (4 * pwC n lam M Bz B1 / (3 * lam))
  refine le_of_tendsto_of_tendsto tsum tR (Eventually.of_forall fun j => ?_)
  show ∑ k, ∫ x in K, ‖d1 (mol (kern δ hδ j) v) k x‖ ^ 2 ≤ _
  rw [← e1 j]
  have hΦc : Continuous fun x => ∑ k, ‖d1 (mol (kern δ hδ j) v) k x‖ ^ 2 :=
    continuous_finsetSum _ fun k _ => (contDiff_d1_top (hw j) k).continuous.norm.pow 2
  exact (setInt_le_cutoff hζ hζc hK hζK hΦc fun x => Finset.sum_nonneg fun k _ => by positivity).trans
    (single_estimate H1 hδ hζ hζc hM0 hM hBz hB1 hz hdz hlam hc hO j)

end LocalCalderon.Thm21.IH
