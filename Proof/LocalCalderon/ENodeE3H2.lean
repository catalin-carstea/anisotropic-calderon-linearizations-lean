module
public import Proof.LocalCalderon.ENodeE3Approx
public import TauCeti.Analysis.Sobolev.Mollification.Interior
public import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import Mathlib

/-! Smooth approximation of cut-off very weak solutions (E3), and smooth cutoffs. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Topology ENNReal Convolution Manifold
variable {n : ℕ}

/-- `L.app` only sees the germ. -/
theorem e3_app_congr (L : Op n) {f g : E n → ℂ} {x : E n} (h : f =ᶠ[𝓝 x] g) :
    L.app f x = L.app g x := by
  have h1 : fderiv ℝ f =ᶠ[𝓝 x] fderiv ℝ g := h.fderiv
  simp only [Op.app, Op.jet, h.eq_of_nhds, h1.eq_of_nhds, h1.fderiv_eq]

/-- Mollified zero extension. -/
def e3_molI {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (phi : ContDiffBump (0 : E n))
    (O' : Set (E n)) (f : E n → F) : E n → F :=
  phi.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] O'.indicator f

theorem e3_fderiv_mol {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (O' : Opens (E n)) {u : E n → F} {U : E n → E n →L[ℝ] F}
    (h : TauCeti.HasWeakFDerivOn volume O' u U)
    (hu : MemLp u 2 (volume.restrict (O' : Set (E n))))
    (hU : MemLp U 2 (volume.restrict (O' : Set (E n))))
    (phi : ContDiffBump (0 : E n)) {x : E n} (hx : Metric.closedBall x phi.rOut ⊆ O') :
    fderiv ℝ (e3_molI phi O' u) x = e3_molI phi O' U x := by
  have h1 := h.fderiv_indicator_convolution_normed hu hU (by norm_num) (by norm_num) phi x hx
  rw [convolution_flip, convolution_flip] at h1
  exact h1

theorem e3_tendsto_molF {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {O' : Set (E n)} (hO' : MeasurableSet O') {f : E n → F}
    (hf : MemLp f 2 (volume.restrict O'))
    {phi : ℕ → ContDiffBump (0 : E n)} (hphi : Tendsto (fun j => (phi j).rOut) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (e3_molI (phi j) O' f - O'.indicator f) 2 volume) atTop (𝓝 0) := by
  have hf' : MemLp (O'.indicator f) 2 volume :=
    (memLp_indicator_iff_restrict hO'.nullMeasurableSet).2 hf
  exact TauCeti.tendsto_eLpNorm_normed_convolution_sub (by norm_num) hphi hf'

theorem e3_contDiff_molI {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {O' : Set (E n)} (hO' : MeasurableSet O') {f : E n → F}
    (hf : MemLp f 2 (volume.restrict O')) (phi : ContDiffBump (0 : E n)) :
    ContDiff ℝ ∞ (e3_molI phi O' f) := by
  have hf' : MemLp (O'.indicator f) 2 volume :=
    (memLp_indicator_iff_restrict hO'.nullMeasurableSet).2 hf
  exact phi.hasCompactSupport_normed.contDiff_convolution_left _ phi.contDiff_normed
      (hf'.locallyIntegrable (by norm_num))

theorem e3_aesm_molF {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {O' : Set (E n)} (hO' : MeasurableSet O') {f : E n → F}
    (hf : MemLp f 2 (volume.restrict O')) (phi : ContDiffBump (0 : E n)) :
    AEStronglyMeasurable (e3_molI phi O' f - O'.indicator f) volume := by
  have hf' : MemLp (O'.indicator f) 2 volume :=
    (memLp_indicator_iff_restrict hO'.nullMeasurableSet).2 hf
  exact (e3_contDiff_molI hO' hf phi).continuous.aestronglyMeasurable.sub hf'.aestronglyMeasurable

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **H² approximation** of a cut-off very weak solution by smooth functions supported in the
support of the cutoff, with `L`-image tending to zero where the cutoff is one. -/
theorem e3_h2_approx (L : Op n) (Ω : Opens (E n)) (hL : L.Admissible Ω) (w : E n → ℂ)
    (hw : VeryWeakSol L Ω w (fun _ => 0)) (ζ : E n → ℝ) (hζ : ContDiff ℝ ∞ ζ)
    (hζc : HasCompactSupport ζ) (hζΩ : tsupport ζ ⊆ Ω) (V : Set (E n)) (hV : IsOpen V)
    (hVζ : ∀ x ∈ V, ζ x = 1) :
    ∃ ψ : ℕ → E n → ℂ, (∀ k, ContDiff ℝ ∞ (ψ k)) ∧ (∀ k, tsupport (ψ k) ⊆ tsupport ζ) ∧
      Tendsto (fun k => eLpNorm (fun x => ψ k x - (ζ x : ℂ) * w x) 2 volume) atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (L.app (ψ k)) 2 (volume.restrict V)) atTop (𝓝 0) := by
  set K := tsupport ζ with hKdef
  have hK : IsCompact K := hζc
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open Ω.isOpen hζΩ
  let O' : Opens (E n) := ⟨Metric.thickening δ K, Metric.isOpen_thickening⟩
  have hO'm : MeasurableSet (O' : Set (E n)) := O'.isOpen.measurableSet
  have hcc : IsCompact (Metric.cthickening δ K) := hK.cthickening
  have hO'sub : (O' : Set (E n)) ⊆ Metric.cthickening δ K :=
    Metric.thickening_subset_cthickening _ _
  have hO'Ω : (O' : Set (E n)) ⊆ Ω := hO'sub.trans hδΩ
  have hO'le : O' ≤ Ω := hO'Ω
  have hVK : V ⊆ K := fun x hx => subset_tsupport _ (by simp [hVζ x hx])
  have hVO : V ⊆ O' := hVK.trans (Metric.self_subset_thickening hδ _)
  obtain ⟨Dw, D2w, hH2, hjet⟩ :=
    interiorH2 n L Ω hL w (fun _ => 0) (fun K _ _ => MemLp.zero) hw
  obtain ⟨⟨hwl, hDwl, hwD⟩, hD2l, hD2D⟩ := hH2
  have hres : volume.restrict (O' : Set (E n)) ≤ volume.restrict (Metric.cthickening δ K) :=
    Measure.restrict_mono hO'sub le_rfl
  have hw2 : MemLp w 2 (volume.restrict O') := (hwl _ hδΩ hcc).mono_measure hres
  have hDw2 : MemLp Dw 2 (volume.restrict O') := (hDwl _ hδΩ hcc).mono_measure hres
  have hD2w2 : MemLp D2w 2 (volume.restrict O') := (hD2l _ hδΩ hcc).mono_measure hres
  have hwD' : TauCeti.HasWeakFDerivOn volume O' w Dw := hwD.mono hO'le
  have hDD' : TauCeti.HasWeakFDerivOn volume O' Dw D2w := hD2D.mono hO'le
  -- the mollifiers
  have hδ4 : 0 < δ / 4 := by positivity
  let phi : ℕ → ContDiffBump (0 : E n) := fun j => IH.bumpSeq (δ / 4) hδ4 j
  have hphi : Tendsto (fun j => (phi j).rOut) atTop (𝓝 0) := IH.bumpSeq_tendsto _ hδ4
  have hball : ∀ j, ∀ x ∈ K, Metric.closedBall x (2 * (phi j).rOut) ⊆ O' := by
    intro j x hx y hy
    have hr : (phi j).rOut ≤ δ / 4 := IH.bumpSeq_rOut_le _ hδ4 j
    have hy' : dist y x < δ := by
      rw [Metric.mem_closedBall] at hy; linarith
    exact Metric.ball_subset_thickening hx δ (Metric.mem_ball.2 hy')
  let conv : ℕ → (E n → ℂ) → E n → ℂ := fun j f => e3_molI (phi j) (O' : Set (E n)) f
  have hwI : MemLp ((O' : Set (E n)).indicator w) 2 volume :=
    (memLp_indicator_iff_restrict hO'm.nullMeasurableSet).2 hw2
  have hconv : ∀ j, ContDiff ℝ ∞ (conv j w) := fun j => e3_contDiff_molI hO'm hw2 (phi j)
  let ψ : ℕ → E n → ℂ := fun j x => (ζ x : ℂ) * conv j w x
  have hζC : ContDiff ℝ ∞ (fun x => (ζ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hζ
  refine ⟨ψ, fun j => hζC.mul (hconv j), fun j => ?_, ?_, ?_⟩
  · -- support
    refine closure_mono fun x hx => ?_
    by_contra h
    exact hx (by simp [ψ, show ζ x = 0 from by simpa using h])
  · -- L² convergence
    obtain ⟨M, hM⟩ := hζ.continuous.bounded_above_of_compact_support hζc
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    have hbd : ∀ j, eLpNorm (fun x => ψ j x - (ζ x : ℂ) * w x) 2 volume ≤
        ENNReal.ofReal M * eLpNorm (conv j w - (O' : Set (E n)).indicator w) 2 volume := by
      intro j
      apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      · have h1 : AEStronglyMeasurable (fun x => ψ j x - (ζ x : ℂ) * (O' : Set (E n)).indicator w x)
            volume :=
          ((hζC.mul (hconv j)).continuous.aestronglyMeasurable).sub
            (hζC.continuous.aestronglyMeasurable.mul hwI.aestronglyMeasurable)
        refine h1.congr (ae_of_all _ fun x => ?_)
        by_cases hx : x ∈ (O' : Set (E n))
        · simp [indicator_of_mem hx]
        · have hζx : ζ x = 0 := by
            by_contra h0
            exact hx (Metric.self_subset_thickening hδ _ (subset_tsupport _ h0))
          simp [ψ, hζx]
      · refine ae_of_all _ fun x => ?_
        by_cases hx : x ∈ (O' : Set (E n))
        · simp only [ψ, Pi.sub_apply, indicator_of_mem hx, ← mul_sub, norm_mul]
          exact mul_le_mul_of_nonneg_right (by simpa using hM x) (norm_nonneg _)
        · have hζx : ζ x = 0 := by
            by_contra h0
            exact hx (Metric.self_subset_thickening hδ _ (subset_tsupport _ h0))
          simp [ψ, hζx]
          positivity
    have ht := ENNReal.Tendsto.const_mul (e3_tendsto_molF hO'm hw2 hphi)
      (Or.inr ENNReal.ofReal_ne_top) (a := ENNReal.ofReal M)
    rw [mul_zero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => bot_le) hbd
  · -- the operator
    have hδ2 : 0 < δ / 2 := by positivity
    set N : Set (E n) := Metric.thickening (δ / 2) K with hNdef
    have hNo : IsOpen N := Metric.isOpen_thickening
    have hVN : V ⊆ N := hVK.trans (Metric.self_subset_thickening hδ2 _)
    have hVΩ : V ⊆ Ω := hVO.trans hO'Ω
    have hballN : ∀ j, ∀ x ∈ N, Metric.closedBall x (phi j).rOut ⊆ O' := by
      intro j x hx y hy
      obtain ⟨z, hz, hxz⟩ := Metric.mem_thickening_iff.1 hx
      have hr : (phi j).rOut ≤ δ / 4 := IH.bumpSeq_rOut_le _ hδ4 j
      rw [Metric.mem_closedBall] at hy
      exact Metric.mem_thickening_iff.2 ⟨z, hz, by linarith [dist_triangle y x z]⟩
    let cD : ℕ → E n → (E n →L[ℝ] ℂ) := fun j => e3_molI (phi j) (O' : Set (E n)) Dw
    let cD2 : ℕ → E n → (E n →L[ℝ] E n →L[ℝ] ℂ) := fun j => e3_molI (phi j) (O' : Set (E n)) D2w
    have hd1 : ∀ j, ∀ x ∈ N, fderiv ℝ (conv j w) x = cD j x := fun j x hx =>
      e3_fderiv_mol O' hwD' hw2 hDw2 (phi j) (hballN j x hx)
    have hd2 : ∀ j, ∀ x ∈ N, fderiv ℝ (fderiv ℝ (conv j w)) x = cD2 j x := by
      intro j x hx
      have hev : fderiv ℝ (conv j w) =ᶠ[𝓝 x] cD j :=
        Filter.eventually_of_mem (hNo.mem_nhds hx) (hd1 j)
      rw [hev.fderiv_eq]
      exact e3_fderiv_mol O' hDD' hDw2 hD2w2 (phi j) (hballN j x hx)
    have happ : ∀ j, ∀ x ∈ V, L.app (ψ j) x = L.jet (conv j w) (cD j) (cD2 j) x := by
      intro j x hx
      have hg : ψ j =ᶠ[𝓝 x] conv j w :=
        Filter.eventually_of_mem (hV.mem_nhds hx) (fun y hy => by simp [ψ, hVζ y hy])
      rw [e3_app_congr L hg]
      simp only [Op.app, Op.jet, hd1 j x (hVN hx), hd2 j x (hVN hx)]
    have hjetV : ∀ᵐ x ∂(volume.restrict V), L.jet w Dw D2w x = 0 :=
      ae_restrict_of_ae_restrict_of_subset hVΩ hjet
    -- coefficient bounds on `K`
    have hKΩ : K ⊆ Ω := hζΩ
    choose Ca hCa using fun i k =>
      hK.exists_bound_of_continuousOn ((hL.1 i k).continuousOn.mono hKΩ)
    choose Cb hCb using fun i =>
      hK.exists_bound_of_continuousOn ((hL.2.1 i).continuousOn.mono hKΩ)
    obtain ⟨Cc, hCc⟩ := e3_linfloc_bound hL.2.2.1 hK hKΩ
    set A : ℝ := (∑ i, ∑ k, |Ca i k|) + (∑ i, |Cb i|) + |Cc| with hAdef
    have hA0 : 0 ≤ A := by positivity
    have hAa : ∀ x ∈ K, ∀ i k, ‖L.a x i k‖ ≤ A := by
      intro x hx i k
      have h1 : |Ca i k| ≤ ∑ k', |Ca i k'| :=
        Finset.single_le_sum (f := fun k' => |Ca i k'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
      have h2 : ∑ k', |Ca i k'| ≤ ∑ i', ∑ k', |Ca i' k'| :=
        Finset.single_le_sum (f := fun i' => ∑ k', |Ca i' k'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      have h3 : 0 ≤ ∑ i, |Cb i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith [hCa i k x hx, le_abs_self (Ca i k), abs_nonneg Cc]
    have hAb : ∀ x ∈ K, ∀ i, ‖L.b x i‖ ≤ A := by
      intro x hx i
      have h1 : |Cb i| ≤ ∑ i', |Cb i'| :=
        Finset.single_le_sum (f := fun i' => |Cb i'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      have h3 : 0 ≤ ∑ i, ∑ k, |Ca i k| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith [hCb i x hx, le_abs_self (Cb i), abs_nonneg Cc]
    have hAc : ∀ᵐ x ∂(volume.restrict V), ‖L.c x‖ ≤ A := by
      have := ae_restrict_of_ae_restrict_of_subset hVK hCc
      filter_upwards [this] with x hx
      have h3 : 0 ≤ ∑ i, ∑ k, |Ca i k| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      have h4 : 0 ≤ ∑ i, |Cb i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith [le_abs_self Cc]
    -- the errors
    let e0 : ℕ → E n → ℂ := fun j => conv j w - (O' : Set (E n)).indicator w
    let e1 : ℕ → E n → (E n →L[ℝ] ℂ) := fun j => cD j - (O' : Set (E n)).indicator Dw
    let e2 : ℕ → E n → (E n →L[ℝ] E n →L[ℝ] ℂ) := fun j => cD2 j - (O' : Set (E n)).indicator D2w
    have he0 : Tendsto (fun j => eLpNorm (e0 j) 2 volume) atTop (𝓝 0) :=
      e3_tendsto_molF hO'm hw2 hphi
    have he1 : Tendsto (fun j => eLpNorm (e1 j) 2 volume) atTop (𝓝 0) :=
      e3_tendsto_molF hO'm hDw2 hphi
    have he2 : Tendsto (fun j => eLpNorm (e2 j) 2 volume) atTop (𝓝 0) :=
      e3_tendsto_molF hO'm hD2w2 hphi
    have hm0 : ∀ j, AEStronglyMeasurable (e0 j) volume := fun j => e3_aesm_molF hO'm hw2 (phi j)
    have hm1 : ∀ j, AEStronglyMeasurable (e1 j) volume := fun j => e3_aesm_molF hO'm hDw2 (phi j)
    have hm2 : ∀ j, AEStronglyMeasurable (e2 j) volume := fun j => e3_aesm_molF hO'm hD2w2 (phi j)
    set B : ℝ := A * ((n : ℝ) * n + n + 1) with hBdef
    have hB0 : 0 ≤ B := by positivity
    have hpt : ∀ j, ∀ᵐ x ∂(volume.restrict V),
        ‖L.app (ψ j) x‖ ≤ B * ‖‖e2 j x‖ + ‖e1 j x‖ + ‖e0 j x‖‖ := by
      intro j
      filter_upwards [hjetV, hAc, ae_restrict_mem hV.measurableSet] with x hx hcx hxV
      have hxO : x ∈ (O' : Set (E n)) := hVO hxV
      have hxK : x ∈ K := hVK hxV
      rw [happ j x hxV, ← sub_zero (L.jet (conv j w) (cD j) (cD2 j) x), ← hx, e3_jet_sub]
      have hb := e3_norm_jet_le L (fun y => conv j w y - w y) (fun y => cD j y - Dw y)
        (fun y => cD2 j y - D2w y) x A (hAa x hxK) (hAb x hxK) hcx
      have q0 : e0 j x = conv j w x - w x := by simp [e0, indicator_of_mem hxO]
      have q1 : e1 j x = cD j x - Dw x := by simp [e1, indicator_of_mem hxO]
      have q2 : e2 j x = cD2 j x - D2w x := by simp [e2, indicator_of_mem hxO]
      rw [q0, q1, q2]
      set a2 := ‖cD2 j x - D2w x‖
      set a1 := ‖cD j x - Dw x‖
      set a0 := ‖conv j w x - w x‖
      have h0 : 0 ≤ a0 := by positivity
      have h1 : 0 ≤ a1 := by positivity
      have h2 : 0 ≤ a2 := by positivity
      rw [Real.norm_of_nonneg (by positivity)]
      refine hb.trans ?_
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [hBdef]
      have : ((n : ℝ) * n) * a2 + n * a1 + a0 ≤ ((n : ℝ) * n + n + 1) * (a2 + a1 + a0) := by
        nlinarith [mul_nonneg hn h2, mul_nonneg hn h1, mul_nonneg (mul_nonneg hn hn) h1,
          mul_nonneg (mul_nonneg hn hn) h0, mul_nonneg hn h0]
      calc A * (((n : ℝ) * n) * a2 + n * a1 + a0) ≤ A * (((n : ℝ) * n + n + 1) * (a2 + a1 + a0)) :=
            mul_le_mul_of_nonneg_left this hA0
        _ = A * ((n : ℝ) * n + n + 1) * (a2 + a1 + a0) := by ring
    have hψs : ∀ j, ContDiff ℝ ∞ (ψ j) := fun j => hζC.mul (hconv j)
    have hmeas : ∀ j, AEStronglyMeasurable (L.app (ψ j)) (volume.restrict V) := by
      intro j
      have hc1 : Continuous (fderiv ℝ (ψ j)) := (hψs j).continuous_fderiv (by simp)
      have hc2 : Continuous (fderiv ℝ (fderiv ℝ (ψ j))) :=
        ((hψs j).fderiv_right (m := 1) (by simp)).continuous_fderiv (by simp)
      have hcm : AEStronglyMeasurable L.c (volume.restrict V) :=
        (hL.2.2.1 K hKΩ hK).aestronglyMeasurable.mono_measure (Measure.restrict_mono hVK le_rfl)
      unfold Op.app Op.jet
      refine (((Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
        Finset.aestronglyMeasurable_fun_sum _ fun k _ => ?_).neg).add
        (Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_)).add ?_
      · exact (((hL.1 i k).continuousOn.mono hVΩ).aestronglyMeasurable hV.measurableSet).mul
          ((hc2.clm_apply continuous_const).clm_apply continuous_const).aestronglyMeasurable
      · exact (((hL.2.1 i).continuousOn.mono hVΩ).aestronglyMeasurable hV.measurableSet).mul
          (hc1.clm_apply continuous_const).aestronglyMeasurable
      · exact hcm.mul (hψs j).continuous.aestronglyMeasurable
    have hbound : ∀ j, eLpNorm (L.app (ψ j)) 2 (volume.restrict V) ≤
        ENNReal.ofReal B * (eLpNorm (e2 j) 2 volume + eLpNorm (e1 j) 2 volume +
          eLpNorm (e0 j) 2 volume) := by
      intro j
      refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hmeas j) (hpt j) 2).trans ?_
      gcongr
      refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
      have hs := eLpNorm_add_le (μ := volume) (p := 2)
        (f := fun x => ‖e2 j x‖ + ‖e1 j x‖) (g := fun x => ‖e0 j x‖) (by norm_num)
      have hs' := eLpNorm_add_le (μ := volume) (p := 2)
        (f := fun x => ‖e2 j x‖) (g := fun x => ‖e1 j x‖) (by norm_num)
      rw [eLpNorm_norm (e2 j) (hm2 j), eLpNorm_norm (e1 j) (hm1 j)] at hs'
      rw [eLpNorm_norm _ (hm0 j)] at hs
      exact hs.trans (add_le_add_left hs' _)
    have hlim : Tendsto (fun j => ENNReal.ofReal B * (eLpNorm (e2 j) 2 volume +
        eLpNorm (e1 j) 2 volume + eLpNorm (e0 j) 2 volume)) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul ((he2.add he1).add he0) (a := ENNReal.ofReal B)
        (Or.inr ENNReal.ofReal_ne_top)
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => bot_le) hbound

/-- A smooth cutoff equal to one on an open neighbourhood of a compact subset of an open set. -/
theorem e3_exists_cutoff {K U : Set (E n)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ ζ : E n → ℝ, ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ U ∧
      ∃ V : Set (E n), IsOpen V ∧ K ⊆ V ∧ ∀ x ∈ V, ζ x = 1 := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  have hsub : K ⊆ interior (Metric.cthickening δ K) :=
    (Metric.self_subset_thickening hδ K).trans
      (interior_maximal (Metric.thickening_subset_cthickening _ _) Metric.isOpen_thickening)
  obtain ⟨f, h1, h0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, E n)
    hK.isClosed hsub (n := ⊤)
  have hcc : IsCompact (Metric.cthickening δ K) := hK.cthickening
  have hts : tsupport f ⊆ Metric.cthickening δ K :=
    closure_minimal (fun x hx => by_contra fun h => hx (h0 x h)) Metric.isClosed_cthickening
  obtain ⟨V, hVo, hKV, hV⟩ : ∃ V, IsOpen V ∧ K ⊆ V ∧ ∀ x ∈ V, f x = 1 := by
    rw [eventually_nhdsSet_iff_exists] at h1
    exact h1
  refine ⟨f, contMDiff_iff_contDiff.1 f.contMDiff, hcc.of_isClosed_subset (isClosed_tsupport _) hts,
    hts.trans hδU, V, hVo, hKV, hV⟩

end LocalCalderon.Thm21.Geom
