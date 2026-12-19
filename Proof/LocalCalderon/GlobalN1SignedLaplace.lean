module

public import Proof.LocalCalderon.GlobalN1CollarGlue
public import Proof.LocalCalderon.Magnetic
import Proof.LocalCalderon.GlobalN1Principal
import Proof.LocalCalderon.GlobalT5
import Proof.LocalCalderon.GlobalG2
import Proof.LocalCalderon.GlobalT1FormPhi
import Proof.LocalCalderon.GlobalN10BoundaryGauge
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

@[expose] public section
noncomputable section
namespace LocalCalderon.GlobalN1

open Set Filter MeasureTheory Matrix
open LocalCalderon.Global LocalCalderon.Global.Cap
open scoped ContDiff Manifold Topology

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
    [MeasurableSpace M] [BorelSpace M]

local notation "J" => 𝓡∂ (m + 1)
local notation "Rr" => 𝓘(ℝ, ℝ)
local notation "Cc" => 𝓘(ℝ, ℂ)

/-- Volume-weighted components of the gradient in the signed chart. -/
def signedLaplaceFlux (G : E (m + 1) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (C : E (m + 1) → ℝ) (i : Fin (m + 1)) (y : E (m + 1)) : ℝ :=
  Real.sqrt (G y).det * ∑ j, (G y)⁻¹ i j * fderiv ℝ C y (axis j)

/-- Divergence form of the Laplacian evaluated on signed coordinate reads. -/
def signedLaplace (G : E (m + 1) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (C : E (m + 1) → ℝ) (y : E (m + 1)) : ℝ :=
  (∑ i, fderiv ℝ (signedLaplaceFlux G C i) y (axis i)) / Real.sqrt (G y).det

private theorem signedLaplaceFlux_smooth
    {G : E (m + 1) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {C : E (m + 1) → ℝ} {O : Set (E (m + 1))} (hO : IsOpen O)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun y => G y i j) O)
    (hP : ∀ y ∈ O, (G y).PosDef)
    (hC : ContDiffOn ℝ ∞ C O) (i : Fin (m + 1)) :
    ContDiffOn ℝ ∞ (signedLaplaceFlux G C i) O := by
  intro y hy
  have hGy (i j) := (hG i j).contDiffAt (hO.mem_nhds hy)
  have hdet := (hP y hy).det_pos
  have hd := (ContDiffAt.matrix_det hGy).sqrt hdet.ne'
  refine (hd.mul (ContDiffAt.sum fun j _ => ?_)).contDiffWithinAt
  exact (Global.T1Form.contDiffAt_inv_entry hGy hdet i j).mul
    (((hC.fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const).contDiffAt (hO.mem_nhds hy))


private theorem weak_signedLaplace
    (D : ProductBoundaryChart (m + 1) M) (g : Metric (m + 1) M)
    {c : M → ℝ} (hc : ContMDiff J Rr ∞ c)
    {G : E (m + 1) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {C : E (m + 1) → ℝ} {O : Set (E (m + 1))} (hO : IsOpen O)
    (hGe : EqOn G (modelChartGramWithin g D) (O ∩ modelChartTarget D))
    (hC : ContDiffOn ℝ ∞ C O)
    (hCe : EqOn C (c ∘ modelChartInverse D) (O ∩ modelChartTarget D))
    {a : E (m + 1) → ℝ} (ha : ContDiff ℝ ∞ a) (haC : HasCompactSupport a)
    (has : tsupport a ⊆ O ∩ modelChartInterior D) :
    (∫ y, a y * (Real.sqrt (G y).det * laplace g c (modelChartInverse D y))) =
      -(∫ y, ∑ i, fderiv ℝ a y (axis i) * signedLaplaceFlux G C i y) := by
  let V := O ∩ modelChartInterior D
  have hV : IsOpen V := hO.inter (isOpen_modelChartInterior D)
  have hVT : V ⊆ O ∩ modelChartTarget D :=
    fun _ hy => ⟨hy.1, modelChartInterior_mem_target D hy.2⟩
  let Ac (y : E (m + 1)) : ℂ := a y
  let Cc' (y : E (m + 1)) : ℂ := C y
  have hAc : ContDiff ℝ ∞ Ac := Complex.ofRealCLM.contDiff.comp ha
  have hAs : tsupport Ac ⊆ tsupport a := closure_mono (by
    intro y hy
    simpa [Ac, Function.mem_support] using hy)
  obtain ⟨u, hu, hus, hur⟩ := exists_testTrace_of_modelChart (D := D) (G := Set.univ)
    (fun _ _ => mem_univ _) hAc (haC.mono' fun y hy => hAs (subset_tsupport _ hy))
    (fun y hy => (has (hAs hy)).2.1)
  let v (x : M) := (u x).re
  have hv : ContMDiff J Rr ∞ v := Complex.reCLM.contDiff.contMDiff.comp hu.1
  have hvr : EqOn a (v ∘ modelChartInverse D) (modelChartTarget D) := by
    intro y hy
    exact congrArg Complex.re (hur hy)
  have hv0 : ∀ x ∉ D.coord.source, v x = 0 := fun x hx => by
    simp [v, image_eq_zero_of_notMem_tsupport (fun ht => hx (hus ht))]
  have hvb (x : (J).boundary M) : v x = 0 := by
    by_cases hx : (x : M) ∈ D.coord.source
    · let y := (splitL (m + 1)).symm (D.coord x)
      have hy : y ∈ modelChartTarget D := by
        change splitL (m + 1) y ∈ D.coord.target
        simpa only [y, ContinuousLinearEquiv.apply_symm_apply] using D.coord.map_source hx
      have hy0 : y 0 = 0 := by
        rw [← splitL_apply_snd, show splitL (m + 1) y = D.coord x from
          (splitL (m + 1)).apply_symm_apply _]
        exact productChart_height_zero_of_boundary D hx x.2
      have hxy : modelChartInverse D y = x := by
        change D.coord.symm (splitL (m + 1) y) = _
        rw [(splitL (m + 1)).apply_symm_apply, D.coord.left_inv hx]
      rw [← hxy, ← show a y = v (modelChartInverse D y) from hvr hy]
      exact image_eq_zero_of_notMem_tsupport (fun hs => (ne_of_gt (has hs).2.2) hy0)
    · exact hv0 x hx
  let μ := tauCetiVolume g
  have hμ : MetricVolume g μ := G2.metricVolume_tauCetiVolume g
  have hactual := integral_green_first_real g hμ
    (hv.of_le (by simp)) (hc.of_le (by simp))
  have hc' : ContMDiff J Cc ∞ (fun x => (c x : ℂ)) :=
    Complex.ofRealCLM.contDiff.contMDiff.comp hc
  let K (y : E (m + 1)) := Matrix.of (fun i j : Fin (m + 1) =>
    (Real.sqrt (G y).det * (G y)⁻¹ i j : ℝ) : Fin (m + 1) → Fin (m + 1) → ℝ)
  let Kc (y : E (m + 1)) := (K y).map Complex.ofReal
  have hM (y : E (m + 1)) (hy : y ∈ V) : G y = modelChartGram g D y :=
    (hGe (hVT hy)).trans (modelChartGram_eq_modelChartGramWithin g D hy.2).symm
  have hweak := greenPair_eq_signed_magneticFlux D hμ (0 : Form (m + 1) M) (0 : M → ℂ)
    hu.1 hc' hus hV (fun y hy => hy.2.1) (hAs.trans has) hur
    (U := Ac) (V := Cc') (fun y hy => congrArg Complex.ofReal (hCe (hVT hy.1)))
    (ρ := fun y => (Real.sqrt (G y).det : ℂ)) (K := Kc)
    (As := 0) (Qs := 0) (fun y hy => by rw [hM y hy.1])
    (fun y hy i j => by simp [Kc, K, hM y hy.1])
    (fun y hy i => by simp [modelChartMagnetic]) (fun _ _ => rfl)
  have hGreen := T5.greenPair_zero_smooth (u := u) hμ hu.1
    (Filter.Eventually.of_forall fun _ => rfl) hc
  let F (y : E (m + 1)) := ∑ i, fderiv ℝ a y (axis i) * signedLaplaceFlux G C i y
  have hpartial (b : E (m + 1) → ℝ) (i : Fin (m + 1)) (y : E (m + 1))
      (hb : DifferentiableAt ℝ b y) :
      partialD i (fun x => (b x : ℂ)) y = (fderiv ℝ b y (axis i) : ℂ) := by
    exact congrArg (fun L : E (m + 1) →L[ℝ] ℂ => L (axis i))
      (Complex.ofRealCLM.hasFDerivAt.comp y hb.hasFDerivAt).fderiv
  have hF0 (y : E (m + 1)) (hy : y ∉ tsupport a) : F y = 0 := by
    simp [F, fderiv_of_notMem_tsupport ℝ hy]
  have hcoord : greenPair g μ (0 : Form (m + 1) M) (0 : M → ℂ) u (dform u)
      (fun x => (c x : ℂ)) = ((∫ y, F y : ℝ) : ℂ) := by
    rw [hweak, ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := G9.up) (fun y hy => hF0 y (fun hy' => hy (has hy').2.2)), ← integral_complex_ofReal]
    apply setIntegral_congr_fun G9.isOpen_up.measurableSet
    intro y hy
    by_cases hys : y ∈ tsupport a
    · have hyV := has hys
      have hcD : DifferentiableAt ℝ C y :=
        ((hC.differentiableOn (by simp)) y hyV.1)
          |>.differentiableAt (hO.mem_nhds hyV.1)
      simp only [Pi.zero_apply, mul_zero, zero_mul, add_zero, sub_zero, magneticDensityFlux,
        Kc, K, Matrix.map_apply, Matrix.of_apply, Ac, Cc',
        hpartial _ _ _ (ha.differentiable (by simp) y), hpartial _ _ _ hcD,
        F, signedLaplaceFlux, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    · have hn : y ∉ tsupport Ac := fun h => hys (hAs h)
      simp [magneticDensityFlux, partialD, fderiv_of_notMem_tsupport ℝ hn, hF0 y hys]
  have hreal : (∫ y, F y) = ∫ x, g.inner x (grad g v x) (grad g c x) ∂μ := by
    rw [hcoord] at hGreen
    simpa only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, one_mul, sub_zero, add_zero, v] using
        congrArg Complex.re hGreen
  have hlap := N10.laplace_eq_T6 g hc
  simp only [hvb, zero_mul, integral_zero, add_zero] at hactual
  change (∫ x, v x * T6.lap g c x ∂μ) = _ at hactual
  rw [← funext hlap] at hactual
  rw [hreal, ← hactual]
  let P (x : M) := v x * laplace g c x
  change _ = ∫ x, P x ∂μ
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D.coord.source)
    (fun x hx => by simp [P, hv0 x hx]), integral_metricVolume_productChart hμ D P,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := modelChartInterior D)
      (fun y hy => by simp [image_eq_zero_of_notMem_tsupport (fun ht => hy (has ht).2)])]
  apply setIntegral_congr_fun (isOpen_modelChartInterior D).measurableSet
  intro y hy
  have hread : v (modelChartInverse D y) = a y := (hvr (modelChartInterior_mem_target D hy)).symm
  change _ = Real.sqrt (modelChartGram g D y).det * P (modelChartInverse D y)
  by_cases hyst : y ∈ tsupport a
  · simp only [P, hread, hM y (has hyst)]
    ring
  · simp [P, hread, image_eq_zero_of_notMem_tsupport hyst]


private theorem integral_signedLaplace_parts
    {G : E (m + 1) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {C : E (m + 1) → ℝ} {O : Set (E (m + 1))} (hO : IsOpen O)
    (hF : ∀ i, ContDiffOn ℝ ∞ (signedLaplaceFlux G C i) O)
    {a : E (m + 1) → ℝ} (ha : ContDiff ℝ ∞ a) (haC : HasCompactSupport a)
    (has : tsupport a ⊆ O) :
    (∫ y, ∑ i, fderiv ℝ a y (axis i) * signedLaplaceFlux G C i y) =
      -(∫ y, a y * ∑ i, fderiv ℝ (signedLaplaceFlux G C i) y (axis i)) := by
  classical
  have hprod {b f : E (m + 1) → ℝ} (hb : Continuous b) (hbC : HasCompactSupport b)
      (hbs : tsupport b ⊆ O) (hf : ContinuousOn f O) :
      Integrable (fun y => b y * f y) := by
    have hc : Continuous (fun y => b y * f y) := by
      apply continuous_iff_continuousAt.mpr
      intro y
      by_cases hy : y ∈ O
      · exact hb.continuousAt.mul (hf.continuousAt (hO.mem_nhds hy))
      · apply continuousAt_const (y := (0 : ℝ)) |>.congr
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun hs => hy (hbs hs))]
          with z hz
        simp [hz]
    exact hc.integrable_of_hasCompactSupport hbC.mul_right
  have hdf (i : Fin (m + 1)) :
      ContinuousOn (fun y => fderiv ℝ (signedLaplaceFlux G C i) y (axis i)) O :=
    (((hF i).fderiv_of_isOpen hO (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiffOn_const).continuousOn
  rw [show (fun y => a y * ∑ i, fderiv ℝ (signedLaplaceFlux G C i) y (axis i)) =
    fun y => ∑ i, a y * fderiv ℝ (signedLaplaceFlux G C i) y (axis i) from
    funext fun y => Finset.mul_sum ..]
  rw [integral_finsetSum, integral_finsetSum, ← Finset.sum_neg_distrib]
  · refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨L, hL⟩ := (ha.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).lipschitzWith_of_hasCompactSupport haC one_ne_zero
    simpa only [(ha.differentiable (by simp) _).lineDeriv_eq_fderiv] using
      TauCeti.integral_lineDeriv_mul_eq_neg_of_contDiffOn (μ := volume) hO
        ((hF i).of_le (by simp)) hL haC has (axis i)
  · intro i _
    exact hprod ha.continuous haC has (hdf i)
  · intro i _
    exact hprod ((ha.continuous_fderiv (by simp)).clm_apply continuous_const)
      (haC.fderiv_apply ℝ _) ((tsupport_fderiv_apply_subset ℝ _).trans has) (hF i).continuousOn


/-- The signed Euclidean formula agrees with the intrinsic Laplacian, also on
the face of the boundary chart. -/
theorem signed_chart_laplace
    (D : ProductBoundaryChart (m + 1) M) (g : Metric (m + 1) M)
    {c : M → ℝ} (hc : ContMDiff J Rr ∞ c)
    {G : E (m + 1) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {C : E (m + 1) → ℝ} {O : Set (E (m + 1))} (hO : IsOpen O)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun y => G y i j) O)
    (hP : ∀ y ∈ O, (G y).PosDef)
    (hGe : EqOn G (modelChartGramWithin g D) (O ∩ modelChartTarget D))
    (hC : ContDiffOn ℝ ∞ C O)
    (hCe : EqOn C (c ∘ modelChartInverse D) (O ∩ modelChartTarget D)) :
    EqOn (laplace g c ∘ modelChartInverse D) (signedLaplace G C) (O ∩ modelChartTarget D) := by
  let V := O ∩ modelChartInterior D
  let S := O ∩ modelChartTarget D
  let A (y : E (m + 1)) := Real.sqrt (G y).det * laplace g c (modelChartInverse D y)
  let B (y : E (m + 1)) := ∑ i, fderiv ℝ (signedLaplaceFlux G C i) y (axis i)
  have hV : IsOpen V := hO.inter (isOpen_modelChartInterior D)
  have hVS : V ⊆ S := fun _ hy => ⟨hy.1, modelChartInterior_mem_target D hy.2⟩
  have hFs := signedLaplaceFlux_smooth hO hG hP hC
  have hAs : ContinuousOn A S := by
    have hd : ContinuousOn (fun y => (G y).det) O := by
      intro y hy
      exact (ContDiffAt.matrix_det
        (fun i j => (hG i j).contDiffAt (hO.mem_nhds hy))).continuousAt.continuousWithinAt
    exact (hd.sqrt.mono inter_subset_left).mul
      ((N10.continuous_laplace g hc).comp_continuousOn
        (modelChartInverse_contMDiffOn D).continuousOn |>.mono inter_subset_right)
  have hBs : ContinuousOn B S :=
    (ContDiffOn.sum (fun i _ => ((hFs i).fderiv_of_isOpen hO
      (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiffOn_const)).continuousOn.mono
      inter_subset_left
  have he : EqOn A B V := by
    refine eqOn_of_squared_test_pairings hV (subset_univ V) (hAs.mono hVS) (hBs.mono hVS) ?_
    intro a ha haC hsa
    rw [Measure.restrict_univ]
    have hs2 : tsupport (fun y => a y ^ 2) ⊆ V :=
      (closure_mono (show Function.support (fun y => a y ^ 2) ⊆ Function.support a from
        fun y hy hz => hy (by simp [hz]))).trans hsa
    have hC2 : HasCompactSupport (fun y => a y ^ 2) :=
      haC.mono' (fun y hy => subset_tsupport _ (fun hz => hy (by simp [hz])))
    have h1 := weak_signedLaplace D g hc hO hGe hC hCe
      (ha.pow 2) hC2 hs2
    have h2 := integral_signedLaplace_parts hO hFs
      (ha.pow 2) hC2 (hs2.trans inter_subset_left)
    exact h1.trans (by rw [h2, neg_neg])
  intro y hy
  have hycl : y ∈ closure V := by
    have ht : y ∈ splitL (m + 1) ⁻¹' D.ambient ∩ halfSpace (m + 1) :=
      (modelChartTarget_eq D) ▸ hy.2
    let γ (t : ℝ) := y + t • (axis (0 : Fin (m + 1)) : E (m + 1))
    have hγ : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have hγ₀ : γ 0 = y := by simp [γ]
    have hγlim : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 y) := by
      rw [← hγ₀]
      exact hγ.continuousAt.continuousWithinAt
    have hOpen : IsOpen (O ∩ splitL (m + 1) ⁻¹' D.ambient) :=
      hO.inter (D.open_ambient.preimage (splitL (m + 1)).continuous)
    have htop := hγlim.eventually (hOpen.mem_nhds ⟨hy.1, ht.1⟩)
    have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
    have : (𝓝[>] (0 : ℝ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioi]; exact le_rfl)
    apply mem_closure_of_tendsto hγlim
    filter_upwards [htop, hpos] with t htt htp
    refine ⟨htt.1, htt.2, ?_⟩
    change 0 < (y + t • (axis (0 : Fin (m + 1)) : E (m + 1))) 0
    have hy0 : 0 ≤ y 0 := ht.2
    simpa [axis] using add_pos_of_nonneg_of_pos hy0 htp
  have : (𝓝[V] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hycl
  have hb : A y = B y := by
    have h₁ := (hAs y hy).mono hVS
    have h₂ := (hBs y hy).mono hVS
    exact tendsto_nhds_unique h₁ (h₂.congr'
      (mem_of_superset self_mem_nhdsWithin (fun z hz => (he hz).symm)))
  have hp := (Real.sqrt_pos.2 (hP y hy.1).det_pos).ne'
  exact (eq_div_iff hp).2 (by simpa [A, B, mul_comm] using hb)

end LocalCalderon.GlobalN1
