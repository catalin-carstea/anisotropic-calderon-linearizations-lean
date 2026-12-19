module

public import Proof.LocalCalderon.ENodeSetupIIISource
import Proof.LocalCalderon.ENodeE3Ibp
import Proof.LocalCalderon.ENodeE3Mass
import Proof.LocalCalderon.ENodeE5Ops
import Proof.LocalCalderon.GlobalPatchG5Adm
import Proof.LocalCalderon.GreenJoint
import Proof.LocalCalderon.GlobalG6CoreC
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib

@[expose] public section
noncomputable section

namespace LocalCalderon.Thm21.Geom

open Set MeasureTheory Filter TopologicalSpace
open _root_.LocalCalderon.Thm21.Cross C8.Src
open scoped ContDiff Topology
variable {n : ℕ}

/-- The source obtained by transferring both derivatives to the Green kernel. -/
def caseIISource (C : E n → Matrix (Fin n) (Fin n) ℂ) (G : P n → ℂ) (p : P n) : ℂ :=
  -(∑ i, ∑ k, C p.2 i k * d2 (fun y => G (p.1, y)) i k p.2)

theorem caseII_snd_hessian_eq {D : Set (P n)} (hD : IsOpen D)
    {G : P n → ℂ} (hG : ContDiffOn ℝ ∞ G D) {p : P n} (hp : p ∈ D) (i k : Fin n) :
    d2 (fun y => G (p.1, y)) i k p.2 =
      fderiv ℝ (fderiv ℝ G) p (0, axis i) (0, axis k) := by
  let v (i : Fin n) : P n := (0, axis i)
  have h₁ : ContDiffOn ℝ ∞ (fderiv ℝ G) D := hG.fderiv_of_isOpen hD (by simp)
  have he : (fun y => d1 (fun z => G (p.1, z)) k y) =ᶠ[𝓝 p.2]
      (fun y => fderiv ℝ G (p.1, y) (v k)) := by
    have hevt : ∀ᶠ y in 𝓝 p.2, (p.1, y) ∈ D :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually_mem
        (hD.mem_nhds hp)
    filter_upwards [hevt] with y hy
    have hG' := ((hG.contDiffAt (hD.mem_nhds hy)).differentiableAt
      (by simp)).hasFDerivAt
    have ha := (hasFDerivAt_const (𝕜 := ℝ) p.1 y : HasFDerivAt (fun _ : E n => p.1) 0 y).prodMk
      (hasFDerivAt_id y)
    change fderiv ℝ (fun z => G (p.1, z)) y (axis k) = _
    exact congrArg (fun L : E n →L[ℝ] ℂ => L (axis k)) (hG'.comp y ha).fderiv
  have hB := (((h₁.clm_apply (g := fun _ => v k) contDiffOn_const).contDiffAt
    (hD.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have ha := (hasFDerivAt_const (𝕜 := ℝ) p.1 p.2 : HasFDerivAt (fun _ : E n => p.1) 0 p.2).prodMk
    (hasFDerivAt_id p.2)
  change fderiv ℝ (fun y => d1 (fun z => G (p.1, z)) k y) p.2 (axis i) = _
  rw [he.fderiv_eq]
  calc
    _ = fderiv ℝ (fun z => fderiv ℝ G z (v k)) p (v i) :=
      congrArg (fun L : E n →L[ℝ] ℂ => L (axis i)) (hB.comp p.2 ha).fderiv
    _ = _ := by
      have hdiff := ((h₁.contDiffAt (hD.mem_nhds hp)).differentiableAt (by simp))
      rw [fderiv_clm_apply hdiff (differentiableAt_const _)]
      simp [v]



private theorem caseII_snd_hessian_continuous {D : Set (P n)} (hD : IsOpen D)
    {G : P n → ℂ} (hG : ContDiffOn ℝ ∞ G D) (i k : Fin n) :
    ContinuousOn (fun p : P n => d2 (fun y => G (p.1, y)) i k p.2) D := by
  have h₁ : ContDiffOn ℝ ∞ (fderiv ℝ G) D := hG.fderiv_of_isOpen hD (by simp)
  have h₂ : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ G)) D := h₁.fderiv_of_isOpen hD (by simp)
  exact ((h₂.clm_apply contDiffOn_const).clm_apply contDiffOn_const).continuousOn.congr
    (fun p hp => caseII_snd_hessian_eq hD hG hp i k)

theorem caseII_snd_hessian_le {D : Set (P n)} (hD : IsOpen D)
    {G : P n → ℂ} (hG : ContDiffOn ℝ ∞ G D) {p : P n} (hp : p ∈ D) (i k : Fin n) :
    ‖d2 (fun y => G (p.1, y)) i k p.2‖ ≤ ‖iteratedFDeriv ℝ 2 G p‖ := by
  rw [caseII_snd_hessian_eq hD hG hp]
  have he : ‖fderiv ℝ (fderiv ℝ G) p‖ = ‖iteratedFDeriv ℝ 2 G p‖ := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  have hn (j : Fin n) : ‖((0, axis j) : P n)‖ = 1 := by
    simp [Prod.norm_def, E5.e5_norm_axis']
  calc
    _ ≤ ‖fderiv ℝ (fderiv ℝ G) p (0, axis i)‖ := by
      simpa only [hn, mul_one] using (fderiv ℝ (fderiv ℝ G) p (0, axis i)).le_opNorm (0, axis k)
    _ ≤ ‖fderiv ℝ (fderiv ℝ G) p‖ := by
      simpa only [hn, mul_one] using (fderiv ℝ (fderiv ℝ G) p).le_opNorm (0, axis i)
    _ = _ := he

theorem caseIISource_l2 {U : TopologicalSpace.Opens (E n)}
    {C : E n → Matrix (Fin n) (Fin n) ℂ} (hC : ∀ i k, L2Loc (U : Set (E n)) (fun y => C y i k))
    {G : P n → ℂ} (hG : ContDiffOn ℝ ∞ G (C8.Src.UU U)) :
    L2LocOn (C8.Src.UU U) (caseIISource C G) := by
  intro K hK hKc
  apply MemLp.neg
  apply memLp_finsetSum
  intro i _
  apply memLp_finsetSum
  intro k _
  simpa only [mul_comm] using
    l2Loc_product_mul_snd (C8.Src.UU_sub U) (caseII_snd_hessian_continuous (C8.Src.UU_open U) hG i k) (hC i k) K hK hKc

theorem integrable_caseII_mul [NeZero n] {U : Set (E n)} {c : E n → ℂ}
    (hc : L2Loc U c) {v : E n → ℂ} (hv : Continuous v)
    (hvc : HasCompactSupport v) (hvU : tsupport v ⊆ U) :
    Integrable (fun y => c y * v y) := by
  obtain ⟨B, hB⟩ := hvc.exists_bound_of_continuousOn hv.continuousOn
  have hL := hc _ hvU hvc
  have hM : MemLp (fun y => c y * v y) 2 (volume.restrict (tsupport v)) := by
    refine MemLp.of_le_mul (c := B) hL (hL.aestronglyMeasurable.mul hv.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (isClosed_tsupport _).measurableSet] with y hy
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hB y hy) (norm_nonneg _)
  refine LocalCalderon.G6.integrable_of_memLp_compact hvc hM fun y hy => ?_
  rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]

private theorem caseII_column_ibp [NeZero n] {U : Set (E n)}
    {c : Fin n → E n → ℂ} (hc : ∀ i, L2Loc U (c i))
    (hdiv : ∀ φ : E n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∑ i, ∫ x, c i x * d1 φ i x = 0)
    {w v : E n → ℂ} (hw : ContDiff ℝ ∞ w)
    (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) (hvU : tsupport v ⊆ U) :
    (∑ i, ∫ y, c i y * (w y * d1 v i y)) =
      -(∑ i, ∫ y, c i y * (d1 w i y * v y)) := by
  have hts (i : Fin n) : tsupport (d1 v i) ⊆ U := (IH.tsupport_d1_subset i).trans hvU
  have hi₁ (i : Fin n) : Integrable (fun y => c i y * (w y * d1 v i y)) :=
    integrable_caseII_mul (hc i) (hw.continuous.mul (e3_d1_smooth hv i).continuous)
      (e3_d1_cpt hvc i).mul_left (tsupport_mul_subset_right.trans (hts i))
  have hi₂ (i : Fin n) : Integrable (fun y => c i y * (d1 w i y * v y)) :=
    integrable_caseII_mul (hc i) ((e3_d1_smooth hw i).continuous.mul hv.continuous)
      hvc.mul_left (tsupport_mul_subset_right.trans hvU)
  have hz := hdiv (fun y => w y * v y) (hw.mul hv) hvc.mul_left
    (tsupport_mul_subset_right.trans hvU)
  simp_rw [Thm21.d1_mul (hw.differentiable (by simp) _) (hv.differentiable (by simp) _),
    mul_add, integral_add (hi₂ _) (hi₁ _), Finset.sum_add_distrib] at hz
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hz)

/-- A symmetric distributionally divergence-free tensor transfers both derivatives
from the test function onto a smooth multiplier. -/
theorem caseII_tensor_ibp [NeZero n] {U : Set (E n)}
    {C : E n → Matrix (Fin n) (Fin n) ℂ}
    (hC : ∀ i k, L2Loc U (fun y => C y i k))
    (hCs : ∀ᵐ y ∂volume.restrict U, (C y).transpose = C y)
    (hdiv : ∀ k, ∀ φ : E n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
        ∑ i, ∫ x, C x i k * d1 φ i x = 0)
    {w v : E n → ℂ} (hw : ContDiff ℝ ∞ w)
    (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) (hvU : tsupport v ⊆ U) :
    (∫ y, w y * (-(∑ i, ∑ k, C y i k * d2 v i k y))) =
      ∫ y, (-(∑ i, ∑ k, C y i k * d2 w i k y)) * v y := by
  have hv1 (k : Fin n) := e3_d1_smooth hv k
  have hv1c (k : Fin n) := e3_d1_cpt hvc k
  have hv1U (k : Fin n) : tsupport (d1 v k) ⊆ U := (IH.tsupport_d1_subset k).trans hvU
  have iL (i k : Fin n) : Integrable (fun y => C y i k * (w y * d2 v i k y)) :=
    integrable_caseII_mul (hC i k) (hw.continuous.mul (e3_d1_smooth (hv1 k) i).continuous)
      (e3_d1_cpt (hv1c k) i).mul_left
      (tsupport_mul_subset_right.trans ((IH.tsupport_d1_subset i).trans (hv1U k)))
  have iR (i k : Fin n) : Integrable (fun y => C y i k * (d2 w i k y * v y)) :=
    integrable_caseII_mul (hC i k) ((e3_d1_smooth (e3_d1_smooth hw k) i).continuous.mul hv.continuous)
      hvc.mul_left (tsupport_mul_subset_right.trans hvU)
  have eqL (y : E n) : w y * (-(∑ i, ∑ k, C y i k * d2 v i k y)) =
      -(∑ i, ∑ k, C y i k * (w y * d2 v i k y)) := by
    simp only [mul_neg, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have eqR (y : E n) : (-(∑ i, ∑ k, C y i k * d2 w i k y)) * v y =
      -(∑ i, ∑ k, C y i k * (d2 w i k y * v y)) := by
    simp only [neg_mul, Finset.sum_mul, mul_assoc]
  simp_rw [eqL, eqR, integral_neg, integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ (fun k _ => iL i k)), integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ (fun k _ => iR i k)), integral_finsetSum _ (fun k _ => iL _ k),
    integral_finsetSum _ (fun k _ => iR _ k), neg_inj]
  rw [Finset.sum_comm]
  calc
    (∑ k, ∑ i, ∫ y, C y i k * (w y * d2 v i k y)) =
        ∑ k, -(∑ i, ∫ y, C y i k * (d1 w i y * d1 v k y)) := by
      exact Finset.sum_congr rfl fun k _ =>
        caseII_column_ibp (fun i => hC i k) (hdiv k) hw (hv1 k) (hv1c k) (hv1U k)
    _ = ∑ i, -(∑ k, ∫ y, C y k i * (d1 w i y * d1 v k y)) := by
      simp only [Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      have he := (ae_restrict_iff' (isClosed_tsupport v).measurableSet).mp
        (ae_restrict_of_ae_restrict_of_subset hvU hCs)
      apply integral_congr_ae
      filter_upwards [he] with y hy
      by_cases hm : y ∈ tsupport v
      · rw [show C y i k = C y k i from (congrFun (congrFun (hy hm) i) k).symm]
      · have hz : d1 v k y = 0 := image_eq_zero_of_notMem_tsupport
            (fun hd => hm ((IH.tsupport_d1_subset k) hd))
        simp [hz]
    _ = ∑ i, ∑ k, ∫ y, C y k i * (d2 w k i y * v y) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [caseII_column_ibp (fun k => hC k i) (hdiv i) (e3_d1_smooth hw i) hv hvc hvU, neg_neg]
      rfl
    _ = _ := Finset.sum_comm

private theorem caseII_test_snd {U : TopologicalSpace.Opens (E n)}
    {φ : P n → ℂ} (hφ : TestOn (C8.Src.UU U) φ) (x : E n) :
    ContDiff ℝ ∞ (fun y => φ (x,y)) ∧ HasCompactSupport (fun y => φ (x,y)) ∧
      tsupport (fun y => φ (x,y)) ⊆ {y | (x,y) ∈ C8.Src.UU U} := by
  have hs := tsupport_slice_snd_subset (φ := φ) x
  refine ⟨hφ.1.comp (contDiff_const.prodMk contDiff_id), ?_, fun _ hy => hφ.2.2 (hs hy)⟩
  exact (hφ.2.1.image continuous_snd).of_isClosed_subset (isClosed_tsupport _)
    (fun y hy => ⟨(x,y), hs hy, rfl⟩)

theorem caseII_source_pairing [NeZero n] {U : TopologicalSpace.Opens (E n)}
    {C : E n → Matrix (Fin n) (Fin n) ℂ}
    (hC : ∀ i k, L2Loc (U : Set (E n)) (fun y => C y i k))
    (hCs : ∀ᵐ y ∂volume.restrict (U : Set (E n)), (C y).transpose = C y)
    (hdiv : ∀ k, ∀ v : E n → ℂ, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ U →
        ∑ i, ∫ y, C y i k * d1 v i y = 0)
    {G φ : P n → ℂ} (hG : ContDiffOn ℝ ∞ G (C8.Src.UU U))
    (hφ : TestOn (C8.Src.UU U) φ) :
    (∫ p, G p * inY (fun v y => -(∑ i, ∑ k, C y i k * d2 v i k y)) φ p) =
      ∫ p, caseIISource C G p * φ p := by
  let K := tsupport φ
  have hK : IsCompact K := hφ.2.1
  have hKU : K ⊆ C8.Src.UU U := hφ.2.2
  let D (i k : Fin n) (p : P n) := d2 (fun y => φ (p.1,y)) i k p.2
  have hz (i k : Fin n) (p : P n) (hp : p ∉ K) : D i k p = 0 := by
    change d1 (d1 (fun y => φ (p.1,y)) k) i p.2 = 0
    apply image_eq_zero_of_notMem_tsupport
    intro h
    exact hp (tsupport_slice_snd_subset p.1 ((IH.tsupport_d1_subset k)
      ((IH.tsupport_d1_subset i) h)))
  have hD (i k : Fin n) : ContinuousOn (D i k) K :=
    (caseII_snd_hessian_continuous isOpen_univ hφ.1.contDiffOn i k).mono (subset_univ _)
  have hI (i k : Fin n) : Integrable (fun p => (G p * C p.2 i k) * D i k p) := by
    have hL := l2Loc_product_mul_snd (C8.Src.UU_sub U) hG.continuousOn (hC i k) K hKU hK
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hD i k)
    let : IsFiniteMeasure (volume.restrict K) := ⟨by
      rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    have hD' : MemLp (D i k) 2 (volume.restrict K) := by
      refine MemLp.of_le_mul (g := fun _ => (1 : ℂ)) (c := B) (memLp_const 1)
        ((hD i k).aestronglyMeasurable hK.measurableSet) ?_
      filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
      simpa using hB p hp
    simpa only [mul_comm] using e3_integrable_product_on_compact K hK _ _ hD' hL (hz i k)
  have hL : Integrable (fun p => G p * inY (fun v y => -(∑ i, ∑ k, C y i k * d2 v i k y)) φ p) := by
    have h := (integrable_finsetSum _ (fun i (_ : i ∈ Finset.univ) =>
      integrable_finsetSum _ (fun k (_ : k ∈ Finset.univ) => hI i k))).neg
    refine h.congr (ae_of_all _ fun p => ?_)
    change -(∑ i, ∑ k, (G p * C p.2 i k) * D i k p) =
      G p * (-(∑ i, ∑ k, C p.2 i k * D i k p))
    simp only [mul_neg, Finset.mul_sum, mul_assoc]
  have hR : Integrable (fun p => caseIISource C G p * φ p) := by
    have hSL := caseIISource_l2 hC hG K hKU hK
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hφ.1.continuous.continuousOn
    let : IsFiniteMeasure (volume.restrict K) := ⟨by
      rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    have hφL : MemLp φ 2 (volume.restrict K) := by
      refine MemLp.of_le_mul (g := fun _ => (1 : ℂ)) (c := B) (memLp_const 1)
        hφ.1.continuous.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
      simpa using hB p hp
    simpa only [mul_comm] using e3_integrable_product_on_compact K hK _ _ hφL hSL
      (fun p hp => image_eq_zero_of_notMem_tsupport hp)
  refine (integral_prod _ hL).trans (Eq.trans ?_ (integral_prod _ hR).symm)
  apply integral_congr_ae
  filter_upwards with x
  let v := fun y : E n => φ (x,y)
  obtain ⟨hv, hvc, hvD⟩ := caseII_test_snd hφ x
  let V := {y | (x,y) ∈ C8.Src.UU U}
  have hV : IsOpen V := (C8.Src.UU_open U).preimage (continuous_const.prodMk continuous_id)
  have hVU : V ⊆ U := fun y hy => (C8.Src.UU_sub U hy).2
  have hGx : ContDiffOn ℝ ∞ (fun y => G (x,y)) V :=
    hG.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hy => hy)
  obtain ⟨w, hw, _, _, O, hO, hKO, hweq⟩ := e3_cut_ext hvc hV hvD hGx
  have hibp := caseII_tensor_ibp hC hCs hdiv hw hv hvc (hvD.trans hVU)
  refine Eq.trans ?_ (hibp.trans ?_)
  · apply integral_congr_ae
    filter_upwards with y
    change G (x,y) * (-(∑ i, ∑ k, C y i k * d2 v i k y)) =
      w y * (-(∑ i, ∑ k, C y i k * d2 v i k y))
    by_cases hy : y ∈ tsupport v
    · rw [hweq y (hKO hy)]
    · have hz' (i k : Fin n) : d2 v i k y = 0 := image_eq_zero_of_notMem_tsupport
        (fun hm => hy ((IH.tsupport_d1_subset k) ((IH.tsupport_d1_subset i) hm)))
      simp [hz']
  · apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ tsupport v
    · have he : w =ᶠ[𝓝 y] (fun z => G (x,z)) :=
        Filter.eventually_of_mem (hO.mem_nhds (hKO hy)) hweq
      have hd (i k : Fin n) : d2 w i k y = d2 (fun z => G (x,z)) i k y := by
        exact congrArg (fun L : E n →L[ℝ] ℂ => L (axis i))
          ((he.fderiv (𝕜 := ℝ)).fun_comp (fun L => L (axis k))).fderiv_eq
      simp only [caseIISource, hd]
    · have hz' : v y = 0 := image_eq_zero_of_notMem_tsupport hy
      change (-(∑ i, ∑ k, C y i k * d2 w i k y)) * v y = caseIISource C G (x,y) * v y
      rw [hz', mul_zero, mul_zero]

private theorem caseII_parametric_d1 {A B K : Set (E n)} (hB : IsOpen B)
    (hK : IsCompact K) (hKA : K ⊆ A) {f : E n → E n → ℂ}
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (B ×ˢ A))
    (i : Fin n) {y : E n} (hy : y ∈ B) :
    d1 (fun t => ∫ x in K, f t x) i y = ∫ x in K, d1 (fun t => f t x) i y := by
  have h := hasFDerivAt_integral_of_contDiffOn (μ := (volume : Measure (E n)))
    (hB.mem_nhds hy) hK hK.measure_lt_top.ne (Subset.rfl : K ⊆ K)
    (hf.mono (prod_mono_right hKA))
  have hcont : ContinuousOn (fun x => fderiv ℝ (fun t => f t x) y) K := by
    have h₁ := (hf.fderiv_left hB (n := 0)).continuousOn
    exact h₁.comp (continuous_const.prodMk continuous_id).continuousOn (fun x hx => ⟨hy,hKA hx⟩)
  have hi : IntegrableOn (fun x => fderiv ℝ (fun t => f t x) y) K :=
    hcont.integrableOn_compact hK
  let eval : (E n →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (axis i)
  calc
    _ = eval (∫ x in K, fderiv ℝ (fun t => f t x) y) :=
      congrArg eval h.fderiv
    _ = _ := (eval.integral_comp_comm hi).symm

private theorem caseII_parametric_hessian_zero {A B K : Set (E n)} (hB : IsOpen B)
    (hK : IsCompact K) (hKA : K ⊆ A) {f : E n → E n → ℂ}
    (hf : ContDiffOn ℝ 2 (Function.uncurry f) (B ×ˢ A))
    (hz : ∀ᵐ y ∂volume.restrict B, (∫ x in K, f y x) = 0)
    (i k : Fin n) {y : E n} (hy : y ∈ B) :
    ∫ x in K, d2 (fun t => f t x) i k y = 0 := by
  let F := fun t => ∫ x in K, f t x
  have hf₁ := hf.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)
  have hF : ContinuousOn F B := fun y hy =>
    (hasFDerivAt_integral_of_contDiffOn (μ := (volume : Measure (E n)))
      (hB.mem_nhds hy) hK hK.measure_lt_top.ne (Subset.rfl : K ⊆ K)
      (hf₁.mono (prod_mono_right hKA))).continuousAt.continuousWithinAt
  have hFz : EqOn F (fun _ => (0 : ℂ)) B :=
    Measure.eqOn_open_of_ae_eq hz hB hF continuousOn_const
  have hD : ContDiffOn ℝ 1
      (Function.uncurry (fun t x => d1 (fun s => f s x) k t)) (B ×ˢ A) :=
    (hf.fderiv_left hB (n := 1)).clm_apply contDiffOn_const
  have he : (fun t => ∫ x in K, d1 (fun s => f s x) k t) =ᶠ[𝓝 y] 0 := by
    filter_upwards [hB.mem_nhds hy] with t ht
    rw [← caseII_parametric_d1 hB hK hKA hf₁ k ht]
    have ht' : F =ᶠ[𝓝 t] 0 := eventually_of_mem (hB.mem_nhds ht) hFz
    change fderiv ℝ F t (axis k) = 0
    rw [ht'.fderiv_eq]
    simp
  change (∫ x in K, d1 (fun t => d1 (fun s => f s x) k t) i y) = 0
  rw [← caseII_parametric_d1 hB hK hKA hD i hy]
  change fderiv ℝ (fun t => ∫ x in K, d1 (fun s => f s x) k t) y (axis i) = 0
  rw [he.fderiv_eq]
  simp

private theorem caseII_appT_smooth {U : TopologicalSpace.Opens (E n)} {L : Op n}
    (hL : L.Admissible U) (hc : ContDiffOn ℝ ∞ L.c U) {ψ : E n → ℂ}
    (hψ : ContDiff ℝ ∞ ψ) : ContDiffOn ℝ ∞ (L.appT ψ) U := by
  have hd {u : E n → ℂ} (hu : ContDiffOn ℝ ∞ u U) (i : Fin n) :
      ContDiffOn ℝ ∞ (d1 u i) U :=
    (hu.fderiv_of_isOpen U.isOpen (by simp)).clm_apply contDiffOn_const
  have ha (i k : Fin n) : ContDiffOn ℝ ∞ (fun x => L.a x i k * ψ x) U :=
    (hL.1 i k).mul hψ.contDiffOn
  have hb (i : Fin n) : ContDiffOn ℝ ∞ (fun x => L.b x i * ψ x) U :=
    (hL.2.1 i).mul hψ.contDiffOn
  unfold Op.appT
  exact (((ContDiffOn.sum fun i _ => ContDiffOn.sum fun k _ => hd (hd (ha i k) k) i).neg).sub
    (ContDiffOn.sum fun i _ => hd (hb i) i)).add (hc.mul hψ.contDiffOn)

private theorem caseII_weak_source_fibres {U : Opens (E n)} {L : Op n}
    (hL : L.Admissible U) (hc : ContDiffOn ℝ ∞ L.c U)
    {A B : Set (E n)} (hB : IsOpen B) (hAU : A ⊆ U) (hAB : A ×ˢ B ⊆ UU U)
    {G : P n → ℂ} (hG : ContDiffOn ℝ ∞ G (UU U))
    (hfib : ∀ᵐ y ∂volume.restrict B, L2Sol L.appT A (fun x => G (x,y)))
    {C : E n → Matrix (Fin n) (Fin n) ℂ}
    (hF2 : MemLp (caseIISource C G) 2 (volume.restrict (A ×ˢ B))) :
    ∀ᵐ y ∂volume.restrict B, L2Sol L.appT A (fun x => caseIISource C G (x,y)) := by
  let F := caseIISource C G
  filter_upwards [ae_memLp_fibre_x hF2, ae_restrict_mem hB.measurableSet]
    with y hyL hyB
  refine ⟨hyL, fun ψ hψ hψc hψA => ?_⟩
  let K := tsupport ψ
  have hKU : K ⊆ U := hψA.trans hAU
  let w := L.appT ψ
  have hw := caseII_appT_smooth hL hc hψ
  have hwz (x : E n) (hx : x ∉ K) : w x = 0 :=
    Cross.appT_local _ (notMem_tsupport_iff_eventuallyEq.mp hx)
  have hswap : MapsTo (fun p : P n => (p.2,p.1)) (B ×ˢ A) (UU U) :=
    fun p hp => hAB ⟨hp.2, hp.1⟩
  have hG' : ContDiffOn ℝ ∞ (fun p : P n => G (p.2,p.1)) (B ×ˢ A) :=
    hG.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn hswap
  have hw' : ContDiffOn ℝ ∞ (fun p : P n => w p.2) (B ×ˢ A) :=
    hw.comp contDiff_snd.contDiffOn (fun p hp => hAU hp.2)
  have hF' : ContDiffOn ℝ 2 (Function.uncurry (fun t x => G (x,t) * w x)) (B ×ˢ A) :=
    (hG'.mul hw').of_le (by simp)
  have hzero : ∀ᵐ t ∂volume.restrict B, (∫ x in K, G (x,t) * w x) = 0 := by
    filter_upwards [hfib] with t ht
    calc
      _ = ∫ x, G (x,t) * w x :=
        setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun x hx => mul_eq_zero_of_right _ (hwz x hx))
      _ = ∫ x in A, G (x,t) * w x :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun x hx => mul_eq_zero_of_right _ (hwz x (fun h => hx (hψA h))))).symm
      _ = 0 := ht.2 ψ hψ hψc hψA
  have hd (i k : Fin n) : (∫ x in K, d2 (fun t => G (x,t)) i k y * w x) = 0 := by
    refine Eq.trans ?_ (caseII_parametric_hessian_zero hB hψc hψA
      hF' hzero i k hyB)
    apply setIntegral_congr_fun hψc.measurableSet
    intro x hx
    have hxy : (x,y) ∈ UU U := hAB ⟨hψA hx, hyB⟩
    have hGt : ContDiffAt ℝ 2 G (x,y) :=
      (hG.contDiffAt ((UU_open U).mem_nhds hxy)).of_le (by simp)
    have hin : ContDiffAt ℝ 2 (fun t : E n => (x,t)) y :=
      (contDiff_const.prodMk contDiff_id).contDiffAt
    have hxG : ContDiffAt ℝ 2 (fun t => G (x,t)) y := hGt.comp y hin
    have hcw : ContDiffAt ℝ 2 (fun _ : E n => w x) y := contDiffAt_const
    change d2 (fun t => G (x,t)) i k y * w x =
      d2 (fun t => G (x,t) * w x) i k y
    rw [PU.d2_mul hxG hcw]
    have hz₁ (j : Fin n) : d1 (fun _ : E n => w x) j y = 0 := by simp [d1]
    have hz₂ : d2 (fun _ : E n => w x) i k y = 0 := by simp [d2]
    simp only [hz₁, hz₂, mul_zero, add_zero]
  have hInt (i k : Fin n) : IntegrableOn
      (fun x => C y i k * (d2 (fun t => G (x,t)) i k y * w x)) K := by
    have hh := (caseII_snd_hessian_continuous (UU_open U) hG i k).comp
      (continuous_id.prodMk continuous_const).continuousOn
      (fun x hx => hAB ⟨hψA hx, hyB⟩)
    exact (continuousOn_const.mul (hh.mul (hw.continuousOn.mono hKU))).integrableOn_compact hψc
  have hEq (x : E n) : F (x,y) * w x =
      -(∑ i, ∑ k, C y i k * (d2 (fun t => G (x,t)) i k y * w x)) := by
    simp only [F, caseIISource, neg_mul, Finset.sum_mul, mul_assoc]
  change (∫ x in A, F (x,y) * w x) = 0
  have hAK : (∫ x in A, F (x,y) * w x) = ∫ x in K, F (x,y) * w x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => mul_eq_zero_of_right _ (hwz x (fun hk => hx (hψA hk))))).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => mul_eq_zero_of_right _ (hwz x hx))).symm
  rw [hAK]
  simp_rw [hEq]
  rw [integral_neg, integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ (fun k _ => hInt i k))]
  simp_rw [integral_finsetSum _ (fun k _ => hInt _ k), integral_const_mul, hd, mul_zero]
  simp

set_option maxHeartbeats 2200000 in
/-- The smooth Green Hessian in the second variable retains the first weak
factor equation after contraction with the locally square-integrable tensor. -/
theorem caseII_source_weak_x {U : TopologicalSpace.Opens (E n)} {L : Op n}
    (hL : L.Admissible U) (hc : ContDiffOn ℝ ∞ L.c U)
    {G : P n → ℂ} (hG : ContDiffOn ℝ ∞ G (C8.Src.UU U))
    (hGweak : WeakJoint L.appT L.app (C8.Src.UU U) G)
    {C : E n → Matrix (Fin n) (Fin n) ℂ}
    (hC : ∀ i k, L2Loc (U : Set (E n)) (fun y => C y i k)) :
    ∀ φ, TestOn (C8.Src.UU U) φ → ∫ p, caseIISource C G p * inX L.appT φ p = 0 := by
  let F := caseIISource C G
  have hF : L2LocOn (C8.Src.UU U) F := caseIISource_l2 hC hG
  intro φ hφ
  refine GK.patch (fun φ => ∫ p, F p * inX L.appT φ p) ?_ ?_ hφ
  · intro ι s v hv
    have hv' : ∀ i ∈ s, TestOn ((U : Set (E n)) ×ˢ (U : Set (E n))) (v i) :=
      fun i hi => testOn_mono (hv i hi) (UU_sub U)
    simp only [GK.inX_finsum hL s hv', Finset.mul_sum]
    exact integral_finsetSum s fun i hi => int_X hL subset_rfl hF (hv i hi)
  · intro p hp
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (UU_open U) p hp
    let A := Metric.ball p.1 (ε / 2)
    let B := Metric.ball p.2 (ε / 2)
    have hK : Metric.closedBall p.1 (ε / 2) ×ˢ Metric.closedBall p.2 (ε / 2) ⊆ UU U := by
      rw [_root_.closedBall_prod_same]
      exact (Metric.closedBall_subset_ball (by linarith)).trans hball
    have hAB : A ×ˢ B ⊆ Metric.closedBall p.1 (ε / 2) ×ˢ Metric.closedBall p.2 (ε / 2) :=
      prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall
    have hBc : p.2 ∈ B := Metric.mem_ball_self (by linarith)
    have hAU : A ⊆ U := fun x hx => (hK (hAB (show (x,p.2) ∈ A ×ˢ B from ⟨hx,hBc⟩))).1.1
    have hG2 : MemLp G 2 (volume.restrict (A ×ˢ B)) :=
      (hGweak.1 _ hK (isCompact_closedBall _ _ |>.prod (isCompact_closedBall _ _))).mono_measure
        (Measure.restrict_mono hAB le_rfl)
    have hF2 : MemLp F 2 (volume.restrict (A ×ˢ B)) :=
      (hF _ hK (isCompact_closedBall _ _ |>.prod (isCompact_closedBall _ _))).mono_measure
        (Measure.restrict_mono hAB le_rfl)
    have hAf : volume A ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
    have hBf : volume B ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
    have g := GK.goodOp_mono (goodOp_appT hL U.isOpen) hAU
    have gx := GK.goodX_mono (goodX_appT hL U.isOpen) hAU
    have hfib := ae_fibre_x g Metric.isOpen_ball hAf hBf hG2 (fun ψ χ hψ hχ => by
      let T := fun p : P n => ψ p.1 * χ p.2
      have hT := testOn_tensor hψ hχ
      have hpt : ∀ z, inX L.appT T z = χ z.2 * L.appT ψ z.1 := by
        intro z
        change L.appT (fun x => ψ x * χ z.2) z.1 = _
        simp_rw [mul_comm (ψ _) (χ z.2)]
        exact g.cmul _ _ _
      have heq := (hGweak.2 T (testOn_mono hT (hAB.trans hK))).1
      rw [integral_inX_eq gx (X := A ×ˢ B) (prod_mono le_rfl (subset_univ _)) hT] at heq
      change (∫ p in A ×ˢ B, G p * inX L.appT T p) = 0 at heq
      simpa only [hpt] using heq)
    have hFfib := caseII_weak_source_fibres hL hc Metric.isOpen_ball hAU
      (hAB.trans hK) hG hfib hF2
    refine ⟨ε / 2, by linarith, hAB.trans hK, fun v hv => ?_⟩
    rw [integral_inX_eq gx (X := A ×ˢ B) (prod_mono le_rfl (subset_univ _)) hv]
    exact prod_of_fibre_x gx hAf hBf hF2 hFfib hv

end LocalCalderon.Thm21.Geom
