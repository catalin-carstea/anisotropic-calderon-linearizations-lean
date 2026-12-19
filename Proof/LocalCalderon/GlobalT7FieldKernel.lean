module

public import Proof.LocalCalderon.GlobalT8FieldIdentity
public import Proof.LocalCalderon.GlobalT6
import Proof.LocalCalderon.GlobalCapVolume
import Proof.LocalCalderon.GlobalG11K0Patch
import Proof.LocalCalderon.GlobalG6Main
import Proof.LocalCalderon.GlobalPatchG5
import Proof.LocalCalderon.GlobalCapTensor
import Proof.LocalCalderon.GlobalCapTensorMain
import Proof.LocalCalderon.GlobalT1DivTools
import Proof.LocalCalderon.GlobalT1SplitAux
import Proof.LocalCalderon.GlobalT1Split
import Proof.LocalCalderon.WeakGreenLp
import Proof.LocalCalderon.GlobalT1DivTrace
import Proof.LocalCalderon.GlobalT9FieldCoordinates
import Proof.LocalCalderon.GlobalT1DivXuH1
import TauCeti.Analysis.Sobolev.CompactSupport
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Global
open Set MeasureTheory Matrix
open scoped ContDiff Manifold Topology

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [T2Space M]
local notation "J" => 𝓡∂ (m + 1)
local notation "Rr" => 𝓘(ℝ, ℝ)

theorem cap_mfderiv_surjective {Γ : Set M} (c : Cap (m + 1) Γ) (x : M) :
    Function.Surjective (mfderiv J J c.emb x) :=
  LinearMap.surjective_of_injective
    (f := (mfderiv J J c.emb x : E (m + 1) →L[ℝ] E (m + 1)).toLinearMap)
    (Cap.mfderiv_emb_injective c x)

theorem capMetric_map_grad {Γ : Set M} (c : Cap (m + 1) Γ) {g g' : Metric (m + 1) M}
    (hg : CapMetric c g g') {u : M → ℝ} (hu : ContMDiff J Rr ∞ u) (x : M) :
    mfderiv J J c.emb x (grad g (u ∘ c.emb) x) = grad g' u (c.emb x) := by
  let D := mfderiv J J c.emb x
  have hsur := cap_mfderiv_surjective c x
  have hcomp := mfderiv_comp x (hu.mdifferentiableAt (by simp)) (c.smooth.mdifferentiableAt (by simp))
  have ho (w : TangentSpace J (c.emb x)) :
      g'.inner (c.emb x) (D (grad g (u ∘ c.emb) x)) w =
        g'.inner (c.emb x) (grad g' u (c.emb x)) w := by
    obtain ⟨z, rfl⟩ := hsur w
    rw [hg x, inner_grad_left, inner_grad_left, hcomp, ContinuousLinearMap.comp_apply]
  have hz := sub_eq_zero.mpr (ho (D (grad g (u ∘ c.emb) x) - grad g' u (c.emb x)))
  have hs : g'.inner (c.emb x)
      (D (grad g (u ∘ c.emb) x) - grad g' u (c.emb x))
      (D (grad g (u ∘ c.emb) x) - grad g' u (c.emb x)) = 0 := by
    rw [map_sub (g'.inner (c.emb x))]
    exact hz
  by_contra h
  exact (ne_of_gt (g'.pos (c.emb x) _ (sub_ne_zero.mpr h))) hs

theorem variation_capMetric {Γ : Set M} (c : Cap (m + 1) Γ)
    {g g' : Metric (m + 1) M} (hg : CapMetric c g g') {k k' : Tensor (m + 1) M}
    (hk : SymmetricL2 k) (hck : CapTensor c k k')
    {u v : M → ℝ} (hu : ContMDiff J Rr ∞ u) (hv : ContMDiff J Rr ∞ v) (x : M) :
    variation g' k' u v (c.emb x) = variation g k (u ∘ c.emb) (v ∘ c.emb) x := by
  let D := mfderiv J J c.emb x
  let b := (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis
  let A := LinearMap.toMatrix b b (D : E (m + 1) →L[ℝ] E (m + 1)).toLinearMap
  have hA : IsUnit A.det := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    exact (LinearMap.isUnit_toMatrix_iff b).2
      ((LinearMap.isUnit_iff_ker_eq_bot _).2 (LinearMap.ker_eq_bot.mpr (Cap.mfderiv_emb_injective c x)))
  have hb (j : Fin (m + 1)) : D (basisAt x j) = ∑ i, A i j • basisAt (c.emb x) i := by
    exact (eq_sum_basisAt (c.emb x) (D (basisAt x j))).trans (Finset.sum_congr rfl fun i hi => by
      congr 1)
  have hgA : gram g x = Aᵀ * gram g' (c.emb x) * A := by
    ext i j
    simp only [gram, Matrix.mul_apply, Matrix.transpose_apply]
    rw [← hg x (basisAt x i) (basisAt x j), hb i, hb j]
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun t _ => by ring
  have hkA : T1Form.kmat k x = Aᵀ * T1Form.kmat k' (c.emb x) * A := by
    ext i j
    rw [T1Form.kmat, ← hck.1 x (basisAt x i) (basisAt x j), hb i, hb j]
    rw [T1Form.k_sum_basisAt, Finset.sum_comm]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun t _ => by ring
  have hk's : (T1Form.kmat k' (c.emb x))ᵀ = T1Form.kmat k' (c.emb x) := by
    ext i j
    obtain ⟨v, hv⟩ := cap_mfderiv_surjective c x (basisAt (c.emb x) j)
    obtain ⟨w, hw⟩ := cap_mfderiv_surjective c x (basisAt (c.emb x) i)
    change k' (c.emb x) (basisAt (c.emb x) j) (basisAt (c.emb x) i) =
      k' (c.emb x) (basisAt (c.emb x) i) (basisAt (c.emb x) j)
    rw [← hv, ← hw, hck.1, hck.1, hk.1]
  have htr := T1Form.trace_change A (gram g' (c.emb x)) (T1Form.kmat k' (c.emb x)) hA hk's
  rw [← hgA, ← hkA] at htr
  have huA := capMetric_map_grad c hg hu x
  have hvA := capMetric_map_grad c hg hv x
  unfold variation
  have hi := hg x (grad g (u ∘ c.emb) x) (grad g (v ∘ c.emb) x)
  have hj := hck.1 x (grad g (u ∘ c.emb) x) (grad g (v ∘ c.emb) x)
  rw [huA, hvA] at hi hj
  rw [hi, hj]
  change (∑ i, ∑ j, (gram g' (c.emb x))⁻¹ i j * T1Form.kmat k' (c.emb x) i j) / 2 * _ - _ =
    (∑ i, ∑ j, (gram g x)⁻¹ i j * T1Form.kmat k x i j) / 2 * _ - _
  rw [htr]

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M]

theorem cap_variation_eq {Γ : Set M} (c : Cap (m + 1) Γ)
    {g g' : Metric (m + 1) M} {μ μ' : Measure M} (hμ : MetricVolume g μ)
    (hμ' : MetricVolume g' μ') (hg : CapMetric c g g') {k k' : Tensor (m + 1) M}
    (hk : SymmetricL2 k) (hck : CapTensor c k k')
    {u v : M → ℝ} (hu : ContMDiff J Rr ∞ u) (hv : ContMDiff J Rr ∞ v) :
    (∫ x, variation g' k' u v x ∂μ') = ∫ x, variation g k (u ∘ c.emb) (v ∘ c.emb) x ∂μ := by
  let F := variation g' k' u v
  have hzero (x : M) (hx : x ∉ range c.emb) : F x = 0 := by
    simp [F, variation, hck.2 x hx]
  obtain ⟨k₀, hc₀, hk₀⟩ := exists_capTensor (m + 1) M c hk
  have hk' : SymmetricL2 k' := (capTensor_eq c hck hc₀).symm ▸ hk₀
  have hF : MemLp F 2 μ' := hμ'.memLp_two_of_localL2 (T1Form.localL2_variation g' hk' hu hv)
  have hvol := capVolume (m + 1) M c hμ hμ' hg
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, hvol, integral_map c.smooth.continuous.measurable.aemeasurable
    (hvol ▸ hF.aestronglyMeasurable.restrict)]
  exact integral_congr_ae (Filter.Eventually.of_forall (variation_capMetric c hg hk hck hu hv))

/-- Cap data make the corrected source pairing vanish when both sources lie in
the cap. -/
theorem KX_vanish_cap {Γ : Set M} (_hΓ : Patch (m + 1) Γ) (c : Cap (m + 1) Γ)
    {g g' : Metric (m + 1) M} {μ μ' : Measure M} (hμ : MetricVolume g μ)
    (hμ' : MetricVolume g' μ') (hg : CapMetric c g g') {k k' : Tensor (m + 1) M}
    (hk : SymmetricL2 k) (hck : CapTensor c k k') (hinv : Invisible g μ Γ k)
    {X : ∀ x : M, TangentSpace J x} (hXE : ∀ x ∈ c.E, X x = 0)
    {η φ wη wφ : M → ℝ} (hη : ContMDiff J Rr ∞ η) (hηE : tsupport η ⊆ c.E)
    (hφ : ContMDiff J Rr ∞ φ) (hφE : tsupport φ ⊆ c.E)
    (hwη : LaplaceSol g' μ' η wη) (hwφ : LaplaceSol g' μ' φ wφ) :
    ∫ x, variation g' k' wη wφ x ∂μ' +
      ∫ x, (η x * (show ℝ from mfderiv J Rr wφ x (X x)) +
        φ x * (show ℝ from mfderiv J Rr wη x (X x))) ∂μ' = 0 := by
  rw [cap_variation_eq c hμ hμ' hg hk hck hwη.1 hwφ.1,
    hinv _ _ (harmonicTest_of_source (m + 1) M c hμ hμ' hg hη hηE hwη)
      (harmonicTest_of_source (m + 1) M c hμ hμ' hg hφ hφE hwφ), zero_add]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
  change η x * T1Div.dr m wφ x (X x) + φ x * T1Div.dr m wη x (X x) = 0
  by_cases hx : x ∈ c.E
  · simp [hXE x hx]
  · simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hηE h)),
      image_eq_zero_of_notMem_tsupport (fun h => hx (hφE h))]

section Cutoff

open TauCeti
open TopologicalSpace
open scoped ENNReal

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M] in
theorem chart_cutoff_data {g : Metric (m + 1) M} {k : Tensor (m + 1) M}
    {U : Set M} (hU : IsOpen U) (hUi : U ⊆ (J).interior M)
    {X : ∀ x : M, TangentSpace J x} (hX : LieOn g k X U)
    {χ : M → ℝ} (hχ : ContMDiff J Rr ∞ χ) (hχU : tsupport χ ⊆ U)
    (p : M) :
    ∃ (D : Fin (m + 1) → Fin (m + 1) → E (m + 1) → ℝ),
      let e := extChartAt J p
      let V := components (fun x => χ x • X x) p
      (∀ a, LocalL2 e.target (V a)) ∧
      (∀ i a, WeakPartial e.target i (V a) (D i a)) ∧
      (∀ a S, interior e.target ⊆ S → S ⊆ e.target → MeasurableSet S → ByParts S 0 (V a) (D 0 a)) ∧
      (∀ i j, ∀ᵐ y ∂volume.restrict (interior e.target),
        (χ (e.symm y) * tensorCoeff k p i j y +
          (T1Form.duF χ p i y) * ∑ a, coeff g p y a j * components X p a y) +
          (T1Form.duF χ p j y) * ∑ a, coeff g p y i a * components X p a y =
        ∑ a, (V a y * partialD a (fun z => coeff g p z i j) y +
          coeff g p y a j * D i a y + coeff g p y i a * D j a y)) := by
  let e := extChartAt J p
  let W := e.target ∩ e.symm ⁻¹' U
  let T := e.target
  let c := χ ∘ e.symm
  let V := components X p
  let Vc := components (fun x => χ x • X x) p
  obtain ⟨D, hV, hDer, hLie⟩ := hX p
  let E' (i a : Fin (m + 1)) (y : E (m + 1)) :=
    c y * D i a y + T1Form.duF χ p i y * V a y
  let Dc (i a : Fin (m + 1)) := W.indicator (E' i a)
  have hW : IsOpen W := isOpen_chart_field_domain p hU hUi
  let K := closure (T ∩ e.symm ⁻¹' tsupport χ)
  have hKT : T ∩ K ⊆ W := by
    intro y hy
    have hc := ((continuousOn_extChartAt_symm (I := J) p) y hy.1).mono
      (inter_subset_left : T ∩ e.symm ⁻¹' tsupport χ ⊆ T)
    have hk := hc.mem_closure (t := tsupport χ) hy.2 (fun _ hz => hz.2 : MapsTo e.symm
      (T ∩ e.symm ⁻¹' tsupport χ) (tsupport χ))
    rw [(isClosed_tsupport χ).closure_eq] at hk
    exact ⟨hy.1, hχU hk⟩
  have hVc (a y) : Vc a y = c y * V a y := by
    unfold Vc V components c
    dsimp only
    rw [map_smul]
    rfl
  have hc_on : ContDiffOn ℝ ∞ c T := T1Form.contDiffOn_read hχ p
  have hWrel : RelOpen W := ⟨W, hW, (inter_eq_left.2
    (inter_subset_left.trans (extChartAt_target_subset_range p) : W ⊆ range J)).symm⟩
  have hWopen : interior W = W := hW.interior_eq
  have hWDer (i a) : WeakPartial W i (fun y => c y * V a y) (E' i a) := by
    have h := T1Div.weakPartial_mul_real hWrel (hc_on.mono inter_subset_left) (hV a) (hDer i a)
    have he (y) (hy : y ∈ W) : T1Div.psi c i y = T1Form.duF χ p i y := by
      have hT : T ∈ 𝓝 y :=
        Filter.mem_of_superset (hW.mem_nhds hy) inter_subset_left
      have hr : range J ∈ 𝓝 y := Filter.mem_of_superset hT (extChartAt_target_subset_range p)
      change fderivWithin ℝ c (range J) y (axis i) = fderivWithin ℝ c T y (axis i)
      rw [fderivWithin_of_mem_nhds hT, fderivWithin_of_mem_nhds hr]
    exact weakPartial_congr hWrel (fun _ _ => rfl) (fun y hy => by simp [E', V, he y hy]) h
  have hc_zero (y) (hy : y ∈ T) (hyK : y ∉ K) : c y = 0 := by
    change χ (e.symm y) = 0
    exact image_eq_zero_of_notMem_tsupport (fun h => hyK (subset_closure ⟨hy, h⟩))
  have hzero (a y) (hy : y ∈ T) (hyK : y ∉ K) : Vc a y = 0 := by
    rw [hVc, hc_zero y hy hyK, zero_mul]
  have hzero' (i a y) (hy : y ∈ T) (hyK : y ∉ K) : E' i a y = 0 := by
    have h0 : c =ᶠ[𝓝[T] y] 0 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hyK),
        self_mem_nhdsWithin] with z hz hzT
      exact hc_zero z hzT hz
    have h0y : c y = 0 := h0.eq_of_nhdsWithin hy
    have hd : T1Form.duF χ p i y = 0 := by
      change fderivWithin ℝ c T y (axis i) = 0
      rw [h0.fderivWithin_eq h0y, fderivWithin_zero]
      rfl
    simp [E', h0y, hd]
  have hLocL2 {f : E (m + 1) → ℝ} (hf : LocalL2 W f)
      (hf₀ : ∀ y ∈ T, y ∉ K → f y = 0) : LocalL2 T (W.indicator f) := by
    intro L hLT hLc
    have hLI : IsCompact (L ∩ K) := hLc.inter_right isClosed_closure
    have hLKW : L ∩ K ⊆ W := (inter_subset_inter_left _ hLT).trans hKT
    have hmem : MemLp ((L ∩ K).indicator f) 2 (volume.restrict L) := by
      rw [memLp_indicator_iff_restrict hLI.measurableSet.nullMeasurableSet,
        Measure.restrict_restrict hLI.measurableSet, inter_eq_left.2 inter_subset_left]
      exact hf _ hLKW hLI
    refine hmem.ae_eq (ae_restrict_of_forall_mem hLc.measurableSet fun y hy => ?_)
    by_cases hym : y ∈ K
    · rw [Set.indicator_of_mem (show y ∈ L ∩ K from ⟨hy, hym⟩), Set.indicator_of_mem (hLKW ⟨hy, hym⟩)]
    · rw [Set.indicator_of_notMem (fun h : y ∈ L ∩ K => hym h.2)]
      by_cases hW' : y ∈ W
      · rw [Set.indicator_of_mem hW', hf₀ y (hLT hy) hym]
      · rw [Set.indicator_of_notMem hW']
  have hVae (a) : W.indicator (fun y => c y * V a y) =ᵐ[volume.restrict T] Vc a :=
    ae_restrict_of_forall_mem (T1Div.relOpen_target p).measurableSet fun y hy => by
      by_cases hw : y ∈ W
      · rw [Set.indicator_of_mem hw, hVc]
      · rw [Set.indicator_of_notMem hw, hzero a y hy (fun h => hw (hKT ⟨hy, h⟩))]
  have hcL (a) : LocalL2 T (Vc a) := T1Form.localL2_congr_ae
    (hLocL2 (LocalL2.smul_continuousOn (hc_on.continuousOn.mono inter_subset_left) (hV a))
      (fun y hy hK => (hVc a y).symm.trans (hzero a y hy hK))) (hVae a)
  obtain ⟨Q, hQ, hQT⟩ := extChartAt_target_eq_inter (m := m) (M := M) p
  change T = Q ∩ range J at hQT
  have hKQ : (ghostOpen hQ : Set (E (m + 1))) ∩ K ⊆ W := by
    have hKr : K ⊆ range J := closure_minimal
      (inter_subset_left.trans (extChartAt_target_subset_range p)) (J).isClosed_range
    intro y hy
    have hyr := hKr hy.2
    have hypos := mem_range_iff.mp hyr
    have hyQ := (show y ∈ Q ∨ y 0 < 0 from hy.1).resolve_right (not_lt.mpr hypos)
    exact hKT ⟨by rw [hQT]; exact ⟨hyQ, hyr⟩, hy.2⟩
  have hLine (i a) : HasWeakLineDerivOn volume (ghostOpen hQ)
      (T.indicator (Vc a)) (T.indicator (Dc i a)) (axis i) := by
    have h := (hWDer i a).2
    change HasWeakLineDerivOn volume ⟨interior W, isOpen_interior⟩
      (fun y => c y * V a y) (E' i a) (axis i) at h
    have he : (⟨interior W, isOpen_interior⟩ : Opens (E (m + 1))) = ⟨W, hW⟩ :=
      SetLike.coe_injective hWopen
    rw [he] at h
    have hf₀ : ∀ᵐ y ∂volume.restrict W, y ∉ K → c y * V a y = 0 :=
      ae_restrict_of_forall_mem hW.measurableSet fun y hy hK => (hVc a y).symm.trans (hzero a y hy.1 hK)
    have hg₀ : ∀ᵐ y ∂volume.restrict W, y ∉ K → E' i a y = 0 :=
      ae_restrict_of_forall_mem hW.measurableSet fun y hy => hzero' i a y hy.1
    have hx := h.indicator_of_isClosed (V := ghostOpen hQ) isClosed_closure hKQ hf₀ hg₀
    refine (hx.congr_ae (.of_forall fun y => ?_)).congr_ae_deriv (.of_forall fun y => ?_)
    · change W.indicator (fun y => c y * V a y) y = T.indicator (Vc a) y
      by_cases hy : y ∈ W
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy.1, hVc]
      · by_cases hyT : y ∈ T
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_mem hyT, hzero a y hyT
              (fun hK => hy (hKT ⟨hyT, hK⟩))]
        · simp [hy, hyT]
    · change W.indicator (E' i a) y = T.indicator (Dc i a) y
      by_cases hy : y ∈ W
      · rw [Set.indicator_of_mem hy.1]
      · by_cases hyT : y ∈ T <;> simp [Dc, hy, hyT]
  have hB (i a) : ByParts T i (Vc a) (Dc i a) := by
    rw [hQT] at hLine ⊢
    exact byParts_of_hasWeakLineDerivOn_ghost hQ (hLine i a)
  refine ⟨Dc, hcL, ?_, ?_, ?_⟩
  · intro i a
    exact ⟨hLocL2 (hWDer i a).1 (hzero' i a),
      (weakPartial_of_byParts (T1Div.relOpen_target p) (hcL a)
        (hLocL2 (hWDer i a).1 (hzero' i a)) (hB i a)).2⟩
  · intro a S hIS hST hSm φ hφ hφc hφs
    have hφT := hφs.trans hST
    have hB' := hB 0 a φ hφ hφc hφT
    have hzeroS (y : E (m + 1)) (hy : y ∈ T) (hyS : y ∉ S) : Vc a y = 0 ∧ Dc 0 a y = 0 := by
      have hyW : y ∉ W := fun hw =>
        hyS (hIS (interior_mono inter_subset_left (hW.interior_eq ▸ hw)))
      exact ⟨hzero a y hy (fun hk => hyW (hKT ⟨hy, hk⟩)), Set.indicator_of_notMem hyW _⟩
    change (∫ y in S, partialD 0 φ y • Vc a y) = -(∫ y in S, φ y • Dc 0 a y)
    have hTm : MeasurableSet T := (T1Div.relOpen_target p).measurableSet
    have hI₁ := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume)
      (f := fun y => partialD 0 φ y • Vc a y) hTm hST
      (fun y hy => by rw [(hzeroS y hy.1 hy.2).1, smul_zero])
    have hI₂ := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume)
      (f := fun y => φ y • Dc 0 a y) hTm hST
      (fun y hy => by rw [(hzeroS y hy.1 hy.2).2, smul_zero])
    rw [← hI₁, ← hI₂]
    exact hB'
  · intro i j
    have hLie' := hLie i j
    change ∀ᵐ y ∂volume.restrict (interior W), _ at hLie'
    rw [hWopen] at hLie'
    have hAE := (ae_restrict_iff' hW.measurableSet).1 hLie' 
    filter_upwards [ae_restrict_of_ae hAE, ae_restrict_mem isOpen_interior.measurableSet] with y hy hyI
    have hyT := interior_subset hyI
    change (c y * tensorCoeff k p i j y + T1Form.duF χ p i y *
        ∑ a, coeff g p y a j * V a y) + T1Form.duF χ p j y *
        (∑ a, coeff g p y i a * V a y) =
      ∑ a, (Vc a y * partialD a (fun z => coeff g p z i j) y +
        coeff g p y a j * Dc i a y + coeff g p y i a * Dc j a y)
    by_cases hyW : y ∈ W
    · simp only [hVc, Dc, Set.indicator_of_mem hyW, E']
      rw [hy hyW]
      simp only [Finset.mul_sum]
      simp_rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      simp only [V] at *
      ring
    · have hyK : y ∉ K := fun h => hyW (hKT ⟨hyT, h⟩)
      have hcy := hc_zero y hyT hyK
      have hdy (b) : T1Form.duF χ p b y = 0 := by
        have h0 : c =ᶠ[𝓝[T] y] 0 := by
          filter_upwards [mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hyK),
            self_mem_nhdsWithin] with z hz hzT
          exact hc_zero z hzT hz
        change fderivWithin ℝ c T y (axis b) = 0
        simp [h0.fderivWithin_eq hcy]
      simp [hcy, hdy, hzero _ _ hyT hyK, Dc, hyW]

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M] in
def cutoffTensor (g : Metric (m + 1) M) (k : Tensor (m + 1) M)
    (χ : M → ℝ) (X : ∀ x : M, TangentSpace J x) : Tensor (m + 1) M :=
  fun x => χ x • k x + (T1Div.dr m χ x).smulRight (g.inner x (X x)) +
    (g.inner x (X x)).smulRight (T1Div.dr m χ x)

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M] in
theorem tensorCoeff_cutoffTensor (g : Metric (m + 1) M) (k : Tensor (m + 1) M)
    {χ : M → ℝ} (hχ : ContMDiff J Rr ∞ χ) (X : ∀ x : M, TangentSpace J x)
    (p : M) (i j : Fin (m + 1)) {y : E (m + 1)}
    (hy : y ∈ interior (extChartAt J p).target) :
    tensorCoeff (cutoffTensor g k χ X) p i j y =
      (χ ((extChartAt J p).symm y) * tensorCoeff k p i j y +
        T1Form.duF χ p i y * ∑ a, coeff g p y a j * components X p a y) +
        T1Form.duF χ p j y * ∑ a, coeff g p y i a * components X p a y := by
  let e := extChartAt J p
  let x := e.symm y
  have hyt := interior_subset hy
  have hx := e.map_target hyt
  have hD (a : Fin (m + 1)) : T1Div.dr m χ x (frame p y a) = T1Form.duF χ p a y := by
    rw [← T1Form.duC_eq_duF hχ p hy]
    rfl
  have hX' : X x = ∑ a, components X p a y • frame p y a := by
    have h := eq_sum_fr p hx (X x)
    have he : e x = y := e.right_inv hyt
    change X x = ∑ a, ((show E (m + 1) from mfderiv J 𝓘(ℝ, E (m + 1)) e x (X x)) a) •
      frame p (e x) a at h
    rw [he] at h
    exact h
  have h₁ : g.inner x (X x) (frame p y j) = ∑ a, coeff g p y a j * components X p a y := by
    conv_lhs => rw [hX']
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have h₂ : g.inner x (X x) (frame p y i) = ∑ a, coeff g p y i a * components X p a y := by
    rw [g.symm x, hX', map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl
  change cutoffTensor g k χ X x (frame p y i) (frame p y j) =
    (χ x * tensorCoeff k p i j y + T1Form.duF χ p i y *
      ∑ a, coeff g p y a j * components X p a y) + T1Form.duF χ p j y *
      ∑ a, coeff g p y i a * components X p a y
  simp only [cutoffTensor, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul, hD, h₁, h₂, tensorCoeff, e, x]
  ring

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
theorem cutoffTensor_weakGaugeBy {g : Metric (m + 1) M} {k : Tensor (m + 1) M}
    {U : Set M} (hU : IsOpen U) (hUi : U ⊆ (J).interior M)
    {X : ∀ x : M, TangentSpace J x} (hX : LieOn g k X U)
    {χ : M → ℝ} (hχ : ContMDiff J Rr ∞ χ) (hχU : tsupport χ ⊆ U)
    {Γ : Set M} (hΓ : MeasurableSet Γ) :
    WeakGaugeBy g Γ (cutoffTensor g k χ X) (fun x => χ x • X x) := by
  intro p
  obtain ⟨D, hV, hD, hB, hLie⟩ := chart_cutoff_data hU hUi hX hχ hχU p
  let e := extChartAt J p
  have hT : MeasurableSet e.target := measurableSet_extChartAt_target p
  have hpre : MeasurableSet ((fun y : e.target => e.symm y) ⁻¹' Γ) :=
    ((continuousOn_extChartAt_symm (I := J) p).domRestrict).measurable hΓ
  have him : (Subtype.val : e.target → E (m + 1)) ''
      ((fun y : e.target => e.symm y) ⁻¹' Γ) = e.target ∩ e.symm ⁻¹' Γ := by
    ext z
    exact ⟨fun ⟨y, hy, h⟩ => h ▸ ⟨y.2, hy⟩, fun ⟨hz, hg⟩ => ⟨⟨z, hz⟩, hg, rfl⟩⟩
  have hS : MeasurableSet (interior e.target ∪ (e.target ∩ e.symm ⁻¹' Γ)) :=
    isOpen_interior.measurableSet.union (him ▸ (MeasurableEmbedding.subtypeVal hT).measurableSet_image.2 hpre)
  refine ⟨D, hV, hD, hB 0 _ interior_subset Subset.rfl (measurableSet_extChartAt_target p),
    fun a => hB a _ subset_union_left (union_subset interior_subset inter_subset_left) hS,
    fun i j => ?_⟩
  filter_upwards [hLie i j, ae_restrict_mem isOpen_interior.measurableSet] with y h hy
  exact (tensorCoeff_cutoffTensor g k hχ X p i j hy).trans h

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M] in
theorem symmetricL2_of_weakGaugeBy {g : Metric (m + 1) M} {k : Tensor (m + 1) M}
    {X : ∀ x : M, TangentSpace J x} {Γ : Set M}
    (hX : WeakGaugeBy g Γ k X) (hk : ∀ x v w, k x v w = k x w v) : SymmetricL2 k := by
  refine ⟨hk, fun p i j => ?_⟩
  let T := (extChartAt J p).target
  let P (a : Fin (m + 1)) (y : E (m + 1)) :=
    fderivWithin ℝ (fun z => coeff g p z i j) T y (axis a)
  have hP (a) : ContinuousOn (P a) T :=
    ((coeff_contDiffOn g p i j).continuousOn_fderivWithin
      (T1Div.relOpen_target p).uniqueDiffOn (by simp)).clm_apply continuousOn_const
  obtain ⟨D, hV, hD, _, _, hLie⟩ := hX p
  have hL : LocalL2 T (fun y => ∑ a,
      (components X p a y * P a y + coeff g p y a j * D i a y + coeff g p y i a * D j a y)) := by
    apply LocalL2.sum Finset.univ
    intro a _
    have h₀ := LocalL2.smul_continuousOn (hP a) (hV a)
    have h₁ := LocalL2.smul_continuousOn (coeff_contDiffOn g p a j).continuousOn (hD i a).1
    have h₂ := LocalL2.smul_continuousOn (coeff_contDiffOn g p i a).continuousOn (hD j a).1
    simpa only [smul_eq_mul, mul_comm (P a _)] using (h₀.add h₁).add h₂
  refine T1Form.localL2_congr_ae hL (T1Form.ae_target_of_interior p ?_)
  filter_upwards [hLie i j, ae_restrict_mem isOpen_interior.measurableSet] with y hy hyT
  have hP_eq (a) : P a y = partialD a (fun z => coeff g p z i j) y := by
    unfold P partialD
    rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hyT)]
  simpa only [hP_eq] using hy.symm

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M] in
theorem cutoffTensor_symm (g : Metric (m + 1) M) {k : Tensor (m + 1) M}
    (hk : SymmetricL2 k) (χ : M → ℝ) (X : ∀ x : M, TangentSpace J x)
    (x : M) (v w : TangentSpace J x) :
    cutoffTensor g k χ X x v w = cutoffTensor g k χ X x w v := by
  simp only [cutoffTensor, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul, hk.1]
  ring

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M] in
theorem cutoffTensor_eq_of_eventuallyEq_one (g : Metric (m + 1) M) (k : Tensor (m + 1) M)
    {χ : M → ℝ} {X : ∀ x : M, TangentSpace J x} {x : M}
    (hχ : χ =ᶠ[𝓝 x] fun _ => (1 : ℝ)) : cutoffTensor g k χ X x = k x := by
  have hd : T1Div.dr m χ x = 0 := by
    change mfderiv J Rr χ x = 0
    simpa only [mfderiv_const, ContinuousLinearMap.comp_zero] using hχ.mfderiv_eq (I := J) (I' := Rr)
  unfold cutoffTensor
  rw [hχ.eq_of_nhds, hd]
  ext v w
  simp

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M] in
theorem variation_eq_zero_of_notMem_tsupport (g : Metric (m + 1) M) (k : Tensor (m + 1) M)
    (u : M → ℝ) {v : M → ℝ} {x : M} (hx : x ∉ tsupport v) :
    variation g k u v x = 0 := by
  have he : v =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hd : mfderiv J Rr v x = 0 := by simpa only [Pi.zero_def, mfderiv_const, ContinuousLinearMap.comp_zero] using he.mfderiv_eq (I := J) (I' := Rr)
  have hg : grad g v x = 0 := by
    unfold grad
    rw [hd]
    change (∑ i : Fin (m + 1), (∑ j, (gram g x)⁻¹ i j * (0 : ℝ)) • basisAt x i) = 0
    simp
  simp [variation, hg]

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M] in
theorem variation_cutoff_eq (g : Metric (m + 1) M) (k : Tensor (m + 1) M)
    {χ : M → ℝ} {X : ∀ x : M, TangentSpace J x} (u v : M → ℝ)
    (hχ : ∀ x ∈ tsupport v, χ =ᶠ[𝓝 x] fun _ => (1 : ℝ)) (x : M) :
    variation g (cutoffTensor g k χ X) u v x = variation g k u v x := by
  by_cases hx : x ∈ tsupport v
  · unfold variation
    rw [cutoffTensor_eq_of_eventuallyEq_one g k (hχ x hx)]
  · rw [variation_eq_zero_of_notMem_tsupport g _ u hx, variation_eq_zero_of_notMem_tsupport g _ u hx]

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M] in
theorem contMDiff_model_lap (g : Metric (m + 1) M) {v : M → ℝ}
    (hv : ContMDiff J Rr ∞ v) : ContMDiff J Rr ∞ (T6.lap g v) := by
  let := g.rb
  have := g.isContMDiffRiemannianBundle
  have := g.isContMDiffRiemannianBundle_one
  exact TauCeti.Manifold.contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp) hv

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M] in
theorem tsupport_neg_lap_subset (g : Metric (m + 1) M) (v : M → ℝ) :
    tsupport (fun x => -T6.lap g v x) ⊆ tsupport v := by
  let := g.rb
  have := g.isContinuousRiemannianBundle
  have := g.isContMDiffRiemannianBundle_one
  apply closure_minimal _ (isClosed_tsupport v)
  intro x hx
  by_contra h
  exact hx (neg_eq_zero.mpr (TauCeti.Manifold.laplaceBeltrami_eq_zero_of_notMem_tsupport (I := J) h))

omit [ConnectedSpace M] in
theorem laplaceSol_neg_lap {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    {v : M → ℝ} (hv : ContMDiff J Rr ∞ v) (hv0 : EqOn v 0 ((J).boundary M)) :
    LaplaceSol g μ (fun x => -T6.lap g v x) v := by
  refine ⟨hv, hv0, fun ψ hψ hψ0 => ?_⟩
  have h := congrArg Neg.neg (T6.green_bdry_zero g hμ hψ hv hψ0)
  rw [neg_neg] at h
  simp_rw [g.symm _ (grad g v _) (grad g ψ _)]
  refine h.symm.trans ?_
  rw [← integral_neg]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by ring

/-- The source test identity before continuation, with a smooth compactly
supported function in the first Laplace slot. -/
theorem corrected_pair_on_laplace_test {g : Metric (m + 1) M} {μ : Measure M}
    (hμ : MetricVolume g μ) (hb : ((J).boundary M).Nonempty)
    {k : Tensor (m + 1) M} (hk : SymmetricL2 k)
    {U : Set M} (hU : IsOpen U) (hUi : U ⊆ (J).interior M)
    {X : ∀ x : M, TangentSpace J x} (hX : LieOn g k X U)
    {α u z : M → ℝ} (hα : ContMDiff J Rr ∞ α) (hu : LaplaceSol g μ α u)
    (hz : ContMDiff J Rr ∞ z) (hzU : tsupport z ⊆ U) :
    (∫ x, variation g k u z x ∂μ) +
      (∫ x, (-T6.lap g z x) * T1Div.dr m u x (X x) ∂μ) +
      (∫ x, α x * T1Div.dr m z x (X x) ∂μ) = 0 := by
  obtain ⟨χ, hχ, hχ1, _, hχU, _⟩ := (HasCompactSupport.of_compactSpace z).isCompact
    |>.exists_contMDiff_one_nhds_tsupport_subset J hU hzU
  have hχ1' (x) (hx : x ∈ tsupport z) : χ =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
    hχ1.filter_mono (nhds_le_nhdsSet hx)
  let Γ := (J).boundary M
  have hΓ : Patch (m + 1) Γ := ⟨hb, Subset.rfl, by
    rw [show (Subtype.val : Γ → M) ⁻¹' Γ = univ from eq_univ_of_forall Subtype.property]
    exact isOpen_univ⟩
  have hΓm : MeasurableSet Γ := ((J).isClosed_boundary (n := ∞) (by simp)).measurableSet
  have hz0 : EqOn z 0 Γ := fun x hx => image_eq_zero_of_notMem_tsupport fun h =>
    disjoint_left.mp (J).disjoint_interior_boundary (hUi (hzU h)) hx
  have hsup (v : M → ℝ) : Supported (n := m + 1) Γ v := fun x _ => x.property
  have hGauge := cutoffTensor_weakGaugeBy hU hUi hX hχ hχU hΓm
  obtain ⟨Du, Dz, hDu, hDz, hVar⟩ := variation_split_field_aux hμ hΓ
    (symmetricL2_of_weakGaugeBy hGauge (cutoffTensor_symm g hk χ X))
    hGauge hu.1 hz (hsup u) (hsup z)
  have hsource : ContMDiff J Rr ∞ (fun x => -T6.lap g z x) := (contMDiff_model_lap g hz).neg
  have hA := laplaceSol_pairing_H1Zero hμ hsource (laplaceSol_neg_lap hμ hz hz0) hDu
  have hB := laplaceSol_pairing_H1Zero hμ hα hu hDz
  rw [hA, hB] at hVar
  have hvarEq : (∫ x, variation g (cutoffTensor g k χ X) u z x ∂μ) =
      ∫ x, variation g k u z x ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall (variation_cutoff_eq g k u z hχ1'))
  have hUeq (x) :
      (-T6.lap g z x) * T1Form.Xu u (fun x => χ x • X x) x =
      (-T6.lap g z x) * T1Div.dr m u x (X x) := by
    by_cases hx : x ∈ tsupport z
    · have heq : χ x • X x = X x := (hχ1' x hx).eq_of_nhds.symm ▸ one_smul ℝ (X x)
      change _ * T1Div.dr m _ x (χ x • X x) = _
      rw [heq]
    · have hzero : (-T6.lap g z x) = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun y => -T6.lap g z y)
          (fun h => hx (tsupport_neg_lap_subset g z h))
      rw [hzero, zero_mul, zero_mul]
  have hZeq (x) : α x * T1Form.Xu z (fun x => χ x • X x) x =
      α x * T1Div.dr m z x (X x) := by
    by_cases hx : x ∈ tsupport z
    · have heq : χ x • X x = X x := (hχ1' x hx).eq_of_nhds.symm ▸ one_smul ℝ (X x)
      change _ * T1Div.dr m _ x (χ x • X x) = _
      rw [heq]
    · have he : z =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport z).isOpen_compl.mem_nhds hx] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have hdz : mfderiv J Rr z x = 0 := by
        simpa only [Pi.zero_def, mfderiv_const, ContinuousLinearMap.comp_zero] using
          he.mfderiv_eq (I := J) (I' := Rr)
      change α x * (show ℝ from mfderiv J Rr z x (χ x • X x)) =
        α x * (show ℝ from mfderiv J Rr z x (X x))
      rw [hdz]
      rfl
  have hAC : (∫ x, ((-T6.lap g z x : ℝ) : ℂ) * (T1Form.Xu u (fun x => χ x • X x) x : ℂ) ∂μ) =
      ((∫ x, (-T6.lap g z x) * T1Div.dr m u x (X x) ∂μ : ℝ) : ℂ) := by
    simp only [← Complex.ofReal_mul, integral_complex_ofReal]
    exact congrArg Complex.ofReal (integral_congr_ae (Filter.Eventually.of_forall hUeq))
  have hBC : (∫ x, (α x : ℂ) * (T1Form.Xu z (fun x => χ x • X x) x : ℂ) ∂μ) =
      ((∫ x, α x * T1Div.dr m z x (X x) ∂μ : ℝ) : ℂ) := by
    simp only [← Complex.ofReal_mul, integral_complex_ofReal]
    exact congrArg Complex.ofReal (integral_congr_ae (Filter.Eventually.of_forall hZeq))
  rw [hvarEq, hAC, hBC, ← Complex.ofReal_neg, ← Complex.ofReal_sub] at hVar
  linarith only [Complex.ofReal_injective hVar]

end Cutoff

section Continuation

open scoped ENNReal

omit [ConnectedSpace M] in
theorem laplace_test_pair_symm {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    {z v : M → ℝ} (hz : ContMDiff J Rr ∞ z) (hv : ContMDiff J Rr ∞ v)
    (hz0 : EqOn z 0 ((J).boundary M)) (hv0 : EqOn v 0 ((J).boundary M)) :
    (∫ x, (-T6.lap g z x) * v x ∂μ) = ∫ x, z x * (-T6.lap g v x) ∂μ := by
  have h₁ := (laplaceSol_neg_lap hμ hz hz0).2.2 v hv hv0
  have h₂ := (laplaceSol_neg_lap hμ hv hv0).2.2 z hz hz0
  simp_rw [g.symm _ (grad g z _) (grad g v _)] at h₁
  rw [← h₁, h₂]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)

set_option maxHeartbeats 400000 in
/-- The very weak tests required by chart UCP follow from the global
distributional Laplace tests. -/
theorem chart_tests_of_manifold_laplace_tests {g : Metric (m + 1) M}
    {μ : Measure M} (hμ : MetricVolume g μ) {U : Set M}
    (hU : IsOpen U) (hUi : U ⊆ (J).interior M)
    {F : M → ℂ}
    (hF : ∀ p : M, LocalL2 ((extChartAt J p).target ∩ (extChartAt J p).symm ⁻¹' U)
      (fun y => F ((extChartAt J p).symm y)))
    (htest : ∀ z : M → ℝ, ContMDiff J Rr ∞ z → tsupport z ⊆ U →
      ∫ x, ((-T6.lap g z x : ℝ) : ℂ) * F x ∂μ = 0)
    (c : CoordPatch (m + 1) M) (hc : c.φ '' (c.U : Set (E (m + 1))) ⊆ U)
    {ψ : E (m + 1) → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψU : tsupport ψ ⊆ (c.U : Set (E (m + 1)))) :
    ∫ y, F (c.φ y) * (patchOp c g 0 0).appT ψ y = 0 := by
  let a := (patchOp c g 0 0).appT ψ
  let v := GP.testFn c ψ
  let v₁ (x : M) := (v x).re
  let v₂ (x : M) := (v x).im
  let q₁ (x : M) := -T6.lap g v₁ x
  let q₂ (x : M) := -T6.lap g v₂ x
  let q (x : M) : ℂ := (q₁ x : ℂ) + Complex.I * (q₂ x : ℂ)
  have hv := GP.contMDiff_testFn c hψ hψc hψU
  have hvU : tsupport v ⊆ U := (GP.tsupport_testFn c hψc hψU).trans (image_mono hψU |>.trans hc)
  have hv₁ : ContMDiff J Rr ∞ v₁ := Complex.reCLM.contDiff.contMDiff.comp hv
  have hv₂ : ContMDiff J Rr ∞ v₂ := Complex.imCLM.contDiff.contMDiff.comp hv
  have hv₁U : tsupport v₁ ⊆ U := (closure_mono (s := Function.support v₁) (t := Function.support v) (fun x h => by
    by_contra hv0
    change ¬ v x ≠ 0 at hv0
    exact h (by simp [v₁, not_not.mp hv0]))).trans hvU
  have hv₂U : tsupport v₂ ⊆ U := (closure_mono (s := Function.support v₂) (t := Function.support v) (fun x h => by
    by_contra hv0
    change ¬ v x ≠ 0 at hv0
    exact h (by simp [v₂, not_not.mp hv0]))).trans hvU
  have hv₁₀ : EqOn v₁ 0 ((J).boundary M) := fun x hx => image_eq_zero_of_notMem_tsupport
    (fun h => disjoint_left.mp (J).disjoint_interior_boundary (hUi (hv₁U h)) hx)
  have hv₂₀ : EqOn v₂ 0 ((J).boundary M) := fun x hx => image_eq_zero_of_notMem_tsupport
    (fun h => disjoint_left.mp (J).disjoint_interior_boundary (hUi (hv₂U h)) hx)
  obtain ⟨_, hFa, Dv, hDv⟩ := G11.patch_smooth_test_lift hμ T5.smoothForm_zero
    (MemLp.zero : MemLp (0 : M → ℂ) ⊤ μ) c ⟨hψ, hψc, hψU⟩
  rw [neg_zero] at hDv
  change WeakDirichlet g μ 0 0 v Dv (G11.Fsrc g c a) at hDv
  let : IsFiniteMeasure μ := hμ.isFiniteMeasure
  have hq₁ : ContMDiff J Rr ∞ q₁ := (contMDiff_model_lap g hv₁).neg
  have hq₂ : ContMDiff J Rr ∞ q₂ := (contMDiff_model_lap g hv₂).neg
  have hq : Continuous q := (Complex.continuous_ofReal.comp hq₁.continuous).add
    (continuous_const.mul (Complex.continuous_ofReal.comp hq₂.continuous))
  have hQa : MemLp q 2 μ := T5.memLp_two_of_continuous hq
  have htz : ∀ z : M → ℝ, ContMDiff J Rr ∞ z → tsupport z ⊆ U →
      (∫ x, (z x : ℂ) * (G11.Fsrc g c a x - q x) ∂μ) = 0 := by
    intro z hz hzU
    have hz0 : EqOn z 0 ((J).boundary M) := fun x hx => image_eq_zero_of_notMem_tsupport
      (fun h => disjoint_left.mp (J).disjoint_interior_boundary (hUi (hzU h)) hx)
    have hzC : ContMDiff J 𝓘(ℝ, ℂ) ∞ (fun x => (z x : ℂ)) :=
      Complex.ofRealCLM.contDiff.contMDiff.comp hz
    have hsource := hDv.2 (fun x => (z x : ℂ)) hzC (fun x hx => by simp [hz0 hx])
    rw [greenPair_laplace_real g μ v Dv hz, laplaceSol_pairing_H1Zero hμ
      (contMDiff_model_lap g hz).neg (laplaceSol_neg_lap hμ hz hz0) hDv.1] at hsource
    have hs :
        (∫ x, ((-T6.lap g z x : ℝ) : ℂ) * v x ∂μ) = ∫ x, (z x : ℂ) * q x ∂μ := by
      let b (x : M) := -T6.lap g z x
      have hb : Continuous b := (contMDiff_model_lap g hz).continuous.neg
      have hi (f h : M → ℝ) (hf : Continuous f) (hh : Continuous h) :
          Integrable (fun x => ((f x * h x : ℝ) : ℂ)) μ :=
        (Complex.continuous_ofReal.comp (hf.mul hh)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hvsplit (x) : (v₁ x : ℂ) + Complex.I * (v₂ x : ℂ) = v x := by
        rw [mul_comm Complex.I]
        exact Complex.re_add_im (v x)
      have hleft (x) : (b x : ℂ) * v x =
          ((b x * v₁ x : ℝ) : ℂ) + Complex.I * ((b x * v₂ x : ℝ) : ℂ) := by
        rw [← hvsplit]
        push_cast
        ring
      have hright (x) : (z x : ℂ) * q x =
          ((z x * q₁ x : ℝ) : ℂ) + Complex.I * ((z x * q₂ x : ℝ) : ℂ) := by
        dsimp [q]
        push_cast
        ring
      change (∫ x, (b x : ℂ) * v x ∂μ) = _
      simp_rw [hleft, hright]
      rw [integral_add (hi _ _ hb hv₁.continuous) ((hi _ _ hb hv₂.continuous).const_mul _),
        integral_add (hi _ _ hz.continuous hq₁.continuous) ((hi _ _ hz.continuous hq₂.continuous).const_mul _)]
      simp only [integral_const_mul, integral_complex_ofReal]
      rw [laplace_test_pair_symm hμ hz hv₁ hz0 hv₁₀, laplace_test_pair_symm hμ hz hv₂ hz0 hv₂₀]
    have hz₂ : MemLp (fun x => (z x : ℂ)) 2 μ := T5.memLp_two_of_continuous hzC.continuous
    simp_rw [mul_sub]
    have hInt₁ : Integrable (fun x => (z x : ℂ) * G11.Fsrc g c a x) μ := hz₂.integrable_mul hFa
    have hInt₂ : Integrable (fun x => (z x : ℂ) * q x) μ := hz₂.integrable_mul hQa
    rw [integral_sub hInt₁ hInt₂, ← hs, hsource]
    rw [sub_eq_zero]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)
  have hEq := ae_zero_of_manifold_tests hμ hU hUi (F := fun x => G11.Fsrc g c a x - q x)
    (fun p K hK hKc => G6.localL2_chart_of_memLp hμ p (hFa.sub hQa) K (hK.trans inter_subset_left) hKc)
    htz
  have hEq' : ∀ᵐ x ∂μ, G11.Fsrc g c a x = q x := by
    filter_upwards [(ae_restrict_iff' hU.measurableSet).1 hEq] with x hx
    by_cases hxu : x ∈ U
    · exact sub_eq_zero.1 (hx hxu)
    · have h₁ : q₁ x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hxu (hv₁U (tsupport_neg_lap_subset g v₁ h))
      have h₂ : q₂ x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hxu (hv₂U (tsupport_neg_lap_subset g v₂ h))
      simp [q, h₁, h₂, G11.Fsrc_of_notMem g c a (fun hz => hxu (hc hz))]
  have hchart := G11.integral_Fsrc hμ c (u := F) (a := a)
  change ∫ y, F (c.φ y) * a y = 0
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (c.U : Set (E (m + 1))))
    (fun y hy => by
      have : y ∉ tsupport ψ := fun h => hy (hψU h)
      simp [a, Thm21.appT_eq_zero_of_not_mem_tsupport _ this])]
  rw [← hchart, integral_congr_ae (hEq'.mono fun x hx => congrArg (F x * ·) hx)]
  have hI₁ : Integrable (fun x => (q₁ x : ℂ) * F x) μ :=
    integrable_manifold_test_mul hμ hF hq₁.continuous ((tsupport_neg_lap_subset g v₁).trans hv₁U)
  have hI₂ : Integrable (fun x => (q₂ x : ℂ) * F x) μ :=
    integrable_manifold_test_mul hμ hF hq₂.continuous ((tsupport_neg_lap_subset g v₂).trans hv₂U)
  have he (x) : F x * q x = (q₁ x : ℂ) * F x + Complex.I * ((q₂ x : ℂ) * F x) := by
    dsimp [q]
    ring
  simp_rw [he]
  rw [integral_add hI₁ (hI₂.const_mul _), integral_const_mul, htest v₁ hv₁ hv₁U, htest v₂ hv₂ hv₂U]
  ring

omit [ConnectedSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M] in
theorem localL2_patch_of_chart_localL2 (g : Metric (m + 1) M) (c : CoordPatch (m + 1) M)
    {U : Set M} (hc : c.φ '' (c.U : Set (E (m + 1))) ⊆ U) {F : M → ℂ}
    (hF : ∀ p : M, LocalL2 ((extChartAt J p).target ∩ (extChartAt J p).symm ⁻¹' U)
      (fun y => F ((extChartAt J p).symm y))) :
    LocalCalderon.L2Loc (c.U : Set (E (m + 1))) (F ∘ c.φ) := by
  have hchart (p : M) {K : Set (E (m + 1))} (hK : K ⊆ GP.W c p) (hKc : IsCompact K) :
      MemLp (F ∘ c.φ) 2 (volume.restrict K) := by
    let e := extChartAt J p
    have himg : IsCompact ((e ∘ c.φ) '' K) :=
      hKc.image_of_continuousOn ((GP.contDiffOn_chi c p).continuousOn.mono hK)
    have hsub : (e ∘ c.φ) '' K ⊆ e.target ∩ e.symm ⁻¹' U := by
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨interior_subset (GP.chi_mem_interior c p (hK hy)), ?_⟩
      show e.symm (e (c.φ y)) ∈ U
      rw [e.left_inv (hK hy).2]
      exact hc ⟨y, (hK hy).1, rfl⟩
    have h₂ := (hF p _ hsub himg).comp_restrict_of_isCompact (GP.isOpen_W c p)
      ((GP.contDiffOn_chi c p).of_le (by simp)) (fun y hy => GP.det_chi_ne g c p (hK hy)) hKc hK
    refine h₂.ae_eq (ae_restrict_of_forall_mem hKc.measurableSet fun y hy => ?_)
    change F (e.symm (e (c.φ y))) = F (c.φ y)
    rw [e.left_inv (hK hy).2]
  intro K hK hKc
  have hex : ∀ y (hy : y ∈ K), ∃ N : Set (E (m + 1)),
      N ∈ 𝓝 y ∧ N ⊆ GP.W c (c.φ y) ∧ IsCompact N :=
    fun y hy => local_compact_nhds ((GP.isOpen_W c (c.φ y)).mem_nhds
      ⟨hK hy, mem_extChartAt_source _⟩)
  choose N hN₁ hN₂ hN₃ using hex
  obtain ⟨t, ht⟩ := hKc.elim_nhds_subcover' (fun y hy => N y hy) hN₁
  have hsub : K ⊆ ⋃ i ∈ t, (K ∩ N i.1 i.2) := by
    intro y hy
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 (ht hy)
    exact mem_iUnion₂.2 ⟨i, hi, hy, hyi⟩
  exact (memLp_biUnion (μ := volume) (f := F ∘ c.φ) (q := 2) (fun i : K => K ∩ N i.1 i.2)
    (fun i => hchart (c.φ i.1) (inter_subset_right.trans (hN₂ _ _))
      (hKc.inter_right (hN₃ _ _).isClosed)) t).mono_measure (Measure.restrict_mono hsub le_rfl)

theorem ucp_manifold_laplace_tests {g : Metric (m + 1) M} {μ : Measure M}
    (hμ : MetricVolume g μ) {U : Set M} (hU : IsOpen U) (hUc : IsConnected U)
    (hUi : U ⊆ (J).interior M) {V : Set M} (hV : IsOpen V) (hVne : V.Nonempty) (hVU : V ⊆ U)
    {F : M → ℂ}
    (hF : ∀ p : M, LocalL2 ((extChartAt J p).target ∩ (extChartAt J p).symm ⁻¹' U)
      (fun y => F ((extChartAt J p).symm y)))
    (htest : ∀ z : M → ℝ, ContMDiff J Rr ∞ z → tsupport z ⊆ U →
      ∫ x, ((-T6.lap g z x : ℝ) : ℂ) * F x ∂μ = 0)
    (hzero : F =ᵐ[μ.restrict V] 0) :
    F =ᵐ[μ.restrict U] 0 := by
  let : SecondCountableTopology (EuclideanHalfSpace (m + 1)) := by
    unfold EuclideanHalfSpace
    infer_instance
  let : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace (m + 1)) M
  let Z : Set M := {x | ∃ W, IsOpen W ∧ x ∈ W ∧ F =ᵐ[μ.restrict W] 0}
  have hZo : IsOpen Z := by
    refine isOpen_iff_forall_mem_open.2 fun x ⟨W, hW, hxW, hW0⟩ =>
      ⟨W, fun y hy => ⟨W, hW, hy, hW0⟩, hW, hxW⟩
  have hVZ : V ⊆ Z := fun x hx => ⟨V, hV, hx, hzero⟩
  obtain ⟨v, hv⟩ := hVne
  have hUZ : U ⊆ Z := by
    refine hUc.isPreconnected.subset_of_closure_inter_subset hZo
      ⟨v, hVU hv, hVZ hv⟩ ?_
    rintro x ⟨hxc, hxU⟩
    obtain ⟨c, hc₀, hcconn, hcU⟩ := GP.exists_patch (hUi hxU) hU hxU
    have hx0 : x ∈ c.φ '' (c.U : Set (E (m + 1))) := ⟨0, c.zero_mem, hc₀⟩
    obtain ⟨z, hzS, hzZ⟩ := mem_closure_iff.1 hxc _ c.isOpen_image hx0
    obtain ⟨y₁, hy₁, rfl⟩ := hzS
    let V' := (c.U : Set (E (m + 1))) ∩ c.φ ⁻¹' Z
    have hV'o : IsOpen V' := c.smooth.continuousOn.isOpen_inter_preimage c.U.isOpen hZo
    have hloc : ∀ y ∈ V', y ∈ LocalCalderon.ZeroLoc (F ∘ c.φ) := by
      rintro y ⟨hyU, W, hW, hyW, hW0⟩
      have hNo := c.smooth.continuousOn.isOpen_inter_preimage c.U.isOpen hW
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hNo y ⟨hyU, hyW⟩
      refine ⟨ε, hε, ?_⟩
      have hP : ∀ᵐ x ∂μ.restrict (c.φ '' (c.U : Set (E (m + 1)))), x ∈ W → F x = 0 :=
        ae_restrict_of_ae (ae_imp_of_ae_restrict hW0)
      have h₁ := (ae_patch (m + 1) M hμ c (fun x => x ∈ W → F x = 0)).1 hP
      have h₂ := ae_restrict_of_ae_restrict_of_subset
        (fun w hw => (hball hw).1 : Metric.ball y ε ⊆ (c.U : Set (E (m + 1)))) h₁
      exact (ae_restrict_iff' Metric.isOpen_ball.measurableSet).2
        (((ae_restrict_iff' Metric.isOpen_ball.measurableSet).1 h₂).mono fun w hw hwb => hw hwb (hball hwb).2)
    have hres := GP.ucp_op c.U hcconn (patchOp c g 0 0)
      (G11.patchOp_admissible hμ c T5.smoothForm_zero MemLp.zero)
      (F ∘ c.φ) (localL2_patch_of_chart_localL2 g c hcU hF)
      (fun _ hψ hψc hψU => chart_tests_of_manifold_laplace_tests hμ hU hUi hF htest c hcU hψ hψc hψU)
      V' hV'o ⟨y₁, hy₁, hzZ⟩ inter_subset_left (LocalCalderon.ae_zero_of_zeroLoc hloc)
    exact ⟨_, c.isOpen_image, hx0, (ae_patch (m + 1) M hμ c (fun x => F x = 0)).2 hres⟩
  exact GP.ae_zero_of_local (fun x hx => hUZ hx)

omit [IsManifold J ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M] in
/-- For a single source on the cap, its Lie correction satisfies the
homogeneous equation and has zero cap data. This bypasses the need
to construct the joint kernel on the full square for T10. -/
theorem field_identity_from_cap_succ : field_identityStmt (m + 1) M := by
  intro _ _ _ _ _ _ hn Γ hΓ c g g' μ μ' hμ hμ' hg k k' hk hck hinv
    U hU hUc hUi hEU X hX hXE E₀ hE₀ hE₀E α u hα hαE hu w Dw hw
  have hb := hΓ.1.mono hΓ.2.1
  have hαcap : tsupport α ⊆ c.E := hαE.trans (subset_closure.trans hE₀E)
  have hαzero (x : M) (z : M → ℝ) : α x * T1Div.dr m z x (X x) = 0 := by
    by_cases hx : x ∈ c.E
    · simp [hXE x hx]
    · simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hαcap h))]
  obtain ⟨k₀, hc₀, hk₀⟩ := exists_capTensor (m + 1) M c hk
  have hk' : SymmetricL2 k' := (capTensor_eq c hck hc₀).symm ▸ hk₀
  let F (x : M) : ℂ := w x + (T1Div.dr m u x (X x) : ℂ)
  have hwloc (p : M) : LocalL2 (extChartAt J p).target (fun y => w ((extChartAt J p).symm y)) :=
    (hw.1 p).1
  have hFloc (p : M) : LocalL2 ((extChartAt J p).target ∩ (extChartAt J p).symm ⁻¹' U)
      (fun y => F ((extChartAt J p).symm y)) := by
    intro K hK hKc
    exact (hwloc p K (hK.trans inter_subset_left) hKc).add
      (localL2_field_observation hU hUi hX hu.1 p K hK hKc)
  have hwcap : ∀ᵐ x ∂μ'.restrict c.E, w x = 0 := by
    apply ae_zero_of_manifold_tests hμ' c.isOpen_E c.E_interior
    · exact fun p K hK hKc => hwloc p K (hK.trans inter_subset_left) hKc
    · intro β hβ hβE
      obtain ⟨v, hv⟩ := T5.exists_sol hμ' hb hβ
      have hrec := laplaceSol_pairing_H1Zero hμ' hβ hv hw.1
      rw [← hrec, hw.2 v hv.1 hv.2.1, integral_complex_ofReal,
        cap_variation_eq c hμ hμ' hg hk hck hu.1 hv.1,
        hinv _ _ (harmonicTest_of_source (m + 1) M c hμ hμ' hg hα hαcap hu)
          (harmonicTest_of_source (m + 1) M c hμ hμ' hg hβ hβE hv), Complex.ofReal_zero]
  have hFcap : F =ᵐ[μ'.restrict c.E] 0 := by
    filter_upwards [hwcap, ae_restrict_mem c.isOpen_E.measurableSet] with x hx hxE
    simp [F, hx, hXE x hxE]
  have htest (z : M → ℝ) (hz : ContMDiff J Rr ∞ z) (hzU : tsupport z ⊆ U) :
      ∫ x, ((-T6.lap g' z x : ℝ) : ℂ) * F x ∂μ' = 0 := by
    have hz0 : EqOn z 0 ((J).boundary M) := fun x hx => image_eq_zero_of_notMem_tsupport
      (fun h => disjoint_left.mp (J).disjoint_interior_boundary (hUi (hzU h)) hx)
    have hsource : ContMDiff J Rr ∞ (fun x => -T6.lap g' z x) := (contMDiff_model_lap g' hz).neg
    have hsourceU := (tsupport_neg_lap_subset g' z).trans hzU
    have h₀ : Integrable (fun x => ((-T6.lap g' z x : ℝ) : ℂ) * w x) μ' :=
      integrable_manifold_test_mul hμ' (fun p K hK hKc => hwloc p K (hK.trans inter_subset_left) hKc)
        hsource.continuous hsourceU
    have h₁ : Integrable (fun x => ((-T6.lap g' z x : ℝ) : ℂ) * (T1Div.dr m u x (X x) : ℂ)) μ' :=
      integrable_manifold_test_mul hμ' (localL2_field_observation hU hUi hX hu.1)
        hsource.continuous hsourceU
    have hrec := laplaceSol_pairing_H1Zero hμ' hsource (laplaceSol_neg_lap hμ' hz hz0) hw.1
    have hpair := corrected_pair_on_laplace_test hμ' hb hk' hU hUi hX hα hu hz hzU
    simp_rw [hαzero _ z, integral_zero, add_zero] at hpair
    simp only [F, mul_add]
    rw [integral_add h₀ h₁, ← hrec, hw.2 z hz hz0]
    simp only [← Complex.ofReal_mul, integral_complex_ofReal, ← Complex.ofReal_add, hpair, Complex.ofReal_zero]
  have hae := ucp_manifold_laplace_tests hμ' hU hUc hUi c.isOpen_E c.isConnected_E.nonempty hEU
    hFloc htest hFcap
  exact hae.mono fun x hx => eq_neg_of_add_eq_zero_right hx

end Continuation

section General

variable {n : ℕ} [NeZero n] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace n) N]

theorem field_identity_from_cap : field_identityStmt n N := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 :=
    ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne n)).symm⟩
  exact field_identity_from_cap_succ

end General

end LocalCalderon.Global

#print axioms LocalCalderon.Global.KX_vanish_cap
#print axioms LocalCalderon.Global.field_identity_from_cap
