module

public import Proof.LocalCalderon.GlobalT11FieldExtension
public import Proof.LocalCalderon.GlobalT11Cross
import Proof.LocalCalderon.GlobalPatchTopology
import Proof.LocalCalderon.TransportExt
public import Proof.LocalCalderon.GlobalT11Residual
public import Proof.LocalCalderon.GlobalT11CorrectedKernel
import Proof.LocalCalderon.GlobalT8FieldIdentity
import Proof.LocalCalderon.GlobalT10Field
import Proof.LocalCalderon.GlobalL1Interior
import Proof.LocalCalderon.GlobalT9FieldCoordinates
import Proof.LocalCalderon.GlobalCapTensorMain
import Proof.LocalCalderon.GlobalT5
import Proof.LocalCalderon.GlobalPatchMetric
import Proof.LocalCalderon.GlobalG11Adm
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

@[expose] public section
noncomputable section
namespace LocalCalderon.Global
open Set MeasureTheory Filter
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]

local notation "J" => 𝓡∂ n
local notation "Ie" => 𝓘(ℝ, E n)
local notation "Rr" => 𝓘(ℝ, ℝ)

/-- The harmonic coordinates, touching side, and the shared extensions of the field
obtained from the corresponding sources before forming the residual tensor. -/
structure HarmonicContactSetup (g : Metric n M) (μ : Measure M) (k : Tensor n M)
    (O : Set M) (X : ∀ x : M, TangentSpace J x) where
  cp : CoordPatch n M
  wide : CoordPatch n M
  wide_phi : cp.φ = wide.φ
  wide_psi : cp.ψ = wide.ψ
  cutoff : M → ℝ
  cutoff_smooth : ContMDiff J Rr ∞ cutoff
  cutoff_support : tsupport cutoff ⊆ wide.φ '' (wide.U : Set (E n))
  cutoff_one : ∀ x ∈ cp.φ '' (cp.U : Set (E n)), cutoff =ᶠ[𝓝 x] fun _ => (1 : ℝ)
  I : Thm21.Interface n
  domain : I.U = cp.U
  center_out : cp.φ 0 ∉ O
  center_closure : cp.φ 0 ∈ closure O
  side_in : I.W ⊆ cp.φ ⁻¹' O
  E₀ : Set M
  sources : Fin n → M → ℝ
  u : Fin n → M → ℝ
  offset : Fin n → ℝ
  no_sources : cp.φ '' (cp.U : Set (E n)) ∩ closure E₀ = ∅
  harmonic : ∀ i, ContMDiff J Rr ∞ (sources i) ∧ tsupport (sources i) ⊆ E₀ ∧
    LaplaceSol g μ (sources i) (u i)
  coordinates : ∀ y ∈ (cp.U : Set (E n)), ∀ i, u i (cp.φ y) = y i + offset i
  w : Fin n → M → ℂ
  Dw : Fin n → Form n M
  weak_solutions : ∀ i, BSol g μ k (u i) (w i) (Dw i)
  l2_components : ∀ a, LocalL2 (cp.U : Set (E n)) (fun y => -(w a (cp.φ y)).re)
  weak_components : ∀ i a, WeakPartial (cp.U : Set (E n)) i (fun y => -(w a (cp.φ y)).re)
    (fun y => -(Dw a (cp.φ y) (mfderiv Ie J cp.φ y (axis i))).re)
  agreement : ∀ᵐ x ∂μ.restrict (O ∩ cp.φ '' (cp.U : Set (E n))), contactField cp w x = X x

theorem exists_harmonicContactSetup (hT9 : harmonic_coordinatesStmt n M)
    (hn : 3 ≤ n) {Γ : Set M} (hΓ : Patch n Γ) (c : Cap n Γ)
    {g g' : Metric n M} {μ μ' : Measure M} (hμ : MetricVolume g μ)
    (hμ' : MetricVolume g' μ') (hg : CapMetric c g g') {k k' : Tensor n M}
    (hk : SymmetricL2 k) (hck : CapTensor c k k') (hinv : Invisible g μ Γ k)
    {O : Set M} (hO : IsOpen O) (hOc : IsConnected O) (hOi : O ⊆ (J).interior M)
    (hEO : c.E ⊆ O) {X : ∀ x : M, TangentSpace J x}
    (hX : LieOn g' k' X O) (hXE : ∀ x ∈ c.E, X x = 0)
    (hne : O ≠ (J).interior M) :
    Nonempty (HarmonicContactSetup g' μ' k' O X) := by
  have hz : ∃ z ∈ (J).interior M, z ∈ closure O ∧ z ∉ O := by
    by_contra! h
    have hcover : (J).interior M ⊆ O ∪ (closure O)ᶜ := by
      intro x hx
      by_cases hx' : x ∈ closure O
      · exact Or.inl (h x hx hx')
      · exact Or.inr hx'
    have hsub := (isConnected_interior n M).isPreconnected.subset_left_of_subset_union
      hO isClosed_closure.isOpen_compl (disjoint_compl_right_iff_subset.mpr subset_closure)
      hcover (hOc.nonempty.mono (subset_inter hOi Subset.rfl))
    exact hne (Subset.antisymm hOi hsub)
  obtain ⟨z, hzi, hzcl, hzo⟩ := hz
  obtain ⟨q, hq⟩ := c.isConnected_E.nonempty
  obtain ⟨F, hFq, hF, hFE⟩ := exists_mem_nhds_isClosed_subset (c.isOpen_E.mem_nhds hq)
  let E₀ := interior F
  have hE₀ : IsOpen E₀ := isOpen_interior
  have hE₀E : closure E₀ ⊆ c.E := (closure_minimal interior_subset hF).trans hFE
  have hq₀ : q ∈ E₀ := mem_interior_iff_mem_nhds.2 hFq
  obtain ⟨α, u, cp, hp, hdisj, hdata, hcoord⟩ :=
    hT9 hn hμ' (hΓ.1.mono hΓ.2.1) hE₀ ⟨q, hq₀⟩ (hE₀E.trans c.E_interior)
      (p := z) ⟨hzi, fun h => hzo (hEO (hE₀E h))⟩
  obtain ⟨wide, cp', I, b, K, hφ, hψ, hK, hsub, hKU, hp', hcl', hI, hW, hsv, hcoord'⟩ :=
    exists_recentered_harmonic_contact cp hO (hp ▸ hzcl) (hp ▸ hzo) hcoord
  have hU : (cp'.U : Set (E n)) ⊆ wide.U := hsub.trans hKU
  have hnosrc : cp'.φ '' (cp'.U : Set (E n)) ∩ closure E₀ = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x hx =>
      (eq_empty_iff_forall_notMem.mp hdisj x) ⟨hsv (image_mono hU (hφ ▸ hx.1)), hx.2⟩
  have hcoord'' : ∀ y ∈ (cp'.U : Set (E n)), ∀ i, u i (cp'.φ y) = y i + b i := by
    rw [hφ]
    exact fun y hy => hcoord' y (hU hy)
  have hcomp := hK.image_of_continuousOn (wide.smooth.continuousOn.mono hKU)
  obtain ⟨χ, hχ, hχone, _, hχs, _⟩ :=
    hcomp.exists_contMDiff_one_nhds_tsupport_subset J wide.isOpen_image (image_mono hKU)
  have hχone' (x : M) (hx : x ∈ cp'.φ '' (cp'.U : Set (E n))) :
      χ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    have hx' : x ∈ wide.φ '' K := image_mono hsub (hφ ▸ hx)
    have hN := mem_nhdsSet_iff_forall.1 hχone x hx'
    filter_upwards [hN] with y hy
    exact hy
  obtain ⟨w, Dw, hw, _, hagree⟩ :=
    exists_contactField_data hn hΓ c hμ hμ' hg hk hck hinv hO hOc hOi hEO hX hXE hE₀ hE₀E cp' hdata hcoord''
  exact ⟨⟨cp', wide, hφ, hψ, χ, hχ, hχs, hχone', I, hI, hp', hcl', hW,
    E₀, α, u, b, hnosrc, hdata, hcoord'', w, Dw, hw,
    fun a => contact_l2_components g' cp' (hw a).1,
    contact_weakPartial g' cp' (fun a => (hw a).1), hagree⟩⟩

/-- The supported source equations imply the harmonic condition in the final contact chart. -/
theorem HarmonicContactSetup.harmonicColumns
    {g : Metric n M} {μ : Measure M} {k : Tensor n M} {O : Set M}
    {X : ∀ x : M, TangentSpace J x} (S : HarmonicContactSetup g μ k O X)
    (hμ : MetricVolume g μ) (a : Fin n) {x : E n} (hx : x ∈ S.I.U) :
    (∑ i, Thm21.d1 (fun z => Thm21.Dg (pullMetric g S.cp.φ) z i a) i x) = 0 := by
  rw [S.domain] at hx
  refine contact_harmonic_column hμ S.cp (S.harmonic a).2.2 ?_ a (S.offset a)
    (fun y hy => S.coordinates y hy a) hx
  intro y hy
  apply image_eq_zero_of_notMem_tsupport
  intro h
  have hz : S.cp.φ y ∈ S.cp.φ '' (S.cp.U : Set (E n)) ∩ closure S.E₀ :=
    ⟨⟨y, hy, rfl⟩, subset_closure ((S.harmonic a).2.1 h)⟩
  simp [S.no_sources] at hz

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- A local Lie identity for the extended field on a neighborhood of contact
gives a strictly larger connected Lie domain. -/
theorem HarmonicContactSetup.extend_lieOn
    {g : Metric n M} {μ : Measure M} {k : Tensor n M} {O : Set M}
    {X : ∀ x : M, TangentSpace J x} (S : HarmonicContactSetup g μ k O X)
    (hμ : MetricVolume g μ) (hO : IsOpen O) (hOc : IsConnected O)
    (hOi : O ⊆ (J).interior M) (hX : LieOn g k X O)
    {Ecap : Set M} (hE : Ecap ⊆ O) (hXE : ∀ x ∈ Ecap, X x = 0)
    {V : Set (E n)} (hV : V ∈ 𝓝 (0 : E n))
    (hLie : LieOn g k (contactField S.cp S.w) (S.cp.φ '' (V ∩ (S.cp.U : Set (E n))))) :
    ∃ (O' : Set M) (X' : ∀ x : M, TangentSpace J x), IsOpen O' ∧ IsConnected O' ∧ O ⊆ O' ∧
      O' ⊆ (J).interior M ∧ LieOn g k X' O' ∧ (∀ x ∈ Ecap, X' x = 0) ∧ ¬ O' ⊆ O := by
  classical
  let c := S.cp
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hV (c.U.isOpen.mem_nhds c.zero_mem) :
      V ∩ (c.U : Set (E n)) ∈ 𝓝 (0 : E n))
  let B := Metric.ball (0 : E n) r
  let N := c.φ '' B
  have hBU : B ⊆ (c.U : Set (E n)) := hrsub.trans inter_subset_right
  have hNsub : N ⊆ c.φ '' (c.U : Set (E n)) := image_mono hBU
  have hN : IsOpen N := by
    have heq : N = c.φ '' (c.U : Set (E n)) ∩ c.ψ ⁻¹' B := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨⟨y, hBU hy, rfl⟩, by rwa [mem_preimage, c.left_inv y (hBU hy)]⟩
      · rintro ⟨⟨y, hy, rfl⟩, hyB⟩
        exact ⟨y, by simpa only [mem_preimage, c.left_inv y hy] using hyB, rfl⟩
    rw [heq]
    exact c.inv_smooth.continuousOn.isOpen_inter_preimage c.isOpen_image Metric.isOpen_ball
  have hN₀ : c.φ 0 ∈ N := ⟨0, Metric.mem_ball_self hr, rfl⟩
  have hNc : IsConnected N :=
    (convex_ball (0 : E n) r).isConnected ⟨0, Metric.mem_ball_self hr⟩
      |>.image _ (c.smooth.continuousOn.mono hBU)
  obtain ⟨q, hqN, hqO⟩ := mem_closure_iff.mp S.center_closure N hN hN₀
  have hNi : N ⊆ (J).interior M := hNsub.trans c.image_interior
  let Y := contactField c S.w
  let X' (x : M) := if x ∈ O then X x else Y x
  have hYN : LieOn g k Y N := lieOn_mono hLie (image_mono hrsub)
  have hEqO : ∀ᵐ x ∂μ.restrict O, X' x = X x :=
    (ae_restrict_mem hO.measurableSet).mono fun x hx => ite_eq_left hx
  have hagree : ∀ᵐ x ∂μ.restrict N, x ∈ O → Y x = X x := by
    refine ae_restrict_of_ae_restrict_of_subset hNsub ?_
    rw [ae_restrict_iff' c.isOpen_image.measurableSet]
    have hm : MeasurableSet (O ∩ c.φ '' (c.U : Set (E n))) :=
      hO.measurableSet.inter c.isOpen_image.measurableSet
    filter_upwards [(ae_restrict_iff' hm).1 S.agreement] with x hx hxU hxO
    exact hx ⟨hxO, hxU⟩
  have hEqN : ∀ᵐ x ∂μ.restrict N, X' x = Y x := by
    filter_upwards [hagree] with x hx
    by_cases ho : x ∈ O
    · exact (ite_eq_left ho).trans (hx ho).symm
    · exact ite_eq_right ho
  let U : Bool → Set M := fun b => if b then O else N
  let Z : Bool → ∀ x : M, TangentSpace J x := fun b => if b then X else Y
  have hUU : (⋃ b, U b) = O ∪ N := by
    ext x
    simp [U, Bool.exists_bool, or_comm]
  have hglue : LieOn g k X' (O ∪ N) := by
    rw [← hUU]
    apply lieOn_iUnion_of_ae (U := U) (Y := Z) hμ
    · intro b; cases b <;> assumption
    · intro b; cases b <;> assumption
    · intro b; cases b <;> assumption
    · intro b; cases b <;> assumption
  refine ⟨O ∪ N, X', hO.union hN, hOc.union ⟨q, hqO, hqN⟩ hNc, subset_union_left,
    union_subset hOi hNi, hglue, ?_, ?_⟩
  · intro x hx
    rw [show X' x = X x from ite_eq_left (hE hx)]
    exact hXE x hx
  · intro h
    exact S.center_out (h (Or.inr hN₀))

theorem HarmonicContactSetup.residual_divergence
    {g : Metric n M} {μ : Measure M} {k : Tensor n M} {O : Set M}
    {X : ∀ x : M, TangentSpace J x} (S : HarmonicContactSetup g μ k O X)
    (hμ : MetricVolume g μ) (hk : SymmetricL2 k)
    (a : Fin n) (φ : E n → ℂ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ S.I.U) :
    (∑ i, ∫ y, contactResidualDensity g k S.cp S.w S.Dw y i a * Thm21.d1 φ i y) = 0 := by
  rw [S.domain] at hφU
  refine contact_div_complex_of_real (U := (S.cp.U : Set (E n))) (fun i y => ?_)
    (fun i => contactResidualDensity_l2 g hk S.cp (fun a => (S.weak_solutions a).1) i a)
    (fun φ hφ hφc hφU => ?_) hφ hφc hφU
  · simp only [contactResidualDensity, Complex.ofReal_re]
  · apply contactResidualDensity_div_real hμ hk S.cp (fun a => (S.harmonic a).2.2.1)
      S.coordinates (fun a y hy => S.harmonicColumns hμ a (by rwa [S.domain])) S.weak_solutions a hφ hφc hφU

/-- A single globally square-integrable residual tensor represents the corrected
pairing throughout the narrowed contact chart. -/
theorem HarmonicContactSetup.exists_fixed_residual
    {g : Metric n M} {μ : Measure M} {k : Tensor n M} {O : Set M}
    {X : ∀ x : M, TangentSpace J x} (S : HarmonicContactSetup g μ k O X)
    (hμ : MetricVolume g μ) (hb : ((J).boundary M).Nonempty) (hk : SymmetricL2 k)
    (hO : IsOpen O) (hOi : O ⊆ (J).interior M) (hX : LieOn g k X O) :
    ∃ k₀ : Tensor n M, SymmetricL2 k₀ ∧
      (∀ y ∈ S.cp.U, contactTensorCoeff k₀ S.cp y = contactResidual g k S.cp S.w S.Dw y) ∧
      (∀ᵐ x ∂μ.restrict (S.cp.φ '' S.I.W), k₀ x = 0) ∧
      ∀ {η β u v : M → ℝ},
        ContMDiff J Rr ∞ η → ContMDiff J Rr ∞ β →
        tsupport η ⊆ S.cp.φ '' (S.cp.U : Set (E n)) →
        tsupport β ⊆ S.cp.φ '' (S.cp.U : Set (E n)) →
        LaplaceSol g μ η u → LaplaceSol g μ β v →
        (∫ x, variation g k₀ u v x ∂μ) =
          (∫ x, variation g k u v x ∂μ) +
            (∫ x, η x * (show ℝ from mfderiv J Rr v x (contactField S.cp S.w x)) +
              β x * (show ℝ from mfderiv J Rr u x (contactField S.cp S.w x)) ∂μ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 :=
    ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne n)).symm⟩
  let c := S.cp
  let wide := S.wide
  let w := S.w
  let Dw := S.Dw
  let χ := S.cutoff
  let k₀ (x : M) := k x - cutoffTensor g (contactLieTensor g wide w Dw) χ (contactField wide w) x
  have hφ : c.φ = wide.φ := S.wide_phi
  have hψ : c.ψ = wide.ψ := S.wide_psi
  have hField : contactField c w = contactField wide w := by unfold contactField; rw [hφ, hψ]
  have hLie : contactLieTensor g c w Dw = contactLieTensor g wide w Dw := by
    unfold contactLieTensor
    rw [hφ, hψ]
  have hhw : ∀ i, H1Zero (w i) (Dw i) := fun i => (S.weak_solutions i).1
  have hz : ContMDiff (𝓡∂ (m + 1)) Rr ∞ (0 : M → ℝ) := contMDiff_const
  have gd (x : M) : grad g 0 x = 0 := by
    unfold grad
    have hh : mfderiv (𝓡∂ (m + 1)) Rr (0 : M → ℝ) x = 0 := mfderiv_const
    simp only [hh, _root_.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have he : (∑ j, (gram g x)⁻¹ i j * (0 : ℝ)) = 0 := by simp
    change (∑ j, (gram g x)⁻¹ i j * (0 : ℝ)) • basisAt x i = 0
    rw [he, zero_smul]
  have hsol : LaplaceSol g μ 0 0 :=
    ⟨hz, fun _ _ => rfl, fun v _ _ => by
      simp only [gd, map_zero, _root_.zero_apply, Pi.zero_apply, zero_mul, integral_zero]⟩
  have hKsym := (contact_pair_cutoff hμ hb hk wide hhw S.cutoff_smooth S.cutoff_support
    hz hz (by simp) (by simp) hsol hsol).1
  have hread (y : E (m + 1)) (hy : y ∈ c.U) :
      contactTensorCoeff k₀ c y = contactResidual g k c w Dw y := by
    have hχ := S.cutoff_one (c.φ y) ⟨y, hy, rfl⟩
    have hcut := cutoffTensor_eq_of_eventuallyEq_one g (contactLieTensor g wide w Dw)
      (X := contactField wide w) hχ
    ext i j
    let v := mfderiv 𝓘(ℝ, E (m + 1)) (𝓡∂ (m + 1)) c.φ y (axis i)
    let z := mfderiv 𝓘(ℝ, E (m + 1)) (𝓡∂ (m + 1)) c.φ y (axis j)
    have hh := congrArg (fun T : TangentSpace (𝓡∂ (m + 1)) (c.φ y) →L[ℝ]
      TangentSpace (𝓡∂ (m + 1)) (c.φ y) →L[ℝ] ℝ => T v z) hcut
    change contactTensorCoeff k c y i j -
      (cutoffTensor g (contactLieTensor g wide w Dw) χ (contactField wide w) (c.φ y)) v z =
      contactResidual g k c w Dw y i j
    rw [hh, ← hLie]
    change contactTensorCoeff k c y i j -
      contactTensorCoeff (contactLieTensor g c w Dw) c y i j = _
    rw [contactLieTensor_chart g c w Dw hy]
    rfl
  have hW : IsOpen S.I.W := S.I.U.isOpen.inter (isOpen_lt S.I.smooth.continuous continuous_const)
  have hWU : S.I.W ⊆ (c.U : Set (E (m + 1))) := fun y hy => S.domain ▸ hy.1
  have hSide : IsOpen (c.φ '' S.I.W) := by
    have he : c.φ '' S.I.W = c.φ '' (c.U : Set (E (m + 1))) ∩ c.ψ ⁻¹' S.I.W := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨⟨y, hWU hy, rfl⟩, by simpa only [mem_preimage, c.left_inv y (hWU hy)] using hy⟩
      · rintro ⟨⟨y, hy, rfl⟩, hy'⟩
        exact ⟨y, by simpa only [mem_preimage, c.left_inv y hy] using hy', rfl⟩
    rw [he]
    exact c.inv_smooth.continuousOn.isOpen_inter_preimage c.isOpen_image hW
  have hzero : ∀ᵐ x ∂μ.restrict (c.φ '' S.I.W), k₀ x = 0 := by
    have hh := ae_all_iff.2 fun i => ae_all_iff.2 fun j =>
      ae_restrict_of_ae_restrict_of_subset (s := S.I.W)
        (t := (c.U : Set (E (m + 1))) ∩ c.φ ⁻¹' O) (fun y hy => ⟨hWU hy, S.side_in hy⟩)
        (contactResidual_ae_zero_of_lieOn hμ c hO hOi hX hhw S.agreement i j)
    have he : ∀ᵐ y ∂volume.restrict S.I.W, k₀ (c.φ y) = 0 := by
      filter_upwards [hh, ae_restrict_mem hW.measurableSet] with y hy hyW
      have h := hread y (hWU hyW)
      have hcoeff (i j : Fin (m + 1)) : contactTensorCoeff k₀ c y i j = 0 :=
        (congrFun (congrFun h i) j).trans (hy i j)
      let A : E (m + 1) →L[ℝ] E (m + 1) := mfderiv 𝓘(ℝ, E (m + 1)) (𝓡∂ (m + 1)) c.φ y
      have hA := GP.mfderiv_injective c (hWU hyW)
      have hAs := LinearMap.surjective_of_injective (f := A.toLinearMap) hA
      ext s t
      obtain ⟨v, hv⟩ := hAs s
      obtain ⟨z, hz⟩ := hAs t
      change A v = s at hv
      change A z = t at hz
      rw [← hv, ← hz]
      let kx : E (m + 1) →L[ℝ] E (m + 1) →L[ℝ] ℝ := k₀ (c.φ y)
      let B : E (m + 1) →L[ℝ] E (m + 1) →L[ℝ] ℝ :=
        ContinuousLinearMap.bilinearComp kx A A
      have haxes (i j : Fin (m + 1)) : B (axis i) (axis j) = 0 := hcoeff i j
      change B (show E (m + 1) from v) (show E (m + 1) from z) = 0
      have he (v z : E (m + 1)) : B v z = 0 := by
        rw [eq_sum_axis v, eq_sum_axis z]
        simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, haxes,
          smul_zero, Finset.sum_const_zero]
      exact he v z
    have hh := ae_restrict_of_ae (s := (c.U : Set (E (m + 1))))
      ((ae_restrict_iff' hW.measurableSet).1 he)
    have himp : ∀ᵐ y ∂volume.restrict (c.U : Set (E (m + 1))),
        (fun x => x ∈ c.φ '' S.I.W → k₀ x = 0) (c.φ y) := by
      filter_upwards [hh, ae_restrict_mem c.U.isOpen.measurableSet] with y hy hyU hxy
      obtain ⟨z, hzW, hz⟩ := hxy
      have hzy : z = y := by rw [← c.left_inv z (hWU hzW), hz, c.left_inv y hyU]
      exact hy (hzy ▸ hzW)
    have hman := (ae_patch (m + 1) M hμ c (fun x => x ∈ c.φ '' S.I.W → k₀ x = 0)).2 himp
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (image_mono hWU) hman,
      ae_restrict_mem hSide.measurableSet] with x hx hxW
    exact hx hxW
  refine ⟨k₀, hKsym, hread, hzero, fun hη hβ hηs hβs hu hv => ?_⟩
  have hηχ : EqOn χ 1 (tsupport _) := fun x hx => (S.cutoff_one x (hηs hx)).eq_of_nhds
  have hβχ : EqOn χ 1 (tsupport _) := fun x hx => (S.cutoff_one x (hβs hx)).eq_of_nhds
  rw [hField]
  exact (contact_pair_cutoff hμ hb hk wide hhw S.cutoff_smooth S.cutoff_support
    hη hβ hηχ hβχ hu hv).2

/-- The corrected bilinear form vanishes on pairs of sources in the old Lie domain. -/
def ContactPairVanishing (g : Metric n M) (μ : Measure M) (k : Tensor n M)
    (O : Set M) (X : ∀ x : M, TangentSpace J x) : Prop :=
  ∀ {η β u v : M → ℝ}, ContMDiff J Rr ∞ η → tsupport η ⊆ O →
    ContMDiff J Rr ∞ β → tsupport β ⊆ O → LaplaceSol g μ η u → LaplaceSol g μ β v →
    (∫ x, variation g k u v x ∂μ) +
      (∫ x, η x * (show ℝ from mfderiv J Rr v x (X x)) +
        β x * (show ℝ from mfderiv J Rr u x (X x)) ∂μ) = 0

omit [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] in
/-- Remaining analytic inputs for the contact construction. They refer to the same
chart, extension, and residual density used in the conditional T11 proof. -/
def HarmonicContactAnalysis : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M],
  ∀ (_hn : 3 ≤ n) {Γ : Set M} (c : Cap n Γ) {g : Metric n M} {μ : Measure M}
    (_hμ : MetricVolume g μ) {k : Tensor n M} (_hk : SymmetricL2 k)
    {G : M × M → ℂ} (_hG : IsGreen g μ 0 0 G)
    {O : Set M} (_hO : IsOpen O) (_hOc : IsConnected O) (_hOi : O ⊆ (J).interior M)
    (_hEO : c.E ⊆ O) {X : ∀ x : M, TangentSpace J x} (_hX : LieOn g k X O)
    (_hXE : ∀ x ∈ c.E, X x = 0)
    (_hpair : ContactPairVanishing g μ k O X)
    (S : HarmonicContactSetup g μ k O X),
    let cp := S.cp
    let I := S.I
    let C := contactResidualDensity g k cp S.w S.Dw
    let L := Thm21.divOp (pullMetric g cp.φ)
    ∃ K : Thm21.P n → ℂ,
      K =ᵐ[volume.restrict ((I.W ×ˢ I.W) ∩ Thm21.offDiag)] 0 ∧
      Thm21.WeakMixed L L (fun φ y => -(∑ i, ∑ a, C y i a * Thm21.d2 φ i a y))
        ((I.W ×ˢ (I.U : Set (E n))) ∩ Thm21.offDiag) (patchKernel cp G) K

omit [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] in
/-- Assemble T11 after the residual and corrected-kernel analysis. -/
theorem contact_harmonic_data_of_analysis (hT9 : harmonic_coordinatesStmt n M)
    (hA : HarmonicContactAnalysis (n := n) (M := M)) : contact_harmonic_dataStmt n M := by
  intro _ _ _ _ _ _ hn Γ hΓ c g g' μ μ' hμ hμ' hg k k' hk hck hinv G hG O X hO hOc hOi hEO hX hXE hne
  obtain ⟨S⟩ := exists_harmonicContactSetup hT9 hn hΓ c hμ hμ' hg hk hck hinv hO hOc hOi hEO hX hXE hne
  obtain ⟨k'', hck'', hk''⟩ := exists_capTensor n M c hk
  have hk' : SymmetricL2 k' := capTensor_eq c hck hck'' ▸ hk''
  have hpair : ContactPairVanishing g' μ' k' O X := fun hη hηO hβ hβO hu hv =>
    contact_KX_vanish hn hΓ c hμ hμ' hg hk hck hinv hO hOc hOi hEO hX hXE hη hηO hβ hβO hu hv
  obtain ⟨K, hK, hmix⟩ :=
    hA hn c hμ' hk' hG hO hOc hOi hEO hX hXE hpair S
  have hCW (i a : Fin n) : (fun y => contactResidualDensity g' k' S.cp S.w S.Dw y i a)
      =ᵐ[volume.restrict S.I.W] 0 := by
    have hsub : S.I.W ⊆ (S.cp.U : Set (E n)) ∩ S.cp.φ ⁻¹' O := fun y hy =>
      ⟨S.domain ▸ hy.1, S.side_in hy⟩
    have hR := ae_all_iff.2 (fun i' => ae_all_iff.2 fun a' =>
      ae_restrict_of_ae_restrict_of_subset hsub
        (contactResidual_ae_zero_of_lieOn hμ' S.cp hO hOi hX (fun a => (S.weak_solutions a).1)
          S.agreement i' a'))
    filter_upwards [hR] with y hy
    have hz : contactResidual g' k' S.cp S.w S.Dw y = 0 := by
      ext i a
      exact hy i a
    simp [contactResidualDensity, hz, contactVariation]
  obtain ⟨H, hH, hvan⟩ := contact_cross_of_correctedKernel S.I _ _ _ _ K hCW hK hmix
  have hC2 (i a : Fin n) : L2Loc (S.I.U : Set (E n))
      (fun y => contactResidualDensity g' k' S.cp S.w S.Dw y i a) := by
    rw [S.domain]
    exact contactResidualDensity_l2 g' hk' S.cp (fun a => (S.weak_solutions a).1) i a
  refine ⟨S.cp, S.I, _, H, S.domain, S.side_in, fun a _ hx => S.harmonicColumns hμ' a hx, ?_, hC2, hCW, S.residual_divergence hμ' hk', hH, hvan, ?_⟩
  · rw [S.domain]
    exact (ae_restrict_mem S.cp.U.isOpen.measurableSet).mono
      (fun _ hy => contactResidualDensity_symm g' k' S.cp hk'.1 S.w S.Dw hy)
  · rintro ⟨V, hV, hzero⟩
    obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.mp
      (inter_mem hV (S.cp.U.isOpen.mem_nhds S.cp.zero_mem) :
        V ∩ (S.cp.U : Set (E n)) ∈ 𝓝 (0 : E n))
    let B := Metric.ball (0 : E n) r
    have hBU : B ⊆ (S.cp.U : Set (E n)) := hB.trans inter_subset_right
    have hC : ∀ᵐ y ∂volume.restrict B, ∀ i j, contactResidualDensity g' k' S.cp S.w S.Dw y i j = 0 :=
      ae_all_iff.2 fun i => ae_all_iff.2 fun j =>
        ae_restrict_of_ae_restrict_of_subset (hB.trans inter_subset_left) (hzero i j)
    have hR : ∀ i j, (fun y => contactResidual g' k' S.cp S.w S.Dw y i j) =ᵐ[volume.restrict B] 0 := by
      intro i j
      filter_upwards [hC, ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy hyB
      have hCy : contactResidualDensity g' k' S.cp S.w S.Dw y = 0 := by
        ext i j; exact hy i j
      have hRy := contactResidual_eq_zero_of_density hn g' k' S.cp S.w S.Dw (hBU hyB) hCy
      exact congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hRy
    have hLie := contact_lieOn_of_residual_zero g' k' S.cp Metric.isOpen_ball hBU
      (fun a => (S.weak_solutions a).1) hR
    exact S.extend_lieOn hμ' hO hOc hOi hX hEO hXE (Metric.ball_mem_nhds _ hr)
      (by rwa [inter_eq_left.mpr hBU])

section ActualContact

open TopologicalSpace LocalCalderon.Thm21 LocalCalderon.Thm21.Cross G11

private theorem contact_open_image {d : ℕ} [NeZero d] {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace d) N] [IsManifold (𝓡∂ d) ∞ N] (c : CoordPatch d N)
    {V : Set (E d)} (hV : IsOpen V) (hVU : V ⊆ c.U) : IsOpen (c.φ '' V) := by
  have he : c.φ '' V = c.φ '' (c.U : Set (E d)) ∩ c.ψ ⁻¹' V := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hVU hy, rfl⟩, by simpa only [mem_preimage, c.left_inv y (hVU hy)] using hy⟩
    · rintro ⟨⟨y, hy, rfl⟩, hx⟩
      exact ⟨y, by simpa only [mem_preimage, c.left_inv y hy] using hx, rfl⟩
  rw [he]
  exact c.inv_smooth.continuousOn.isOpen_inter_preimage c.isOpen_image hV

/-- The actual corrected kernel on the one-sided separated products, obtained
from the single cutoff residual and the Dirichlet inverse. -/
theorem harmonic_contact_analysis_succ {m : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) N] :
    HarmonicContactAnalysis (n := m + 1) (M := N) := by
  classical
  intro _ _ _ _ _ _ hn Γ cap g μ hμ k hk G hG O hO hOc hOi hEO X hX hXE hvan S
  let := hμ.isFiniteMeasure
  let c := S.cp
  let I := S.I
  let C := contactResidualDensity g k c S.w S.Dw
  let L := patchOp c g 0 0
  have hId : L = divOp (pullMetric g c.φ) := patchOp_zero c g
  have hb : ((𝓡∂ (m + 1)).boundary N).Nonempty :=
    cap.patch_Γstar.1.mono cap.patch_Γstar.2.1
  have hW : IsOpen I.W := I.U.isOpen.inter (isOpen_lt I.smooth.continuous continuous_const)
  have hWU : I.W ⊆ (c.U : Set (E (m + 1))) := fun y hy => S.domain ▸ hy.1
  obtain ⟨k₀, hk₀, hread, hz, hKPair⟩ := S.exists_fixed_residual hμ hb hk hO hOi hX
  obtain ⟨a⟩ := exists_finAtlas (n := m + 1) (M := N)
  obtain ⟨Fsol, hSol, hJet⟩ := contact_laplace_energyInverse a hμ hb
  let pair (f b : E (m + 1) → ℂ) : ℂ :=
    if hf : MemLp (Fsrc g c f) 2 μ then
      if hb : MemLp (Fsrc g c b) 2 μ then
        contactEnergyPair a g μ k₀ Fsol (hf.toLp _) (hb.toLp _)
      else 0
    else 0
  have hpair (f b : E (m + 1) → ℂ) (hf : MemLp (Fsrc g c f) 2 μ) (hb : MemLp (Fsrc g c b) 2 μ) :
      pair f b = contactEnergyPair a g μ k₀ Fsol (hf.toLp _) (hb.toLp _) := by
    simp [pair, hf, hb]
  have hzero (ψ χ : E (m + 1) → ℝ)
      (hψ : TestFn I.W (fun x => (ψ x : ℂ))) (hχ : TestFn I.W (fun x => (χ x : ℂ))) :
      pair (fun x => (ψ x : ℂ)) (fun x => (χ x : ℂ)) = 0 := by
    let f : E (m + 1) → ℂ := fun x => ψ x
    let b : E (m + 1) → ℂ := fun x => χ x
    have hfU : TestFn c.U f := ⟨hψ.1, hψ.2.1, hψ.2.2.trans hWU⟩
    have hbU : TestFn c.U b := ⟨hχ.1, hχ.2.1, hχ.2.2.trans hWU⟩
    let η := fun x => (Fsrc g c f x).re
    let β := fun x => (Fsrc g c b x).re
    have hηs := contact_smooth_Fsrc g c hfU
    have hβs := contact_smooth_Fsrc g c hbU
    have hη : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ η :=
      Complex.reCLM.contDiff.contMDiff.comp hηs.1
    have hβ : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ β :=
      Complex.reCLM.contDiff.contMDiff.comp hβs.1
    have hηW : tsupport η ⊆ c.φ '' I.W :=
      (tsupport_comp_subset (g := Complex.re) (by simp) _).trans (hηs.2.trans (image_mono hψ.2.2))
    have hβW : tsupport β ⊆ c.φ '' I.W :=
      (tsupport_comp_subset (g := Complex.re) (by simp) _).trans (hβs.2.trans (image_mono hχ.2.2))
    have hηU := hηW.trans (image_mono hWU)
    have hβU := hβW.trans (image_mono hWU)
    have hWO : c.φ '' I.W ⊆ O := image_subset_iff.mpr S.side_in
    have hηO := hηW.trans hWO
    have hβO := hβW.trans hWO
    obtain ⟨u, hu⟩ := T5.exists_sol hμ hb hη
    obtain ⟨v, hv⟩ := T5.exists_sol hμ hb hβ
    have hL1 := contact_test_source_memLp hμ c hfU
    have hL2 := contact_test_source_memLp hμ c hbU
    let F := hL1.toLp (Fsrc g c f)
    let G₀ := hL2.toLp (Fsrc g c b)
    have hF : F =ᵐ[μ] fun x => (η x : ℂ) :=
      hL1.coeFn_toLp.trans (.of_forall fun x => (contact_Fsrc_ofReal g c ψ x).symm)
    have hG₀ : G₀ =ᵐ[μ] fun x => (β x : ℂ) :=
      hL2.coeFn_toLp.trans (.of_forall fun x => (contact_Fsrc_ofReal g c χ x).symm)
    change pair f b = _
    rw [hpair f b hL1 hL2, contactEnergyPair_real a hμ k₀ hk₀ Fsol hJet hη hβ hu hv _ _ hF hG₀,
      hKPair hη hβ hηU hβU hu hv]
    let hXv (x : N) := (show ℝ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) v x (X x))
    let hXu (x : N) := (show ℝ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) u x (X x))
    have he :
        (∫ x, η x * (show ℝ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) v x (contactField c S.w x)) +
          β x * (show ℝ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) u x (contactField c S.w x)) ∂μ) =
          ∫ x, η x * hXv x + β x * hXu x ∂μ := by
      apply integral_congr_ae
      filter_upwards [(ae_restrict_iff'
        (hO.measurableSet.inter c.isOpen_image.measurableSet)).1 S.agreement] with x hx
      by_cases h : x ∈ O ∩ c.φ '' (c.U : Set (E (m + 1)))
      · rw [hx h]
      · have hη0 := image_eq_zero_of_notMem_tsupport (fun t => h ⟨hηO t, hηU t⟩)
        have hβ0 := image_eq_zero_of_notMem_tsupport (fun t => h ⟨hβO t, hβU t⟩)
        change η x * (show ℝ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) v x (contactField c S.w x)) +
          β x * (show ℝ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) u x (contactField c S.w x)) =
          η x * hXv x + β x * hXu x
        rw [hη0, hβ0, zero_mul, zero_mul, zero_mul, zero_mul]
    rw [he]
    exact congrArg Complex.ofReal (hvan hη hηO hβ hβO hu hv)
  have hL := patchOp_admissible hμ c (T5.smoothForm_zero (M := N)) (q := 0) MemLp.zero
  change ∃ H : Thm21.P (m + 1) → ℂ, H =ᵐ[volume.restrict ((I.W ×ˢ I.W) ∩ offDiag)] 0 ∧
    WeakMixed (divOp (pullMetric g c.φ)) (divOp (pullMetric g c.φ))
      (fun ψ y => -(∑ i, ∑ j, C y i j * d2 ψ i j y))
        ((I.W ×ˢ (I.U : Set (E (m + 1)))) ∩ offDiag) (patchKernel c G) H
  rw [← hId, S.domain]
  apply contact_glue_mixed_boxes hW hWU L hL C (patchKernel c G) pair hzero
  intro p hp
  obtain ⟨r₁, hr₁, hr₁W⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hp.1.1)
  obtain ⟨r₂, hr₂, hr₂U⟩ := Metric.mem_nhds_iff.mp (c.U.isOpen.mem_nhds hp.1.2)
  have hxy : p.1 ≠ p.2 := hp.2
  have hdist : 0 < dist p.1 p.2 := dist_pos.2 hxy
  let r := min (r₁ / 2) (min (r₂ / 2) (dist p.1 p.2 / 4))
  have hr : 0 < r := lt_min (half_pos hr₁) (lt_min (half_pos hr₂) (by positivity))
  have hrW : r < r₁ := (min_le_left _ _).trans_lt (half_lt_self hr₁)
  have hrU : r < r₂ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr₂)
  have hrD : r ≤ dist p.1 p.2 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  let V₀ := Metric.ball p.1 r
  let P := Metric.closedBall p.1 (r / 2)
  let Q := Metric.closedBall p.2 (r / 2)
  let R := Metric.closedBall p.1 (r / 4)
  let W₀ : Opens (E (m + 1)) := ⟨Metric.ball p.1 (r / 3), Metric.isOpen_ball⟩
  let A := Metric.ball p.1 (r / 4)
  let B := Metric.ball p.2 (r / 2)
  have hV₀W : V₀ ⊆ I.W := (Metric.ball_subset_ball hrW.le).trans hr₁W
  have hPV₀ : P ⊆ V₀ := Metric.closedBall_subset_ball (by linarith)
  have hPU := hPV₀.trans (hV₀W.trans hWU)
  have hQU : Q ⊆ c.U := (Metric.closedBall_subset_ball (by linarith)).trans hr₂U
  have hRW : R ⊆ W₀ := Metric.closedBall_subset_ball (by linarith)
  have hWP : (W₀ : Set (E (m + 1))) ⊆ P :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))
  have hAR : A ⊆ R := Metric.ball_subset_closedBall
  have hBQ : B ⊆ Q := Metric.ball_subset_closedBall
  have hRQ : Disjoint R Q := by
    rw [disjoint_left]
    intro x hx hx'
    have h₁ : dist p.1 x ≤ r / 4 := by rw [dist_comm]; exact hx
    have h₂ : dist x p.2 ≤ r / 2 := hx'
    have h := dist_triangle p.1 x p.2
    linarith
  let K := (c.φ '' V₀)ᶜ
  let V := (c.φ '' P)ᶜ
  have hK : IsCompact K := (contact_open_image c Metric.isOpen_ball (hV₀W.trans hWU)).isClosed_compl.isCompact
  have hV : IsOpen V := ((isCompact_closedBall _ _).image_of_continuousOn
    (c.smooth.continuousOn.mono hPU)).isClosed.isOpen_compl
  have hKV : K ⊆ V := compl_subset_compl.mpr (image_mono hPV₀)
  have hkK : ∀ᵐ x ∂μ.restrict Kᶜ, k₀ x = 0 := by
    rw [show Kᶜ = c.φ '' V₀ by simp [K]]
    exact ae_restrict_of_ae_restrict_of_subset (image_mono hV₀W) hz
  have hC (y : E (m + 1)) (hy : y ∈ c.U) (i j : Fin (m + 1)) :
      C y i j = (Jg (pullMetric g c.φ) y : ℂ) *
      (contactVariation (pullMetric g c.φ y) (contactTensorCoeff k₀ c y) i j : ℂ) := by
    rw [hread y hy]
    exact Complex.ofReal_mul _ _
  have hdiv (j : Fin (m + 1)) (χ : E (m + 1) → ℂ) (hχ : TestFn c.U χ) :
      (∑ i, ∫ y, C y i j * d1 χ i y) = 0 :=
    S.residual_divergence hμ hk j χ hχ.1 hχ.2.1 (S.domain ▸ hχ.2.2)
  obtain ⟨H, hH, hGC, hm, hpr⟩ := contact_residual_rect_mixed hn a hμ Fsol hSol hJet hk₀
    hV hK hKV hkK c hG C hC (fun i j => contactResidualDensity_l2 g hk c
      (fun i => (S.weak_solutions i).1) i j) hdiv (isCompact_closedBall _ _) (isCompact_closedBall _ _)
    (isCompact_closedBall _ _) hRW hWP hPU hQU disjoint_compl_right
    Metric.isOpen_ball Metric.isOpen_ball hAR hBQ hRQ
  have hAB : A ×ˢ B ⊆ (I.W ×ˢ (c.U : Set (E (m + 1)))) ∩ offDiag := by
    intro q hq
    refine ⟨⟨hV₀W (hPV₀ (hWP (hRW (hAR hq.1)))), hQU (hBQ hq.2)⟩, ?_⟩
    intro he
    have hh : q.1 = q.2 := he
    exact disjoint_left.mp hRQ (hAR hq.1) (hh.symm ▸ hBQ hq.2)
  refine ⟨⟨A, B, Metric.isOpen_ball, Metric.isOpen_ball,
    ne_top_of_le_ne_top (isCompact_closedBall _ _).measure_lt_top.ne (measure_mono hAR),
    ne_top_of_le_ne_top (isCompact_closedBall _ _).measure_lt_top.ne (measure_mono hBQ),
    hAB, H, hH, hGC, hm, ?_⟩, Metric.mem_ball_self (by positivity), Metric.mem_ball_self (by positivity)⟩
  intro ψ χ hψ hχ
  have hf := contact_test_source_memLp hμ c (f := ψ)
    ⟨hψ.1, hψ.2.1, hψ.2.2.trans (hAR.trans (hRW.trans (hWP.trans hPU)))⟩
  have hb := contact_test_source_memLp hμ c (f := χ) ⟨hχ.1, hχ.2.1, hχ.2.2.trans (hBQ.trans hQU)⟩
  rw [hpair ψ χ hf hb]
  exact hpr ψ χ _ _ (hψ.1.continuous.memLp_of_hasCompactSupport hψ.2.1)
    (hχ.1.continuous.memLp_of_hasCompactSupport hχ.2.1)
    (fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hψ.2.2 h)))
    (fun y hy => image_eq_zero_of_notMem_tsupport (fun h => hy (hχ.2.2 h)))
    hf.coeFn_toLp hb.coeFn_toLp

end ActualContact

omit [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] in
theorem harmonic_contact_analysis : HarmonicContactAnalysis (n := n) (M := M) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 :=
    ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne n)).symm⟩
  exact harmonic_contact_analysis_succ

omit [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] in
/-- T11, harmonic contact for the maximal Lie domain. -/
theorem contact_harmonic_data : contact_harmonic_dataStmt n M :=
  contact_harmonic_data_of_analysis (harmonic_coordinates_of_interiorJetEvaluation interior_jet_evaluation)
    harmonic_contact_analysis


end LocalCalderon.Global

#print axioms LocalCalderon.Global.contact_harmonic_data
