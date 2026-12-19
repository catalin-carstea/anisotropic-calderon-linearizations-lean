module

public import Proof.LocalCalderon.GlobalPatchG3Weak
public import Proof.LocalCalderon.GlobalWeakLieTransport
import Proof.LocalCalderon.H10Frame
import Proof.LocalCalderon.TransportExt
import Proof.LocalCalderon.GlobalCapTensorL2
import TauCeti.Analysis.Sobolev.Leibniz
import Proof.LocalCalderon.GlobalT7FieldKernel
import Proof.LocalCalderon.GlobalT9FieldCoordinates
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables

@[expose] public section
noncomputable section

namespace LocalCalderon.Global
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

local notation "J" => 𝓡∂ n
local notation "Ie" => 𝓘(ℝ, E n)
local notation "Rr" => 𝓘(ℝ, ℝ)

open Cap (vectorJet vectorJet_apply vectorJet_axis clm_exp)

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] in
/-- Form the weak jet of a transported vector using an open-chart change and smooth
coefficient multiplication. The coefficients are already expressed in the new chart. -/
theorem weak_chart_field_jet
    {U V : Opens (E n)} {F : E n → E n} (hF : ContDiffOn ℝ ∞ F U)
    (hdet : ∀ y ∈ (U : Set (E n)), (fderiv ℝ F y).det ≠ 0) (hmap : MapsTo F U V)
    {X : Fin n → E n → ℝ} {D : Fin n → Fin n → E n → ℝ}
    (hX : ∀ a, LocalL2 (V : Set (E n)) (X a))
    (hD : ∀ i a, WeakPartial (V : Set (E n)) i (X a) (D i a))
    (A : Fin n → Fin n → E n → ℝ) (hA : ∀ a b, ContDiffOn ℝ ∞ (A a b) U) :
    let W (a : Fin n) (y : E n) := ∑ b, A a b y * X b (F y)
    ∃ dW : Fin n → Fin n → E n → ℝ,
      (∀ a, LocalL2 (U : Set (E n)) (W a)) ∧
      ∀ i a, WeakPartial (U : Set (E n)) i (W a) (dW i a) := by
  let W (a : Fin n) (y : E n) := ∑ b, A a b y * X b (F y)
  let DX (i b : Fin n) (y : E n) := ∑ j, (fderiv ℝ F y (axis i)) j * D j b (F y)
  let DW (i a : Fin n) (y : E n) := ∑ b,
    (A a b y * DX i b y + fderiv ℝ (A a b) y (axis i) * X b (F y))
  have hUo : (⟨interior (U : Set (E n)), isOpen_interior⟩ : Opens (E n)) = U :=
    SetLike.coe_injective U.isOpen.interior_eq
  have hVo : (⟨interior (V : Set (E n)), isOpen_interior⟩ : Opens (E n)) = V :=
    SetLike.coe_injective V.isOpen.interior_eq
  have hD' (i a : Fin n) : TauCeti.HasWeakLineDerivOn volume V (X a) (D i a) (axis i) := by
    have hh := (hD i a).2
    rwa [hVo] at hh
  have hC (i a : Fin n) : TauCeti.HasWeakLineDerivOn volume U (fun y => X a (F y)) (DX i a) (axis i) := by
    have hz (j : Fin n) := (hD' j a).clm_comp Complex.ofRealCLM
    have h := (GP.hasWeakLineDerivOn_comp_axes_on hz hF hdet hmap i).clm_comp Complex.reCLM
    simpa [DX, Complex.re_sum, Complex.real_smul, Complex.mul_re] using h
  have hComp {f : E n → ℝ} (hf : LocalL2 (V : Set (E n)) f) :
      LocalL2 (U : Set (E n)) (f ∘ F) := by
    intro K hK hc
    exact (hf _ (image_subset_iff.mpr (hK.trans hmap))
      (hc.image_of_continuousOn (hF.continuousOn.mono hK))).comp_restrict_of_isCompact
        U.isOpen (hF.of_le (by simp)) (fun y hy => hdet y (hK hy)) hc hK
  have hDX (i b : Fin n) : LocalL2 (U : Set (E n)) (DX i b) := by
    refine LocalL2.sum _ fun j _ => ?_
    have hcoef : ContinuousOn (fun y => (fderiv ℝ F y (axis i)) j) U :=
      (EuclideanSpace.proj j).continuous.comp_continuousOn
        (((hF.fderiv_of_isOpen (m := 0) U.isOpen (by simp)).clm_apply contDiffOn_const).continuousOn)
    simpa only [smul_eq_mul, Function.comp_apply] using LocalL2.smul_continuousOn hcoef (hComp (hD j b).1)
  refine ⟨DW, fun a => LocalL2.sum _ (fun b _ => LocalL2.smul_continuousOn (hA a b).continuousOn (hComp (hX b))),
    fun i a => ⟨LocalL2.sum _ (fun b _ => LocalL2.add ?_ ?_), ?_⟩⟩
  · exact LocalL2.smul_continuousOn (hA a b).continuousOn (hDX i b)
  · exact LocalL2.smul_continuousOn
      (((hA a b).fderiv_of_isOpen (m := 0) U.isOpen (by simp)).clm_apply contDiffOn_const).continuousOn
      (hComp (hX b))
  · rw [hUo]
    exact TauCeti.HasWeakLineDerivOn.sum _ fun b _ => (hC i b).contDiffOn_smul (hA a b)

/-- The preferred chart frame composed with the transition differential is the
contact chart frame. -/
theorem contact_chart_frame (c : CoordPatch n M) (p : M) {y : E n}
    (hy : y ∈ GP.W c p) (v : E n) :
    let e := extChartAt J p
    let F := e ∘ c.φ
    (mfderivWithin Ie J e.symm (range J) (F y) (fderiv ℝ F y v) : E n) =
      (mfderiv Ie J c.φ y v : E n) := by
  dsimp only
  let e := extChartAt J p
  let F := e ∘ c.φ
  let B : E n →L[ℝ] E n := mfderivWithin Ie J e.symm (range J) (F y)
  let A := fderiv ℝ F y
  let L : E n →L[ℝ] E n := mfderiv Ie J c.φ y
  have he : B.comp A = L := by
    apply ContinuousLinearMap.ext
    intro u
    have haxis (i : Fin n) : (B.comp A) (axis i) = L (axis i) := by
      rw [ContinuousLinearMap.comp_apply, eq_sum_axis (A (axis i)), map_sum]
      simp only [map_smul]
      exact (GP.mfderiv_axis_eq c p hy.1 hy.2 i).symm
    rw [eq_sum_axis u, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [map_smul, haxis i]
  exact DFunLike.congr_fun he v

/-- The field components read from the source solutions extend in the harmonic patch. -/
theorem contact_weak_components (g : Metric n M) (cp : CoordPatch n M)
    {w : Fin n → M → ℂ} {Dw : Fin n → Form n M}
    (hw : ∀ a, H1Zero (w a) (Dw a)) (i a : Fin n) :
    TauCeti.HasWeakLineDerivOn volume cp.U (fun y => -(w a (cp.φ y)).re)
      (fun y => -(Dw a (cp.φ y) (mfderiv Ie J cp.φ y (axis i))).re) (axis i) := by
  have hH : H1On (univ : Set M) (w a) (Dw a) := fun p => by
    simpa [preimage_univ, inter_univ] using And.intro (hw a p).1 (hw a p).2.1
  exact ((GP.weak_patch g cp (subset_univ _) hH i).clm_comp Complex.reCLM).neg

theorem contact_l2_components (g : Metric n M) (c : CoordPatch n M)
    {w : M → ℂ} {Dw : Form n M} (hw : H1Zero w Dw) :
    L2Loc (c.U : Set (E n)) (fun y => -(w (c.φ y)).re) := by
  have hH : H1On (univ : Set M) w Dw := fun p => by
    simpa [preimage_univ, inter_univ] using And.intro (hw p).1 (hw p).2.1
  intro K hK hKc
  exact (-Complex.reCLM).comp_memLp' (GP.l2Loc_patch g c (subset_univ _) hH K hK hKc)

/-- Local square integrability can be checked on the intersections with preferred charts. -/
theorem contact_l2_of_chartPieces (c : CoordPatch n M) {A : Type*} [NormedAddCommGroup A] {F : E n → A}
    (hpiece : ∀ p (K : Set (E n)), K ⊆ GP.W c p → IsCompact K →
      MemLp F 2 (volume.restrict K)) : L2Loc (c.U : Set (E n)) F := by
  intro K hK hKc
  have hex : ∀ y (hy : y ∈ K), ∃ N : Set (E n), N ∈ 𝓝 y ∧ N ⊆ GP.W c (c.φ y) ∧ IsCompact N :=
    fun y hy => local_compact_nhds ((GP.isOpen_W c (c.φ y)).mem_nhds ⟨hK hy, mem_extChartAt_source _⟩)
  choose N hN1 hN2 hN3 using hex
  obtain ⟨t, ht⟩ := hKc.elim_nhds_subcover' (fun y hy => N y hy) fun y hy => hN1 y hy
  have hsub : K ⊆ ⋃ i ∈ t, (K ∩ N i.1 i.2) := by
    intro y hy
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 (ht hy)
    exact mem_iUnion₂.2 ⟨i, hi, hy, hyi⟩
  have hfin := memLp_biUnion (μ := volume) (f := F) (q := 2) (fun i : K => K ∩ N i.1 i.2)
    (fun i => hpiece (c.φ i.1) _ (inter_subset_right.trans (hN2 _ _))
      (hKc.inter_right (hN3 _ _).isClosed)) t
  exact hfin.mono_measure (Measure.restrict_mono hsub le_rfl)

/-- The pulled-back weak derivatives are locally square integrable in the
harmonic chart. -/
theorem contact_l2_derivatives (g : Metric n M) (c : CoordPatch n M)
    {u : M → ℂ} {Du : Form n M} (hH : H1Zero u Du) (i : Fin n) :
    L2Loc (c.U : Set (E n))
      (fun y => Du (c.φ y) (mfderiv Ie J c.φ y (axis i))) := by
  let D (y : E n) := Du (c.φ y) (mfderiv Ie J c.φ y (axis i))
  have hpiece (p : M) {K : Set (E n)} (hK : K ⊆ GP.W c p) (hKc : IsCompact K) :
      MemLp D 2 (volume.restrict K) := by
    let e := extChartAt J p
    let F := e ∘ c.φ
    have hcont := GP.contDiffOn_chi c p
    let d (a : Fin n) (z : E n) := Du (e.symm z) (frame p z a)
    have hcoef (a : Fin n) : ContinuousOn (fun y => (fderiv ℝ F y (axis i)) a) (GP.W c p) :=
      (EuclideanSpace.proj a).continuous.comp_continuousOn
        (((hcont.fderiv_of_isOpen (m := ∞) (GP.isOpen_W c p) (by simp)).clm_apply contDiffOn_const).continuousOn)
    have hsum : LocalL2 (GP.W c p) (fun y => ∑ a, (fderiv ℝ F y (axis i) a) • (d a ∘ F) y) := by
      refine LocalL2.sum _ fun a _ => LocalL2.smul_continuousOn (hcoef a) ?_
      intro L hL hLc
      have htar : F '' L ⊆ e.target := by
        rintro _ ⟨y, hy, rfl⟩
        exact e.map_source (hL hy).2
      have hm : MemLp (d a) 2 (volume.restrict (F '' L)) :=
        ((hH p).2.1 a).1 _ htar (hLc.image_of_continuousOn (hcont.continuousOn.mono hL))
      exact hm.comp_restrict_of_isCompact (GP.isOpen_W c p) (hcont.of_le (by simp))
        (fun y hy => GP.det_chi_ne g c p (hL hy)) hLc hL
    refine (hsum _ hK hKc).ae_eq (ae_restrict_of_forall_mem hKc.measurableSet fun y hy => ?_)
    have h := hK hy
    change ∑ a, (fderiv ℝ F y (axis i) a) • Du (e.symm (e (c.φ y))) (frame p (F y) a) = D y
    unfold D
    rw [GP.mfderiv_axis_eq c p h.1 h.2 i]
    refine Eq.trans ?_ (form_sum_apply Du (c.φ y) (fun k => fderiv ℝ F y (axis i) k)
      (fun k => (frame p (F y) k : E n))).symm
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    exact form_congr_point Du (e.left_inv h.2) _
  exact contact_l2_of_chartPieces c fun p _ => hpiece p

/-- The extended field has a locally square-integrable weak jet in the patch. -/
theorem contact_weakPartial (g : Metric n M) (c : CoordPatch n M)
    {w : Fin n → M → ℂ} {Dw : Fin n → Form n M}
    (hw : ∀ a, H1Zero (w a) (Dw a)) (i a : Fin n) :
    WeakPartial (c.U : Set (E n)) i (fun y => -(w a (c.φ y)).re)
      (fun y => -(Dw a (c.φ y) (mfderiv Ie J c.φ y (axis i))).re) := by
  constructor
  · intro K hK hKc
    exact ((-Complex.reCLM).comp_memLp' (contact_l2_derivatives g c (hw a) i K hK hKc))
  · have hU : (⟨interior (c.U : Set (E n)), isOpen_interior⟩ : TopologicalSpace.Opens (E n)) = c.U :=
      SetLike.coe_injective c.U.isOpen.interior_eq
    rw [hU]
    exact contact_weak_components g c hw i a

omit [IsManifold (𝓡∂ n) ∞ M] in
/-- The chart differential of the field with the prescribed harmonic components
has these components when tested by the differentials of the harmonic functions. -/
theorem contact_coordinate_differential (cp : CoordPatch n M)
    {u : Fin n → M → ℝ} {b : Fin n → ℝ}
    (hu : ∀ i, ContMDiff J Rr ∞ (u i))
    (hc : ∀ y ∈ (cp.U : Set (E n)), ∀ i, u i (cp.φ y) = y i + b i)
    {y : E n} (hy : y ∈ cp.U) (v : E n) (i : Fin n) :
    (show ℝ from mfderiv J Rr (u i) (cp.φ y) (mfderiv Ie J cp.φ y v)) = v i := by
  let π := EuclideanSpace.proj (𝕜 := ℝ) i
  have hφ : MDifferentiableAt Ie J cp.φ y :=
    ((cp.smooth y hy).contMDiffAt (cp.U.isOpen.mem_nhds hy)).mdifferentiableAt (by simp)
  have hlocal : u i ∘ cp.φ =ᶠ[𝓝 y] fun z => π z + b i := by
    filter_upwards [cp.U.isOpen.mem_nhds hy] with z hz
    exact hc z hz i
  have hd : mfderiv Ie Rr (u i ∘ cp.φ) y = π := by
    rw [hlocal.mfderiv_eq]
    exact (π.hasFDerivAt.add_const (b i)).hasMFDerivAt.mfderiv
  rw [mfderiv_comp y ((hu i).mdifferentiableAt (by simp)) hφ] at hd
  exact DFunLike.congr_fun hd v

/-- Push the vector with the prescribed harmonic components into the manifold. -/
def contactField (cp : CoordPatch n M) (w : Fin n → M → ℂ) (x : M) : TangentSpace J x :=
  mfderiv Ie J cp.φ (cp.ψ x) (WithLp.toLp 2 (fun a => -(w a x).re) : E n)

/-- The extended field transforms as a tangent vector on the overlap. -/
theorem contact_components_push (c : CoordPatch n M) (w : Fin n → M → ℂ)
    (X : ∀ x : M, TangentSpace J x) (p : M) {y : E n}
    (hy : y ∈ GP.W c p) (hX : contactField c w (c.φ y) = X (c.φ y)) :
    let F := extChartAt J p ∘ c.φ
    fderiv ℝ F y (WithLp.toLp 2 (fun a => -(w a (c.φ y)).re)) =
      WithLp.toLp 2 (fun a => components X p a (F y)) := by
  dsimp only
  let e := extChartAt J p
  let F := e ∘ c.φ
  let B : E n →L[ℝ] E n := mfderivWithin Ie J e.symm (range J) (F y)
  let A := fderiv ℝ F y
  let Y : E n := WithLp.toLp 2 (fun a => -(w a (c.φ y)).re)
  let Z : E n := WithLp.toLp 2 (fun a => components X p a (F y))
  have hT : F y ∈ e.target := e.map_source hy.2
  obtain ⟨L, hL⟩ := isInvertible_mfderivWithin_extChartAt_symm (I := J) (x := p) hT
  have hinj : Function.Injective B := by rw [show B = (L.toContinuousLinearMap : E n →L[ℝ] E n) from hL.symm]; exact L.injective
  have hZ : B Z = X (c.φ y) := by
    have he : e.symm (F y) = c.φ y := e.left_inv hy.2
    change B (mfderiv J Ie e (e.symm (F y)) (X (e.symm (F y)))) = X (c.φ y)
    have h := congrArg (fun Q => Q (X (e.symm (F y))))
      (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := J) (x := p) hT)
    exact h.trans (congrArg (fun x => (X x : E n)) he)
  change A Y = Z
  apply hinj
  rw [hZ]
  have h := contact_chart_frame c p hy Y
  change B (A Y) = _ at h
  rw [← hX]
  unfold contactField
  rw [c.left_inv y hy.1]
  exact h

omit [IsManifold (𝓡∂ n) ∞ M] in
theorem contactField_differential (cp : CoordPatch n M)
    {u : Fin n → M → ℝ} {b : Fin n → ℝ}
    (hu : ∀ i, ContMDiff J Rr ∞ (u i))
    (hc : ∀ y ∈ (cp.U : Set (E n)), ∀ i, u i (cp.φ y) = y i + b i)
    {x : M} (hx : x ∈ cp.φ '' (cp.U : Set (E n))) (w : Fin n → M → ℂ) (i : Fin n) :
    (show ℝ from mfderiv J Rr (u i) x (contactField cp w x)) = -(w i x).re := by
  obtain ⟨y, hy, rfl⟩ := hx
  unfold contactField
  rw [cp.left_inv y hy]
  exact contact_coordinate_differential cp hu hc hy _ i

theorem ae_contactField_eq [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M} {O : Set M}
    (cp : CoordPatch n M) {u : Fin n → M → ℝ} {b : Fin n → ℝ}
    (hu : ∀ i, ContMDiff J Rr ∞ (u i))
    (hc : ∀ y ∈ (cp.U : Set (E n)), ∀ i, u i (cp.φ y) = y i + b i)
    {X : ∀ x : M, TangentSpace J x} {w : Fin n → M → ℂ}
    (hobs : ∀ i, ∀ᵐ x ∂μ.restrict O, ((show ℝ from mfderiv J Rr (u i) x (X x)) : ℂ) = -w i x) :
    ∀ᵐ x ∂μ.restrict (O ∩ cp.φ '' (cp.U : Set (E n))), contactField cp w x = X x := by
  have hm : μ.restrict (O ∩ cp.φ '' (cp.U : Set (E n))) ≤ μ.restrict O :=
    Measure.restrict_mono inter_subset_left le_rfl
  filter_upwards [ae_all_iff.2 (fun i => ae_mono hm (hobs i)),
    ae_mono (Measure.restrict_mono inter_subset_right le_rfl)
      (ae_restrict_mem cp.isOpen_image.measurableSet : ∀ᵐ x ∂μ.restrict _, x ∈ _)] with x hxobs hx
  apply coordPatch_differentials_injective cp u b hu hc hx
  funext i
  exact (contactField_differential cp hu hc hx w i).trans (congrArg Complex.re (hxobs i)).symm


/-- Choose the weak Dirichlet solutions that recover the existing field and give
a field on the whole harmonic patch. -/
theorem exists_contactField_data
    [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
    (hn : 3 ≤ n) {Γ : Set M} (hΓ : Patch n Γ) (c : Cap n Γ)
    {g g' : Metric n M} {μ μ' : Measure M} (hμ : MetricVolume g μ)
    (hμ' : MetricVolume g' μ') (hg : CapMetric c g g') {k k' : Tensor n M}
    (hk : SymmetricL2 k) (hck : CapTensor c k k') (hinv : Invisible g μ Γ k)
    {O : Set M} (hO : IsOpen O) (hOc : IsConnected O) (hOi : O ⊆ (J).interior M)
    (hEO : c.E ⊆ O) {X : ∀ x : M, TangentSpace J x}
    (hX : LieOn g' k' X O) (hXE : ∀ x ∈ c.E, X x = 0)
    {E₀ : Set M} (hE₀ : IsOpen E₀) (hE₀E : closure E₀ ⊆ c.E)
    (cp : CoordPatch n M) {α u : Fin n → M → ℝ} {b : Fin n → ℝ}
    (hdata : ∀ i, ContMDiff J Rr ∞ (α i) ∧ tsupport (α i) ⊆ E₀ ∧ LaplaceSol g' μ' (α i) (u i))
    (hc : ∀ y ∈ (cp.U : Set (E n)), ∀ i, u i (cp.φ y) = y i + b i) :
    ∃ (w : Fin n → M → ℂ) (Dw : Fin n → Form n M),
      (∀ i, BSol g' μ' k' (u i) (w i) (Dw i)) ∧
      (∀ i a, TauCeti.HasWeakLineDerivOn volume cp.U (fun y => -(w a (cp.φ y)).re)
        (fun y => -(Dw a (cp.φ y) (mfderiv Ie J cp.φ y (axis i))).re) (axis i)) ∧
      (∀ᵐ x ∂μ'.restrict (O ∩ cp.φ '' (cp.U : Set (E n))), contactField cp w x = X x) := by
  choose w Dw hw using fun i => exists_cap_BSol c hμ' hk hck (hdata i).2.2.1
  refine ⟨w, Dw, hw, fun i a => contact_weak_components g' cp (fun j => (hw j).1) i a, ?_⟩
  apply ae_contactField_eq cp (fun i => (hdata i).2.2.1) hc
  intro i
  exact field_identity_from_cap hn hΓ c hμ hμ' hg hk hck hinv hO hOc hOi hEO hX hXE
    hE₀ hE₀E (hdata i).1 (hdata i).2.1 (hdata i).2.2 (hw i)

end LocalCalderon.Global

#print axioms LocalCalderon.Global.exists_contactField_data
