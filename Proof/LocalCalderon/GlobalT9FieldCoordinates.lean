module

public import Proof.LocalCalderon.GlobalPatchMetric
public import Proof.LocalCalderon.GlobalL1InteriorCaller
import Proof.LocalCalderon.GlobalT1FormGlue
import Proof.LocalCalderon.GlobalPatchG5Patch
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Global
open Set MeasureTheory Filter
open scoped ContDiff Manifold Topology
variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
local notation "J" => 𝓡∂ n
local notation "Ie" => 𝓘(ℝ, E n)
local notation "Rr" => 𝓘(ℝ, ℝ)

/-- The defining identities of a harmonic coordinate patch force its coordinate
differentials to separate tangent vectors everywhere on the image. -/
theorem coordPatch_differentials_injective (c : CoordPatch n M)
    (u : Fin n → M → ℝ) (b : Fin n → ℝ) (hu : ∀ i, ContMDiff J Rr ∞ (u i))
    (hcoord : ∀ y ∈ (c.U : Set (E n)), ∀ i, u i (c.φ y) = y i + b i)
    {p : M} (hp : p ∈ c.φ '' (c.U : Set (E n))) :
    Function.Injective (fun v : TangentSpace J p => fun i =>
      (show ℝ from mfderiv J Rr (u i) p v)) := by
  obtain ⟨y, hy, rfl⟩ := hp
  have hφ : MDifferentiableAt Ie J c.φ y :=
    ((c.smooth y hy).contMDiffAt (c.U.isOpen.mem_nhds hy)).mdifferentiableAt (by simp)
  have hs : Function.Surjective (mfderiv Ie J c.φ y) := by
    let L : E n →L[ℝ] E n := mfderiv Ie J c.φ y
    exact (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 (GP.mfderiv_injective c hy)
  intro v w heq
  obtain ⟨v', rfl⟩ := hs v
  obtain ⟨w', rfl⟩ := hs w
  congr 1
  apply PiLp.ext
  intro i
  let π := EuclideanSpace.proj (𝕜 := ℝ) i
  have hevent : u i ∘ c.φ =ᶠ[𝓝 y] fun z => π z + b i := by
    filter_upwards [c.U.isOpen.mem_nhds hy] with z hz
    exact hcoord z hz i
  have hd : mfderiv Ie Rr (u i ∘ c.φ) y = π := by
    rw [hevent.mfderiv_eq]
    exact (π.hasFDerivAt.add_const (b i)).hasMFDerivAt.mfderiv
  rw [mfderiv_comp y ((hu i).mdifferentiableAt (by simp)) hφ] at hd
  have h₁ := DFunLike.congr_fun hd v'
  have h₂ := DFunLike.congr_fun hd w'
  exact h₁.symm.trans ((congrFun heq i).trans h₂)

/-- The field identities for the same finite family of solutions give agreement on
the patch up to a null set. The measure can already be restricted to the overlap. -/
theorem ae_field_eq_of_coordPatch [MeasurableSpace M] {μ : Measure M}
    (c : CoordPatch n M) (u : Fin n → M → ℝ) (b : Fin n → ℝ)
    (hu : ∀ i, ContMDiff J Rr ∞ (u i))
    (hcoord : ∀ y ∈ (c.U : Set (E n)), ∀ i, u i (c.φ y) = y i + b i)
    {X Y : ∀ x : M, TangentSpace J x} {w : Fin n → M → ℂ}
    (hX : ∀ i, ∀ᵐ x ∂μ, ((show ℝ from mfderiv J Rr (u i) x (X x)) : ℂ) = -w i x)
    (hY : ∀ i, ∀ᵐ x ∂μ, ((show ℝ from mfderiv J Rr (u i) x (Y x)) : ℂ) = -w i x) :
    ∀ᵐ x ∂μ, x ∈ c.φ '' (c.U : Set (E n)) → X x = Y x := by
  filter_upwards [ae_all_iff.2 hX, ae_all_iff.2 hY] with x hx hy hp
  apply coordPatch_differentials_injective c u b hu hcoord hp
  funext i
  exact Complex.ofReal_injective ((hx i).trans (hy i).symm)

omit [IsManifold (𝓡∂ n) ∞ M] in
/-- Pass from local agreement to agreement on a Lindelöf set. -/
theorem ae_field_eq_of_open_cover [MeasurableSpace M] {μ : Measure M}
    {s : Set M} (hs : IsLindelof s) {X Y : ∀ x : M, TangentSpace J x}
    (hloc : ∀ x ∈ s, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∀ᵐ y ∂μ, y ∈ U → X y = Y y) :
    ∀ᵐ x ∂μ, x ∈ s → X x = Y x := by
  classical
  choose U ho hm hU using fun x : s => hloc x x.property
  have hcov : s ⊆ ⋃ x : s, U x := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hm ⟨x, hx⟩⟩
  obtain ⟨t, htc, ht⟩ := hs.elim_countable_subcover U ho hcov
  let : Countable t := htc.to_subtype
  have hall : ∀ᵐ x ∂μ, ∀ i : t, x ∈ U i → X x = Y x :=
    ae_all_iff.2 (fun i => hU i)
  filter_upwards [hall] with x hx hsx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (ht hsx)
  obtain ⟨hit, hxi⟩ := mem_iUnion.mp hi
  exact hx ⟨i, hit⟩ hxi

theorem isOpen_chart_field_domain (p : M) {U : Set M} (hU : IsOpen U)
    (hUi : U ⊆ (J).interior M) :
    IsOpen ((extChartAt J p).target ∩ (extChartAt J p).symm ⁻¹' U) := by
  let e := extChartAt J p
  have heq : e.target ∩ e.symm ⁻¹' U = interior e.target ∩ e.symm ⁻¹' U := by
    apply Subset.antisymm _ (inter_subset_inter_left _ interior_subset)
    rintro y ⟨hy, hyU⟩
    refine ⟨T1Form.mem_interior_target_of_mem hy ?_, hyU⟩
    have hiy := ((J).mem_interior_iff_extChartAt_mem_interior_range (n := ∞) (by simp)
      (e.map_target hy)).1 (hUi hyU)
    change e (e.symm y) ∈ interior (range J) at hiy
    simpa only [e.right_inv hy] using hiy
  rw [heq]
  exact ((continuousOn_extChartAt_symm (I := J) p).mono interior_subset).isOpen_inter_preimage
    isOpen_interior hU

set_option synthInstance.maxHeartbeats 100000 in
/-- A finite smooth family with independent differentials can itself be used
as coordinates, normalized by its value at the center. -/
theorem exists_coordPatch_of_differentials {p : M} {O : Set M} (hO : IsOpen O)
    (hpO : p ∈ O) (hp : p ∈ (J).interior M) (u : Fin n → M → ℝ)
    (hu : ∀ i, ContMDiff J Rr ∞ (u i))
    (hinj : Function.Injective (fun v : TangentSpace J p => fun i =>
      (show ℝ from mfderiv J Rr (u i) p v))) :
    ∃ cp : CoordPatch n M, cp.φ 0 = p ∧ cp.φ '' (cp.U : Set (E n)) ⊆ O ∧
      ∀ y ∈ (cp.U : Set (E n)), ∀ i, u i (cp.φ y) = y i + u i p := by
  obtain ⟨c, hc₀, _, hcO⟩ := GP.exists_patch hp hO hpO
  let f (z : E n) : E n := WithLp.toLp 2 (fun i => u i (c.φ z) - u i p)
  have hf_C (i : Fin n) : ContDiffOn ℝ ∞ (fun z => u i (c.φ z) - u i p) (c.U : Set (E n)) := by
    have hglobal : ContMDiffOn J Rr ∞ (u i) univ := (hu i).contMDiffOn
    exact (contMDiffOn_iff_contDiffOn.1 (hglobal.comp c.smooth (mapsTo_univ _ _))).sub contDiffOn_const
  have hf : ContDiffOn ℝ ∞ f (c.U : Set (E n)) :=
    (contDiffOn_piLp 2).2 hf_C
  have hf0 : ContDiffAt ℝ ∞ f 0 := hf.contDiffAt (c.U.isOpen.mem_nhds c.zero_mem)
  have hfd := hf0.differentiableAt (by simp)
  have hφd : MDifferentiableAt Ie J c.φ 0 :=
    ((c.smooth _ c.zero_mem).contMDiffAt (c.U.isOpen.mem_nhds c.zero_mem)).mdifferentiableAt (by simp)
  have hdiff (i : Fin n) (v : E n) : (fderiv ℝ f 0 v) i =
      (show ℝ from mfderiv J Rr (u i) (c.φ 0) (mfderiv Ie J c.φ 0 v)) := by
    let π := EuclideanSpace.proj (𝕜 := ℝ) i
    have hπ : HasFDerivAt (fun z => π (f z)) (π.comp (fderiv ℝ f 0)) 0 :=
      π.hasFDerivAt.comp 0 hfd.hasFDerivAt
    have hcomp : MDifferentiableAt Ie Rr (u i ∘ c.φ) 0 :=
      ((hu i).mdifferentiableAt (by simp)).comp 0 hφd
    have hchain := DFunLike.congr_fun
      (mfderiv_comp 0 ((hu i).mdifferentiableAt (by simp)) hφd) v
    rw [mfderiv_eq_fderiv] at hchain
    change fderiv ℝ (u i ∘ c.φ) 0 v = _ at hchain
    have hπ' : (fun z => π (f z)) = fun z => (u i ∘ c.φ) z - u i p := rfl
    rw [hπ'] at hπ
    have heq := DFunLike.congr_fun
      (hπ.fderiv.symm.trans (((hcomp.differentiableAt).hasFDerivAt.sub_const (u i p)).fderiv)) v
    exact heq.trans hchain
  have hi : Function.Injective (fderiv ℝ f 0) := by
    intro v w h
    apply GP.mfderiv_injective c c.zero_mem
    have hi' : Function.Injective (fun v : TangentSpace J (c.φ 0) => fun i =>
        (show ℝ from mfderiv J Rr (u i) (c.φ 0) v)) := hc₀.symm ▸ hinj
    apply hi'
    funext i
    exact (hdiff i v).symm.trans ((congrArg (fun z : E n => z i) h).trans (hdiff i w))
  let B (z : E n) := fderiv ℝ f z
  have hB0 : IsUnit (B 0) := ContinuousLinearMap.isUnit_iff_bijective.2
    ⟨hi, LinearMap.surjective_of_injective (f := (B 0).toLinearMap) hi⟩
  let L (z : E n) (hz : IsUnit (B z)) : E n ≃L[ℝ] E n :=
    ContinuousLinearEquiv.ofBijective (B z)
      (LinearMap.ker_eq_bot.mpr (ContinuousLinearMap.isUnit_iff_bijective.1 hz).1)
      (LinearMap.range_eq_top.mpr (ContinuousLinearMap.isUnit_iff_bijective.1 hz).2)
  have hfL0 : HasFDerivAt f (L 0 hB0 : E n →L[ℝ] E n) 0 := hfd.hasFDerivAt
  let e := hf0.toOpenPartialHomeomorph f hfL0 (by simp)
  have he0 : (0 : E n) ∈ e.source := hf0.mem_toOpenPartialHomeomorph_source hfL0 (by simp)
  have hfzero : f 0 = 0 := by ext i; simp [f, hc₀]
  have he0' : (0 : E n) ∈ e.target := hfzero ▸ e.map_source he0
  have heinv : e.symm 0 = 0 := by
    have h := e.left_inv he0
    change e.symm (f 0) = 0 at h
    rwa [hfzero] at h
  have hB : ContinuousOn B (c.U : Set (E n)) :=
    hf.continuousOn_fderiv_of_isOpen c.U.isOpen (by simp)
  let W := (c.U : Set (E n)) ∩ B ⁻¹' {L | IsUnit L}
  have hW : IsOpen W := hB.isOpen_inter_preimage c.U.isOpen Units.isOpen
  let V := e.target ∩ e.symm ⁻¹' W
  have hV : IsOpen V := e.isOpen_inter_preimage_symm hW
  have hV0 : (0 : E n) ∈ V := by
    refine ⟨he0', ?_⟩
    change e.symm 0 ∈ W
    rw [heinv]
    exact ⟨c.zero_mem, hB0⟩
  have hInv : ContDiffOn ℝ ∞ e.symm V := by
    intro y hy
    have hAt := hf.contDiffAt (c.U.isOpen.mem_nhds hy.2.1)
    have hder : HasFDerivAt e (L (e.symm y) hy.2.2 : E n →L[ℝ] E n) (e.symm y) :=
      (hAt.differentiableAt (by simp)).hasFDerivAt
    exact (e.contDiffAt_symm hy.1 hder hAt).contDiffWithinAt
  have hφV : MapsTo e.symm V (c.U : Set (E n)) := fun y hy => hy.2.1
  have hInvImg : IsOpen (e.symm '' V) := e.isOpen_image_symm_of_subset_target hV inter_subset_left
  have hImage : (c.φ ∘ e.symm) '' V = c.φ '' (c.U : Set (E n)) ∩ c.ψ ⁻¹' (e.symm '' V) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨⟨e.symm y, hφV hy, rfl⟩, ?_⟩
      change c.ψ (c.φ (e.symm y)) ∈ e.symm '' V
      rw [c.left_inv _ (hφV hy)]
      exact ⟨y, hy, rfl⟩
    · rintro ⟨⟨z, hz, rfl⟩, h⟩
      change c.ψ (c.φ z) ∈ e.symm '' V at h
      rw [c.left_inv _ hz] at h
      obtain ⟨y, hy, rfl⟩ := h
      exact ⟨y, hy, rfl⟩
  have hImg : IsOpen ((c.φ ∘ e.symm) '' V) := hImage ▸
    c.inv_smooth.continuousOn.isOpen_inter_preimage c.isOpen_image hInvImg
  have hSub : (c.φ ∘ e.symm) '' V ⊆ c.φ '' (c.U : Set (E n)) :=
    hImage ▸ inter_subset_left
  have hψ : MapsTo c.ψ ((c.φ ∘ e.symm) '' V) (c.U : Set (E n)) := by
    rintro x ⟨y, hy, rfl⟩
    change c.ψ (c.φ (e.symm y)) ∈ (c.U : Set (E n))
    rw [c.left_inv _ (hφV hy)]
    exact hφV hy
  let cp : CoordPatch n M :=
    { U := ⟨V, hV⟩, zero_mem := hV0, φ := c.φ ∘ e.symm, ψ := f ∘ c.ψ
      smooth := c.smooth.comp (contMDiffOn_iff_contDiffOn.2 hInv) hφV
      inv_smooth := (contMDiffOn_iff_contDiffOn.2 hf).comp (c.inv_smooth.mono hSub) hψ
      left_inv := fun y hy => by
        change f (c.ψ (c.φ (e.symm y))) = y
        rw [c.left_inv _ (hφV hy)]
        exact e.right_inv hy.1
      isOpen_image := hImg
      image_interior := fun x ⟨y, hy, hxy⟩ => hxy ▸ c.image_interior ⟨_, hφV hy, rfl⟩ }
  refine ⟨cp, by simp [cp, heinv, hc₀], fun x ⟨y, hy, hxy⟩ => hxy ▸ hcO ⟨_, hφV hy, rfl⟩,
    fun y hy i => ?_⟩
  have he := congrArg (fun v : E n => v i) (e.right_inv hy.1)
  change u i (c.φ (e.symm y)) - u i p = y i at he
  exact sub_eq_iff_eq_add.mp he

section Evaluation

variable [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]

omit [IsManifold J ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] in
/-- The real one-point evaluation gives exactly the harmonic coordinate
patch in T9. -/
theorem harmonic_coordinates_of_interiorJetEvaluation
    (hL1 : InteriorJetEvaluation n M) : harmonic_coordinatesStmt n M := by
  intro _ _ _ _ _ _ hn g μ hμ hb E₀ hE₀ hne hE₀i p hp
  classical
  choose η u hη hηE hu hu0 hd using fun i : Fin n =>
    interior_laplace_gradient_evaluation hL1 (by omega) hμ hb hE₀ hne hE₀i hp.1
      (fun j => if j = i then (1 : ℝ) else 0)
  have hinj : Function.Injective (fun v : TangentSpace J p => fun i =>
      (show ℝ from mfderiv J Rr (u i) p v)) := by
    intro v w h
    have hco (z : TangentSpace J p) (i : Fin n) :
        (show ℝ from mfderiv J Rr (u i) p z) = (toE z) i := by
      conv_lhs => rw [eq_sum_basisAt p z]
      simp only [map_sum, map_smul, hd]
      change (∑ j, (toE z) j * (if j = i then (1 : ℝ) else 0)) = (toE z) i
      simp [mul_ite]
    exact WithLp.ofLp_injective 2 (funext fun i =>
      (hco v i).symm.trans ((congrFun h i).trans (hco w i)))
  have hp' : p ∈ (closure E₀)ᶜ := hp.2
  obtain ⟨cp, hp₀, himg, hcoord⟩ := exists_coordPatch_of_differentials
    isClosed_closure.isOpen_compl hp' hp.1 u (fun i => (hu i).1) hinj
  refine ⟨η, u, cp, hp₀, ?_, fun i => ⟨hη i, hηE i, hu i⟩, hcoord⟩
  exact disjoint_iff_inter_eq_empty.1 (disjoint_left.2 (fun _ hx => himg hx))

end Evaluation

end LocalCalderon.Global

#print axioms LocalCalderon.Global.coordPatch_differentials_injective
#print axioms LocalCalderon.Global.ae_field_eq_of_coordPatch
#print axioms LocalCalderon.Global.ae_field_eq_of_open_cover
#print axioms LocalCalderon.Global.harmonic_coordinates_of_interiorJetEvaluation
