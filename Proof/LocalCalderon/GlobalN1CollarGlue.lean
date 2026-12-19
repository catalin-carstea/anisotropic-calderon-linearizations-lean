module

public import Proof.LocalCalderon.GlobalN1C1
public import Proof.LocalCalderon.GlobalCapExt
import Proof.LocalCalderon.Divergence
import Proof.LocalCalderon.GlobalG2
import Proof.LocalCalderon.GaugeSufficiencyPoint
import Proof.LocalCalderon.TransportExt
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables

public section
noncomputable section
namespace LocalCalderon.GlobalN1

open Set Filter Matrix
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  {g : Metric n M} {Γ : Set M} {x : M}

local notation "J" => 𝓡∂ n
local notation "Ke" => 𝓘(ℝ, E n)

namespace BoundaryNormalChart

variable (D : BoundaryNormalChart g Γ x)

open LocalCalderon.Global.Cap

/-- A boundary normal chart gives a product boundary chart with the same
inward height and the same coordinate neighborhood. -/
def productChart : ProductBoundaryChart n M := by
  let S := D.U ∩ halfSpace n
  let T := (splitL n).symm ⁻¹' D.U
  let Hp : Set (Zt n × ℝ) := univ ×ˢ Ici 0
  have hS (z : Zt n × ℝ) : (splitL n).symm z ∈ S ↔ z ∈ T ∩ Hp := by
    simp [S, T, Hp, halfSpace, splitL_symm_zero']
  let e : PartialEquiv M (Zt n × ℝ) :=
    { toFun := splitL n ∘ D.ψ
      invFun := D.φ ∘ (splitL n).symm
      source := D.φ '' S
      target := T ∩ Hp
      map_source' := by
        rintro _ ⟨y, hy, rfl⟩
        change splitL n (D.ψ (D.φ y)) ∈ T ∩ Hp
        rw [D.left_inv y hy, ← hS, ContinuousLinearEquiv.symm_apply_apply]
        exact hy
      map_target' := fun z hz => mem_image_of_mem _ ((hS z).2 hz)
      left_inv' := by
        rintro _ ⟨y, hy, rfl⟩
        simp only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply, D.left_inv y hy]
      right_inv' := by
        intro z hz
        simp only [Function.comp_apply, D.left_inv _ ((hS z).2 hz),
          ContinuousLinearEquiv.apply_symm_apply] }
  refine ⟨e, D.isOpen_image, T, D.isOpen_U.preimage (splitL n).symm.continuous, rfl,
    ?_, ?_, ?_⟩
  · exact (splitL n).contDiff.contMDiff.comp_contMDiffOn D.smooth_ψ
  · exact D.smooth_φ.comp ((splitL n).symm.contDiff.contMDiff.contMDiffOn)
      (fun z hz => (hS z).2 hz)
  · rintro _ ⟨y, hy, rfl⟩
    change D.φ y ∈ (J).interior M ↔ 0 < (splitL n (D.ψ (D.φ y))).2
    rw [D.left_inv y hy, splitL_apply_snd]
    refine ⟨fun hi => ?_, D.interior_mem y hy⟩
    by_contra! hneg
    have h0 := le_antisymm hneg (show 0 ≤ y 0 from hy.2)
    exact ((J).isInteriorPoint_iff_not_isBoundaryPoint _).1 hi (D.face_mem_boundary y hy h0)

/-- The face of the product chart stays in the prescribed measured patch. -/
theorem productChart_face_mem_patch {z : Zt n} (hz : (z, (0 : ℝ)) ∈ D.productChart.coord.target) :
    D.productChart.coord.symm (z, 0) ∈ Γ := by
  change (splitL n).symm (z, 0) ∈ D.U ∧ _ at hz
  exact D.face_mem_patch _ ⟨hz.1, by simp [halfSpace, splitL_symm_zero]⟩
    (splitL_symm_zero z 0)

/-- The normal coordinates have an injective derivative up to the boundary. -/
theorem injective_mfderivWithin {y : E n} (hy : y ∈ D.U ∩ halfSpace n) :
    Function.Injective (mfderivWithin Ke J D.φ (D.U ∩ halfSpace n) y) := by
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp D.isOpen_U y hy.1
  have hUD : UniqueMDiffWithinAt Ke (D.U ∩ halfSpace n) y :=
    ((C1.uniqueDiffOn_ball_half hr hy.2) y ⟨Metric.mem_ball_self hr, hy.2⟩).uniqueMDiffWithinAt.mono
      (inter_subset_inter_left _ hrsub)
  have hφ := (D.smooth_φ y hy).mdifferentiableWithinAt (by simp)
  have hψ := (D.smooth_ψ (D.φ y) (mem_image_of_mem D.φ hy)).mdifferentiableWithinAt (by simp)
  have hcomp := HasMFDerivWithinAt.comp y hψ.hasMFDerivWithinAt hφ.hasMFDerivWithinAt
    (fun z hz => mem_image_of_mem D.φ hz)
  have hid := (hasMFDerivAt_id (I := Ke) y).hasMFDerivWithinAt (s := D.U ∩ halfSpace n)
  have heq := hUD.eq hcomp (hid.congr_mono (fun z hz => D.left_inv z hz) (D.left_inv y hy) Subset.rfl)
  intro v w hvw
  have hv := congrArg (fun L => L v) heq
  have hw := congrArg (fun L => L w) heq
  change mfderivWithin J Ke D.ψ (D.φ '' (D.U ∩ halfSpace n)) (D.φ y)
    (mfderivWithin Ke J D.φ (D.U ∩ halfSpace n) y v) = v at hv
  change mfderivWithin J Ke D.ψ (D.φ '' (D.U ∩ halfSpace n)) (D.φ y)
    (mfderivWithin Ke J D.φ (D.U ∩ halfSpace n) y w) = w at hw
  rw [hvw] at hv
  exact hv.symm.trans hw

/-- Positive definiteness of the metric in the normal coordinates. -/
theorem pullMetric_posDef {y : E n} (hy : y ∈ D.U ∩ halfSpace n) :
    (pullMetricWithin g D.φ (D.U ∩ halfSpace n) y).PosDef := by
  let L : E n →L[ℝ] TangentSpace J (D.φ y) := mfderivWithin Ke J D.φ (D.U ∩ halfSpace n) y
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    simp only [conjTranspose_apply, star_trivial, pullMetricWithin]
    exact g.symm _ _ _
  · intro v hv
    let V : E n := WithLp.toLp 2 v
    have hV : V ≠ 0 := fun h => hv (congrArg WithLp.ofLp h)
    have hsum := C1.inner_expand g (D.φ y) L V V
    have hread : star v ⬝ᵥ (pullMetricWithin g D.φ (D.U ∩ halfSpace n) y *ᵥ v) =
        g.inner (D.φ y) (L V) (L V) := by
      rw [hsum, show star v = v from star_trivial v]
      simp only [dotProduct, mulVec, pullMetricWithin, Finset.mul_sum, V]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      let G := g.inner (D.φ y) (L (axis i)) (L (axis j))
      change v i * (G * v j) = G * v i * v j
      rw [← mul_assoc, mul_comm (v i) G]
    rw [hread]
    exact g.pos _ _ (fun h => hV (D.injective_mfderivWithin hy (h.trans L.map_zero.symm)))

/-- The coefficients of a normal chart admit a common smooth symmetric extension
across the face on a smaller coordinate ball. -/
theorem exists_signed_pullMetric {a : E n} (ha : a ∈ D.U) :
    ∃ (G : E n → Matrix (Fin n) (Fin n) ℝ) (r : ℝ), 0 < r ∧ Metric.ball a r ⊆ D.U ∧
      (∀ i j, ContDiff ℝ ∞ (fun y => G y i j)) ∧
      (∀ y i j, G y i j = G y j i) ∧
      EqOn G (pullMetricWithin g D.φ (D.U ∩ halfSpace n))
        (Metric.ball a r ∩ halfSpace n) := by
  let m : E n → Fin n → Fin n → ℝ := pullMetricWithin g D.φ (D.U ∩ halfSpace n)
  have hm : ContDiffOn ℝ ∞ m (D.U ∩ range J) := by
    rw [← C1.halfSpace_eq_range]
    exact contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => D.smooth_h i j
  obtain ⟨F, r, hr, hrU, hs, he⟩ :=
    LocalCalderon.Global.Cap.exists_contDiff_extension_halfSpace hm (D.isOpen_U.mem_nhds ha)
  refine ⟨fun y i j => (F y i j + F y j i) / 2, r, hr, hrU,
    fun i j => ?_, fun _ _ _ => by ring, ?_⟩
  · have hi := (contDiff_pi.mp hs) i
    have hj := (contDiff_pi.mp hs) j
    exact (((contDiff_pi.mp hi) j).add ((contDiff_pi.mp hj) i)).div_const 2
  · intro y hy
    have hF := he (show y ∈ Metric.ball a r ∩ range J from
      ⟨hy.1, (C1.halfSpace_eq_range (n := n)) ▸ hy.2⟩)
    have hsym := (D.pullMetric_posDef ⟨hrU hy.1, hy.2⟩).isHermitian
    ext i j
    have hji := hsym.apply i j
    simp only [star_trivial] at hji
    change (F y i j + F y j i) / 2 = pullMetricWithin g D.φ (D.U ∩ halfSpace n) y i j
    rw [hF]
    change (m y i j + m y j i) / 2 = m y i j
    change m y j i = m y i j at hji
    rw [hji]
    ring

/-- The tangential block in normal coordinates is itself positive definite. -/
theorem tangential_pullMetric_posDef {m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
    {g : Metric (m + 1) M} {Γ : Set M} {x : M} (D : BoundaryNormalChart g Γ x)
    {y : E (m + 1)} (hy : y ∈ D.U ∩ halfSpace (m + 1)) :
    ((pullMetricWithin g D.φ (D.U ∩ halfSpace (m + 1)) y).submatrix
      Fin.succ Fin.succ).PosDef :=
  (D.pullMetric_posDef hy).submatrix (Fin.succ_injective m)

/-- The collar density is the square root of the tangential determinant. -/
theorem pullMetric_det_tangential {m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
    {g : Metric (m + 1) M} {Γ : Set M} {x : M} (D : BoundaryNormalChart g Γ x)
    {y : E (m + 1)} (hy : y ∈ D.U ∩ halfSpace (m + 1)) :
    (pullMetricWithin g D.φ (D.U ∩ halfSpace (m + 1)) y).det =
      ((pullMetricWithin g D.φ (D.U ∩ halfSpace (m + 1)) y).submatrix
        Fin.succ Fin.succ).det := by
  let G := pullMetricWithin g D.φ (D.U ∩ halfSpace (m + 1)) y
  have h0 : G 0 0 = 1 := D.normal_norm y hy
  have hs (i : Fin m) : G 0 i.succ = 0 := D.normal_orth y hy _ (Fin.succ_ne_zero i)
  change G.det = (G.submatrix Fin.succ Fin.succ).det
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [h0, hs]

end BoundaryNormalChart
section FaceChart

open LocalCalderon.Global.Cap

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace n) N]
  [IsManifold (𝓡∂ n) ∞ N]

/-- The tangential coordinate expression of a map between boundary patches. -/
def faceCoordinateMap (D₁ : ProductBoundaryChart n M) (D₂ : ProductBoundaryChart n N)
    (ι : M → N) (z : Zt n) : Zt n :=
  (D₂.coord (ι (D₁.coord.symm (z, 0)))).1

/-- The face of a relatively open half-space chart is open in its tangent model. -/
theorem isOpen_faceTarget (D : ProductBoundaryChart n M) :
    IsOpen {z : Zt n | (z, (0 : ℝ)) ∈ D.coord.target} := by
  have h :
      {z : Zt n | (z, (0 : ℝ)) ∈ D.coord.target} =
        (fun z : Zt n => (z, (0 : ℝ))) ⁻¹' D.ambient := by
    ext z
    rw [D.target_eq]
    simp
  rw [h]
  exact D.open_ambient.preimage (continuous_id'.prodMk continuous_const)

/-- A smooth map of boundary patches has a smooth tangential read in product coordinates. -/
theorem contDiffOn_faceCoordinateMap (D₁ : ProductBoundaryChart n M)
    (D₂ : ProductBoundaryChart n N) {ι : M → N} {G : Set M} {U : Set (Zt n)}
    (hι : ContMDiffOn J J ∞ ι G)
    (hU : MapsTo (fun z : Zt n => (z, (0 : ℝ))) U D₁.coord.target)
    (hG : MapsTo (fun z : Zt n => D₁.coord.symm (z, 0)) U G)
    (h₂ : MapsTo (fun z : Zt n => ι (D₁.coord.symm (z, 0))) U D₂.coord.source) :
    ContDiffOn ℝ ∞ (faceCoordinateMap D₁ D₂ ι) U := by
  have hIn : ContMDiffOn 𝓘(ℝ, Zt n) J ∞ (fun z : Zt n => D₁.coord.symm (z, 0)) U :=
    D₁.smooth_inverse.comp ((contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn) hU
  have hOut := D₂.smooth.comp (hι.comp hIn hG) h₂
  exact contMDiffOn_iff_contDiffOn.mp (contDiff_fst.contMDiff.comp_contMDiffOn hOut)

/-- A boundary image lying in a product chart has height exactly zero. -/
theorem productChart_height_zero_of_boundary (D : ProductBoundaryChart n M) {x : M}
    (hx : x ∈ D.coord.source) (hb : x ∈ (J).boundary M) : (D.coord x).2 = 0 := by
  have ht : D.coord x ∈ D.ambient ∩ (univ ×ˢ Ici (0 : ℝ)) :=
    D.target_eq ▸ D.coord.map_source hx
  apply le_antisymm _ ht.2.2
  apply le_of_not_gt
  intro hp
  exact ((J).isBoundaryPoint_iff_not_isInteriorPoint x).1 hb ((D.interior_iff x hx).2 hp)

/-- Tangential reads remember the exact point of the measured boundary. -/
theorem faceCoordinateMap_read (D₁ : ProductBoundaryChart n M)
    (D₂ : ProductBoundaryChart n N) {ι : M → N} {z : Zt n}
    (hx : ι (D₁.coord.symm (z, 0)) ∈ D₂.coord.source)
    (hb : ι (D₁.coord.symm (z, 0)) ∈ (J).boundary N) :
    D₂.coord.symm (faceCoordinateMap D₁ D₂ ι z, 0) = ι (D₁.coord.symm (z, 0)) := by
  rw [← D₂.coord.left_inv hx]
  congr 1
  exact Prod.ext rfl (productChart_height_zero_of_boundary D₂ hx hb).symm

/-- In normal product charts whose faces lie in the measured patches, a
patch map gives a smooth tangential partial equivalence on the overlap. -/
theorem exists_faceCoordinateEquiv (D₁ : ProductBoundaryChart n M)
    (D₂ : ProductBoundaryChart n N) {Γ : Set M} {Δ : Set N} {ι : M → N}
    (hΓ : Patch n Γ) (hΔ : Patch n Δ) (hι : PatchMap n Γ Δ ι)
    (h₁ : MapsTo (fun z : Zt n => D₁.coord.symm (z, 0))
      {z | (z, (0 : ℝ)) ∈ D₁.coord.target} Γ)
    (h₂ : MapsTo (fun z : Zt n => D₂.coord.symm (z, 0))
      {z | (z, (0 : ℝ)) ∈ D₂.coord.target} Δ) :
    ∃ e : PartialEquiv (Zt n) (Zt n), IsOpen e.source ∧ IsOpen e.target ∧
      e.source = {z | (z, (0 : ℝ)) ∈ D₁.coord.target ∧
        ι (D₁.coord.symm (z, 0)) ∈ D₂.coord.source} ∧
      (e : Zt n → Zt n) = faceCoordinateMap D₁ D₂ ι ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ z ∈ e.source, D₂.coord.symm (e z, 0) = ι (D₁.coord.symm (z, 0)) := by
  obtain ⟨ιinv, hleft, hιinv⟩ := hι.2.2
  have hright : RightInvOn ιinv ι Δ := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hι.1.surjOn hy
    rw [hleft hx]
  have hInvMap : MapsTo ιinv Δ Γ := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hι.1.surjOn hy
    simpa only [hleft hx] using hx
  let U₀ : Set (Zt n) := {z | (z, (0 : ℝ)) ∈ D₁.coord.target}
  let W₀ : Set (Zt n) := {z | (z, (0 : ℝ)) ∈ D₂.coord.target}
  let f (z : Zt n) := ι (D₁.coord.symm (z, 0))
  let k (z : Zt n) := ιinv (D₂.coord.symm (z, 0))
  let U := U₀ ∩ f ⁻¹' D₂.coord.source
  let W := W₀ ∩ k ⁻¹' D₁.coord.source
  have hf : ContinuousOn f U₀ := hι.2.1.continuousOn.comp
    (D₁.smooth_inverse.continuousOn.comp
      (continuous_id'.prodMk continuous_const).continuousOn (fun _ hz => hz)) h₁
  have hk : ContinuousOn k W₀ := hιinv.continuousOn.comp
    (D₂.smooth_inverse.continuousOn.comp
      (continuous_id'.prodMk continuous_const).continuousOn (fun _ hz => hz)) h₂
  have hU : IsOpen U := hf.isOpen_inter_preimage (isOpen_faceTarget D₁) D₂.open_source
  have hW : IsOpen W := hk.isOpen_inter_preimage (isOpen_faceTarget D₂) D₁.open_source
  let F := faceCoordinateMap D₁ D₂ ι
  let K := faceCoordinateMap D₂ D₁ ιinv
  have hFb (z : Zt n) (hz : z ∈ U) : f z ∈ (J).boundary N :=
    hΔ.2.1 (hι.1.mapsTo (h₁ hz.1))
  have hKb (z : Zt n) (hz : z ∈ W) : k z ∈ (J).boundary M :=
    hΓ.2.1 (hInvMap (h₂ hz.1))
  have hFread (z : Zt n) (hz : z ∈ U) : D₂.coord.symm (F z, 0) = f z :=
    faceCoordinateMap_read D₁ D₂ hz.2 (hFb z hz)
  have hKread (z : Zt n) (hz : z ∈ W) : D₁.coord.symm (K z, 0) = k z :=
    faceCoordinateMap_read D₂ D₁ hz.2 (hKb z hz)
  have hFmap : MapsTo F U W := by
    intro z hz
    refine ⟨?_, ?_⟩
    · change (F z, 0) ∈ D₂.coord.target
      have hb := productChart_height_zero_of_boundary D₂ hz.2 (hFb z hz)
      have he : (F z, 0) = D₂.coord (f z) := Prod.ext rfl hb.symm
      rw [he]
      exact D₂.coord.map_source hz.2
    · change ιinv (D₂.coord.symm (F z, 0)) ∈ D₁.coord.source
      rw [hFread z hz, hleft (h₁ hz.1)]
      exact D₁.coord.map_target hz.1
  have hKmap : MapsTo K W U := by
    intro z hz
    refine ⟨?_, ?_⟩
    · change (K z, 0) ∈ D₁.coord.target
      have hb := productChart_height_zero_of_boundary D₁ hz.2 (hKb z hz)
      have he : (K z, 0) = D₁.coord (k z) := Prod.ext rfl hb.symm
      rw [he]
      exact D₁.coord.map_source hz.2
    · change ι (D₁.coord.symm (K z, 0)) ∈ D₂.coord.source
      rw [hKread z hz, hright (h₂ hz.1)]
      exact D₂.coord.map_target hz.1
  have hLF : LeftInvOn K F U := by
    intro z hz
    change (D₁.coord (ιinv (D₂.coord.symm (F z, 0)))).1 = z
    rw [hFread z hz, hleft (h₁ hz.1), D₁.coord.right_inv hz.1]
  have hRK : RightInvOn K F W := by
    intro z hz
    change (D₂.coord (ι (D₁.coord.symm (K z, 0)))).1 = z
    rw [hKread z hz, hright (h₂ hz.1), D₂.coord.right_inv hz.1]
  refine ⟨⟨F, K, U, W, hFmap, hKmap, hLF, hRK⟩, hU, hW, rfl, rfl, ?_, ?_, hFread⟩
  · exact contDiffOn_faceCoordinateMap D₁ D₂ hι.2.1 (fun _ hz => hz.1)
      (fun _ hz => h₁ hz.1) (fun _ hz => hz.2)
  · exact contDiffOn_faceCoordinateMap D₂ D₁ hιinv (fun _ hz => hz.1)
      (fun _ hz => h₂ hz.1) (fun _ hz => hz.2)

/-- Reparameterize a product chart by a smooth coordinate map preserving
normal height, restricting to a common signed neighborhood. -/
def reparameterizeProductChart (D : ProductBoundaryChart n M)
    (e : PartialEquiv (Zt n × ℝ) (Zt n × ℝ))
    (ho : IsOpen e.target) (he : ContDiffOn ℝ ∞ e e.source)
    (hei : ContDiffOn ℝ ∞ e.symm e.target)
    (height : ∀ z ∈ e.source, (e z).2 = z.2)
    {W : Set (Zt n × ℝ)} (hW : IsOpen W) (hs : W ⊆ e.source) (hD : MapsTo e W D.ambient) :
    ProductBoundaryChart n M := by
  let H : Set (Zt n × ℝ) := univ ×ˢ Ici 0
  let V := e.target ∩ e.symm ⁻¹' W
  let S := D.coord.source ∩ D.coord ⁻¹' V
  let F : PartialEquiv M (Zt n × ℝ) :=
    { toFun := e.symm ∘ D.coord
      invFun := D.coord.symm ∘ e
      source := S
      target := W ∩ H
      map_source' := by
        intro x hx
        refine ⟨hx.2.2, ?_⟩
        have hq := D.coord.map_source hx.1
        rw [D.target_eq] at hq
        have hu : e (e.symm (D.coord x)) = D.coord x := e.right_inv hx.2.1
        have hh := height (e.symm (D.coord x)) (hs hx.2.2)
        rw [hu] at hh
        exact ⟨mem_univ _, hh ▸ hq.2.2⟩
      map_target' := by
        intro z hz
        have hEz : e z ∈ D.coord.target := by
          rw [D.target_eq]
          exact ⟨hD hz.1, mem_univ _, height z (hs hz.1) ▸ hz.2.2⟩
        change D.coord.symm (e z) ∈ S
        refine ⟨D.coord.map_target hEz, ?_⟩
        change D.coord (D.coord.symm (e z)) ∈ e.target ∩ e.symm ⁻¹' W
        rw [D.coord.right_inv hEz]
        exact ⟨e.map_source (hs hz.1), by simpa only [mem_preimage, e.left_inv (hs hz.1)] using hz.1⟩
      left_inv' := by
        intro x hx
        change D.coord.symm (e (e.symm (D.coord x))) = x
        rw [e.right_inv hx.2.1, D.coord.left_inv hx.1]
      right_inv' := by
        intro z hz
        have hEz : e z ∈ D.coord.target := by
          rw [D.target_eq]
          exact ⟨hD hz.1, mem_univ _, height z (hs hz.1) ▸ hz.2.2⟩
        change e.symm (D.coord (D.coord.symm (e z))) = z
        rw [D.coord.right_inv hEz, e.left_inv (hs hz.1)] }
  have hV : IsOpen V := hei.continuousOn.isOpen_inter_preimage ho hW
  have hS : IsOpen S := D.smooth.continuousOn.isOpen_inter_preimage D.open_source hV
  refine ⟨F, hS, W, hW, rfl, ?_, ?_, ?_⟩
  · exact hei.contMDiffOn.comp (D.smooth.mono inter_subset_left) (fun x hx => hx.2.1)
  · apply D.smooth_inverse.comp (he.contMDiffOn.mono (inter_subset_left.trans hs))
    intro z hz
    rw [D.target_eq]
    exact ⟨hD hz.1, mem_univ _, height z (hs hz.1) ▸ hz.2.2⟩
  · intro x hx
    change x ∈ (J).interior M ↔ 0 < (e.symm (D.coord x)).2
    have hh := height (e.symm (D.coord x)) (hs hx.2.2)
    rw [e.right_inv hx.2.1] at hh
    rw [← hh]
    exact D.interior_iff x hx.1

/-- Both measured collars can be written over a common signed neighborhood
by transporting the right face coordinates while keeping the normal height. -/
theorem exists_aligned_productCharts (D₁ : ProductBoundaryChart n M)
    (D₂ : ProductBoundaryChart n N) {Γ : Set M} {Δ : Set N} {ι : M → N}
    (hΓ : Patch n Γ) (hΔ : Patch n Δ) (hι : PatchMap n Γ Δ ι)
    (h₁ : MapsTo (fun z : Zt n => D₁.coord.symm (z, 0))
      {z | (z, (0 : ℝ)) ∈ D₁.coord.target} Γ)
    (h₂ : MapsTo (fun z : Zt n => D₂.coord.symm (z, 0))
      {z | (z, (0 : ℝ)) ∈ D₂.coord.target} Δ)
    {z₀ : Zt n} (hz₀ : (z₀, (0 : ℝ)) ∈ D₁.coord.target)
    (hi₀ : ι (D₁.coord.symm (z₀, 0)) ∈ D₂.coord.source) :
    ∃ (L : ProductBoundaryChart n M) (R : ProductBoundaryChart n N)
      (e : PartialEquiv (Zt n) (Zt n)),
      (z₀, (0 : ℝ)) ∈ L.coord.target ∧ L.ambient = R.ambient ∧
      (L.coord.symm : (Zt n × ℝ) → M) = D₁.coord.symm ∧
      (R.coord.symm : (Zt n × ℝ) → N) = (fun p => D₂.coord.symm (e p.1, p.2)) ∧
      L.ambient ⊆ D₁.ambient ∧ IsOpen e.source ∧ IsOpen e.target ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ p ∈ L.ambient, p.1 ∈ e.source ∧ (e p.1, p.2) ∈ D₂.ambient) ∧
      (∀ z, (z, (0 : ℝ)) ∈ L.coord.target →
        R.coord.symm (z, 0) = ι (L.coord.symm (z, 0))) := by
  obtain ⟨e, heo, heio, hes, hfun, he, hei, hread⟩ :=
    exists_faceCoordinateEquiv D₁ D₂ hΓ hΔ hι h₁ h₂
  let E := e.prod (PartialEquiv.refl ℝ)
  have hEo : IsOpen E.source := heo.prod isOpen_univ
  have hEio : IsOpen E.target := heio.prod isOpen_univ
  have hE : ContDiffOn ℝ ∞ E E.source :=
    (he.comp (s := E.source) contDiff_fst.contDiffOn (fun _ hp => hp.1)).prodMk contDiff_snd.contDiffOn
  have hEi : ContDiffOn ℝ ∞ E.symm E.target :=
    (hei.comp (s := E.target) contDiff_fst.contDiffOn (fun _ hp => hp.1)).prodMk contDiff_snd.contDiffOn
  let W := D₁.ambient ∩ (E.source ∩ E ⁻¹' D₂.ambient)
  have hW : IsOpen W := D₁.open_ambient.inter
    (hE.continuousOn.isOpen_inter_preimage hEo D₂.open_ambient)
  let L := reparameterizeProductChart D₁ (PartialEquiv.refl (Zt n × ℝ))
    isOpen_univ contDiffOn_id contDiffOn_id (fun _ _ => rfl)
    hW (subset_univ _) (fun _ h => h.1)
  let R := reparameterizeProductChart D₂ E hEio hE hEi (fun _ _ => rfl)
    hW (fun _ hp => hp.2.1) (fun _ hp => hp.2.2)
  refine ⟨L, R, e, ?_, rfl, rfl, rfl, inter_subset_left, heo, heio, he, hei,
    fun _ hp => ⟨hp.2.1.1, hp.2.2⟩, ?_⟩
  · have hz : z₀ ∈ e.source := hes ▸ ⟨hz₀, hi₀⟩
    have hL : (z₀, (0 : ℝ)) ∈ D₁.ambient :=
      (D₁.target_eq ▸ hz₀ : _ ∈ D₁.ambient ∩ (univ ×ˢ Ici 0)).1
    have hb : ι (D₁.coord.symm (z₀, 0)) ∈ (J).boundary N :=
      hΔ.2.1 (hι.1.mapsTo (h₁ hz₀))
    have hc : (e z₀, (0 : ℝ)) = D₂.coord (ι (D₁.coord.symm (z₀, 0))) := by
      have ht := productChart_height_zero_of_boundary D₂ hi₀ hb
      rw [hfun]
      exact Prod.ext rfl ht.symm
    refine ⟨⟨hL, ⟨hz, trivial⟩, ?_⟩, mem_univ _, le_rfl⟩
    change (e z₀, (0 : ℝ)) ∈ D₂.ambient
    rw [hc]
    exact (D₂.target_eq ▸ D₂.coord.map_source hi₀ : _ ∈ D₂.ambient ∩ (univ ×ˢ Ici 0)).1
  · intro z hz
    exact hread z hz.1.2.1.1

/-- A compactly supported smooth signed-coordinate profile lifts by zero to a
smooth function with its boundary support in the measured patch. -/
theorem exists_testTrace_of_productChart [T2Space M]
    (D : ProductBoundaryChart n M) {G : Set M}
    (hG : ∀ z : Zt n, (z, (0 : ℝ)) ∈ D.coord.target → D.coord.symm (z, 0) ∈ G)
    {f : (Zt n × ℝ) → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ D.ambient) :
    ∃ u : M → ℂ, TestTrace n G u ∧ EqOn (u ∘ D.coord.symm) f D.coord.target ∧
      tsupport u ⊆ D.coord.symm '' (tsupport f ∩ D.coord.target) := by
  classical
  let K := tsupport f ∩ D.coord.target
  have hK : IsCompact K := by
    have he : K = tsupport f ∩ (univ ×ˢ Ici (0 : ℝ)) := by
      dsimp only [K]
      rw [D.target_eq, ← inter_assoc, inter_eq_left.mpr hs]
    rw [he]
    exact hc.inter_right (isClosed_univ.prod isClosed_Ici)
  let S := D.coord.symm '' K
  have hS : IsClosed S :=
    (hK.image_of_continuousOn (D.smooth_inverse.continuousOn.mono inter_subset_right)).isClosed
  have hSD : S ⊆ D.coord.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact D.coord.map_target hz.2
  let u := D.coord.source.piecewise (f ∘ D.coord) 0
  have hus : Function.support u ⊆ S := by
    intro x hx
    by_cases hxD : x ∈ D.coord.source
    · refine ⟨D.coord x, ⟨subset_tsupport f ?_, D.coord.map_source hxD⟩, D.coord.left_inv hxD⟩
      simpa only [Function.mem_support, u, piecewise_eq_of_mem _ _ _ hxD, Function.comp_apply]
        using hx
    · exact (hx (piecewise_eq_of_notMem _ _ _ hxD)).elim
  have huS : tsupport u ⊆ S := closure_minimal hus hS
  have hu : ContMDiff J 𝓘(ℝ, ℂ) ∞ u := by
    intro x
    by_cases hx : x ∈ D.coord.source
    · have he : (f ∘ D.coord) =ᶠ[𝓝 x] u :=
        mem_of_superset (D.open_source.mem_nhds hx) (fun _ hz => (piecewise_eq_of_mem _ _ _ hz).symm)
      exact ((hf.contMDiff.comp_contMDiffOn D.smooth).contMDiffAt
        (D.open_source.mem_nhds hx)).congr_of_eventuallyEq he.symm
    · have hn : x ∉ tsupport u := fun h => hx (hSD (huS h))
      exact contMDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hn)
  have htrace : Supported (n := n) G u := by
    have hsub := tsupport_comp_subset_preimage (f := ((↑) : (J).boundary M → M)) u
      continuous_subtypeVal
    intro x hx
    obtain ⟨z, hz, hzx⟩ := huS (hsub hx)
    have hz0 : z.2 = 0 := by
      have h := productChart_height_zero_of_boundary D (D.coord.map_target hz.2) (hzx ▸ x.2)
      rwa [D.coord.right_inv hz.2] at h
    have he : z = (z.1, 0) := Prod.ext rfl hz0
    change (x : M) ∈ G
    rw [← hzx, he]
    exact hG z.1 (he ▸ hz.2)
  refine ⟨u, ⟨hu, htrace⟩, ?_, huS⟩
  intro z hz
  change u (D.coord.symm z) = f z
  rw [show u (D.coord.symm z) = f (D.coord (D.coord.symm z)) from
    piecewise_eq_of_mem _ _ _ (D.coord.map_target hz), D.coord.right_inv hz]

/-- Signed profiles with identical face values lift to matching test traces on
the actual measured patches. -/
theorem exists_paired_testTraces_of_productCharts [T2Space M] [T2Space N]
    (D₁ : ProductBoundaryChart n M) (D₂ : ProductBoundaryChart n N)
    {Γ : Set M} {Δ : Set N} {ι : M → N}
    (hΓ : Patch n Γ) (hΔ : Patch n Δ) (hι : PatchMap n Γ Δ ι)
    (hT : D₁.coord.target = D₂.coord.target)
    (h₁ : ∀ z : Zt n, (z, (0 : ℝ)) ∈ D₁.coord.target → D₁.coord.symm (z, 0) ∈ Γ)
    (hmatch : ∀ z : Zt n, (z, (0 : ℝ)) ∈ D₁.coord.target →
      D₂.coord.symm (z, 0) = ι (D₁.coord.symm (z, 0)))
    {f₁ f₂ : (Zt n × ℝ) → ℂ}
    (hf₁ : ContDiff ℝ ∞ f₁) (hf₂ : ContDiff ℝ ∞ f₂)
    (hc₁ : HasCompactSupport f₁) (hc₂ : HasCompactSupport f₂)
    (hs₁ : tsupport f₁ ⊆ D₁.ambient) (hs₂ : tsupport f₂ ⊆ D₂.ambient)
    (hface : ∀ z : Zt n, (z, (0 : ℝ)) ∈ D₁.coord.target → f₁ (z, 0) = f₂ (z, 0)) :
    ∃ (u : M → ℂ) (v : N → ℂ), TestTrace n Γ u ∧ TestTrace n Δ v ∧
      tsupport u ⊆ D₁.coord.source ∧ tsupport v ⊆ D₂.coord.source ∧
      EqOn (u ∘ D₁.coord.symm) f₁ D₁.coord.target ∧
      EqOn (v ∘ D₂.coord.symm) f₂ D₂.coord.target ∧ EqOn u (v ∘ ι) Γ := by
  have h₂ (z : Zt n) (hz : (z, (0 : ℝ)) ∈ D₂.coord.target) :
      D₂.coord.symm (z, 0) ∈ Δ := by
    rw [hmatch z (hT ▸ hz)]
    exact hι.1.mapsTo (h₁ z (hT ▸ hz))
  obtain ⟨u, hu, hur, hus⟩ := exists_testTrace_of_productChart D₁ h₁ hf₁ hc₁ hs₁
  obtain ⟨v, hv, hvr, hvs⟩ := exists_testTrace_of_productChart D₂ h₂ hf₂ hc₂ hs₂
  refine ⟨u, v, hu, hv, ?_, ?_, hur, hvr, ?_⟩
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := hus hx
    exact D₁.coord.map_target hz.2
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := hvs hx
    exact D₂.coord.map_target hz.2
  intro x hx
  by_cases hx₁ : x ∈ D₁.coord.source
  · have hp := D₁.coord.map_source hx₁
    let p := D₁.coord x
    have hz := productChart_height_zero_of_boundary D₁ hx₁ (hΓ.2.1 hx)
    have he : p = (p.1, 0) := Prod.ext rfl hz
    have hp' : (p.1, (0 : ℝ)) ∈ D₁.coord.target := he ▸ hp
    have hL : D₁.coord.symm (p.1, 0) = x := he ▸ D₁.coord.left_inv hx₁
    have hR : D₂.coord.symm (p.1, 0) = ι x :=
      (hmatch _ hp').trans (congrArg ι hL)
    calc
      u x = f₁ (p.1, 0) := hL ▸ hur hp'
      _ = f₂ (p.1, 0) := hface _ hp'
      _ = v (ι x) := hR ▸ (hvr (hT ▸ hp')).symm
  · have hx₂ : ι x ∉ D₂.coord.source := by
      intro hi
      have ht := D₂.coord.map_source hi
      have hb := productChart_height_zero_of_boundary D₂ hi (hΔ.2.1 (hι.1.mapsTo hx))
      let p := D₂.coord (ι x)
      have hps : p ∈ D₁.coord.target := hT ▸ ht
      have he : p = (p.1, 0) := Prod.ext rfl hb
      have hx' : D₁.coord.symm p ∈ Γ := by rw [he]; exact h₁ _ (he ▸ hps)
      have hxp : D₁.coord.symm p = x := hι.1.injOn hx' hx (by
        have hm : D₂.coord.symm p = ι (D₁.coord.symm p) := by
          rw [he]; exact hmatch _ (he ▸ hps)
        rw [← hm, D₂.coord.left_inv hi])
      exact hx₁ (hxp ▸ D₁.coord.map_target hps)
    have huz : u x = 0 := image_eq_zero_of_notMem_tsupport (fun hxS => by
      obtain ⟨z, hz, rfl⟩ := hus hxS
      exact hx₁ (D₁.coord.map_target hz.2))
    have hvz : v (ι x) = 0 := image_eq_zero_of_notMem_tsupport (fun hxS => by
      obtain ⟨z, hz, he⟩ := hvs hxS
      exact hx₂ (he ▸ D₂.coord.map_target hz.2))
    exact huz.trans hvz.symm

end FaceChart

section EuclideanProduct

open MeasureTheory

/-- Signed coordinates with the normal height in the zeroth component. -/
@[expose] def euclideanCollar (m : ℕ) : (E m × ℝ) ≃L[ℝ] E (m + 1) :=
  (show (E m × ℝ) ≃ₗ[ℝ] E (m + 1) from
    { toFun := fun p => WithLp.toLp 2 (Fin.cons p.2 (fun j => p.1 j))
      invFun := fun y => (WithLp.toLp 2 (fun j => y j.succ), y 0)
      left_inv := fun _ => rfl
      right_inv := fun y => by
        ext j
        exact Fin.cases rfl (fun _ => rfl) j
      map_add' := fun p q => by
        ext j
        exact Fin.cases rfl (fun _ => rfl) j
      map_smul' := fun a p => by
        ext j
        exact Fin.cases rfl (fun _ => rfl) j }).toContinuousLinearEquiv

@[simp] theorem euclideanCollar_height {m : ℕ} (p : E m × ℝ) :
    euclideanCollar m p 0 = p.2 := rfl

@[simp] theorem euclideanCollar_tangent {m : ℕ} (p : E m × ℝ) (j : Fin m) :
    euclideanCollar m p j.succ = p.1 j := rfl

theorem euclideanCollar_axis_normal (m : ℕ) :
    euclideanCollar m ((0 : E m), (1 : ℝ)) = axis 0 := by
  ext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [axis]
  · simp [axis]

theorem euclideanCollar_axis_tangent {m : ℕ} (j : Fin m) :
    euclideanCollar m (axis j, (0 : ℝ)) = axis j.succ := by
  ext k
  refine Fin.cases ?_ (fun l => ?_) k
  · simp [axis]
  · simp [axis, PiLp.single_apply]

/-- The signed Euclidean collar coordinates have product Lebesgue measure,
with no normalization factor. -/
theorem measurePreserving_euclideanCollar (m : ℕ) :
    MeasurePreserving (euclideanCollar m) := by
  have h₁ : MeasurePreserving (WithLp.ofLp : E (m + 1) → (Fin (m + 1) → ℝ)) :=
    PiLp.volume_preserving_ofLp _
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  have h₂ : MeasurePreserving e := volume_preserving_piFinSuccAbove _ _
  have h₃ : MeasurePreserving (Prod.swap : ℝ × (Fin m → ℝ) → (Fin m → ℝ) × ℝ) :=
    Measure.measurePreserving_swap
  have h₄ : MeasurePreserving (Prod.map (WithLp.toLp 2 : (Fin m → ℝ) → E m) (id : ℝ → ℝ)) :=
    (PiLp.volume_preserving_toLp (Fin m)).prod (MeasurePreserving.id volume)
  have h := h₄.comp (h₃.comp (h₂.comp h₁))
  have he : (Prod.map (WithLp.toLp 2) id ∘ Prod.swap ∘ e ∘ WithLp.ofLp :
      E (m + 1) → E m × ℝ) = (euclideanCollar m).symm := by
    funext y
    apply Prod.ext
    · ext j
      change (e (WithLp.ofLp y)).2 j = y j.succ
      simp [e, Fin.tail]
    · rfl
  have h' : MeasurePreserving ((euclideanCollar m).symm : E (m + 1) → E m × ℝ) := by
    rw [← he]
    exact h
  exact h'.symm (euclideanCollar m).symm.toHomeomorph.toMeasurableEquiv

end EuclideanProduct

section Volume

open MeasureTheory Bundle
open LocalCalderon.Global.Cap

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

local notation "Jm" => 𝓡∂ (m + 1)
local notation "Km" => 𝓘(ℝ, E (m + 1))

/-- Read the frozen metric volume in any injective Euclidean parameterization.
The use of the standard orthonormal basis fixes the Haar normalization. -/
theorem integral_metricVolume_parametrization
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    {φ : E (m + 1) → M} {S : Set (E (m + 1))}
    (hS : MeasurableSet S) (hi : InjOn φ S)
    (hφ : ∀ y ∈ S, MDifferentiableAt Km Jm φ y) (F : M → G) :
    (∫ x in φ '' S, F x ∂μ) = ∫ y in S,
      Real.sqrt (Matrix.of (fun i j : Fin (m + 1) =>
        g.inner (φ y) (mfderiv Km Jm φ y (axis i))
          (mfderiv Km Jm φ y (axis j)))).det • F (φ y) := by
  let : RiemannianBundle (fun x : M => TangentSpace Jm x) := ⟨g.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle (E (m + 1)) (fun x : M => TangentSpace Jm x) :=
    g.isContinuousRiemannianBundle
  let b := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  have hb (i : Fin (m + 1)) : b.toBasis i = axis i := by
    simp [b, axis, EuclideanSpace.basisFun_apply]
  have h :=
    b.toBasis.setIntegral_riemannianVolume_image_of_injOn (I := Jm) rfl hS hi hφ F
  rw [hμ.eq_tauCetiVolume]
  change (∫ x in φ '' S, F x ∂TauCeti.riemannianVolume Jm M) = _
  rw [h, b.addHaar_eq_volume]
  apply setIntegral_congr_fun hS
  intro y hy
  have hj := g.riemannianJacobian_eq_sqrt_det_inner b.toBasis φ y
  simp only [hb] at hj
  exact congrArg (fun q : ℝ => q • F (φ y)) hj

/-- The Euclidean-coordinate inverse of a product boundary chart. -/
@[expose] def modelChartInverse (D : ProductBoundaryChart (m + 1) M) : E (m + 1) → M :=
  D.coord.symm ∘ splitL (m + 1)

/-- Open interior of the Euclidean-coordinate target. -/
@[expose] def modelChartInterior (D : ProductBoundaryChart (m + 1) M) : Set (E (m + 1)) :=
  splitL (m + 1) ⁻¹' D.ambient ∩ {y | 0 < y 0}

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
theorem isOpen_modelChartInterior (D : ProductBoundaryChart (m + 1) M) :
    IsOpen (modelChartInterior D) :=
  (D.open_ambient.preimage (splitL (m + 1)).continuous).inter
    (isOpen_lt continuous_const (by fun_prop))

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
theorem modelChartInterior_mem_target (D : ProductBoundaryChart (m + 1) M)
    {y : E (m + 1)} (hy : y ∈ modelChartInterior D) : splitL (m + 1) y ∈ D.coord.target := by
  rw [D.target_eq]
  exact ⟨hy.1, mem_univ _, le_of_lt (show 0 < y 0 from hy.2)⟩

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
theorem modelChartInverse_mdifferentiableAt (D : ProductBoundaryChart (m + 1) M)
    {y : E (m + 1)} (hy : y ∈ modelChartInterior D) :
    MDifferentiableAt Km Jm (modelChartInverse D) y := by
  have h : ContMDiffOn Km Jm ∞ (modelChartInverse D) (modelChartInterior D) :=
    D.smooth_inverse.comp ((splitL (m + 1)).contDiff.contMDiff.contMDiffOn)
      (fun _ hz => modelChartInterior_mem_target D hz)
  exact (h.contMDiffAt ((isOpen_modelChartInterior D).mem_nhds hy)).mdifferentiableAt (by simp)

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
theorem image_modelChartInterior (D : ProductBoundaryChart (m + 1) M) :
    modelChartInverse D '' modelChartInterior D = D.coord.source ∩ (Jm).interior M := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have ht := modelChartInterior_mem_target D hy
    refine ⟨D.coord.map_target ht, ?_⟩
    apply (D.interior_iff _ (D.coord.map_target ht)).2
    rw [D.coord.right_inv ht, splitL_apply_snd]
    exact hy.2
  · rintro ⟨hx, hi⟩
    refine ⟨(splitL (m + 1)).symm (D.coord x), ?_, ?_⟩
    · have ht : D.coord x ∈ D.ambient ∩ (univ ×ˢ Ici 0) := D.target_eq ▸ D.coord.map_source hx
      refine ⟨?_, ?_⟩
      · change (splitL (m + 1)) ((splitL (m + 1)).symm (D.coord x)) ∈ D.ambient
        simpa only [ContinuousLinearEquiv.apply_symm_apply] using ht.1
      · change 0 < (splitL (m + 1)).symm (D.coord x) 0
        rw [splitL_symm_zero']
        exact (D.interior_iff x hx).1 hi
    · simp only [modelChartInverse, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply,
        D.coord.left_inv hx]

/-- The frozen metric volume can be integrated in the interior of a product
boundary chart. The measured boundary itself has zero metric volume. -/
theorem integral_metricVolume_productChart [T2Space M] [CompactSpace M]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    (D : ProductBoundaryChart (m + 1) M) (F : M → G) :
    (∫ x in D.coord.source, F x ∂μ) = ∫ y in modelChartInterior D,
      Real.sqrt (Matrix.of (fun i j : Fin (m + 1) =>
        g.inner (modelChartInverse D y) (mfderiv Km Jm (modelChartInverse D) y (axis i))
          (mfderiv Km Jm (modelChartInverse D) y (axis j)))).det • F (modelChartInverse D y) := by
  have hμb := LocalCalderon.Global.G2.boundary_null hμ
  have hae : D.coord.source =ᵐ[μ] D.coord.source ∩ (Jm).interior M := by
    have hb : ∀ᵐ x ∂μ, x ∉ (Jm).boundary M := by
      apply ae_iff.mpr
      have he : {a : M | ¬ a ∉ (Jm).boundary M} = (Jm).boundary M := Set.ext fun _ => not_not
      rw [he]
      exact hμb
    filter_upwards [hb] with x hx
    exact ⟨fun h => ⟨h, ((Jm).isInteriorPoint_iff_not_isBoundaryPoint _).2 hx⟩, And.left⟩
  rw [setIntegral_congr_set hae, ← image_modelChartInterior D]
  apply integral_metricVolume_parametrization hμ (isOpen_modelChartInterior D).measurableSet
  · intro y hy z hz heq
    apply (splitL (m + 1)).injective
    exact D.coord.symm.injOn (modelChartInterior_mem_target D hy)
      (modelChartInterior_mem_target D hz) heq
  · exact fun _ hy => modelChartInverse_mdifferentiableAt D hy

variable (D : ProductBoundaryChart (m + 1) M)

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
/-- The inverse coordinate map has injective differential on its interior. -/
theorem modelChartInverse_mfderiv_injective {y : E (m + 1)} (hy : y ∈ modelChartInterior D) :
    Function.Injective (mfderiv Km Jm (modelChartInverse D) y) := by
  let P := modelChartInverse D
  let Q := (splitL (m + 1)).symm ∘ D.coord
  have hP := modelChartInverse_mdifferentiableAt D hy
  have hs : P y ∈ D.coord.source := D.coord.map_target (modelChartInterior_mem_target D hy)
  have hQs : ContMDiffOn Jm Km ∞ Q D.coord.source :=
    (splitL (m + 1)).symm.contDiff.contMDiff.comp_contMDiffOn D.smooth
  have hQ := (hQs.contMDiffAt (D.open_source.mem_nhds hs)).mdifferentiableAt (by simp)
  have hid : Q ∘ P =ᶠ[𝓝 y] id := mem_of_superset ((isOpen_modelChartInterior D).mem_nhds hy)
    (fun z hz => by
      change Q (P z) = z
      simp only [P, Q, modelChartInverse, Function.comp_apply,
        D.coord.right_inv (modelChartInterior_mem_target D hz),
        ContinuousLinearEquiv.symm_apply_apply])
  have hcomp := HasMFDerivAt.comp y hQ.hasMFDerivAt hP.hasMFDerivAt
  have he := (hasMFDerivAt_id (I := Km) y).congr_of_eventuallyEq hid
  have hEq := hcomp.mfderiv.symm.trans he.mfderiv
  intro v w hvw
  have hV := congrArg (fun L => L v) hEq
  have hW := congrArg (fun L => L w) hEq
  change mfderiv Jm Km Q (P y) (mfderiv Km Jm P y v) = v at hV
  change mfderiv Jm Km Q (P y) (mfderiv Km Jm P y w) = w at hW
  rw [hvw] at hV
  exact hV.symm.trans hW

/-- The coordinate Gram matrix for a pulled-back metric, using a derivative
defined on the closed side of a normal collar when appropriate. -/
@[expose] def metricGramOfDerivative (g : Metric (m + 1) M) {x : M}
    (L : E (m + 1) →L[ℝ] TangentSpace Jm x) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j => g.inner x (L (axis i)) (L (axis j))

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
theorem metricGramOfDerivative_posDef (g : Metric (m + 1) M) {x : M}
    (L : E (m + 1) →L[ℝ] TangentSpace Jm x) (hL : Function.Injective L) :
    (metricGramOfDerivative g L).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    simp only [conjTranspose_apply, star_trivial, metricGramOfDerivative, of_apply]
    exact g.symm _ _ _
  · intro v hv
    let V : E (m + 1) := WithLp.toLp 2 v
    have hV : V ≠ 0 := fun h => hv (congrArg WithLp.ofLp h)
    have hsum := C1.inner_expand g x L V V
    have hread : star v ⬝ᵥ (metricGramOfDerivative g L *ᵥ v) = g.inner x (L V) (L V) := by
      rw [hsum, show star v = v from star_trivial v]
      simp only [dotProduct, mulVec, metricGramOfDerivative, of_apply, Finset.mul_sum, V]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      let a := g.inner x (L (axis i)) (L (axis j))
      change v i * (a * v j) = a * v i * v j
      rw [← mul_assoc, mul_comm (v i) a]
    rw [hread]
    exact g.pos _ _ (fun h => hV (hL (h.trans L.map_zero.symm)))

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
/-- Inverse-metric contraction of covectors in the pulled-back frame. -/
theorem contraction_metricGramOfDerivative (g : Metric (m + 1) M) {x : M}
    (L : E (m + 1) →L[ℝ] TangentSpace Jm x) (hL : Function.Injective L)
    (α β : TangentSpace Jm x →L[ℝ] ℂ) :
    Bm (gram g x)⁻¹ (fun i => α (basisAt x i)) (fun i => β (basisAt x i)) =
      Bm (metricGramOfDerivative g L)⁻¹ (fun i => α (L (axis i))) (fun i => β (L (axis i))) := by
  let Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun i k => (toE (L (axis k))) i
  have hQ (k : Fin (m + 1)) : L (axis k) = ∑ i, Q i k • basisAt x i := eq_sum_basisAt x _
  have hG : Qᵀ * gram g x * Q = (1 : ℝ) • metricGramOfDerivative g L := by
    ext k l
    simp only [one_smul, metricGramOfDerivative, of_apply]
    rw [hQ k, hQ l, inner_sum_basisAt]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hform (γ : TangentSpace Jm x →L[ℝ] ℂ) :
      (fun k => γ (L (axis k))) = ((Q.map (Complex.ofReal : ℝ → ℂ))ᵀ *ᵥ
        (fun i => γ (basisAt x i))) := by
    ext k
    rw [hQ k, map_sum]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply, map_smul,
      Complex.real_smul]
  have hunit := (metricGramOfDerivative_posDef g L hL).det_pos.ne'.isUnit
  have hh := Bm_inv_transform (gram g x) (metricGramOfDerivative g L) Q 1 one_ne_zero hG hunit
    (fun i => α (basisAt x i)) (fun i => β (basisAt x i))
  rw [← hform, ← hform] at hh
  simpa only [Complex.ofReal_one, inv_one, one_mul] using hh

@[expose] def modelChartGram (g : Metric (m + 1) M) (D : ProductBoundaryChart (m + 1) M)
    (y : E (m + 1)) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  metricGramOfDerivative g (mfderiv Km Jm (modelChartInverse D) y)

@[expose] def modelChartMagnetic (D : ProductBoundaryChart (m + 1) M) (A : Form (m + 1) M)
    (y : E (m + 1)) (i : Fin (m + 1)) : ℂ :=
  A (modelChartInverse D y) (mfderiv Km Jm (modelChartInverse D) y (axis i))

/-- Coordinate expression for the unconjugated magnetic Green integrand. -/
@[expose] def modelChartGreenIntegrand (D : ProductBoundaryChart (m + 1) M)
    (g : Metric (m + 1) M) (A : Form (m + 1) M) (q : M → ℂ)
    (U V : E (m + 1) → ℂ) (y : E (m + 1)) : ℂ :=
  Bm (modelChartGram g D y)⁻¹
    (fun i => partialD i U y + Complex.I * modelChartMagnetic D A y i * U y)
    (fun i => partialD i V y - Complex.I * modelChartMagnetic D A y i * V y) +
    q (modelChartInverse D y) * U y * V y

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
theorem dform_modelChartInverse {u : M → ℂ} (hu : ContMDiff Jm 𝓘(ℝ, ℂ) ∞ u)
    {y : E (m + 1)} (hy : y ∈ modelChartInterior D) (i : Fin (m + 1)) :
    dform u (modelChartInverse D y) (mfderiv Km Jm (modelChartInverse D) y (axis i)) =
      partialD i (u ∘ modelChartInverse D) y := by
  have hd := mfderiv_comp y (hu.mdifferentiableAt (by simp))
    (modelChartInverse_mdifferentiableAt D hy)
  have he := congrArg (fun L => L (axis i : E (m + 1))) hd
  rw [mfderiv_eq_fderiv] at he
  exact he.symm

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
theorem gI_eq_modelChartGreenIntegrand (g : Metric (m + 1) M)
    (A : Form (m + 1) M) (q : M → ℂ) {u v : M → ℂ}
    (hu : ContMDiff Jm 𝓘(ℝ, ℂ) ∞ u) (hv : ContMDiff Jm 𝓘(ℝ, ℂ) ∞ v)
    {y : E (m + 1)} (hy : y ∈ modelChartInterior D) :
    gI g A q u (dform u) v (modelChartInverse D y) =
      modelChartGreenIntegrand D g A q (u ∘ modelChartInverse D) (v ∘ modelChartInverse D) y := by
  let x := modelChartInverse D y
  let L : E (m + 1) →L[ℝ] TangentSpace Jm x := mfderiv Km Jm (modelChartInverse D) y
  let α : TangentSpace Jm x →L[ℝ] ℂ := dform u x + (Complex.I * u x) • A x
  let β : TangentSpace Jm x →L[ℝ] ℂ := dform v x - (Complex.I * v x) • A x
  have hα (w : TangentSpace Jm x) : α w = dform u x w + Complex.I * A x w * u x := by
    change dform u x w + (Complex.I * u x) * A x w = _
    ring
  have hβ (w : TangentSpace Jm x) : β w = dform v x w - Complex.I * A x w * v x := by
    change dform v x w - (Complex.I * v x) * A x w = _
    ring
  have hl := contraction_metricGramOfDerivative g L (modelChartInverse_mfderiv_injective D hy) α β
  rw [Bm_inv_eq_sum] at hl
  simp only [hα, hβ] at hl
  change _ = Bm (metricGramOfDerivative g L)⁻¹ _ _ + q x * u x * v x
  have hU (i : Fin (m + 1)) : dform u x (L (axis i)) = partialD i (u ∘ modelChartInverse D) y :=
    dform_modelChartInverse D hu hy i
  have hV (i : Fin (m + 1)) : dform v x (L (axis i)) = partialD i (v ∘ modelChartInverse D) y :=
    dform_modelChartInverse D hv hy i
  simp only [hU, hV] at hl
  exact congrArg (fun z : ℂ => z + q x * u x * v x) hl

/-- Exact weak Green pairing in a boundary chart for smooth trial functions
supported in its source. -/
theorem greenPair_eq_integral_modelChart [T2Space M] [CompactSpace M]
    {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    (A : Form (m + 1) M) (q : M → ℂ) {u v : M → ℂ}
    (hu : ContMDiff Jm 𝓘(ℝ, ℂ) ∞ u) (hv : ContMDiff Jm 𝓘(ℝ, ℂ) ∞ v)
    (hs : tsupport u ⊆ D.coord.source) :
    greenPair g μ A q u (dform u) v = ∫ y in modelChartInterior D,
      Real.sqrt (modelChartGram g D y).det •
        modelChartGreenIntegrand D g A q (u ∘ modelChartInverse D) (v ∘ modelChartInverse D) y := by
  have hzero (x : M) (hx : x ∉ D.coord.source) : gI g A q u (dform u) v x = 0 := by
    have hn : x ∉ tsupport u := fun h => hx (hs h)
    have hval := image_eq_zero_of_notMem_tsupport hn
    have hd : dform (n := m + 1) u x = 0 := by
      change mfderiv Jm 𝓘(ℝ, ℂ) u x = 0
      have he := notMem_tsupport_iff_eventuallyEq.mp hn
      rw [he.mfderiv_eq (I := Jm) (I' := 𝓘(ℝ, ℂ)),
        show mfderiv Jm 𝓘(ℝ, ℂ) (0 : M → ℂ) x = 0 from mfderiv_const]
      exact ContinuousLinearMap.comp_zero _
    simp [gI, hval, hd]
  rw [greenPair_eq_integral, ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    integral_metricVolume_productChart hμ D]
  apply setIntegral_congr_fun (isOpen_modelChartInterior D).measurableSet
  intro y hy
  exact congrArg (fun z : ℂ => Real.sqrt (modelChartGram g D y).det • z)
    (gI_eq_modelChartGreenIntegrand D g A q hu hv hy)

end Volume

section BoundaryAdapter

open LocalCalderon.Global.Cap

variable {m : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) N] [IsManifold (𝓡∂ (m + 1)) ∞ N]

local notation "Jm" => 𝓡∂ (m + 1)
local notation "Km" => 𝓘(ℝ, E (m + 1))

@[expose] def modelChartTarget (D : ProductBoundaryChart (m + 1) M) : Set (E (m + 1)) :=
  splitL (m + 1) ⁻¹' D.coord.target

theorem modelChartTarget_eq (D : ProductBoundaryChart (m + 1) M) :
    modelChartTarget D = (splitL (m + 1) ⁻¹' D.ambient) ∩ halfSpace (m + 1) := by
  ext y
  simp [modelChartTarget, D.target_eq, halfSpace, splitL_apply_snd]

theorem modelChartTarget_uniqueMDiffWithinAt (D : ProductBoundaryChart (m + 1) M)
    {y : E (m + 1)} (hy : y ∈ modelChartTarget D) :
    UniqueMDiffWithinAt Km (modelChartTarget D) y := by
  rw [modelChartTarget_eq] at hy ⊢
  have ho := D.open_ambient.preimage (splitL (m + 1)).continuous
  obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.mp ho y hy.1
  have h := (C1.uniqueDiffOn_ball_half hr hy.2) y ⟨Metric.mem_ball_self hr, hy.2⟩
  exact h.uniqueMDiffWithinAt.mono (inter_subset_inter_left _ hrs)

theorem modelChartInverse_contMDiffOn (D : ProductBoundaryChart (m + 1) M) :
    ContMDiffOn Km Jm ∞ (modelChartInverse D) (modelChartTarget D) :=
  D.smooth_inverse.comp ((splitL (m + 1)).contDiff.contMDiff.contMDiffOn) (fun _ hz => hz)

theorem modelChartInverse_mfderivWithin_injective (D : ProductBoundaryChart (m + 1) M)
    {y : E (m + 1)} (hy : y ∈ modelChartTarget D) :
    Function.Injective (mfderivWithin Km Jm (modelChartInverse D) (modelChartTarget D) y) := by
  let P := modelChartInverse D
  let Q := (splitL (m + 1)).symm ∘ D.coord
  have hP := ((modelChartInverse_contMDiffOn D) y hy).mdifferentiableWithinAt (by simp)
  have hs : P y ∈ D.coord.source := D.coord.map_target hy
  have hQs : ContMDiffOn Jm Km ∞ Q D.coord.source :=
    (splitL (m + 1)).symm.contDiff.contMDiff.comp_contMDiffOn D.smooth
  have hQ := (hQs.contMDiffAt (D.open_source.mem_nhds hs)).mdifferentiableAt (by simp)
  have hcomp := HasMFDerivWithinAt.comp y
    (hQ.hasMFDerivAt.hasMFDerivWithinAt (s := D.coord.source)) hP.hasMFDerivWithinAt
    (fun z hz => D.coord.map_target hz)
  have hid (z : E (m + 1)) (hz : z ∈ modelChartTarget D) : Q (P z) = z := by
    simp only [P, Q, modelChartInverse, Function.comp_apply, D.coord.right_inv hz,
      ContinuousLinearEquiv.symm_apply_apply]
  have hId := (hasMFDerivAt_id (I := Km) y).hasMFDerivWithinAt (s := modelChartTarget D)
  have he := hId.congr_mono hid (hid y hy) Subset.rfl
  have hEq := (modelChartTarget_uniqueMDiffWithinAt D hy).eq hcomp he
  intro v w hvw
  have hV := congrArg (fun L => L v) hEq
  have hW := congrArg (fun L => L w) hEq
  change mfderiv Jm Km Q (P y)
    (mfderivWithin Km Jm P (modelChartTarget D) y v) = v at hV
  change mfderiv Jm Km Q (P y)
    (mfderivWithin Km Jm P (modelChartTarget D) y w) = w at hW
  rw [hvw] at hV
  exact hV.symm.trans hW

/-- The metric read at the face with the one-sided chart differential. -/
@[expose] def modelChartGramWithin (g : Metric (m + 1) M) (D : ProductBoundaryChart (m + 1) M)
    (y : E (m + 1)) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  metricGramOfDerivative g (mfderivWithin Km Jm (modelChartInverse D) (modelChartTarget D) y)

/-- The one-sided magnetic coefficients read in the Euclidean model. -/
@[expose] def modelChartMagneticWithin (D : ProductBoundaryChart (m + 1) M) (A : Form (m + 1) M)
    (y : E (m + 1)) (i : Fin (m + 1)) : ℂ :=
  A (modelChartInverse D y) (mfderivWithin Km Jm (modelChartInverse D) (modelChartTarget D) y (axis i))

/-- Locally, the metric and magnetic form in a product chart are smooth up
to the boundary. The reads use the same one-sided differential as the jet condition. -/
theorem exists_contDiffOn_modelChart_data
    (D : ProductBoundaryChart (m + 1) M) (g : Metric (m + 1) M)
    {A : Form (m + 1) M} (hA : SmoothForm A)
    {q : M → ℂ} (hq : ContMDiff Jm 𝓘(ℝ, ℂ) ∞ q)
    {y₀ : E (m + 1)} (hy₀ : y₀ ∈ modelChartTarget D) :
    ∃ O : Set (E (m + 1)), IsOpen O ∧ y₀ ∈ O ∧ O ⊆ splitL (m + 1) ⁻¹' D.ambient ∧
      O ∩ halfSpace (m + 1) ⊆ modelChartTarget D ∧
      (∀ i j, ContDiffOn ℝ ∞ (fun y => modelChartGramWithin g D y i j) (O ∩ halfSpace (m + 1))) ∧
      (∀ i, ContDiffOn ℝ ∞ (fun y => modelChartMagneticWithin D A y i) (O ∩ halfSpace (m + 1))) ∧
      ContDiffOn ℝ ∞ (q ∘ modelChartInverse D) (O ∩ halfSpace (m + 1)) := by
  let P := modelChartInverse D
  let x := P y₀
  let e := extChartAt Jm x
  let O₀ := (splitL (m + 1)) ⁻¹' D.ambient
  have hO₀ : IsOpen O₀ := D.open_ambient.preimage (splitL (m + 1)).continuous
  have hP := modelChartInverse_contMDiffOn D
  have hyS : P y₀ ∈ e.source := mem_extChartAt_source x
  have hpre := (hP.continuousOn y₀ hy₀).preimage_mem_nhdsWithin
    ((isOpen_extChartAt_source (I := Jm) x).mem_nhds hyS)
  obtain ⟨W, hW, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hpre
  obtain ⟨W₁, hW₁W, hW₁o, hyW₁⟩ := mem_nhds_iff.mp hW
  let O := W₁ ∩ O₀
  let S := O ∩ halfSpace (m + 1)
  have hO : IsOpen O := hW₁o.inter hO₀
  have hyO : y₀ ∈ O := ⟨hyW₁, (modelChartTarget_eq D ▸ hy₀).1⟩
  have hST : S ⊆ modelChartTarget D := by
    rw [modelChartTarget_eq]
    exact fun y hy => ⟨hy.1.2, hy.2⟩
  have hSrc : MapsTo P S e.source := fun y hy => hsub ⟨hW₁W hy.1.1, hST hy⟩
  let χ := e ∘ P
  have hχ : ContDiffOn ℝ ∞ χ S := by
    apply contMDiffOn_iff_contDiffOn.mp
    apply (contMDiffOn_extChartAt (I := Jm) (n := ∞) (x := x)).comp (hP.mono hST)
    intro z hz
    rw [← extChartAt_source (𝓡∂ (m + 1)) x]
    exact hSrc hz
  have hUD : UniqueDiffOn ℝ S := by
    intro y hy
    obtain ⟨r, hr, hsO⟩ := Metric.isOpen_iff.mp hO y hy.1
    exact ((C1.uniqueDiffOn_ball_half hr hy.2) y ⟨Metric.mem_ball_self hr, hy.2⟩).mono
      (inter_subset_inter_left _ hsO)
  have hDy : ContDiffOn ℝ ∞ (fderivWithin ℝ χ S) S := hχ.fderivWithin hUD (by simp)
  let c (i k : Fin (m + 1)) (y : E (m + 1)) := fderivWithin ℝ χ S y (axis i) k
  have hc (i k : Fin (m + 1)) : ContDiffOn ℝ ∞ (c i k) S :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp_contDiffOn (hDy.clm_apply contDiffOn_const)
  have hχT : MapsTo χ S e.target := fun y hy => e.map_source (hSrc hy)
  have hEqP (y : E (m + 1)) (hy : y ∈ S) : e.symm (χ y) = P y := e.left_inv (hSrc hy)
  have hRead (y : E (m + 1)) (hy : y ∈ S) (i : Fin (m + 1)) :
      (show E (m + 1) from mfderivWithin Km Jm P (modelChartTarget D) y (axis i)) =
        (show E (m + 1) from
          mfderivWithin Km Jm e.symm (range Jm) (χ y) (fderivWithin ℝ χ S y (axis i))) := by
    have hE0 := (contMDiffOn_extChartAt_symm (I := Jm) (n := ∞) x) (χ y) (hχT hy)
    have hE1 := hE0.mono_of_mem_nhdsWithin (extChartAt_target_mem_nhdsWithin' (hSrc hy))
    have hE := hE1.mdifferentiableWithinAt (by simp)
    have hdχ : MDifferentiableWithinAt Km Km χ S y :=
      mdifferentiableWithinAt_iff_differentiableWithinAt.mpr ((hχ y hy).differentiableWithinAt (by simp))
    have hm := mfderivWithin_comp y hE hdχ (fun z hz => (extChartAt_target_subset_range x) (hχT hz))
      (hUD y hy).uniqueMDiffWithinAt
    have hPm := mfderivWithin_subset hST (hUD y hy).uniqueMDiffWithinAt
      ((hP y (hST hy)).mdifferentiableWithinAt (by simp))
    have hcong := mfderivWithin_congr (I := Km) (I' := Jm) (s := S) (fun z hz => hEqP z hz) (hEqP y hy)
    have hread (w : E (m + 1)) :
        (mfderivWithin Km Jm P S y w : E (m + 1)) =
          (mfderivWithin Km Jm (e.symm ∘ χ) S y w : E (m + 1)) := by
      exact (congrArg (fun f => (f w : E (m + 1))) hcong).symm
    rw [← hPm, hread, hm, mfderivWithin_eq_fderivWithin]
    rfl
  refine ⟨O, hO, hyO, inter_subset_right, hST, fun i j => ?_, fun i => ?_,
    contMDiffOn_iff_contDiffOn.mp (hq.comp_contMDiffOn (hP.mono hST))⟩
  · have hsm : ContDiffOn ℝ ∞ (fun y => ∑ a, ∑ b, coeff g x (χ y) a b * c i a y * c j b y) S :=
      ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
        (((coeff_contDiffOn g x a b).comp hχ hχT).mul (hc i a)).mul (hc j b)
    refine hsm.congr (fun y hy => ?_)
    let D' : E (m + 1) →L[ℝ] TangentSpace Jm (e.symm (χ y)) :=
      mfderivWithin Km Jm e.symm (range Jm) (χ y)
    have hq := C1.inner_expand g (e.symm (χ y)) D'
      (fderivWithin ℝ χ S y (axis i)) (fderivWithin ℝ χ S y (axis j))
    let B (p : M) (v w : E (m + 1)) := g.inner p v w
    let L : E (m + 1) →L[ℝ] TangentSpace Jm (P y) :=
      mfderivWithin Km Jm P (modelChartTarget D) y
    calc
      _ = B (e.symm (χ y)) (L (axis i)) (L (axis j)) :=
        congrArg (fun p : M => B p (L (axis i)) (L (axis j))) (hEqP y hy).symm
      _ = B (e.symm (χ y)) (D' (fderivWithin ℝ χ S y (axis i)))
          (D' (fderivWithin ℝ χ S y (axis j))) :=
        congrArg₂ (B (e.symm (χ y))) (hRead y hy i) (hRead y hy j)
      _ = _ := hq
  · have hsm : ContDiffOn ℝ ∞ (fun y => ∑ a, c i a y •
        A (e.symm (χ y)) (frame x (χ y) a)) S :=
      ContDiffOn.sum fun a _ => (hc i a).smul ((hA x a).comp hχ hχT)
    refine hsm.congr (fun y hy => ?_)
    let D' : E (m + 1) →L[ℝ] TangentSpace Jm (e.symm (χ y)) :=
      mfderivWithin Km Jm e.symm (range Jm) (χ y)
    let w := fderivWithin ℝ χ S y (axis i)
    have hsum : A (e.symm (χ y)) (D' w) =
        ∑ a, c i a y • A (e.symm (χ y)) (frame x (χ y) a) := by
      conv_lhs => rw [eq_sum_axis w]
      simp only [map_sum, map_smul]
      rfl
    let B (p : M) (v : E (m + 1)) := A p v
    let L : E (m + 1) →L[ℝ] TangentSpace Jm (P y) :=
      mfderivWithin Km Jm P (modelChartTarget D) y
    calc
      _ = B (e.symm (χ y)) (L (axis i)) :=
        congrArg (fun p : M => B p (L (axis i))) (hEqP y hy).symm
      _ = A (e.symm (χ y)) (D' w) := congrArg (B (e.symm (χ y))) (hRead y hy i)
      _ = _ := hsum

/-- A simultaneous signed smooth extension of the chart metric, magnetic
form, and potential. Their one-sided reads agree throughout a common ball. -/
theorem exists_signed_modelChart_data
    (D : ProductBoundaryChart (m + 1) M) (g : Metric (m + 1) M)
    {A : Form (m + 1) M} (hA : SmoothForm A)
    {q : M → ℂ} (hq : ContMDiff Jm 𝓘(ℝ, ℂ) ∞ q)
    {y₀ : E (m + 1)} (hy₀ : y₀ ∈ modelChartTarget D) :
    ∃ (r : ℝ) (G : E (m + 1) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
      (B : E (m + 1) → Fin (m + 1) → ℂ) (Q : E (m + 1) → ℂ),
      0 < r ∧ Metric.ball y₀ r ⊆ splitL (m + 1) ⁻¹' D.ambient ∧
      (Metric.ball y₀ r ∩ halfSpace (m + 1)) ⊆ modelChartTarget D ∧
      (∀ i j, ContDiff ℝ ∞ (fun y => G y i j)) ∧ (∀ i, ContDiff ℝ ∞ (fun y => B y i)) ∧
      ContDiff ℝ ∞ Q ∧
      EqOn G (modelChartGramWithin g D) (Metric.ball y₀ r ∩ halfSpace (m + 1)) ∧
      EqOn B (modelChartMagneticWithin D A) (Metric.ball y₀ r ∩ halfSpace (m + 1)) ∧
      EqOn Q (q ∘ modelChartInverse D) (Metric.ball y₀ r ∩ halfSpace (m + 1)) := by
  obtain ⟨O, hO, hyO, hOA, hOT, hG, hB, hQ⟩ := exists_contDiffOn_modelChart_data D g hA hq hy₀
  let data (y : E (m + 1)) :
      (Fin (m + 1) → Fin (m + 1) → ℝ) × (Fin (m + 1) → ℂ) × ℂ :=
    (modelChartGramWithin g D y, modelChartMagneticWithin D A y, q (modelChartInverse D y))
  have hd : ContDiffOn ℝ ∞ data (O ∩ range Jm) := by
    rw [← C1.halfSpace_eq_range]
    exact (contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => hG i j).prodMk
      ((contDiffOn_pi.mpr hB).prodMk hQ)
  obtain ⟨F, r, hr, hrO, hF, he⟩ := exists_contDiff_extension_halfSpace hd (hO.mem_nhds hyO)
  rw [← C1.halfSpace_eq_range] at he
  exact ⟨r, fun y => (F y).1, fun y => (F y).2.1, fun y => (F y).2.2,
    hr, hrO.trans hOA, fun y hy => hOT ⟨hrO hy.1, hy.2⟩,
    fun i j => (contDiff_pi.mp ((contDiff_pi.mp hF.fst) i)) j,
    fun i => (contDiff_pi.mp hF.snd.fst) i, hF.snd.snd,
    fun y hy => congrArg Prod.fst (he hy), fun y hy => congrArg (fun p => p.2.1) (he hy),
    fun y hy => congrArg (fun p => p.2.2) (he hy)⟩

/-- A general smooth manifold test has a smooth signed coordinate read on
a neighborhood of any prescribed compact support of the trial wave. -/
theorem exists_signed_modelChart_test
    (D : ProductBoundaryChart (m + 1) M)
    {v : M → ℂ} (hv : ContMDiff Jm 𝓘(ℝ, ℂ) ∞ v)
    {K : Set (E (m + 1))} (hK : IsCompact K)
    (hKD : K ⊆ (splitL (m + 1)) ⁻¹' D.ambient) :
    ∃ (V : E (m + 1) → ℂ) (O : Set (E (m + 1))),
      ContDiff ℝ ∞ V ∧ IsOpen O ∧ K ⊆ O ∧ O ⊆ (splitL (m + 1)) ⁻¹' D.ambient ∧
      EqOn V (v ∘ modelChartInverse D) (O ∩ halfSpace (m + 1)) := by
  let S := (splitL (m + 1)) ⁻¹' D.ambient
  have hS : IsOpen S := D.open_ambient.preimage (splitL (m + 1)).continuous
  obtain ⟨χ, hχ, -, hχ1, -, hχs⟩ := hK.exists_contDiff_cutoff hS hKD
  have hχS : tsupport χ ⊆ S := hχs
  let v₀ := v ∘ modelChartInverse D
  have hvs : ContDiffOn ℝ ∞ v₀ (S ∩ range Jm) := by
    rw [← C1.halfSpace_eq_range, ← modelChartTarget_eq D]
    exact contMDiffOn_iff_contDiffOn.mp (hv.comp_contMDiffOn (modelChartInverse_contMDiffOn D))
  let V₀ (y : E (m + 1)) := (χ y : ℂ) * v₀ y
  have hV₀ : ContDiffOn ℝ ∞ V₀ (range Jm) := by
    intro y hy
    by_cases hys : y ∈ S
    · have hs : S ∩ range Jm ∈ 𝓝[range Jm] y := inter_range_mem_nhdsWithin hS hys
      exact (((Complex.ofRealCLM.contDiff.comp hχ).contDiffWithinAt).mul
        (hvs y ⟨hys, hy⟩)).mono_of_mem_nhdsWithin hs
    · have hn : y ∉ tsupport χ := fun h => hys (hχS h)
      have he : V₀ =ᶠ[𝓝 y] fun _ => (0 : ℂ) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with z hz
        simp [V₀, hz]
      exact contDiffWithinAt_const.congr_of_eventuallyEq (nhdsWithin_le_nhds he) he.self_of_nhds
  obtain ⟨V, hV, hVe⟩ := exists_contDiff_eqOn_range' hV₀
  let O := interior (χ ⁻¹' {1}) ∩ S
  refine ⟨V, O, hV, isOpen_interior.inter hS, fun y hy => ⟨hχ1 hy, hKD hy⟩,
    inter_subset_right, ?_⟩
  intro y hy
  have h1 : χ y = 1 := interior_subset hy.1.1
  rw [hVe ((C1.halfSpace_eq_range (n := m + 1)) ▸ hy.2)]
  simp [V₀, v₀, h1]

theorem BoundaryNormalChart.modelChartTarget_productChart
    {g : Metric (m + 1) M} {Γ : Set M} {x : M} (D : BoundaryNormalChart g Γ x) :
    modelChartTarget D.productChart = D.U ∩ halfSpace (m + 1) := by
  ext y
  change (splitL (m + 1)).symm (splitL (m + 1) y) ∈ D.U ∧
    (splitL (m + 1) y) ∈ univ ×ˢ Ici 0 ↔ _
  simp [halfSpace, splitL_apply_snd]

theorem BoundaryNormalChart.modelChartInverse_productChart
    {g : Metric (m + 1) M} {Γ : Set M} {x : M} (D : BoundaryNormalChart g Γ x) :
    modelChartInverse D.productChart = D.φ := by
  funext y
  change D.φ ((splitL (m + 1)).symm (splitL (m + 1) y)) = D.φ y
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem BoundaryNormalChart.modelChartGramWithin_productChart
    {g : Metric (m + 1) M} {Γ : Set M} {x : M} (D : BoundaryNormalChart g Γ x)
    (y : E (m + 1)) : modelChartGramWithin g D.productChart y =
      pullMetricWithin g D.φ (D.U ∩ halfSpace (m + 1)) y := by
  unfold modelChartGramWithin
  rw [D.modelChartInverse_productChart, D.modelChartTarget_productChart]
  rfl

theorem modelChartGram_eq_modelChartGramWithin
    (g : Metric (m + 1) M) (D : ProductBoundaryChart (m + 1) M)
    {y : E (m + 1)} (hy : y ∈ modelChartInterior D) :
    modelChartGram g D y = modelChartGramWithin g D y := by
  unfold modelChartGram modelChartGramWithin
  rw [(modelChartInverse_mdifferentiableAt D hy).hasMFDerivAt.hasMFDerivWithinAt.mfderivWithin
    (modelChartTarget_uniqueMDiffWithinAt D (modelChartInterior_mem_target D hy))]

theorem modelChartMagnetic_eq_modelChartMagneticWithin
    (D : ProductBoundaryChart (m + 1) M) (A : Form (m + 1) M)
    {y : E (m + 1)} (hy : y ∈ modelChartInterior D) :
    modelChartMagnetic D A y = modelChartMagneticWithin D A y := by
  unfold modelChartMagnetic modelChartMagneticWithin
  rw [(modelChartInverse_mdifferentiableAt D hy).hasMFDerivAt.hasMFDerivWithinAt.mfderivWithin
    (modelChartTarget_uniqueMDiffWithinAt D (modelChartInterior_mem_target D hy))]

/-- Euclidean read of a tangential coordinate change with normal height fixed. -/
def heightPreservingMap (e : PartialEquiv (Zt (m + 1)) (Zt (m + 1))) :
    E (m + 1) → E (m + 1) :=
  fun y => (splitL (m + 1)).symm (e ((splitL (m + 1) y).1), y 0)

theorem heightPreservingMap_deriv
    (e : PartialEquiv (Zt (m + 1)) (Zt (m + 1)))
    (he : ContDiffOn ℝ ∞ e e.source) (hE : IsOpen e.source)
    {y : E (m + 1)} (hy : (splitL (m + 1) y).1 ∈ e.source) :
    DifferentiableAt ℝ (heightPreservingMap e) y ∧
      fderiv ℝ (heightPreservingMap e) y (axis 0) = axis 0 ∧
      ∀ w : E (m + 1), fderiv ℝ (heightPreservingMap e) y w 0 = w 0 := by
  let a : E (m + 1) →L[ℝ] Zt (m + 1) :=
    (ContinuousLinearMap.fst ℝ _ ℝ).comp (splitL (m + 1)).toContinuousLinearMap
  let b : E (m + 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ _ ℝ).comp (splitL (m + 1)).toContinuousLinearMap
  have hd := (he.contDiffAt (hE.mem_nhds hy)).differentiableAt (by simp)
  have hda := hd.hasFDerivAt.comp y a.hasFDerivAt
  have hdb := b.hasFDerivAt (x := y)
  have h := (splitL (m + 1)).symm.toContinuousLinearMap.hasFDerivAt.comp y (hda.prodMk hdb)
  have heq (w : E (m + 1)) : fderiv ℝ (heightPreservingMap e) y w =
      (splitL (m + 1)).symm (fderiv ℝ e (a y) (a w), w 0) :=
    congrArg (fun L => L w) h.fderiv
  have haxis : splitL (m + 1) (axis 0) = (0, 1) := by
    apply (splitL (m + 1)).symm.injective
    rw [ContinuousLinearEquiv.symm_apply_apply, splitL_symm_apply]
    simp
  have ha0 : a (axis 0) = 0 := congrArg Prod.fst haxis
  refine ⟨h.differentiableAt, ?_, fun w => (congrArg (fun v : E (m + 1) => v 0) (heq w)).trans
    (splitL_symm_zero _ _)⟩
  rw [heq, ha0, map_zero]
  have h0 : (axis (0 : Fin (m + 1)) : E (m + 1)) 0 = 1 := by simp [axis]
  rw [h0, splitL_symm_apply]
  simp

private theorem normalInner_zero_of_height_zero {g : Metric (m + 1) M} {x : M}
    (K : E (m + 1) →L[ℝ] TangentSpace Jm x)
    (h : ∀ i : Fin (m + 1), i ≠ 0 → g.inner x (K (axis 0)) (K (axis i)) = 0)
    {w : E (m + 1)} (hw : w 0 = 0) : g.inner x (K (axis 0)) (K w) = 0 := by
  nth_rw 1 [eq_sum_axis w]
  simp only [map_sum, map_smul]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i = 0
  · subst i
    simp [hw]
  · simp [h i hi]

/-- Purely tangential reparameterization preserves the unit normal and its
orthogonality to the tangential coordinate directions. -/
theorem modelChartGramWithin_reparam_normal
    (D : ProductBoundaryChart (m + 1) M) (g : Metric (m + 1) M)
    (e : PartialEquiv (Zt (m + 1)) (Zt (m + 1)))
    (heo : IsOpen e.source) (heio : IsOpen e.target)
    (he : ContDiffOn ℝ ∞ e e.source) (hei : ContDiffOn ℝ ∞ e.symm e.target)
    {W : Set (Zt (m + 1) × ℝ)} (hW : IsOpen W)
    (hs : W ⊆ (e.prod (PartialEquiv.refl ℝ)).source)
    (hD : MapsTo (e.prod (PartialEquiv.refl ℝ)) W D.ambient)
    (hNorm : ∀ z ∈ modelChartTarget D, modelChartGramWithin g D z 0 0 = 1)
    (hOrth : ∀ z ∈ modelChartTarget D, ∀ i : Fin (m + 1), i ≠ 0 →
      modelChartGramWithin g D z 0 i = 0) :
    let P := e.prod (PartialEquiv.refl ℝ)
    let ho : IsOpen P.target := heio.prod isOpen_univ
    let hsmo : ContDiffOn ℝ ∞ P P.source :=
      (he.comp (s := P.source) contDiff_fst.contDiffOn (fun _ hp => hp.1)).prodMk contDiff_snd.contDiffOn
    let hsmoi : ContDiffOn ℝ ∞ P.symm P.target :=
      (hei.comp (s := P.target) contDiff_fst.contDiffOn (fun _ hp => hp.1)).prodMk contDiff_snd.contDiffOn
    let R := reparameterizeProductChart D P ho hsmo hsmoi (fun _ _ => rfl) hW hs hD
    ∀ y ∈ modelChartTarget R, modelChartGramWithin g R y 0 0 = 1 ∧
      ∀ i : Fin (m + 1), i ≠ 0 → modelChartGramWithin g R y 0 i = 0 := by
  dsimp only
  let P := e.prod (PartialEquiv.refl ℝ)
  let ho : IsOpen P.target := heio.prod isOpen_univ
  let hsmo : ContDiffOn ℝ ∞ P P.source :=
    (he.comp (s := P.source) contDiff_fst.contDiffOn (fun _ hp => hp.1)).prodMk contDiff_snd.contDiffOn
  let hsmoi : ContDiffOn ℝ ∞ P.symm P.target :=
    (hei.comp (s := P.target) contDiff_fst.contDiffOn (fun _ hp => hp.1)).prodMk contDiff_snd.contDiffOn
  let R := reparameterizeProductChart D P ho hsmo hsmoi (fun _ _ => rfl) hW hs hD
  intro y hy
  change y ∈ modelChartTarget R at hy
  change modelChartGramWithin g R y 0 0 = 1 ∧
    ∀ i : Fin (m + 1), i ≠ 0 → modelChartGramWithin g R y 0 i = 0
  let H := heightPreservingMap e
  have hmap : MapsTo H (modelChartTarget R) (modelChartTarget D) := by
    intro z hz
    change (splitL (m + 1) z) ∈ W ∩ (univ ×ˢ Ici 0) at hz
    change splitL (m + 1) (heightPreservingMap e z) ∈ D.coord.target
    rw [D.target_eq]
    simp only [heightPreservingMap, ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨hD hz.1, mem_univ _, hz.2.2⟩
  have ht : (splitL (m + 1) y).1 ∈ e.source :=
    (hs (show (splitL (m + 1) y) ∈ W from hy.1)).1
  obtain ⟨hdH, haxis, hheight⟩ := heightPreservingMap_deriv e he heo ht
  have hdQ := ((modelChartInverse_contMDiffOn D) (H y) (hmap hy)).mdifferentiableWithinAt (by simp)
  have hinv : modelChartInverse R = modelChartInverse D ∘ H := by
    funext z
    change D.coord.symm (P (splitL (m + 1) z)) =
      D.coord.symm (splitL (m + 1) ((splitL (m + 1)).symm (P (splitL (m + 1) z))))
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have hchain := mfderivWithin_comp y hdQ
    hdH.hasFDerivAt.hasMFDerivAt.mdifferentiableAt.mdifferentiableWithinAt hmap
    (modelChartTarget_uniqueMDiffWithinAt R hy)
  rw [← hinv] at hchain
  have hDread (w : E (m + 1)) : mfderivWithin Km Jm (modelChartInverse R) (modelChartTarget R) y w =
      mfderivWithin Km Jm (modelChartInverse D) (modelChartTarget D) (H y)
        (fderiv ℝ H y w) := by
    rw [hchain, mfderivWithin_eq_fderivWithin, hdH.fderivWithin
      ((modelChartTarget_uniqueMDiffWithinAt R hy).uniqueDiffWithinAt)]
    rfl
  let K : E (m + 1) →L[ℝ] TangentSpace Jm (modelChartInverse D (H y)) :=
    mfderivWithin Km Jm (modelChartInverse D) (modelChartTarget D) (H y)
  have hread (i j : Fin (m + 1)) :
      modelChartGramWithin g R y i j = g.inner (modelChartInverse D (H y))
        (K (fderiv ℝ H y (axis i))) (K (fderiv ℝ H y (axis j))) := by
    have hbase := congrFun hinv y
    let B (x : M) (v w : E (m + 1)) := g.inner x v w
    calc
      _ = B (modelChartInverse R y) (K (fderiv ℝ H y (axis i))) (K (fderiv ℝ H y (axis j))) :=
        congrArg₂ (B (modelChartInverse R y)) (hDread (axis i)) (hDread (axis j))
      _ = _ := congrArg (fun x : M => B x (K (fderiv ℝ H y (axis i)))
        (K (fderiv ℝ H y (axis j)))) hbase
  refine ⟨?_, fun i hi => ?_⟩
  · rw [hread, haxis]
    exact hNorm (H y) (hmap hy)
  · rw [hread, haxis]
    apply normalInner_zero_of_height_zero K (hOrth (H y) (hmap hy))
    rw [hheight]
    simp [axis, Ne.symm hi]

theorem modelChartGramWithin_mono
    (g : Metric (m + 1) M) (D D' : ProductBoundaryChart (m + 1) M)
    (hA : D.ambient ⊆ D'.ambient) (hF : modelChartInverse D = modelChartInverse D')
    {y : E (m + 1)} (hy : y ∈ modelChartTarget D) :
    modelChartGramWithin g D y = modelChartGramWithin g D' y := by
  have hsub : modelChartTarget D ⊆ modelChartTarget D' := by
    rw [modelChartTarget_eq, modelChartTarget_eq]
    exact inter_subset_inter_left _ (preimage_mono hA)
  have hQ := ((modelChartInverse_contMDiffOn D') y (hsub hy)).mdifferentiableWithinAt (by simp)
  unfold modelChartGramWithin
  rw [hF, mfderivWithin_subset hsub (modelChartTarget_uniqueMDiffWithinAt D hy) hQ]

/-- A pair of measured charts with common face coordinates and both metrics
in boundary normal form on the same target. -/
structure AlignedNormalCharts (g : Metric (m + 1) M) (g' : Metric (m + 1) N)
    (Γ : Set M) (ι : M → N) (x : M) where
  L : ProductBoundaryChart (m + 1) M
  R : ProductBoundaryChart (m + 1) N
  y : E (m + 1)
  ambient_eq : L.ambient = R.ambient
  y_target : y ∈ modelChartTarget L
  y_face : y 0 = 0
  y_point : modelChartInverse L y = x
  footprint : ∀ z : Zt (m + 1), (z, (0 : ℝ)) ∈ L.coord.target → L.coord.symm (z, 0) ∈ Γ
  face_eq : ∀ z : Zt (m + 1), (z, (0 : ℝ)) ∈ L.coord.target →
    R.coord.symm (z, 0) = ι (L.coord.symm (z, 0))
  normal_left : ∀ z ∈ modelChartTarget L, modelChartGramWithin g L z 0 0 = 1 ∧
    ∀ i : Fin (m + 1), i ≠ 0 → modelChartGramWithin g L z 0 i = 0
  normal_right : ∀ z ∈ modelChartTarget R, modelChartGramWithin g' R z 0 0 = 1 ∧
    ∀ i : Fin (m + 1), i ≠ 0 → modelChartGramWithin g' R z 0 i = 0

/-- The actual boundary identification admits simultaneous metric-normal
coordinates centered at any measured point. -/
theorem exists_alignedNormalCharts
    (g : Metric (m + 1) M) (g' : Metric (m + 1) N)
    {Γ : Set M} {Δ : Set N} {ι : M → N}
    (hΓ : Patch (m + 1) Γ) (hΔ : Patch (m + 1) Δ) (hι : PatchMap (m + 1) Γ Δ ι)
    {x : M} (hx : x ∈ Γ) : Nonempty (AlignedNormalCharts g g' Γ ι x) := by
  obtain ⟨B₁⟩ := exists_boundary_normal_chart (n := m + 1) (M := M) g Γ hΓ x hx
  obtain ⟨B₂⟩ := exists_boundary_normal_chart (n := m + 1) (M := N) g' Δ hΔ (ι x) (hι.1.mapsTo hx)
  let D₁ := B₁.productChart
  let D₂ := B₂.productChart
  let y := B₁.y₀
  let z := (splitL (m + 1) y).1
  have hy : y ∈ modelChartTarget D₁ :=
    B₁.modelChartTarget_productChart.symm ▸ ⟨B₁.y₀_mem, B₁.y₀_face.ge⟩
  have hz : (z, (0 : ℝ)) ∈ D₁.coord.target := by
    have he : (z, (0 : ℝ)) = splitL (m + 1) y := Prod.ext rfl B₁.y₀_face.symm
    exact he ▸ hy
  have hyx : modelChartInverse D₁ y = x :=
    (congrFun B₁.modelChartInverse_productChart y).trans B₁.φ_y₀
  have hzx : D₁.coord.symm (z, 0) = x := by
    have he : (z, (0 : ℝ)) = splitL (m + 1) y := Prod.ext rfl B₁.y₀_face.symm
    exact he ▸ hyx
  have hy₂ : B₂.y₀ ∈ modelChartTarget D₂ :=
    B₂.modelChartTarget_productChart.symm ▸ ⟨B₂.y₀_mem, B₂.y₀_face.ge⟩
  have h₂x : ι x ∈ D₂.coord.source := B₂.φ_y₀ ▸ B₂.modelChartInverse_productChart ▸
    D₂.coord.map_target (show splitL (m + 1) B₂.y₀ ∈ D₂.coord.target from hy₂)
  obtain ⟨L, R, e, hcenter, hamb, hL, hR, hLD, heo, heio, he, hei, hemap, hmatch⟩ :=
    exists_aligned_productCharts D₁ D₂ hΓ hΔ hι (fun _ hz => B₁.productChart_face_mem_patch hz)
      (fun _ hz => B₂.productChart_face_mem_patch hz) hz (hzx.symm ▸ h₂x)
  have hLY : y ∈ modelChartTarget L := by
    have heq : (z, (0 : ℝ)) = splitL (m + 1) y := Prod.ext rfl B₁.y₀_face.symm
    change splitL (m + 1) y ∈ L.coord.target
    exact heq ▸ hcenter
  have hLI : modelChartInverse L = modelChartInverse D₁ := by
    simp only [modelChartInverse, hL]
  have hFoot (u : Zt (m + 1)) (hu : (u, (0 : ℝ)) ∈ L.coord.target) : L.coord.symm (u, 0) ∈ Γ := by
    rw [hL]
    apply B₁.productChart_face_mem_patch
    have ha : (u, (0 : ℝ)) ∈ L.ambient ∩ (univ ×ˢ Ici 0) := L.target_eq ▸ hu
    rw [D₁.target_eq]
    exact ⟨hLD ha.1, ha.2⟩
  have hnorm (w : E (m + 1)) (hw : w ∈ modelChartTarget D₂) :
      modelChartGramWithin g' D₂ w 0 0 = 1 ∧
      ∀ i : Fin (m + 1), i ≠ 0 → modelChartGramWithin g' D₂ w 0 i = 0 := by
    rw [B₂.modelChartGramWithin_productChart w]
    have hw' := B₂.modelChartTarget_productChart ▸ hw
    exact ⟨B₂.normal_norm _ hw', B₂.normal_orth _ hw'⟩
  let P := e.prod (PartialEquiv.refl ℝ)
  let ho : IsOpen P.target := heio.prod isOpen_univ
  let hsmo : ContDiffOn ℝ ∞ P P.source :=
    (he.comp (s := P.source) contDiff_fst.contDiffOn (fun _ hp => hp.1)).prodMk contDiff_snd.contDiffOn
  let hsmoi : ContDiffOn ℝ ∞ P.symm P.target :=
    (hei.comp (s := P.target) contDiff_fst.contDiffOn (fun _ hp => hp.1)).prodMk contDiff_snd.contDiffOn
  let R' := reparameterizeProductChart D₂ P ho hsmo hsmoi (fun _ _ => rfl) L.open_ambient
    (fun p hp => ⟨(hemap p hp).1, mem_univ _⟩) (fun p hp => (hemap p hp).2)
  have hRI : modelChartInverse R = modelChartInverse R' := by
    simp only [modelChartInverse, hR]
    rfl
  refine ⟨⟨L, R, y, hamb, hLY, B₁.y₀_face, (congrFun hLI y).trans hyx, hFoot, hmatch,
    ?_, ?_⟩⟩
  · intro w hw
    rw [modelChartGramWithin_mono g L D₁ hLD hLI hw, B₁.modelChartGramWithin_productChart w]
    have hw' : w ∈ (splitL (m + 1) ⁻¹' D₁.ambient) ∩ halfSpace (m + 1) := by
      have : w ∈ splitL (m + 1) ⁻¹' L.ambient ∩ halfSpace (m + 1) := modelChartTarget_eq L ▸ hw
      exact ⟨hLD this.1, this.2⟩
    have hw'' : w ∈ B₁.U ∩ halfSpace (m + 1) :=
      B₁.modelChartTarget_productChart ▸ (modelChartTarget_eq D₁).symm ▸ hw'
    exact ⟨B₁.normal_norm _ hw'', B₁.normal_orth _ hw''⟩
  · intro w hw
    have hRA : R.ambient = R'.ambient := hamb.symm
    rw [modelChartGramWithin_mono g' R R' hRA.le hRI hw]
    have hw' : w ∈ modelChartTarget R' := by
      rw [modelChartTarget_eq R, hRA, ← modelChartTarget_eq R'] at hw
      exact hw
    exact modelChartGramWithin_reparam_normal D₂ g' e heo heio he hei L.open_ambient
      (fun p hp => ⟨(hemap p hp).1, mem_univ _⟩) (fun p hp => (hemap p hp).2)
      (fun z hz => (hnorm z hz).1) (fun z hz => (hnorm z hz).2) w hw'

private theorem faceCurve_mfderiv (D : ProductBoundaryChart (m + 1) M)
    {y : E (m + 1)} (hy : y ∈ modelChartTarget D) (hy₀ : y 0 = 0)
    (i : Fin m) :
    let γ (t : ℝ) := y + t • axis i.succ
    let c := modelChartInverse D ∘ γ
    MDifferentiableAt 𝓘(ℝ, ℝ) Jm c 0 ∧
      (show E (m + 1) from mfderiv 𝓘(ℝ, ℝ) Jm c 0 1) =
        (show E (m + 1) from
          mfderivWithin Km Jm (modelChartInverse D) (modelChartTarget D) y (axis i.succ)) := by
  let γ (t : ℝ) := y + t • axis i.succ
  have hγ0 : γ 0 = y := by simp [γ]
  have hγc : Continuous γ := by dsimp [γ]; fun_prop
  have hnormal (t : ℝ) : γ t 0 = 0 := by
    simp [γ, axis, Ne.symm (Fin.succ_ne_zero i), hy₀]
  have hne : γ ⁻¹' modelChartTarget D ∈ 𝓝 (0 : ℝ) := by
    have hyA : y ∈ splitL (m + 1) ⁻¹' D.ambient := (modelChartTarget_eq D ▸ hy).1
    have ho := D.open_ambient.preimage (splitL (m + 1)).continuous
    have hh := (ho.preimage hγc).mem_nhds (show γ 0 ∈ splitL (m + 1) ⁻¹' D.ambient by rwa [hγ0])
    exact mem_of_superset hh (fun t ht => (modelChartTarget_eq D).symm ▸
      ⟨ht, show 0 ≤ γ t 0 from (hnormal t).ge⟩)
  have hdγ : HasDerivAt γ (axis i.succ) 0 := by
    simpa only [γ, one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const (axis i.succ)).const_add y
  have hD := ((modelChartInverse_contMDiffOn D) (γ 0) (hγ0 ▸ hy)).mdifferentiableWithinAt (by simp)
  have hchain := (HasMFDerivWithinAt.comp (0 : ℝ) hD.hasMFDerivWithinAt
    hdγ.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt Subset.rfl).hasMFDerivAt hne
  refine ⟨hchain.mdifferentiableAt, ?_⟩
  have he := congrArg (fun L => (L (1 : ℝ) : E (m + 1))) hchain.mfderiv
  change (mfderiv 𝓘(ℝ, ℝ) Jm (modelChartInverse D ∘ γ) 0 1 : E (m + 1)) =
    (mfderivWithin Km Jm (modelChartInverse D) (modelChartTarget D) (γ 0)
      (ContinuousLinearMap.toSpanSingleton ℝ (axis i.succ) 1) : E (m + 1)) at he
  have hx : ContinuousLinearMap.toSpanSingleton ℝ (axis i.succ) 1 = axis i.succ := by simp
  rw [hx, hγ0] at he
  exact he

/-- Aligned equality of one tangential diagonal entry supplies the nonzero
vector needed by the conformal-scale recovery on the observed face. -/
theorem exists_tangent_metric_eq_of_aligned_diagonal
    (L : ProductBoundaryChart (m + 1) M) (R : ProductBoundaryChart (m + 1) N)
    (F : M ≃ₘ⟮Jm, Jm⟯ N) (g : Metric (m + 1) M) (g' : Metric (m + 1) N)
    (hA : L.ambient = R.ambient)
    (hface : ∀ z ∈ modelChartTarget L, z 0 = 0 →
      F (modelChartInverse L z) = modelChartInverse R z)
    {y : E (m + 1)} (hy : y ∈ modelChartTarget L) (hy₀ : y 0 = 0)
    (i : Fin m) (hmetric : modelChartGramWithin g L y i.succ i.succ =
      modelChartGramWithin g' R y i.succ i.succ) :
    ∃ v : TangentSpace Jm (modelChartInverse L y), v ≠ 0 ∧
      g'.inner (F (modelChartInverse L y))
        (mfderiv Jm Jm F (modelChartInverse L y) v)
        (mfderiv Jm Jm F (modelChartInverse L y) v) =
        g.inner (modelChartInverse L y) v v := by
  let P := modelChartInverse L
  let Q := modelChartInverse R
  let γ (t : ℝ) := y + t • axis i.succ
  let v : TangentSpace Jm (P y) := mfderivWithin Km Jm P (modelChartTarget L) y (axis i.succ)
  let v' : TangentSpace Jm (Q y) := mfderivWithin Km Jm Q (modelChartTarget R) y (axis i.succ)
  have hyR : y ∈ modelChartTarget R := by
    rw [modelChartTarget_eq] at hy ⊢
    rwa [← hA]
  obtain ⟨hdL, heL⟩ := faceCurve_mfderiv L hy hy₀ i
  obtain ⟨hdR, heR⟩ := faceCurve_mfderiv R hyR hy₀ i
  change MDifferentiableAt 𝓘(ℝ, ℝ) Jm (P ∘ γ) 0 at hdL
  change MDifferentiableAt 𝓘(ℝ, ℝ) Jm (Q ∘ γ) 0 at hdR
  have hv : v ≠ 0 := by
    intro h
    let D := mfderivWithin Km Jm P (modelChartTarget L) y
    have he : D (axis i.succ) = D 0 := h.trans D.map_zero.symm
    have hz := modelChartInverse_mfderivWithin_injective L hy he
    have haxis := congrArg (fun w : E (m + 1) => w i.succ) hz
    change (axis i.succ : E (m + 1)) i.succ = (0 : ℝ) at haxis
    simp [axis] at haxis
  have hγ0 : γ 0 = y := by simp [γ]
  have hγc : Continuous γ := by dsimp [γ]; fun_prop
  have hnormal (t : ℝ) : γ t 0 = 0 := by
    simp [γ, axis, Ne.symm (Fin.succ_ne_zero i), hy₀]
  have hfaceCurve : Q ∘ γ =ᶠ[𝓝 (0 : ℝ)] (F : M → N) ∘ (P ∘ γ) := by
    have hyA : y ∈ splitL (m + 1) ⁻¹' L.ambient := (modelChartTarget_eq L ▸ hy).1
    have ho := L.open_ambient.preimage (splitL (m + 1)).continuous
    have hh := (ho.preimage hγc).mem_nhds (show γ 0 ∈ splitL (m + 1) ⁻¹' L.ambient by rwa [hγ0])
    filter_upwards [hh] with t ht
    have hz : γ t ∈ modelChartTarget L := (modelChartTarget_eq L).symm ▸
      ⟨ht, show 0 ≤ γ t 0 from (hnormal t).ge⟩
    exact (hface (γ t) hz (hnormal t)).symm
  have hdF := ((F.mdifferentiable (by simp)) ((P ∘ γ) 0)).hasMFDerivAt
  have hchain := HasMFDerivAt.comp (0 : ℝ) hdF hdL.hasMFDerivAt
  have hEq := (hchain.congr_of_eventuallyEq hfaceCurve).mfderiv
  have hvF := congrArg (fun D => (D (1 : ℝ) : E (m + 1))) hEq
  change (show E (m + 1) from mfderiv 𝓘(ℝ, ℝ) Jm (Q ∘ γ) 0 1) =
    (show E (m + 1) from mfderiv Jm Jm F (P (γ 0))
      (mfderiv 𝓘(ℝ, ℝ) Jm (P ∘ γ) 0 1)) at hvF
  change (mfderiv 𝓘(ℝ, ℝ) Jm (P ∘ γ) 0 1 : E (m + 1)) = v at heL
  change (mfderiv 𝓘(ℝ, ℝ) Jm (Q ∘ γ) 0 1 : E (m + 1)) = v' at heR
  rw [hγ0, heR] at hvF
  have hvF' : (show E (m + 1) from mfderiv Jm Jm F (P y) v) = v' := by
    exact (congrArg (fun w : E (m + 1) => (mfderiv Jm Jm F (P y) w : E (m + 1))) heL).symm.trans hvF.symm
  have hg' := congrArg (fun (z : N) =>
    (fun w : E (m + 1) => g'.inner z w w)) (hface y hy hy₀)
  refine ⟨v, hv, ?_⟩
  calc
    _ = g'.inner (F (P y)) (show E (m + 1) from v') (show E (m + 1) from v') :=
      congrArg (fun w : E (m + 1) => g'.inner (F (P y)) w w) hvF'
    _ = g'.inner (Q y) v' v' := congrFun hg' v'
    _ = g.inner (P y) v v := hmetric.symm

/-- Boundary identification by a diffeomorphism can be substituted directly
for the measured patch map in the tangential-scale argument. -/
theorem exists_tangent_metric_eq_of_aligned_face
    (L : ProductBoundaryChart (m + 1) M) (R : ProductBoundaryChart (m + 1) N)
    (F : M ≃ₘ⟮Jm, Jm⟯ N) (g : Metric (m + 1) M) (g' : Metric (m + 1) N)
    {Γ : Set M} {ι : M → N} (hF : EqOn F ι Γ)
    (hA : L.ambient = R.ambient)
    (hΓ : ∀ z : Zt (m + 1), (z, (0 : ℝ)) ∈ L.coord.target → L.coord.symm (z, 0) ∈ Γ)
    (hmatch : ∀ z : Zt (m + 1), (z, (0 : ℝ)) ∈ L.coord.target →
      R.coord.symm (z, 0) = ι (L.coord.symm (z, 0)))
    {y : E (m + 1)} (hy : y ∈ modelChartTarget L) (hy₀ : y 0 = 0)
    {x : M} (hx : modelChartInverse L y = x)
    (i : Fin m) (hmetric : modelChartGramWithin g L y i.succ i.succ =
      modelChartGramWithin g' R y i.succ i.succ) :
    ∃ v : TangentSpace Jm x, v ≠ 0 ∧
      g'.inner (F x) (mfderiv Jm Jm F x v) (mfderiv Jm Jm F x v) = g.inner x v v := by
  have hface (z : E (m + 1)) (hz : z ∈ modelChartTarget L) (hz₀ : z 0 = 0) :
      F (modelChartInverse L z) = modelChartInverse R z := by
    let p := splitL (m + 1) z
    have hp : p ∈ L.coord.target := hz
    have hpeq : p = (p.1, 0) := Prod.ext rfl hz₀
    change F (L.coord.symm p) = R.coord.symm p
    rw [hpeq, hF (hΓ _ (hpeq ▸ hp)), hmatch _ (hpeq ▸ hp)]
  rw [← hx]
  exact exists_tangent_metric_eq_of_aligned_diagonal L R F g g' hA hface hy hy₀ i hmetric

end BoundaryAdapter

end LocalCalderon.GlobalN1
