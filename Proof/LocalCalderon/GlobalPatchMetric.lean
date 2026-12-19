module

public import Proof.LocalCalderon.GlobalDefs
public import Proof.LocalCalderon.Volume
public import Proof.LocalCalderon.Frames
public import Proof.LocalCalderon.TransportChart
import Mathlib

/-! # G1, G1' (and G12): patch read-out of metric, forms and coefficients -/

@[expose] public section
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LocalCalderon.Global
open Bundle Set MeasureTheory Filter TopologicalSpace Matrix
open scoped ContDiff Manifold Topology ENNReal

section G1

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

local notation "J" => 𝓡∂ n
local notation "Ie" => 𝓘(ℝ, E n)

/-- The tangent vector `mfderiv φ y (axis i)` depends smoothly on `y`. -/
theorem GP.contMDiffOn_tangent_axis (c : CoordPatch n M) (i : Fin n) :
    ContMDiffOn Ie (ModelWithCorners.tangent J) ∞
      (fun y : E n => (⟨c.φ y, mfderiv Ie J c.φ y (axis i)⟩ : TangentBundle J M)) c.U := by
  have hσ : ContMDiff Ie (ModelWithCorners.tangent Ie) ∞
      (fun x : E n => (⟨x, axis i⟩ : TangentBundle Ie (E n))) := by
    let d := tangentBundleModelSpaceDiffeomorph Ie ⊤
    have hpair : ContMDiff Ie (ModelWithCorners.prod Ie Ie) ∞
        (fun x : E n => (x, axis i)) := contMDiff_id.prodMk contMDiff_const
    rw [chartedSpaceSelf_prod] at hpair
    exact d.symm.contMDiff.comp hpair
  have hD := c.smooth.contMDiffOn_tangentMapWithin (m := ∞)
    (by simp) c.U.isOpen.uniqueMDiffOn
  refine (hD.comp hσ.contMDiffOn (fun x hx => hx)).congr ?_
  intro x hx
  change _ = (⟨c.φ x, mfderivWithin Ie J c.φ (c.U : Set (E n)) x (axis i)⟩ : TangentBundle J M)
  rw [mfderivWithin_of_isOpen c.U.isOpen hx]

theorem GP.pullMetric_contDiffOn (g : Metric n M) (c : CoordPatch n M) (i k : Fin n) :
    ContDiffOn ℝ ∞ (fun y => pullMetric g c.φ y i k) (c.U : Set (E n)) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace J x) := ⟨g.toRiemannianMetric⟩
  rw [← contMDiffOn_iff_contDiffOn]
  exact (GP.contMDiffOn_tangent_axis c i).inner_bundle (GP.contMDiffOn_tangent_axis c k)

theorem GP.mfderiv_injective (c : CoordPatch n M) {y : E n} (hy : y ∈ (c.U : Set (E n))) :
    Function.Injective (mfderiv Ie J c.φ y) := by
  have hψ : MDifferentiableAt J Ie c.ψ (c.φ y) :=
    ((c.inv_smooth (c.φ y) ⟨y, hy, rfl⟩).contMDiffAt
      (c.isOpen_image.mem_nhds ⟨y, hy, rfl⟩)).mdifferentiableAt (by simp)
  have hφ : MDifferentiableAt Ie J c.φ y :=
    ((c.smooth y hy).contMDiffAt (c.U.isOpen.mem_nhds hy)).mdifferentiableAt (by simp)
  have hcomp : mfderiv Ie Ie (c.ψ ∘ c.φ) y = ContinuousLinearMap.id ℝ _ := by
    have : (c.ψ ∘ c.φ) =ᶠ[𝓝 y] id := by
      filter_upwards [c.U.isOpen.mem_nhds hy] with z hz using c.left_inv z hz
    rw [this.mfderiv_eq]; exact mfderiv_id
  rw [mfderiv_comp y hψ hφ] at hcomp
  intro v w hvw
  have h1 := DFunLike.congr_fun hcomp v
  have h2 := DFunLike.congr_fun hcomp w
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
  exact h1.symm.trans ((congrArg (mfderiv J Ie c.ψ (c.φ y)) hvw).trans h2)

/-- Chain rule: `dφ(axis i)` in the frame of a preferred chart at `φ y`. -/
theorem GP.mfderiv_axis_eq (c : CoordPatch n M) (p : M) {y : E n} (hy : y ∈ (c.U : Set (E n)))
    (hs : c.φ y ∈ (extChartAt J p).source) (i : Fin n) :
    (mfderiv Ie J c.φ y (axis i) : E n) =
      ∑ k, (fderiv ℝ (extChartAt J p ∘ c.φ) y (axis i) k) •
        (frame p (extChartAt J p (c.φ y)) k : E n) := by
  set e := extChartAt J p with he
  have hWo : IsOpen ((c.U : Set (E n)) ∩ c.φ ⁻¹' e.source) :=
    (c.smooth.continuousOn).isOpen_inter_preimage c.U.isOpen (isOpen_extChartAt_source (I := J) p)
  have hyW : y ∈ (c.U : Set (E n)) ∩ c.φ ⁻¹' e.source := ⟨hy, hs⟩
  have hχ : ContMDiffOn Ie Ie ∞ (e ∘ c.φ) ((c.U : Set (E n)) ∩ c.φ ⁻¹' e.source) := by
    refine (contMDiffOn_extChartAt (I := J) (n := ∞) (x := p)).comp
      (c.smooth.mono inter_subset_left) (fun z hz => by
        show c.φ z ∈ (chartAt (EuclideanHalfSpace n) p).source
        rw [← extChartAt_source (𝓡∂ n) p]; exact hz.2)
  have hχ' : ContDiffOn ℝ ∞ (e ∘ c.φ) ((c.U : Set (E n)) ∩ c.φ ⁻¹' e.source) :=
    contMDiffOn_iff_contDiffOn.1 hχ
  have hχd : DifferentiableAt ℝ (e ∘ c.φ) y :=
    (hχ'.differentiableOn (by simp) y hyW).differentiableAt (hWo.mem_nhds hyW)
  have hf : HasMFDerivWithinAt Ie Ie (e ∘ c.φ) ((c.U : Set (E n)) ∩ c.φ ⁻¹' e.source) y
      (fderiv ℝ (e ∘ c.φ) y) := hχd.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
  have hz : e (c.φ y) ∈ e.target := e.map_source hs
  have hA := (mdifferentiableWithinAt_chart_symm p hz).hasMFDerivWithinAt
  have hmaps : Set.MapsTo (e ∘ c.φ) ((c.U : Set (E n)) ∩ c.φ ⁻¹' e.source) (range J) := fun z hz' =>
    extChartAt_target_subset_range (I := J) p (e.map_source hz'.2)
  have hL := HasMFDerivWithinAt.comp y hA hf (show _ ⊆ (e ∘ c.φ) ⁻¹' (range J) from hmaps)
  have hL' := hL.congr_of_eventuallyEq (f₁ := c.φ)
    (eventuallyEq_of_mem self_mem_nhdsWithin (fun z hz' => (e.left_inv hz'.2).symm))
    (e.left_inv hs).symm
  have hφ : HasMFDerivAt Ie J c.φ y _ := hL'.hasMFDerivAt (hWo.mem_nhds hyW)
  refine (congrArg (fun L => ((L (axis i) : TangentSpace J (c.φ y)) : E n)) hφ.mfderiv).trans ?_
  change (mfderivWithin Ie J e.symm (range J) (e (c.φ y)) (fderiv ℝ (e ∘ c.φ) y (axis i)) : E n) = _
  generalize fderiv ℝ (e ∘ c.φ) y (axis i) = v
  let C' : E n →L[ℝ] E n := mfderivWithin Ie J e.symm (range J) (e (c.φ y))
  have hv : C' v = ∑ k, v k • C' (axis k) := by
    conv_lhs => rw [eq_sum_axis v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul]
  exact hv

/-- The part of the patch mapped into the source of the preferred chart at `p`. -/
def GP.W (c : CoordPatch n M) (p : M) : Set (E n) :=
  (c.U : Set (E n)) ∩ c.φ ⁻¹' (extChartAt J p).source

theorem GP.isOpen_W (c : CoordPatch n M) (p : M) : IsOpen (GP.W c p) :=
  (c.smooth.continuousOn).isOpen_inter_preimage c.U.isOpen (isOpen_extChartAt_source (I := J) p)

theorem GP.contDiffOn_chi (c : CoordPatch n M) (p : M) :
    ContDiffOn ℝ ∞ (extChartAt J p ∘ c.φ) (GP.W c p) := by
  have hχ : ContMDiffOn Ie Ie ∞ (extChartAt J p ∘ c.φ) (GP.W c p) := by
    refine (contMDiffOn_extChartAt (I := J) (n := ∞) (x := p)).comp
      (c.smooth.mono inter_subset_left) (fun z hz => by
        show c.φ z ∈ (chartAt (EuclideanHalfSpace n) p).source
        rw [← extChartAt_source (𝓡∂ n) p]; exact hz.2)
  exact contMDiffOn_iff_contDiffOn.1 hχ

theorem GP.pullForm_contDiffOn (c : CoordPatch n M) {A : Form n M} (hA : SmoothForm A) (i : Fin n) :
    ContDiffOn ℝ ∞ (fun y => pullForm A c.φ y i) (c.U : Set (E n)) := by
  intro y0 hy0
  apply ContDiffAt.contDiffWithinAt
  set p := c.φ y0 with hp
  set e := extChartAt J p with he
  have hs : c.φ y0 ∈ e.source := mem_extChartAt_source (I := J) p
  have hyW : y0 ∈ GP.W c p := ⟨hy0, hs⟩
  have hχ := GP.contDiffOn_chi c p
  have hD : ∀ k, ContDiffOn ℝ ∞ (fun y => (fderiv ℝ (e ∘ c.φ) y (axis i)) k) (GP.W c p) := by
    intro k
    have h1 : ContDiffOn ℝ ∞ (fun y => fderiv ℝ (e ∘ c.φ) y) (GP.W c p) :=
      hχ.fderiv_of_isOpen (GP.isOpen_W c p) (by simp)
    have h2 : ContDiffOn ℝ ∞ (fun y => fderiv ℝ (e ∘ c.φ) y (axis i)) (GP.W c p) :=
      h1.clm_apply contDiffOn_const
    exact (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp_contDiffOn h2
  have hmaps : Set.MapsTo (e ∘ c.φ) (GP.W c p) e.target := fun z hz => e.map_source hz.2
  have hF : ∀ k, ContDiffOn ℝ ∞ (fun y => (A (e.symm (e (c.φ y))) (frame p (e (c.φ y)) k) : ℂ))
      (GP.W c p) := fun k =>
    (hA p k).comp hχ hmaps
  have hsum : ContDiffOn ℝ ∞ (fun y => ∑ k, (fderiv ℝ (e ∘ c.φ) y (axis i) k) •
      (A (e.symm (e (c.φ y))) (frame p (e (c.φ y)) k) : ℂ)) (GP.W c p) :=
    ContDiffOn.sum fun k _ => (hD k).smul (hF k)
  have heq : Set.EqOn (fun y => pullForm A c.φ y i) (fun y => ∑ k, (fderiv ℝ (e ∘ c.φ) y (axis i) k) •
      (A (e.symm (e (c.φ y))) (frame p (e (c.φ y)) k) : ℂ)) (GP.W c p) := by
    intro y hy
    have h1 := GP.mfderiv_axis_eq c p hy.1 hy.2 i
    show (A (c.φ y) (mfderiv Ie J c.φ y (axis i)) : ℂ) = _
    refine (form_congr_point A (e.left_inv hy.2).symm
      (mfderiv Ie J c.φ y (axis i) : E n)).trans ?_
    rw [h1]
    exact form_sum_apply A _ _ _
  exact ((hsum.congr heq).contDiffAt ((GP.isOpen_W c p).mem_nhds hyW))

theorem GP.pullMetric_posDef (g : Metric n M) (c : CoordPatch n M) {y : E n}
    (hy : y ∈ (c.U : Set (E n))) : (pullMetric g c.φ y).PosDef := by
  let D : E n →L[ℝ] TangentSpace J (c.φ y) := mfderiv Ie J c.φ y
  let b := g.inner (c.φ y)
  have hD : Function.Injective D := GP.mfderiv_injective c hy
  have hc : ∀ i j, pullMetric g c.φ y i j = b (D (axis i)) (D (axis j)) := fun i j => rfl
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    simp only [Matrix.conjTranspose_apply, hc, star_trivial]
    exact g.symm _ _ _
  · intro v hv
    let v' : E n := WithLp.toLp 2 v
    have hv' : v' ≠ 0 := fun h => hv (congrArg WithLp.ofLp h)
    have hsum : D v' = ∑ i : Fin n, v i • D (axis i) := by
      have : v' = ∑ i : Fin n, v i • axis i := by
        ext k
        simp [v', axis, Pi.single_apply]
      rw [this, map_sum]
      simp only [map_smul]
    have hq : v ⬝ᵥ (pullMetric g c.φ y *ᵥ v) = b (D v') (D v') := by
      rw [hsum]
      simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
        smul_eq_mul, dotProduct, Matrix.mulVec, hc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
      rw [g.symm _ (D (axis i)) (D (axis x))]
      ring
    rw [show star v = v from star_trivial v]
    rw [hq]
    exact g.pos _ _ (fun h => hv' (hD (h.trans (D.map_zero).symm)))

theorem pullMetric_smoothElliptic : pullMetric_smoothEllipticStmt n M := by
  intro _ _ _ _ _ _ g c
  exact ⟨fun i k => GP.pullMetric_contDiffOn g c i k, fun y hy => GP.pullMetric_posDef g c hy⟩

theorem patchOp_zero : patchOp_zeroStmt n M := by
  intro _ _ _ _ _ _ c g
  have hA : pullForm (0 : Form n M) c.φ = fun _ _ => 0 := rfl
  have hq : ((0 : M → ℂ) ∘ c.φ) = fun _ => 0 := rfl
  unfold patchOp Thm21.magOp Thm21.divOp
  rw [hA, hq]
  congr 1
  · funext x k
    simp
  · funext x
    simp [Thm21.d1]

end G1

end LocalCalderon.Global
