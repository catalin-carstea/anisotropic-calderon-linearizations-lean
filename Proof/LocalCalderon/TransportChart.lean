module

public import Proof.LocalCalderon.TransportDefs
public import Proof.LocalCalderon.TransportGhost
public import Proof.LocalCalderon.TransportZT
public import Proof.LocalCalderon.TransportExt
public import Proof.LocalCalderon.TransportMult
public import Proof.LocalCalderon.TransportGlue
public import Proof.LocalCalderon.TransportPiece
public import Proof.LocalCalderon.WeakGreenChart
import Mathlib

/-! Change of preferred charts along a diffeomorphism: the map `τ = e_p ∘ Φ⁻¹ ∘ e_q⁻¹`, its
domain, smoothness, face preservation, invertible derivative, and the frame identity. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Manifold Topology

section Chart

variable {n : ℕ} [NeZero n]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace n) N]
  [IsManifold (𝓡∂ n) ∞ N]
local notation "J" => 𝓡∂ n

theorem chartTarget_relOpen (p : M) : RelOpen (extChartAt J p).target := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact extChartAt_target_eq_inter p

/-- The chart change `y ↦ e_p (f (e_q⁻¹ y))`. -/
def chartRep (f : N → M) (p : M) (q : N) (y : E n) : E n :=
  extChartAt J p (f ((extChartAt J q).symm y))

/-- The set where the chart change is defined. -/
def chartRepDom (f : N → M) (p : M) (q : N) : Set (E n) :=
  (extChartAt J q).target ∩ {y | f ((extChartAt J q).symm y) ∈ (extChartAt J p).source}

theorem chartRepDom_relOpen {f : N → M} (hf : Continuous f) (p : M) (q : N) :
    RelOpen (chartRepDom (n := n) f p q) := by
  obtain ⟨O, hO, hT⟩ := chartTarget_relOpen (n := n) q
  have hc : ContinuousOn (fun y => f ((extChartAt J q).symm y)) (extChartAt J q).target :=
    hf.comp_continuousOn (continuousOn_extChartAt_symm (I := J) q)
  obtain ⟨U, hU, hUe⟩ := continuousOn_iff'.1 hc _ (isOpen_extChartAt_source (I := J) p)
  refine ⟨U ∩ O, hU.inter hO, ?_⟩
  unfold chartRepDom
  rw [inter_comm]
  change (fun y => f ((extChartAt J q).symm y)) ⁻¹' (extChartAt J p).source ∩ _ = _
  rw [hUe, hT, inter_assoc]

theorem chartRepDom_subset (f : N → M) (p : M) (q : N) :
    chartRepDom (n := n) f p q ⊆ (extChartAt J q).target := inter_subset_left

theorem mem_chartRepDom {f : N → M} {p : M} {q : N} {y : E n}
    (hy : y ∈ chartRepDom (n := n) f p q) : f ((extChartAt J q).symm y) ∈ (extChartAt J p).source :=
  hy.2

theorem mapsTo_chartRep (f : N → M) (p : M) (q : N) :
    MapsTo (chartRep (n := n) f p q) (chartRepDom f p q) (extChartAt J p).target :=
  fun _ hy => (extChartAt J p).map_source hy.2

theorem symm_chartRep {f : N → M} {p : M} {q : N} {y : E n} (hy : y ∈ chartRepDom (n := n) f p q) :
    (extChartAt J p).symm (chartRep f p q y) = f ((extChartAt J q).symm y) :=
  (extChartAt J p).left_inv hy.2

theorem contDiffOn_chartRep {f : N → M} (hf : ContMDiff J J ∞ f) (p : M) (q : N) :
    ContDiffOn ℝ ∞ (chartRep (n := n) f p q) (chartRepDom f p q) := by
  have h1 : ContMDiffOn 𝓘(ℝ, E n) J ∞ (extChartAt J q).symm (chartRepDom f p q) :=
    (contMDiffOn_extChartAt_symm (I := J) q).mono (chartRepDom_subset f p q)
  have h2 : ContMDiffOn 𝓘(ℝ, E n) J ∞ (fun y => f ((extChartAt J q).symm y))
      (chartRepDom f p q) := hf.comp_contMDiffOn h1
  have h3 : ContMDiffOn 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞
      (fun y => extChartAt J p (f ((extChartAt J q).symm y))) (chartRepDom f p q) :=
    (contMDiffOn_extChartAt (I := J) (x := p)).comp h2 (fun y hy => by have := hy.2; rwa [extChartAt_source] at this)
  exact contMDiffOn_iff_contDiffOn.mp h3

theorem isInteriorPoint_iff_chart (p : M) {x : M} (hx : x ∈ (extChartAt J p).source) :
    ModelWithCorners.IsInteriorPoint J x ↔ 0 < extChartAt J p x 0 := by
  have hx' : x ∈ (chartAt (EuclideanHalfSpace n) p).source := by rwa [extChartAt_source] at hx
  rw [ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := J) (n := ∞) (by simp) (chart_mem_atlas _ p) hx']
  obtain ⟨O, hO, hT⟩ := chartTarget_relOpen (n := n) p
  change extChartAt J p x ∈ interior (extChartAt J p).target ↔ _
  have hm : extChartAt J p x ∈ (extChartAt J p).target := (extChartAt J p).map_source hx
  rw [hT, interior_inter_range hO]
  rw [hT] at hm
  exact ⟨fun h => h.2, fun h => ⟨hm.1, h⟩⟩

theorem chartRep_face (Ψ : N ≃ₘ⟮J, J⟯ M) (p : M) (q : N) {y : E n}
    (hy : y ∈ chartRepDom (n := n) Ψ p q) : (chartRep Ψ p q y 0 = 0 ↔ y 0 = 0) := by
  have hy1 : y ∈ (extChartAt J q).target := hy.1
  have hxs : (extChartAt J q).symm y ∈ (extChartAt J q).source := (extChartAt J q).map_target hy1
  have hxy : extChartAt J q ((extChartAt J q).symm y) = y := (extChartAt J q).right_inv hy1
  have h1 : ModelWithCorners.IsInteriorPoint J ((extChartAt J q).symm y) ↔ 0 < y 0 := by
    rw [isInteriorPoint_iff_chart q hxs, hxy]
  have h2 : ModelWithCorners.IsInteriorPoint J (Ψ ((extChartAt J q).symm y)) ↔ ModelWithCorners.IsInteriorPoint J ((extChartAt J q).symm y) :=
    Iff.of_eq (congrArg (fun S => ((extChartAt J q).symm y) ∈ S)
      (Ψ.preimage_interior (n := ∞) (by simp)))
  have h3 : ModelWithCorners.IsInteriorPoint J (Ψ ((extChartAt J q).symm y)) ↔ 0 < chartRep Ψ p q y 0 :=
    isInteriorPoint_iff_chart p hy.2
  have hp : 0 ≤ chartRep Ψ p q y 0 :=
    mem_range_iff.mp ((chartTarget_relOpen (n := n) p).subset_range (mapsTo_chartRep Ψ p q hy))
  have hq : 0 ≤ y 0 := mem_range_iff.mp ((chartTarget_relOpen (n := n) q).subset_range hy1)
  have key : 0 < chartRep Ψ p q y 0 ↔ 0 < y 0 := h3.symm.trans (h2.trans h1)
  constructor
  · intro h; by_contra h'; exact absurd (key.2 (lt_of_le_of_ne hq (Ne.symm h'))) (by rw [h]; simp)
  · intro h; by_contra h'; exact absurd (key.1 (lt_of_le_of_ne hp (Ne.symm h'))) (by rw [h]; simp)

theorem chartRep_mem_dom (Φ : M ≃ₘ⟮J, J⟯ N) (p : M) (q : N) {y : E n}
    (hy : y ∈ chartRepDom (n := n) Φ.symm p q) :
    chartRep Φ.symm p q y ∈ chartRepDom (n := n) Φ q p := by
  refine ⟨mapsTo_chartRep Φ.symm p q hy, ?_⟩
  show Φ ((extChartAt J p).symm (chartRep Φ.symm p q y)) ∈ (extChartAt J q).source
  rw [symm_chartRep hy, Φ.apply_symm_apply]
  exact (extChartAt J q).map_target hy.1

theorem chartRep_inv (Φ : M ≃ₘ⟮J, J⟯ N) (p : M) (q : N) {y : E n}
    (hy : y ∈ chartRepDom (n := n) Φ.symm p q) :
    chartRep Φ q p (chartRep Φ.symm p q y) = y := by
  unfold chartRep
  rw [(extChartAt J p).left_inv hy.2, Φ.apply_symm_apply]
  exact (extChartAt J q).right_inv hy.1

theorem chartRep_det (Φ : M ≃ₘ⟮J, J⟯ N) (p : M) (q : N) {y : E n}
    (hy : y ∈ chartRepDom (n := n) Φ.symm p q) :
    (fderivWithin ℝ (chartRep Φ.symm p q) (range J) y).det ≠ 0 := by
  have hS := chartRepDom_relOpen (n := n) Φ.symm.continuous p q
  have hτ := contDiffOn_chartRep (n := n) Φ.symm.contMDiff p q
  have hσ := contDiffOn_chartRep (n := n) Φ.contMDiff q p
  have hy' := chartRep_mem_dom Φ p q hy
  have hd1 : HasFDerivWithinAt (chartRep (n := n) Φ.symm p q)
      (fderivWithin ℝ (chartRep (n := n) Φ.symm p q) (chartRepDom Φ.symm p q) y)
      (chartRepDom Φ.symm p q) y :=
    ((hτ.differentiableOn (by simp)) y hy).hasFDerivWithinAt
  have hd2 : HasFDerivWithinAt (chartRep (n := n) Φ q p)
      (fderivWithin ℝ (chartRep (n := n) Φ q p) (chartRepDom Φ q p)
        (chartRep Φ.symm p q y)) (chartRepDom Φ q p) (chartRep Φ.symm p q y) :=
    ((hσ.differentiableOn (by simp)) _ hy').hasFDerivWithinAt
  have hc := hd2.comp y hd1 (fun z hz => chartRep_mem_dom Φ p q hz)
  have hid : HasFDerivWithinAt (chartRep (n := n) Φ q p ∘ chartRep (n := n) Φ.symm p q)
      (ContinuousLinearMap.id ℝ (E n)) (chartRepDom Φ.symm p q) y :=
    (hasFDerivWithinAt_id y (chartRepDom Φ.symm p q)).congr
      (fun z hz => chartRep_inv Φ p q hz) (chartRep_inv Φ p q hy)
  have heq := (hS.uniqueDiffOn y hy).eq hc hid
  rw [fderivWithin_range_eq hS _ hy]
  intro hdet
  have h1 := congrArg ContinuousLinearMap.det heq
  have h2 : (ContinuousLinearMap.id ℝ (E n)).det = 1 := by simp [ContinuousLinearMap.det]
  have h3 : ((fderivWithin ℝ (chartRep (n := n) Φ q p) (chartRepDom Φ q p)
        (chartRep Φ.symm p q y)).comp
      (fderivWithin ℝ (chartRep (n := n) Φ.symm p q) (chartRepDom Φ.symm p q) y)).det = 0 := by
    simp only [ContinuousLinearMap.det] at hdet ⊢
    have hh := LinearMap.det_comp
      ((fderivWithin ℝ (chartRep (n := n) Φ q p) (chartRepDom Φ q p)
        (chartRep Φ.symm p q y) : E n →L[ℝ] E n) : E n →ₗ[ℝ] E n)
      ((fderivWithin ℝ (chartRep (n := n) Φ.symm p q) (chartRepDom Φ.symm p q) y :
        E n →L[ℝ] E n) : E n →ₗ[ℝ] E n)
    refine hh.trans ?_
    rw [hdet, mul_zero]
  rw [h3, h2] at h1
  exact zero_ne_one h1

theorem mdifferentiableWithinAt_chart_symm (p : M) {z : E n} (hz : z ∈ (extChartAt J p).target) :
    MDifferentiableWithinAt 𝓘(ℝ, E n) J (extChartAt J p).symm (range J) z := by
  obtain ⟨O, hO, hT⟩ := chartTarget_relOpen (n := n) p
  have h1 := ((contMDiffOn_extChartAt_symm (I := J) (n := ∞) p).mdifferentiableOn (by simp)) z hz
  have hz' := hz
  rw [hT] at hz'
  refine h1.mono_of_mem_nhdsWithin ?_
  rw [hT]
  exact inter_range_mem_nhdsWithin hO hz'.1

/-- **The frame identity.** The differential of `Φ⁻¹` carries the `q`-frame to the combination of
the `p`-frame given by the Jacobian of the chart change. -/
theorem frame_identity (Φ : M ≃ₘ⟮J, J⟯ N) (p : M) (q : N) {y : E n}
    (hy : y ∈ chartRepDom (n := n) Φ.symm p q) (i : Fin n) :
    (mfderiv J J Φ.symm ((extChartAt J q).symm y) (frame q y i) : E n) =
      ∑ k, (fderivWithin ℝ (chartRep (n := n) Φ.symm p q) (range J) y (axis i) k) •
        (frame p (chartRep (n := n) Φ.symm p q y) k : E n) := by
  have hS := chartRepDom_relOpen (n := n) Φ.symm.continuous p q
  have hτ := contDiffOn_chartRep (n := n) Φ.symm.contMDiff p q
  have hsub : chartRepDom (n := n) Φ.symm p q ⊆ range J := hS.subset_range
  have hA := (mdifferentiableWithinAt_chart_symm q hy.1).hasMFDerivWithinAt.mono hsub
  have hB : HasMFDerivWithinAt J J Φ.symm Set.univ ((extChartAt J q).symm y)
      (mfderiv J J Φ.symm ((extChartAt J q).symm y)) :=
    ((Φ.symm.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt).hasMFDerivWithinAt
  have hL := HasMFDerivWithinAt.comp y hB hA (fun _ _ => mem_univ _)
  have hτ1 : HasFDerivWithinAt (chartRep (n := n) Φ.symm p q)
      (fderivWithin ℝ (chartRep (n := n) Φ.symm p q) (chartRepDom Φ.symm p q) y)
      (chartRepDom Φ.symm p q) y := ((hτ.differentiableOn (by simp)) y hy).hasFDerivWithinAt
  have hτ2 := hτ1.hasMFDerivWithinAt
  have hC := (mdifferentiableWithinAt_chart_symm p (mapsTo_chartRep Φ.symm p q hy)).hasMFDerivWithinAt
  have hR := HasMFDerivWithinAt.comp y hC hτ2
    (fun z hz => hS.subset_range.trans (subset_refl _) |> fun _ =>
      (chartTarget_relOpen (n := n) p).subset_range (mapsTo_chartRep Φ.symm p q hz))
  have hR' := hR.congr_of_eventuallyEq
    (f₁ := fun z => Φ.symm ((extChartAt J q).symm z))
    (eventuallyEq_of_mem self_mem_nhdsWithin (fun z hz => (symm_chartRep hz).symm))
    (symm_chartRep hy).symm
  have hU : UniqueMDiffWithinAt 𝓘(ℝ, E n) (chartRepDom (n := n) Φ.symm p q) y :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (hS.uniqueDiffOn y hy)
  have heq := hU.eq hL hR'
  have h1 : (mfderiv J J Φ.symm ((extChartAt J q).symm y) (frame q y i) : E n) =
      (mfderivWithin 𝓘(ℝ, E n) J (extChartAt J p).symm (range J) (chartRep (n := n) Φ.symm p q y)
        (fderivWithin ℝ (chartRep (n := n) Φ.symm p q) (chartRepDom Φ.symm p q) y (axis i)) : E n) :=
    congrFun (congrArg DFunLike.coe heq) (axis i)
  rw [h1, ← fderivWithin_range_eq hS _ hy]
  generalize fderivWithin ℝ (chartRep (n := n) Φ.symm p q) (range J) y (axis i) = v
  let C' : E n →L[ℝ] E n :=
    mfderivWithin 𝓘(ℝ, E n) J (extChartAt J p).symm (range J) (chartRep (n := n) Φ.symm p q y)
  have hv : C' v = ∑ k, v k • C' (axis k) := by
    conv_lhs => rw [eq_sum_axis v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul]
  exact hv

/-- Zero-trace data on a manifold: in every preferred chart the datum `(w ∘ e⁻¹, A(frame))` is a
zero-trace datum on the chart target. -/
def ZTM (w : M → ℂ) (A : Form n M) : Prop :=
  ∀ p : M, ZT (extChartAt J p).target (fun y => w ((extChartAt J p).symm y))
    (fun i y => A ((extChartAt J p).symm y) (frame p y i))

theorem form_sum_apply (A : Form n M) (x : M) (c : Fin n → ℝ) (F : Fin n → E n) :
    (A x (∑ k, c k • F k) : ℂ) = ∑ k, c k • (A x (F k) : ℂ) := by
  let L : E n →L[ℝ] ℂ := A x
  exact (map_sum L _ _).trans (Finset.sum_congr rfl fun k _ => map_smul L _ _)

theorem form_congr_point (A : Form n M) {x₁ x₂ : M} (h : x₁ = x₂) (v : E n) :
    (A x₁ v : ℂ) = A x₂ v := by subst h; rfl

theorem ztm_transport (Φ : M ≃ₘ⟮J, J⟯ N) {w : M → ℂ} {A : Form n M} (h : ZTM w A) :
    ZTM (fun x => w (Φ.symm x))
      (fun x => (A (Φ.symm x)).comp (mfderiv J J Φ.symm x)) := by
  intro q
  refine zt_glue (chartTarget_relOpen q) fun y₀ hy₀ => ?_
  set p : M := Φ.symm ((extChartAt J q).symm y₀) with hp
  have hy₀S : y₀ ∈ chartRepDom (n := n) Φ.symm p q := ⟨hy₀, by
    show Φ.symm ((extChartAt J q).symm y₀) ∈ (extChartAt J p).source
    rw [← hp]; exact mem_extChartAt_source p⟩
  refine zt_piece (chartTarget_relOpen p) (chartRepDom_relOpen Φ.symm.continuous p q)
    (chartTarget_relOpen q) (chartRepDom_subset _ p q) (contDiffOn_chartRep Φ.symm.contMDiff p q)
    (mapsTo_chartRep Φ.symm p q) (fun y hy => chartRep_face Φ.symm p q hy)
    (fun y hy => chartRep_det Φ p q hy) (h p) (w' := fun y => w (Φ.symm ((extChartAt J q).symm y)))
    (v' := fun i y => (A (Φ.symm ((extChartAt J q).symm y))).comp
      (mfderiv J J Φ.symm ((extChartAt J q).symm y)) (frame q y i)) ?_ ?_ hy₀S
  · intro y hy
    show w (Φ.symm ((extChartAt J q).symm y)) = w ((extChartAt J p).symm (chartRep Φ.symm p q y))
    rw [symm_chartRep hy]
  · intro i y hy
    have hx := symm_chartRep hy
    have h1 := frame_identity Φ p q hy i
    show (A (Φ.symm ((extChartAt J q).symm y)) (mfderiv J J Φ.symm ((extChartAt J q).symm y)
      (frame q y i)) : ℂ) = _
    refine (congrArg (fun v : E n => (A (Φ.symm ((extChartAt J q).symm y)) v : ℂ)) h1).trans ?_
    refine (form_sum_apply A _ _ (fun k => (frame p (chartRep (n := n) Φ.symm p q y) k : E n))).trans ?_
    exact Finset.sum_congr rfl fun k _ =>
      congrArg (fun z : ℂ => _ • z) (form_congr_point A hx.symm _)

end Chart

end LocalCalderon
