module

public import Proof.LocalCalderon.GlobalT13NormalTrace
import Proof.LocalCalderon.GlobalG9Glue
import Mathlib
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.Leibniz

/-! # T13: all components have zero trace on the cap attachment -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.Cap
open Set Filter MeasureTheory TopologicalSpace _root_.Metric TauCeti
open scoped ContDiff Manifold Topology Distributions

variable {n : ℕ} [NeZero n]
local notation "En" => LocalCalderon.E n
local notation "J" => 𝓡∂ n
local notation "T" => TangentSpace J

/-- Weak chain rule for a smooth map defined on an open chart domain. -/
theorem weakLineDerivOn_comp_axes_open {U V : Opens En} {F : En → En}
    (hF : ContDiffOn ℝ ∞ F U) (hdet : ∀ y ∈ (U : Set En), (fderiv ℝ F y).det ≠ 0)
    (hmap : MapsTo F U V) {u : En → ℝ} {d : Fin n → En → ℝ}
    (hu : ∀ i, HasWeakLineDerivOn volume V u (d i) (axis i)) (i : Fin n) :
    HasWeakLineDerivOn volume U (fun y => u (F y))
      (fun y => ∑ j, fderiv ℝ F y (axis i) j * d j (F y)) (axis i) := by
  have hu' (j : Fin n) : HasWeakLineDerivOn volume V u (d j) (axisBasis n j) := by
    rw [axisBasis_apply]
    exact hu j
  have hfd := (axisBasis n).hasWeakFDerivOn_sum_smulRight (μ := volume)
    (hu 0).locallyIntegrableOn hu'
  have hc := hfd.comp_contDiffOn_diffeo (U := U) (Φ := F) (hF.of_le (by simp)) hdet hmap
  refine (hc.hasWeakLineDerivOn (axis i)).congr_ae_deriv (.of_forall fun y => ?_)
  simp [_root_.sum_apply, axisBasis, smul_eq_mul]

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

/-- At the attachment, the original chart extends into the enlarged interior. The field
is zero on the cap side of this extended chart. -/
theorem pullField_seamTrace_piece {Γ : Set M} (c : Cap n Γ) (hc : c.CoversExterior)
    {g' : Metric n M} {k' : Tensor n M} {X : ∀ x : M, T x}
    (hX : TangentLie g' k' X) (hXE : ∀ x ∈ c.E, X x = 0) (p : M)
    {D : Fin n → Fin n → En → ℝ}
    (hD : ∀ i a, WeakPartial (extChartAt J p).target i (components (pullVectorField c X) p a) (D i a))
    {y₀ : En} (hy₀ : y₀ ∈ (extChartAt J p).target)
    (hseam : (extChartAt J p).symm y₀ ∈ c.Γstar) (i a : Fin n) :
    ∃ r > 0, ball y₀ r ∩ range J ⊆ (extChartAt J p).target ∧
      HasWeakLineDerivOn volume ⟨ball y₀ r, isOpen_ball⟩
        ((ball y₀ r ∩ range J).indicator (components (pullVectorField c X) p a))
        ((ball y₀ r ∩ range J).indicator (D i a)) (axis i) := by
  let q := c.emb ((extChartAt J p).symm y₀)
  let e' := extChartAt J q
  let V : Opens En := ⟨interior e'.target, isOpen_interior⟩
  have hq : q ∈ (J).interior M := (c.seam ⟨_, hseam, rfl⟩).1
  have hqV : e' q ∈ (V : Set En) := by
    obtain ⟨O', hO', hT'⟩ := chartTarget_relOpen (n := n) q
    change e' q ∈ interior e'.target
    rw [hT', interior_inter_range hO']
    exact ⟨(hT' ▸ mem_extChartAt_target q).1, (isInteriorPoint_iff_chart q
      (mem_extChartAt_source q)).1 hq⟩
  obtain ⟨Φ, r, hr, hs, ht, hΦ, hiΦ, hdom, hEq, hder, hneg⟩ :=
    exists_pullField_trace_chart c p hy₀ V.isOpen hqV
  let O := ball y₀ r
  let B := O ∩ range J
  let U : Opens En := ⟨O, isOpen_ball⟩
  let u := components (pullVectorField c X) p
  let u' := components X q
  have hMap : MapsTo Φ U V := fun y hy => ht (Φ.map_source (hs.symm ▸ hy))
  have hSmooth : ContDiffOn ℝ ∞ Φ U := by
    change ContDiffOn ℝ ∞ Φ (ball y₀ r)
    rwa [← hs]
  have hdet (y : En) (hy : y ∈ (U : Set En)) :
      (fderiv ℝ Φ y).det ≠ 0 := Φ.det_fderiv_ne_zero_of_contDiffOn hΦ hiΦ (by simp) (hs.symm ▸ hy)
  obtain ⟨D', -, hD', -, -⟩ := hX q
  let C b y := (fderiv ℝ Φ.symm (Φ y) (axis b)) a
  have hC (b : Fin n) : ContDiffOn ℝ ∞ (C b) U := by
    have hInv := (hiΦ.fderiv_of_isOpen (m := ∞) Φ.open_target (by simp)).clm_apply
      (contDiffOn_const (c := axis b))
    exact (EuclideanSpace.proj a : En →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (hInv.comp hSmooth (fun y hy => Φ.map_source (hs.symm ▸ hy)))
  have hweak (b : Fin n) := weakLineDerivOn_comp_axes_open hSmooth hdet hMap
    (fun j => (hD' j b).2) i
  have hsum := HasWeakLineDerivOn.sum Finset.univ fun b _ => (hweak b).contDiffOn_smul (hC b)
  have hval : (fun y => ∑ b, C b y * u' b (Φ y)) =ᵐ[volume.restrict (U : Set En)] B.indicator (u a) := by
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with y hy
    have hV : Φ y ∈ interior e'.target := hMap hy
    have hyT' := interior_subset hV
    by_cases hyH : y ∈ range J
    · have hyB : y ∈ B := ⟨hy, hyH⟩
      rw [indicator_of_mem hyB]
      have hv := pullField_trace_coord c X p q hΦ hiΦ (hs.symm ▸ hy) (hdom hyB) (hEq hyB) (hder y hyB)
      have hv' : (fderiv ℝ Φ.symm (Φ y) (WithLp.toLp 2 (fun b => u' b (Φ y)))) a = u a y :=
        congrArg (EuclideanSpace.proj a : En →L[ℝ] ℝ) hv
      have hf := clm_exp ((EuclideanSpace.proj a : En →L[ℝ] ℝ).comp (fderiv ℝ Φ.symm (Φ y)))
        (WithLp.toLp 2 (fun b => u' b (Φ y)))
      change (fderiv ℝ Φ.symm (Φ y) (WithLp.toLp 2 (fun b => u' b (Φ y)))) a =
        ∑ b, u' b (Φ y) * C b y at hf
      exact (by simpa only [mul_comm] using hf.symm.trans hv')
    · have hyB : y ∉ B := fun h => hyH h.2
      rw [indicator_of_notMem hyB]
      obtain ⟨O', hO', hT'⟩ := chartTarget_relOpen (n := n) q
      have hypos : 0 < Φ y 0 := by
        change Φ y ∈ interior (extChartAt J q).target at hV
        rw [hT', interior_inter_range hO'] at hV
        exact hV.2
      have hyI : e'.symm (Φ y) ∈ (J).interior M := by
        refine (isInteriorPoint_iff_chart q (e'.map_target hyT')).2 ?_
        change 0 < e' (e'.symm (Φ y)) 0
        rwa [e'.right_inv hyT']
      have hz := hXE (e'.symm (Φ y)) (hc.symm ▸ ⟨hyI, hneg y hy hyH hyT'⟩)
      refine Finset.sum_eq_zero fun b _ => ?_
      change C b y *
        (show En from mfderiv J 𝓘(ℝ, En) e' (e'.symm (Φ y)) (X (e'.symm (Φ y)))) b = 0
      rw [hz, map_zero]
      change C b y * (0 : ℝ) = 0
      exact mul_zero _
  have hzero := weakDerivative_ghost_identify isOpen_ball (d := D i a) i
    (⟨G9.LocalL2.mono_set (hD i a).1 (hdom.trans inter_subset_left),
      (hD i a).2.mono (interior_mono (hdom.trans inter_subset_left))⟩)
    (hsum.congr_ae hval)
  exact ⟨r, hr, hdom.trans inter_subset_left, hzero⟩

end LocalCalderon.Global.Cap
