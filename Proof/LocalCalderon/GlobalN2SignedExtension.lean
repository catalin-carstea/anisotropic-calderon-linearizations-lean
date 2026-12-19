module

public import Proof.LocalCalderon.GlobalN2SmoothPasting
public import Proof.LocalCalderon.Geometry
import Proof.LocalCalderon.GlobalCapExt
import Proof.LocalCalderon.TransportGhost
import Mathlib

/-! # N2: common exterior extensions of coefficient fields with equal boundary jets -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.N2

open Set Filter
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CompleteSpace V]

local notation "J" => 𝓡∂ n

omit [CompleteSpace V] in
private theorem extension_derivative_eq {F f : E n → V} (hf : ContDiff ℝ ∞ F)
    {U : Set (E n)} (hU : IsOpen U) (he : EqOn F f (U ∩ range J))
    {x : E n} (hx : x ∈ U ∩ range J) (k : ℕ) :
    iteratedFDeriv ℝ k F x = iteratedFDerivWithin ℝ k f (range J) x := by
  have hh : F =ᶠ[𝓝[range J] x] f := by
    filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hx.1), self_mem_nhdsWithin]
      with y hy hyJ
    exact he ⟨hy, hyJ⟩
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv (J).uniqueDiffOn
    (hf.contDiffAt.of_le (by simp)) hx.2]
  exact hh.iteratedFDerivWithin_eq (he hx) k

/-- Extend both fields across the same face, using the first extension on the exterior
side for both. The data on the original side are kept throughout the smaller half-ball. -/
theorem exists_common_signed_extension {O : Set (E n)} (hO : IsOpen O)
    {x : E n} (hx : x ∈ O) {f₁ f₂ : E n → V}
    (hf₁ : ContDiffOn ℝ ∞ f₁ (O ∩ range J))
    (hf₂ : ContDiffOn ℝ ∞ f₂ (O ∩ range J))
    (hjets : ∀ y ∈ O, y 0 = 0 → ∀ k : ℕ,
      iteratedFDerivWithin ℝ k f₁ (range J) y = iteratedFDerivWithin ℝ k f₂ (range J) y) :
    ∃ (r : ℝ) (F₁ F₂ : E n → V), 0 < r ∧ Metric.ball x r ⊆ O ∧
      ContDiffOn ℝ ∞ F₁ (Metric.ball x r) ∧ ContDiffOn ℝ ∞ F₂ (Metric.ball x r) ∧
      EqOn F₁ f₁ (Metric.ball x r ∩ range J) ∧ EqOn F₂ f₂ (Metric.ball x r ∩ range J) ∧
      EqOn F₁ F₂ (Metric.ball x r ∩ (range J)ᶜ) := by
  classical
  obtain ⟨F₁, r₁, hr₁, hU₁, hF₁, he₁⟩ :=
    Cap.exists_contDiff_extension_halfSpace hf₁ (hO.mem_nhds hx)
  obtain ⟨F₂, r₂, hr₂, _, hF₂, he₂⟩ :=
    Cap.exists_contDiff_extension_halfSpace hf₂ (hO.mem_nhds hx)
  let r := min r₁ r₂
  let U := Metric.ball x r
  have hU₁' : U ⊆ Metric.ball x r₁ := Metric.ball_subset_ball (min_le_left ..)
  have hU₂' : U ⊆ Metric.ball x r₂ := Metric.ball_subset_ball (min_le_right ..)
  have hUO := hU₁'.trans hU₁
  let F := (range J).piecewise F₂ F₁
  have hfront : frontier (range J) = {y : E n | y 0 = 0} := by
    rw [range_modelWithCornersEuclideanHalfSpace, frontier_halfSpace]
    ext y
    exact eq_comm
  have hF : ContDiffOn ℝ ∞ F U := contDiffOn_piecewise_of_matched_jets (S := range J) Metric.isOpen_ball
    hF₂.contDiffOn hF₁.contDiffOn (fun k y hy => by
      have h₀ : y 0 = 0 := show y ∈ {z : E n | z 0 = 0} from hfront ▸ hy.2
      have hyJ : y ∈ range J := mem_range_iff.2 (by rw [h₀])
      rw [extension_derivative_eq hF₁ Metric.isOpen_ball he₁ ⟨hU₁' hy.1, hyJ⟩ k,
        extension_derivative_eq hF₂ Metric.isOpen_ball he₂ ⟨hU₂' hy.1, hyJ⟩ k]
      exact (hjets y (hUO hy.1) h₀ k).symm)
  refine ⟨r, F₁, F, lt_min hr₁ hr₂, hUO, hF₁.contDiffOn, hF, ?_, ?_, ?_⟩
  · exact he₁.mono (inter_subset_inter_left _ hU₁')
  · exact fun y hy => (piecewise_eq_of_mem _ _ _ hy.2).trans (he₂ ⟨hU₂' hy.1, hy.2⟩)
  · exact fun y hy => (piecewise_eq_of_notMem _ _ _ hy.2).symm

end LocalCalderon.Global.N2
