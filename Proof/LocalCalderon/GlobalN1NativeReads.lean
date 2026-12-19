module

public import Proof.LocalCalderon.GlobalN1NativeCollar
import Mathlib

/-! # The scalar chart reads determine the tensor jets -/

@[expose] public section
noncomputable section
namespace LocalCalderon.GlobalN1

open Set Filter
open LocalCalderon.Global LocalCalderon.Global.Cap LocalCalderon.Global.N2
open scoped ContDiff Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]

local notation "J" => 𝓡∂ (m + 1)
local notation "F" => E (m + 1)
local notation "Cc" => 𝓘(ℝ, ℂ)
local notation "BChart" => ProductBoundaryChart (m + 1)

theorem clm_eq_on_axes {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {L R : F →L[ℝ] V} (h : ∀ i, L (axis i) = R (axis i)) : L = R := by
  ext v
  conv_lhs => rw [eq_sum_axis v]
  conv_rhs => rw [eq_sum_axis v]
  simp only [map_sum, map_smul, h]

theorem separates_bilinearRead (u v : BilinE (m + 1))
    (h : ∀ ij : Fin (m + 1) × Fin (m + 1), bilinearRead ij.1 ij.2 u = bilinearRead ij.1 ij.2 v) :
    u = v :=
  clm_eq_on_axes fun i => clm_eq_on_axes fun j => h (i, j)

theorem separates_formRead (u v : F →L[ℝ] ℂ)
    (h : ∀ i, formRead i u = formRead i v) : u = v :=
  clm_eq_on_axes h

theorem contDiffWithinAt_separating_reads {X V W ι : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [Fintype ι]
    {T : Set X} {u : X → V} {x : X} (L : ι → V →L[ℝ] W)
    (hinj : ∀ u v, (∀ i, L i u = L i v) → u = v)
    (h : ∀ i, ContDiffWithinAt ℝ ∞ (L i ∘ u) T x) : ContDiffWithinAt ℝ ∞ u T x := by
  let f : V →L[ℝ] (ι → W) := ContinuousLinearMap.pi L
  have hfinj : Function.Injective f := fun _ _ he => hinj _ _ (fun i => congrFun he i)
  have hker : LinearMap.ker f.toLinearMap = ⊥ := LinearMap.ker_eq_bot.2 hfinj
  let g : (ι → W) →L[ℝ] V := (LinearMap.leftInverse f.toLinearMap).toContinuousLinearMap
  have hg : g ∘ (f ∘ u) = u := by
    funext x
    exact LinearMap.leftInverse_apply_of_inj hker (u x)
  rw [← hg]
  exact g.contDiff.contDiffAt.comp_contDiffWithinAt x (contDiffWithinAt_pi.mpr h)

theorem native_field_smooth (D : BChart M) (g : Metric (m + 1) M)
    {A : Form (m + 1) M} (hA : SmoothForm A) {q : M → ℂ} (hq : ContMDiff J Cc ∞ q)
    {z : F} (hz : z ∈ modelChartTarget D) :
    ContDiffWithinAt ℝ ∞ (nativeField (bilinPull (m + 1)) D g.inner) (modelChartTarget D) z ∧
    ContDiffWithinAt ℝ ∞ (nativeField (formPull (m + 1)) D A) (modelChartTarget D) z ∧
    ContDiffWithinAt ℝ ∞ (nativeField (scalarPull (m + 1)) D q) (modelChartTarget D) z := by
  obtain ⟨O, hO, hzO, _, _, hg, ha, hq₀⟩ := exists_contDiffOn_modelChart_data D g hA hq hz
  have hzH : z ∈ halfSpace (m + 1) := (modelChartTarget_eq D ▸ hz).2
  have hmem : O ∩ halfSpace (m + 1) ∈ 𝓝[modelChartTarget D] z :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hzO))
      (mem_of_superset self_mem_nhdsWithin fun p hp => (modelChartTarget_eq D ▸ hp).2)
  refine ⟨contDiffWithinAt_separating_reads (fun ij : Fin (m + 1) × Fin (m + 1) =>
    bilinearRead ij.1 ij.2) separates_bilinearRead ?_,
    contDiffWithinAt_separating_reads formRead separates_formRead ?_, ?_⟩
  · intro ij
    have hh := (hg ij.1 ij.2 z ⟨hzO, hzH⟩).mono_of_mem_nhdsWithin hmem
    exact hh
  · intro i
    have hh := (ha i z ⟨hzO, hzH⟩).mono_of_mem_nhdsWithin hmem
    exact hh
  · exact (hq₀ z ⟨hzO, hzH⟩).mono_of_mem_nhdsWithin hmem

end LocalCalderon.GlobalN1
