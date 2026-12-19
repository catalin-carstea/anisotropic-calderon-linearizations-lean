module

public import Proof.LocalCalderon.GlobalN2FieldRead
public import Proof.LocalCalderon.GlobalN2FieldGlue
public import Proof.LocalCalderon.GlobalN2JetTransport
import Proof.LocalCalderon.GreenBdRealDivergence
import Mathlib

/-! # N2: the boundary jets of the metric, magnetic form, and potential in the common chart -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.N2

open Set Cap ContinuousLinearMap
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n]
  {M N : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M] [TopologicalSpace N] [T2Space N] [CompactSpace N] [ChartedSpace (EuclideanHalfSpace n) N]
  [IsManifold (𝓡∂ n) ∞ N]

local notation "J" => 𝓡∂ n
local notation "Cc" => 𝓘(ℝ, ℂ)

private theorem clm_eq_of_axis {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {L L' : E n →L[ℝ] V} (h : ∀ i, L (axis i) = L' (axis i)) : L = L' := by
  apply ContinuousLinearMap.ext
  intro v
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v]
  conv_rhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v]
  simp only [map_sum, map_smul]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Thm21.GB.basisFun_eq_axis, h i]

def bilinearRead (i j : Fin n) : BilinE n →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ (axis j)).comp (ContinuousLinearMap.apply ℝ _ (axis i))

def formRead (i : Fin n) : (E n →L[ℝ] ℂ) →L[ℝ] ℂ :=
  ContinuousLinearMap.apply ℝ ℂ (axis i)

theorem metric_jet_transfer {g : Metric n M} {g' : Metric n N}
    {Θ : M → N} {O : Set M} (hO : IsOpen O) (hΘ : ContMDiffOn J J ∞ Θ O)
    {x : M} (hx : x ∈ O)
    (hjets : ∀ i j, FlatAgree (fun y => coeff g x y i j)
      (fun y => g'.inner (Θ ((extChartAt J x).symm y))
        (mfderiv J J Θ ((extChartAt J x).symm y) (frame x y i))
        (mfderiv J J Θ ((extChartAt J x).symm y) (frame x y j))) (extChartAt J x x))
    {p : M} (hp : x ∈ (extChartAt J p).source) :
    SameJetWithin (range J) (fieldRep (bilinPull n) (fun z => g.inner z) p)
      (fieldRep (bilinPull n) (manifoldPull (bilinPull n) (fun z => g'.inner z) Θ) p)
      (extChartAt J p x) := by
  have hu := (smoothOn_of_metric g).mono (subset_univ O)
  have hv := smoothOn_manifoldPull (bilinPull n) (smoothOn_of_metric g') hO hΘ
  apply field_jet_change_chart (bilinPull n) hO hu hv hx p hp
  refine field_jet_at_from_reads (bilinPull n) hO hu hv hx
    (fun ij : Fin n × Fin n => bilinearRead ij.1 ij.2) ?_ ?_
  · intro a b hab
    apply clm_eq_of_axis fun i => clm_eq_of_axis fun j => ?_
    exact hab (i, j)
  · exact fun ij => hjets ij.1 ij.2

theorem form_jet_transfer {A : Form n M} {A' : Form n N}
    (hA : SmoothForm A) (hA' : SmoothForm A')
    {Θ : M → N} {O : Set M} (hO : IsOpen O) (hΘ : ContMDiffOn J J ∞ Θ O)
    {x : M} (hx : x ∈ O)
    (hjets : ∀ i, FlatAgree (fun y => A ((extChartAt J x).symm y) (frame x y i))
      (fun y => A' (Θ ((extChartAt J x).symm y))
        (mfderiv J J Θ ((extChartAt J x).symm y) (frame x y i))) (extChartAt J x x))
    {p : M} (hp : x ∈ (extChartAt J p).source) :
    SameJetWithin (range J) (fieldRep (formPull n) (fun z => A z) p)
      (fieldRep (formPull n) (manifoldPull (formPull n) (fun z => A' z) Θ) p)
      (extChartAt J p x) := by
  have hu := (smoothOn_of_smoothForm hA).mono (subset_univ O)
  have hv := smoothOn_manifoldPull (formPull n) (smoothOn_of_smoothForm hA') hO hΘ
  apply field_jet_change_chart (formPull n) hO hu hv hx p hp
  exact field_jet_at_from_reads (formPull n) hO hu hv hx formRead
    (fun _ _ hh => clm_eq_of_axis hh) hjets

theorem potential_jet_transfer {q : M → ℂ} {q' : N → ℂ}
    (hq : ContMDiff J Cc ∞ q) (hq' : ContMDiff J Cc ∞ q')
    {Θ : M → N} {O : Set M} (hO : IsOpen O) (hΘ : ContMDiffOn J J ∞ Θ O)
    {x : M} (hx : x ∈ O)
    (hjets : FlatAgree (fun y => q ((extChartAt J x).symm y))
      (fun y => q' (Θ ((extChartAt J x).symm y))) (extChartAt J x x))
    {p : M} (hp : x ∈ (extChartAt J p).source) :
    SameJetWithin (range J) (q ∘ (extChartAt J p).symm)
      ((q' ∘ Θ) ∘ (extChartAt J p).symm) (extChartAt J p x) := by
  have hu := (smoothOn_of_contMDiff hq).mono (subset_univ O)
  have hv := smoothOn_manifoldPull (scalarPull n) (smoothOn_of_contMDiff hq') hO hΘ
  exact field_jet_change_chart (scalarPull n) hO hu hv hx p hp hjets

end LocalCalderon.Global.N2
