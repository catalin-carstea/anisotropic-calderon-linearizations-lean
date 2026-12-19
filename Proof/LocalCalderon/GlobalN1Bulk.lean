module

public import Proof.LocalCalderon.GlobalN1TrialLimits

public section
noncomputable section

namespace LocalCalderon.GlobalN1

open Set MeasureTheory Filter Matrix
open LocalCalderon.Global.Cap
open scoped ContDiff Manifold Topology
open CalderonPatch.BoundaryLayer

variable {d : ℕ}

@[expose] def collarFormDensity
    (K : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (A : Fin (d + 1) → ℂ) (Q u v : ℂ)
    (du dv : Fin (d + 1) → ℂ) : ℂ :=
  (∑ j, ∑ i, K i j * (du i + Complex.I * A i * u) *
    (dv j - Complex.I * A j * v)) + Q * u * v

theorem collarFormDensity_neg_swap
    (K : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (hK : ∀ i j, K i j = K j i)
    (A : Fin (d + 1) → ℂ) (Q u v : ℂ) (du dv : Fin (d + 1) → ℂ) :
    collarFormDensity K (-A) Q v u dv du = collarFormDensity K A Q u v du dv := by
  unfold collarFormDensity
  rw [Finset.sum_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Pi.neg_apply]
    rw [hK j i]
    ring
  · ring

@[expose] def weightedMagnetic
    (K : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (A : Fin (d + 1) → ℂ) :
    Fin (d + 1) → ℂ :=
  fun j => ∑ i, K i j * A i

@[expose] def weightedElectric
    (K : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (A : Fin (d + 1) → ℂ) (Q : ℂ) :
    ℂ := Q + ∑ j, ∑ i, K i j * A i * A j

theorem collarFormDensity_expansion
    (K : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (hK : ∀ i j, K i j = K j i)
    (A : Fin (d + 1) → ℂ) (Q u v : ℂ) (du dv : Fin (d + 1) → ℂ) :
    collarFormDensity K A Q u v du dv =
      (∑ j, ∑ i, K i j * du i * dv j) +
      (∑ j, weightedMagnetic K A j * (Complex.I * (u * dv j - du j * v))) +
      weightedElectric K A Q * (u * v) := by
  classical
  unfold collarFormDensity weightedElectric weightedMagnetic
  have hm (j i : Fin (d + 1)) :
      K i j * (du i + Complex.I * A i * u) * (dv j - Complex.I * A j * v) =
        K i j * du i * dv j + K i j * A i * (Complex.I * (u * dv j)) -
        K i j * A j * (Complex.I * (du i * v)) + K i j * A i * A j * (u * v) := by
    linear_combination -K i j * A i * A j * u * v * Complex.I_sq
  simp_rw [hm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_sub, add_mul,
    Finset.sum_mul]
  have he : (∑ j, ∑ i, K i j * A j * (Complex.I * (du i * v))) =
      ∑ j, ∑ i, K i j * A i * (Complex.I * (du j * v)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro i hi
    rw [hK j i]
  rw [he]
  ring

namespace SignedMagneticReads

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [ChartedSpace (EuclideanHalfSpace (d + 1)) M]
  [IsManifold (𝓡∂ (d + 1)) ∞ M]
  {D : ProductBoundaryChart (d + 1) M} {g : Metric (d + 1) M} {A : Form (d + 1) M}
  {q : M → ℂ} {y₀ : E (d + 1)} (S : SignedMagneticReads D g A q y₀)

@[expose] def bulk (U V : E (d + 1) → ℂ) (y : E (d + 1)) : ℂ :=
  collarFormDensity (S.weightedInverse y) (S.magnetic y)
    ((S.density y : ℂ) * S.potential y) (U y) (V y)
    (fun i => partialD i U y) (fun i => partialD i V y)

theorem weightedInverse_symm (y : E (d + 1)) (i j : Fin (d + 1)) :
    S.weightedInverse y i j = S.weightedInverse y j i := by
  simp only [weightedInverse, Matrix.of_apply, S.inverse_symm y i j]

theorem greenPair_eq_bulk {μ : Measure M} (hμ : MetricVolume g μ)
    {u v : M → ℂ} (hu : ContMDiff (𝓡∂ (d + 1)) 𝓘(ℝ, ℂ) ∞ u)
    (hv : ContMDiff (𝓡∂ (d + 1)) 𝓘(ℝ, ℂ) ∞ v) (hs : tsupport u ⊆ D.coord.source)
    {U V : E (d + 1) → ℂ} (hU : tsupport U ⊆ Metric.ball y₀ S.r)
    (huR : EqOn U (u ∘ modelChartInverse D) (modelChartTarget D))
    (hvR : EqOn V (v ∘ modelChartInverse D) (modelChartTarget D)) :
    greenPair g μ A q u (dform u) v = ∫ y in G9.up, S.bulk U V y := by
  have hB (y : E (d + 1)) (hy : y ∈ Metric.ball y₀ S.r ∩ modelChartInterior D) :
      y ∈ Metric.ball y₀ S.r ∩ halfSpace (d + 1) :=
    ⟨hy.1, le_of_lt (show 0 < y 0 from hy.2.2)⟩
  have hR (y : E (d + 1)) (hy : y ∈ Metric.ball y₀ S.r ∩ modelChartInterior D) :
      S.density y = Real.sqrt (modelChartGram g D y).det := by
    rw [modelChartGram_eq_modelChartGramWithin g D hy.2]
    exact S.density_eq (hB y hy)
  have hK (y : E (d + 1)) (hy : y ∈ Metric.ball y₀ S.r ∩ modelChartInterior D) (i j) :
      S.weightedInverse y i j = (S.density y : ℂ) * ((modelChartGram g D y)⁻¹ i j : ℂ) := by
    rw [modelChartGram_eq_modelChartGramWithin g D hy.2]
    simp only [weightedInverse, Matrix.of_apply, S.inverse_eq (hB y hy)]
  have hA (y : E (d + 1)) (hy : y ∈ Metric.ball y₀ S.r ∩ modelChartInterior D) (i) :
      S.magnetic y i = modelChartMagnetic D A y i := by
    rw [modelChartMagnetic_eq_modelChartMagneticWithin D A hy.2]
    exact congrFun (S.magnetic_eq (hB y hy)) i
  have hvR' : EqOn V (v ∘ modelChartInverse D) (Metric.ball y₀ S.r ∩ halfSpace (d + 1)) :=
    hvR.mono (fun y hy => (modelChartTarget_eq D).symm ▸ ⟨S.ambient_sub hy.1, hy.2⟩)
  rw [greenPair_eq_signed_magneticFlux D hμ A q hu hv hs Metric.isOpen_ball S.ambient_sub
    hU huR hvR' (fun y hy => congrArg Complex.ofReal (hR y hy)) hK hA
    (fun y hy => S.potential_eq (hB y hy))]
  apply setIntegral_congr_fun G9.isOpen_up.measurableSet
  intro y _
  unfold bulk collarFormDensity magneticDensityFlux
  simp only [Finset.sum_mul, mul_assoc]

end SignedMagneticReads

end LocalCalderon.GlobalN1
