module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Distribution.TestFunction

@[expose] public section
noncomputable section
namespace LocalCalderon.MathlibOnly
open Set MeasureTheory
open scoped ContDiff Distributions Manifold Topology

-- Adapted from CalderonN.Coordinates and CalderonPatch.Energy (one-patch project).
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
def axis {n : ℕ} (i : Fin n) : E n := EuclideanSpace.single i 1

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

local notation "J" => 𝓡∂ n
local notation "T" => TangentSpace (𝓡∂ n)

abbrev Metric (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) 1 M] :=
  Bundle.ContMDiffRiemannianMetric (𝓡∂ n) ∞ (E n) (fun x : M => TangentSpace (𝓡∂ n) x)

def frame (p : M) (y : E n) (i : Fin n) : T ((extChartAt J p).symm y) :=
  mfderivWithin 𝓘(ℝ, E n) J (extChartAt J p).symm (range J) y (axis i)

def coeff (g : Metric n M) (p : M) (y : E n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => g.inner ((extChartAt J p).symm y) (frame p y i) (frame p y j)

def MetricVolume [MeasurableSpace M] (g : Metric n M) (μ : Measure M) : Prop :=
  ∀ p : M, let e := extChartAt J p
           (μ.restrict e.source).map e = (volume.restrict e.target).withDensity
             (fun y => ENNReal.ofReal (Real.sqrt (coeff g p y).det))

def Patch (n : ℕ) [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] (Γ : Set M) : Prop :=
  Γ.Nonempty ∧ Γ ⊆ (𝓡∂ n).boundary M ∧ IsOpen ((↑) ⁻¹' Γ : Set ((𝓡∂ n).boundary M))

def Supported {F : Type*} [Zero F] (Γ : Set M) (u : M → F) : Prop :=
  tsupport (fun x : (J).boundary M => u x) ⊆ ((↑) ⁻¹' Γ)

-- TangentSpace uses the preferred chart at x as its underlying vector space.
def basisAt (x : M) (i : Fin n) : T x := (axis i : E n)

def gram (g : Metric n M) (x : M) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => g.inner x (basisAt x i) (basisAt x j)

def partialD {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin n) (u : E n → F) (y : E n) : F := fderiv ℝ u y (axis i)

def LocalL2 {F : Type*} [NormedAddCommGroup F] (U : Set (E n)) (u : E n → F) : Prop :=
  ∀ K ⊆ U, IsCompact K → MemLp u 2 (volume.restrict K)

-- Test against ambient functions avoiding only the excluded part of the half-space.
-- With the open interior as D this is weak differentiation. Including a face
-- in D imposes zero trace there through the missing boundary term.
def ByParts {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : Set (E n)) (i : Fin n) (u v : E n → F) : Prop :=
  ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ∩ range J ⊆ D →
      (∫ y in D, partialD i φ y • u y) = -(∫ y in D, φ y • v y)

/--
A coordinate weak partial derivative on the open interior of the chart, with
the derivative square-integrable on compact subsets of the relative target.
The complete codomain and both local-integrability conditions ensure that the
test identity represents a weak derivative.

The test-function formulation is adapted from Tau Ceti's
`HasWeakLineDerivOn` (copyright 2026 The Tau Ceti contributors, Apache 2.0).
Its equivalence to the released definition is proved in `MathlibOnly.Equivalence`.
-/
def WeakPartial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Set (E n)) (i : Fin n) (u v : E n → F) : Prop :=
  LocalL2 U v ∧ CompleteSpace F ∧ LocallyIntegrableOn u (interior U) volume ∧
    LocallyIntegrableOn v (interior U) volume ∧
    ∀ φ : 𝓓(⟨interior U, isOpen_interior⟩, ℝ),
      (∫ y, lineDeriv ℝ (φ : E n → ℝ) y (axis i) • u y) =
        -(∫ y, (φ : E n → ℝ) y • v y)

end LocalCalderon.MathlibOnly
