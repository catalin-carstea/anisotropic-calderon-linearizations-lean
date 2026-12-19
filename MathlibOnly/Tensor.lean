module
public import MathlibOnly.Geometry

@[expose] public section
noncomputable section
namespace LocalCalderon.MathlibOnly
open Set MeasureTheory
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
local notation "J" => 𝓡∂ n
local notation "T" => TangentSpace (𝓡∂ n)
local notation "R" => 𝓘(ℝ, ℝ)

abbrev Tensor (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] :=
  ∀ x : M, TangentSpace (𝓡∂ n) x →L[ℝ] TangentSpace (𝓡∂ n) x →L[ℝ] ℝ

def tensorCoeff (k : Tensor n M) (p : M) (i j : Fin n) (y : E n) : ℝ :=
  k ((extChartAt J p).symm y) (frame p y i) (frame p y j)

def SymmetricL2 (k : Tensor n M) : Prop :=
  (∀ x v w, k x v w = k x w v) ∧
    ∀ (p : M) i j, LocalL2 (extChartAt J p).target (tensorCoeff k p i j)

def components (X : ∀ x : M, T x) (p : M) (a : Fin n) (y : E n) : ℝ :=
  let e := extChartAt J p
  (show E n from mfderiv J 𝓘(ℝ, E n) e (e.symm y) (X (e.symm y))) a

-- D i a represents ∂ᵢ Xᵃ. Coordinate 0 is transverse to the flat boundary.
def WeakGauge (g : Metric n M) (Γ : Set M) (k : Tensor n M) : Prop :=
  ∃ X : ∀ x : M, T x, ∀ p : M,
    let e := extChartAt J p
    let U := e.target
    let V := components X p
    ∃ D : Fin n → Fin n → E n → ℝ,
      (∀ a, LocalL2 U (V a)) ∧ (∀ i a, WeakPartial U i (V a) (D i a)) ∧
      ByParts U 0 (V 0) (D 0 0) ∧
      (∀ a, ByParts (interior U ∪ (U ∩ e.symm ⁻¹' Γ)) 0 (V a) (D 0 a)) ∧
      ∀ i j, ∀ᵐ y ∂volume.restrict (interior U),
        tensorCoeff k p i j y = ∑ a,
          (V a y * partialD a (fun z => coeff g p z i j) y +
           coeff g p y a j * D i a y + coeff g p y i a * D j a y)

def grad (g : Metric n M) (u : M → ℝ) (x : M) : T x :=
  ∑ i : Fin n, (∑ j, (gram g x)⁻¹ i j *
    (show ℝ from mfderiv J R u x (basisAt x j))) • basisAt x i

def variation (g : Metric n M) (k : Tensor n M) (u v : M → ℝ) (x : M) : ℝ :=
  let tr := ∑ i : Fin n, ∑ j : Fin n, (gram g x)⁻¹ i j * k x (basisAt x i) (basisAt x j)
  tr / 2 * g.inner x (grad g u x) (grad g v x) - k x (grad g u x) (grad g v x)

variable [MeasurableSpace M]

def HarmonicTest (g : Metric n M) (μ : Measure M) (Γ : Set M) (u : M → ℝ) : Prop :=
  ContMDiff J R ∞ u ∧ Supported (n := n) Γ u ∧
    ∀ v : M → ℝ, ContMDiff J R ∞ v → EqOn v 0 ((J).boundary M) →
      ∫ x, g.inner x (grad g u x) (grad g v x) ∂μ = 0

def Invisible (g : Metric n M) (μ : Measure M) (Γ : Set M) (k : Tensor n M) : Prop :=
  ∀ u v, HarmonicTest g μ Γ u → HarmonicTest g μ Γ v →
    ∫ x, variation g k u v x ∂μ = 0

end LocalCalderon.MathlibOnly
