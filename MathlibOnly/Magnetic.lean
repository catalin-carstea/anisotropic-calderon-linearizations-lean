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
local notation "C" => 𝓘(ℝ, ℂ)
local notation "R" => 𝓘(ℝ, ℝ)

abbrev Form (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] :=
  ∀ x : M, TangentSpace (𝓡∂ n) x →L[ℝ] ℂ

def SmoothForm (A : Form n M) : Prop :=
  ∀ p : M, ∀ i : Fin n, ContDiffOn ℝ ∞
    (fun y => A ((extChartAt J p).symm y) (frame p y i)) (extChartAt J p).target

def TestTrace (n : ℕ) [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] (Γ : Set M) (h : M → ℂ) : Prop :=
  ContMDiff (𝓡∂ n) C ∞ h ∧ Supported (n := n) Γ h

-- u and Du are representatives, h is any smooth lift of their Dirichlet trace.
def H2Trace (u : M → ℂ) (Du : Form n M) (h : M → ℂ) : Prop :=
  ∀ p : M,
    let e := extChartAt J p
    let d := fun i y => Du (e.symm y) (frame p y i)
    LocalL2 e.target (u ∘ e.symm) ∧
    (∀ i, WeakPartial e.target i (u ∘ e.symm) (d i) ∧
      ∀ j, ∃ w, WeakPartial e.target j (d i) w) ∧
    ByParts e.target 0 (fun y => u (e.symm y) - h (e.symm y))
      (fun y => d 0 y - (show ℂ from mfderiv J C h (e.symm y) (frame p y 0)))

variable [MeasurableSpace M]

-- The second magnetic differential has the opposite sign, without conjugation.
def greenPair (g : Metric n M) (μ : Measure M) (A : Form n M) (q u : M → ℂ)
    (Du : Form n M) (v : M → ℂ) : ℂ :=
  ∫ x, ((∑ i : Fin n, ∑ j : Fin n, (((gram g x)⁻¹ i j : ℝ) : ℂ) *
    (Du x (basisAt x i) + Complex.I * A x (basisAt x i) * u x) *
    ((show ℂ from mfderiv J C v x (basisAt x j)) - Complex.I * A x (basisAt x j) * v x))
    + q x * u x * v x) ∂μ

def SolutionWithTrace (g : Metric n M) (μ : Measure M) (Γ : Set M)
    (A : Form n M) (q u : M → ℂ) (Du : Form n M) (h : M → ℂ) : Prop :=
  TestTrace n Γ h ∧ H2Trace u Du h ∧
  ∀ v : M → ℂ, ContMDiff J C ∞ v → EqOn v 0 ((J).boundary M) →
    greenPair g μ A q u Du v = 0

def ProductAnnihilator (g : Metric n M) (μ : Measure M) (Γ : Set M)
    (A₁ A₂ : Form n M) (q₁ q₂ f : M → ℂ) : Prop :=
  ∀ u Du h v Dv l,
    SolutionWithTrace g μ Γ (-A₁) q₁ u Du h →
    SolutionWithTrace g μ Γ A₂ q₂ v Dv l →
    ∫ x, f x * u x * v x ∂μ = 0

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace n) N]
  [IsManifold (𝓡∂ n) ∞ N] [MeasurableSpace N]

-- Only values on the patch matter. The inverse is smooth there as well.
def PatchMap (n : ℕ) [NeZero n] {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace n) M] [ChartedSpace (EuclideanHalfSpace n) N]
    (Γ : Set M) (Δ : Set N) (ι : M → N) : Prop :=
  BijOn ι Γ Δ ∧ ContMDiffOn (𝓡∂ n) (𝓡∂ n) ∞ ι Γ ∧
    ∃ ψ : N → M, LeftInvOn ψ ι Γ ∧ ContMDiffOn (𝓡∂ n) (𝓡∂ n) ∞ ψ Δ

-- Equality of Neumann densities by duality with all matching test traces.
def DataInclusion (g : Metric n M) (g' : Metric n N) (μ : Measure M) (ν : Measure N)
    (Γ : Set M) (Δ : Set N) (ι : M → N) (A : Form n M) (A' : Form n N)
    (q : M → ℂ) (q' : N → ℂ) : Prop :=
  ∀ u Du h, SolutionWithTrace g μ Γ A q u Du h →
    ∃ v Dv l, SolutionWithTrace g' ν Δ A' q' v Dv l ∧ EqOn h (l ∘ ι) Γ ∧
      ∀ a b, TestTrace n Γ a → TestTrace n Δ b → EqOn a (b ∘ ι) Γ →
        greenPair g μ A q u Du a = greenPair g' ν A' q' v Dv b

-- Flux J g^{ij} ∂_j c in a fixed chart.
def flux (g : Metric n M) (c : M → ℝ) (p : M) (i : Fin n) (y : E n) : ℝ :=
  let e := extChartAt J p
  Real.sqrt (coeff g p y).det * ∑ j, (coeff g p y)⁻¹ i j *
    (show ℝ from mfderiv J R c (e.symm y) (frame p y j))

def laplace (g : Metric n M) (c : M → ℝ) (p : M) : ℝ :=
  let y := extChartAt J p p
  (∑ i, fderivWithin ℝ (flux g c p i) (range J) y (axis i)) /
    Real.sqrt (coeff g p y).det

def Gauges (g : Metric n M) (g' : Metric n N) (Γ : Set M) (ι : M → N)
    (A : Form n M) (A' : Form n N) (q : M → ℂ) (q' : N → ℂ) : Prop :=
  ∃ (Φ : M ≃ₘ⟮J, J⟯ N) (c : M → ℝ) (κ : M → ℂ),
    EqOn Φ ι Γ ∧ ContMDiff J R ∞ c ∧ ContMDiff J C ∞ κ ∧
    (∀ x, 0 < c x ∧ κ x ≠ 0) ∧ EqOn c 1 Γ ∧ EqOn κ 1 Γ ∧
    (∀ x ∈ Γ, flux g c x 0 (extChartAt J x x) = 0) ∧
    ∀ x : M,
      (∀ v w : T x, g'.inner (Φ x) (mfderiv J J Φ x v) (mfderiv J J Φ x w) =
        c x ^ (4 / ((n : ℝ) - 2)) * g.inner x v w) ∧
      (∀ v : T x, A' (Φ x) (mfderiv J J Φ x v) =
        A x v - Complex.I * (κ x)⁻¹ * (show ℂ from mfderiv J C κ x v)) ∧
      q' (Φ x) = ((c x ^ (-((n : ℝ) + 2) / ((n : ℝ) - 2)) : ℝ) : ℂ) *
        (-(laplace g c x : ℂ) + q x * c x)

end LocalCalderon.MathlibOnly
