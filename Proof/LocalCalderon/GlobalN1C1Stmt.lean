module

public import Proof.LocalCalderon.GlobalDefs

/-!
# N1.C1: statement of `exists_boundary_normal_chart`

A one-sided Riemannian boundary-normal chart: near `x ∈ Γ` there are a relatively open
half-neighbourhood `S = U ∩ {y 0 ≥ 0}` in the model `E n` and a smooth one-sided chart `φ : S → M`
with smooth left inverse, carrying the face `{y 0 = 0}` into `Γ` and the interior into the interior
of `M`, such that `φ^* g = dt² + h(x', t)` with `t = y 0` (coordinates `y = (t, x')`).
The normal parameter `t` is the `g`-distance to `∂M` (this is the content of the pair
`g(∂_t,∂_t) = 1`, `g(∂_t,∂_i) = 0` together with `φ({t = 0}) ⊆ ∂M`; the distance formulation is
a consequence and not part of this statement).
-/

@[expose] public section
noncomputable section
namespace LocalCalderon.GlobalN1
open Set MeasureTheory
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

/-- The closed half-space `{y | 0 ≤ y 0}` in the model `E n`; `y 0` is the normal coordinate `t`. -/
def halfSpace (n : ℕ) [NeZero n] : Set (E n) := {y | 0 ≤ y 0}

/-- Pullback of `g` along a one-sided coordinate map `φ` defined on `S ⊆ E n`
(one-sided derivative `mfderivWithin`). -/
def pullMetricWithin (g : Metric n M) (φ : E n → M) (S : Set (E n)) (y : E n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i k => g.inner (φ y) (mfderivWithin 𝓘(ℝ, E n) (𝓡∂ n) φ S y (axis i))
    (mfderivWithin 𝓘(ℝ, E n) (𝓡∂ n) φ S y (axis k))

/-- A boundary normal chart of `(M, g)` at `x ∈ Γ`, centered at `y₀` on the face `{t = 0}`. -/
structure BoundaryNormalChart (g : Metric n M) (Γ : Set M) (x : M) where
  U : Set (E n)
  φ : E n → M
  ψ : M → E n
  y₀ : E n
  isOpen_U : IsOpen U
  y₀_mem : y₀ ∈ U
  y₀_face : y₀ 0 = 0
  φ_y₀ : φ y₀ = x
  smooth_φ : ContMDiffOn 𝓘(ℝ, E n) (𝓡∂ n) ∞ φ (U ∩ halfSpace n)
  smooth_ψ : ContMDiffOn (𝓡∂ n) 𝓘(ℝ, E n) ∞ ψ (φ '' (U ∩ halfSpace n))
  left_inv : ∀ y ∈ U ∩ halfSpace n, ψ (φ y) = y
  isOpen_image : IsOpen (φ '' (U ∩ halfSpace n))
  face_mem_boundary : ∀ y ∈ U ∩ halfSpace n, y 0 = 0 → φ y ∈ (𝓡∂ n).boundary M
  face_mem_patch : ∀ y ∈ U ∩ halfSpace n, y 0 = 0 → φ y ∈ Γ
  interior_mem : ∀ y ∈ U ∩ halfSpace n, 0 < y 0 → φ y ∈ (𝓡∂ n).interior M
  /-- `g(∂_t, ∂_t) = 1`. -/
  normal_norm : ∀ y ∈ U ∩ halfSpace n, pullMetricWithin g φ (U ∩ halfSpace n) y 0 0 = 1
  /-- `g(∂_t, ∂_i) = 0` (Gauss lemma). -/
  normal_orth : ∀ y ∈ U ∩ halfSpace n, ∀ i, i ≠ 0 →
    pullMetricWithin g φ (U ∩ halfSpace n) y 0 i = 0
  /-- `h(x', t)` is smooth up to `t = 0`. -/
  smooth_h : ∀ i k, ContDiffOn ℝ ∞ (fun y => pullMetricWithin g φ (U ∩ halfSpace n) y i k)
    (U ∩ halfSpace n)

/-- C1. Existence of boundary normal charts. -/
def ExistsBoundaryNormalChartStmt (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] : Prop :=
  ∀ (g : Metric n M) (Γ : Set M), Patch n Γ → ∀ x ∈ Γ, Nonempty (BoundaryNormalChart g Γ x)

end LocalCalderon.GlobalN1
