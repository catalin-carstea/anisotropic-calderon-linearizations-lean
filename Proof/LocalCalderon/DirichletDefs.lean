module
public import Proof.LocalCalderon.Magnetic

/-! Integrator-owned shared vocabulary for the global Dirichlet theory on `M`.
Workers must not edit this file. -/

@[expose] public section
noncomputable section
namespace LocalCalderon
open Set MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
open Filter

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
local notation "J" => 𝓡∂ n

/-- First-order Sobolev data with zero Dirichlet trace, read in every preferred chart.
This is the first-order part of `H2Trace u Du 0`. -/
def H1Zero (u : M → ℂ) (Du : Form n M) : Prop :=
  ∀ p : M,
    let e := extChartAt J p
    let d := fun i y => Du (e.symm y) (frame p y i)
    LocalL2 e.target (u ∘ e.symm) ∧ (∀ i, WeakPartial e.target i (u ∘ e.symm) (d i)) ∧
    ByParts e.target 0 (u ∘ e.symm) (d 0)

variable [MeasurableSpace M]

/-- Weak solution of the Dirichlet problem `P_{g,A,q} u = F` in `M`, `u = 0` on `∂M`,
tested in the unconjugated pairing `greenPair`. The transpose of `P_{g,A,q}` in this
pairing is `P_{g,-A,q}`. -/
def WeakDirichlet (g : Metric n M) (μ : Measure M) (A : Form n M) (q u : M → ℂ)
    (Du : Form n M) (F : M → ℂ) : Prop :=
  H1Zero u Du ∧ ∀ v : M → ℂ, ContMDiff J 𝓘(ℝ, ℂ) ∞ v → EqOn v 0 ((J).boundary M) →
    greenPair g μ A q u Du v = ∫ x, F x * v x ∂μ

/-- The Fredholm alternative (index zero) for the magnetic Dirichlet problem. -/
def DirichletFredholm (g : Metric n M) (μ : Measure M) (A : Form n M) (q : M → ℂ) : Prop :=
  ∃ (k : ℕ) (z w : Fin k → M → ℂ) (Dz Dw : Fin k → Form n M),
    -- kernel of the forward problem
    (∀ i, WeakDirichlet g μ A q (z i) (Dz i) 0) ∧
    (∀ c : Fin k → ℂ, (fun x => ∑ i, c i * z i x) =ᵐ[μ] 0 → c = 0) ∧
    (∀ u Du, WeakDirichlet g μ A q u Du 0 →
      ∃ c : Fin k → ℂ, u =ᵐ[μ] fun x => ∑ i, c i * z i x) ∧
    -- kernel of the transpose problem, of the same dimension
    (∀ i, WeakDirichlet g μ (-A) q (w i) (Dw i) 0) ∧
    (∀ c : Fin k → ℂ, (fun x => ∑ i, c i * w i x) =ᵐ[μ] 0 → c = 0) ∧
    (∀ v Dv, WeakDirichlet g μ (-A) q v Dv 0 →
      ∃ c : Fin k → ℂ, v =ᵐ[μ] fun x => ∑ i, c i * w i x) ∧
    -- solvability
    ∀ F : M → ℂ, MemLp F 2 μ →
      ((∃ u Du, WeakDirichlet g μ A q u Du F) ↔ ∀ i, ∫ x, F x * w i x ∂μ = 0)

/-- Pointwise squared metric norm `g^{ij} Du(bᵢ) conj(Du(bⱼ))` of a complex form. -/
def formNormSq (g : Metric n M) (Du : Form n M) (x : M) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (gram g x)⁻¹ i j *
    (Du x (basisAt x i) * (starRingEnd ℂ) (Du x (basisAt x j))).re

/-- Rellich compactness on `M`: bounded `H1Zero` data have an `L²`-convergent subsequence. -/
def ManifoldRellich (g : Metric n M) (μ : Measure M) : Prop :=
  ∀ (u : ℕ → M → ℂ) (Du : ℕ → Form n M) (C : ℝ≥0∞), C ≠ ⊤ →
    (∀ k, H1Zero (u k) (Du k)) →
    (∀ k, ∫⁻ x, ENNReal.ofReal (‖u k x‖ ^ 2 + formNormSq g (Du k) x) ∂μ ≤ C) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : M → ℂ, MemLp v 2 μ ∧
      Tendsto (fun k => eLpNorm (u (φ k) - v) 2 μ) atTop (𝓝 0)

end LocalCalderon
