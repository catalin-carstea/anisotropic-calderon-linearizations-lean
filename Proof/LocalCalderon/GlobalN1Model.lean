module

public import Proof.LocalCalderon.GlobalDefs
public import Proof.LocalCalderon.GlobalN1Algebra

@[expose] public section
noncomputable section
namespace LocalCalderon.GlobalN1
open Set MeasureTheory
open scoped ContDiff Manifold Topology

/-! # N1: boundary-normal model vocabulary and the `pair_boundary` interface (definitions only). -/

/-- Boundary-normal model: tangential dimension `d`, `g = dt² + h(x',t)`, `A = A_∥ + 0·dt`. -/
structure Collar (d : ℕ) where
  h : (Fin d → ℝ) → ℝ → Matrix (Fin d) (Fin d) ℝ
  a : (Fin d → ℝ) → ℝ → Fin d → ℂ
  q : (Fin d → ℝ) → ℝ → ℂ
  h_smooth : ∀ i j, ContDiff ℝ ∞ (fun p : (Fin d → ℝ) × ℝ => h p.1 p.2 i j)
  a_smooth : ∀ i, ContDiff ℝ ∞ (fun p : (Fin d → ℝ) × ℝ => a p.1 p.2 i)
  q_smooth : ContDiff ℝ ∞ (fun p : (Fin d → ℝ) × ℝ => q p.1 p.2)
  h_pos : ∀ x t, 0 ≤ t → (h x t).PosDef

namespace Collar
variable {d : ℕ} (C : Collar d)

/-- Normal jet at `t = 0` of a coefficient. -/
def jet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : (Fin d → ℝ) → ℝ → V) (m : ℕ) (x : Fin d → ℝ) : V := iteratedDeriv m (F x) 0

/-- `√det h`. -/
def vol (x : Fin d → ℝ) (t : ℝ) : ℝ := Real.sqrt (C.h x t).det

/-- The bilinear pairing `B(w,z)` of TeX 1771 in boundary normal coordinates. -/
def pairing (w z : (Fin d → ℝ) × ℝ → ℂ) : ℂ :=
  ∫ p : (Fin d → ℝ) × ℝ in {p | 0 ≤ p.2},
    (C.vol p.1 p.2 : ℂ) *
      ((∑ i, ∑ j, (((C.h p.1 p.2)⁻¹ i j : ℝ) : ℂ) *
          (fderiv ℝ w p (((Pi.single i (1:ℝ), (0:ℝ)) : (Fin d → ℝ) × ℝ)) + Complex.I * C.a p.1 p.2 i * w p) *
          (fderiv ℝ z p (((Pi.single j (1:ℝ), (0:ℝ)) : (Fin d → ℝ) × ℝ)) - Complex.I * C.a p.1 p.2 j * z p))
        + deriv (fun t => w (p.1, t)) p.2 * deriv (fun t => z (p.1, t)) p.2
        + C.q p.1 p.2 * w p * z p)

end Collar

open LocalCalderon.Global in
variable (n : ℕ) [NeZero n] (M N : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace n) N] in
/-- N1.S5. `pair_boundary` (TeX 1750), weak form. -/
def PairBoundaryStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] [IsManifold (𝓡∂ n) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N] [MeasurableSpace N] [BorelSpace N],
  ∀ (hn : 3 ≤ n)
    (g : Metric n M) (g' : Metric n N) (μ : Measure M) (ν : Measure N)
    (hμ : MetricVolume g μ) (hν : MetricVolume g' ν)
    (Γ : Set M) (Δ : Set N) (hΓ : Patch n Γ) (hΔ : Patch n Δ)
    (ι : M → N) (hι : PatchMap n Γ Δ ι)
    (A : Form n M) (A' : Form n N) (hA : SmoothForm A) (hA' : SmoothForm A')
    (q : M → ℂ) (q' : N → ℂ) (hq : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℂ) ∞ q) (hq' : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℂ) ∞ q')
    (hD : DataInclusion g g' μ ν Γ Δ ι A A' q q')
    (u : M → ℂ) (Du : Form n M) (h : M → ℂ) (hu : SolutionWithTrace g μ Γ A q u Du h)
    (v : N → ℂ) (Dv : Form n N) (l : N → ℂ) (hv : SolutionWithTrace g' ν Δ (-A') q' v Dv l)
    (a : M → ℂ) (b : N → ℂ), TestTrace n Γ a → TestTrace n Δ b →
    EqOn a (l ∘ ι) Γ → EqOn h (b ∘ ι) Γ →
    greenPair g μ A q u Du a = greenPair g' ν (-A') q' v Dv b

end LocalCalderon.GlobalN1
