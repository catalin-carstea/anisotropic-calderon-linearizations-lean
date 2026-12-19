module

public import Proof.LocalCalderon.CollarF1EnergyWeights
public import Proof.LocalCalderon.CollarF1ProductTangential
public import Proof.LocalCalderon.CollarF1Conformal

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Energy

open LocalCalderon.Thm21 Set MeasureTheory
open scoped ContDiff ENNReal
variable {n : ℕ}

def principalGradientSq (h : MetricField n) (u : P n → ℝ) (p : P n) : ℝ :=
  gInner h p.1 (dxGrad h u p) (dxGrad h u p) + gInner h p.2 (dyGrad h u p) (dyGrad h u p)

def principalEnergyDensity (C : Collar n) (m : ℕ) (s : ℝ) (u : P n → ℂ) (p : P n) : ℝ :=
  let h := C.h m s 0
  let g := C.h m s 1
  let ρ := Jg h p.1 * Jg g p.2
  C.W₀ m s p * ρ * (C.r m s p.2 ^ 2 * C.β m s p.2) *
    (principalGradientSq h (fun q => (u q).re) p +
      principalGradientSq h (fun q => (u q).im) p +
      (C.ell m s p)⁻¹ ^ 2 * ‖u p‖ ^ 2)

def principalLaplaceDensity (C : Collar n) (m : ℕ) (s : ℝ) (u : P n → ℂ) (p : P n) : ℝ :=
  let h := C.h m s 0
  let g := C.h m s 1
  let ρ := Jg h p.1 * Jg g p.2
  C.W₀ m s p * ρ *
    (‖lapComplex h (fun x => u (x, p.2)) p.1‖ ^ 2 +
      ‖lapComplex g (fun y => u (p.1, y)) p.2‖ ^ 2)

/-- The smooth estimate in the conformal metrics before returning to the normalized equations. -/
def PrincipalProductEnergy (n : ℕ) : Prop :=
  ∀ (_hn : 2 ≤ n) (K : ℕ → ℝ) (Cmb : ℝ),
    ∃ D : ℝ, ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1,
      ∀ C : Collar n, C.Bounded K → C.MetricBound Cmb m s →
        ∀ (u : P n → ℂ), ContDiff ℝ ∞ u → HasCompactSupport u →
          tsupport u ⊆ energyOuter C m s →
          (∫⁻ p in C.Ωs m s, ENNReal.ofReal (principalEnergyDensity C m s u p)) ≤
            ENNReal.ofReal D * ∫⁻ p in C.Ωs m s, ENNReal.ofReal (principalLaplaceDensity C m s u p)

end LocalCalderon.Thm21.Geom.Energy
