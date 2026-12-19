module
public import Proof.LocalCalderon.ENodeE1Errors
public import Proof.LocalCalderon.ENodeE3Support
public import Proof.LocalCalderon.CutReg
import Mathlib

/-! # E1 (errors): `ErrorsStmt` from cut regularity

`e12_errors_of_cutReg : CutRegStmt n → ErrorsStmt n`, and `e12_errors : ErrorsStmt n` with the
proved `cutReg`. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter TopologicalSpace LocalCalderon.Thm21
open scoped ContDiff Topology ENNReal

variable {n : ℕ}

/-- **E1** (errors), from cut regularity. -/
theorem e12_errors_of_cutReg (hcr : CutRegStmt n) : ErrorsStmt n := by
  intro hn K Kc θ₀ hθ
  obtain ⟨m₁, Cj, hcut⟩ := hcr hn K θ₀ hθ
  obtain ⟨m₂, hrs⟩ := e3_radius_small (n := n) K
  refine ⟨E12.e12Cc n Kc Cj, max m₁ m₂, fun m hm s hs S hstd N H' hext => ?_⟩
  have hsmall := hrs m (le_of_max_le_right hm) s hs S.C hstd.bounded
  obtain ⟨hreg, hbd⟩ := hcut m (le_of_max_le_left hm) s hs S.C hstd.bounded
  exact E12.e12_errors_core hn S hstd hθ hs hsmall hreg hbd hext

/-- **E1** (errors), with the proved cut regularity. -/
theorem e12_errors : ErrorsStmt n :=
  e12_errors_of_cutReg (cutReg n)

end LocalCalderon.Thm21.Geom
