module

public import Proof.LocalCalderon.ENodeE7
import Mathlib

/-! # E7 `contact` (integration)

`ContactStmt` follows from `contact_sym` (enodes-e7-2) using the `CaseI.symm` field added on
2026-12-19 (see the comment on `CaseI.symm` in ENodeDefs). -/

@[expose] public section

namespace LocalCalderon.Thm21.Geom.E7

variable {n : ℕ}

theorem contact : ContactStmt n := by
  intro hn K Kc
  obtain ⟨m₀, h⟩ := contact_sym (n := n) hn K Kc
  exact ⟨m₀, fun m hm hev Cm' Fs sq hStd hC hsq hTB =>
    h m hm hev Cm' Fs sq hStd hC (fun j a x hx i k => (Fs j).symm a x hx i k) hsq hTB⟩

end LocalCalderon.Thm21.Geom.E7
