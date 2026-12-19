module

public import Proof.LocalCalderon.ENodeC8Dirichlet
public import Proof.LocalCalderon.Thm21Cross
import Proof.LocalCalderon.InhomBall
import Proof.LocalCalderon.PropGermJoint
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.C8
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped ENNReal
open LocalCalderon LocalCalderon.Thm21 Src

variable {n : ℕ}

/-- The domains and observation sets in a two-variable crossing. -/
structure CrossPlan (n : ℕ) where
  Ω₁ : Set (E n)
  Ω₂ : Set (E n)
  S₁ : Set (E n)
  S₂ : Set (E n)
  O₁ : Set (E n)
  O₂ : Set (E n)
  open₁ : IsOpen Ω₁
  open₂ : IsOpen Ω₂
  bd₁ : Bornology.IsBounded Ω₁
  bd₂ : Bornology.IsBounded Ω₂
  conn₁ : IsConnected Ω₁
  conn₂ : IsConnected Ω₂
  sOpen₁ : IsOpen S₁
  sOpen₂ : IsOpen S₂
  oOpen₁ : IsOpen O₁
  oOpen₂ : IsOpen O₂
  sSub₁ : S₁ ⊆ Ω₁
  sSub₂ : S₂ ⊆ Ω₂
  oSub₁ : O₁ ⊆ Ω₁
  oSub₂ : O₂ ⊆ Ω₂

namespace CrossPlan

def input (X : CrossPlan n) : Set (P n) := (X.Ω₁ ×ˢ X.S₂) ∪ (X.S₁ ×ˢ X.Ω₂)
def output (X : CrossPlan n) : Set (P n) := X.O₁ ×ˢ X.O₂

/-- Apply the crossing lemma after subtracting a particular solution. The input
may lie in a compact subset of the known region, with the output extending past it. -/
theorem run (X : CrossPlan n) {L₁ L₂ : Op n} {U : Opens (E n)} {src : P n → ℂ}
    (h₁ : L₁.Admissible U) (h₂ : L₂.Admissible U)
    (hU₁ : X.Ω₁ ⊆ U) (hU₂ : X.Ω₂ ⊆ U) (hsep : X.Ω₁ ×ˢ X.Ω₂ ⊆ UU U)
    {σ₁ σ₂ : ℝ} (hσ₁ : σ₁ ∈ Ioo (0 : ℝ) 1) (hσ₂ : σ₂ ∈ Ioo (0 : ℝ) 1)
    (hσ : 1 < σ₁ + σ₂) (hI₁ : Interp L₁.appT X.Ω₁ X.S₁ X.O₁ σ₁)
    (hI₂ : Interp L₂.app X.Ω₂ X.S₂ X.O₂ σ₂)
    {P₀ F : P n → ℂ} (hP : WeakSrc L₁ L₂ src (X.Ω₁ ×ˢ X.Ω₂) P₀)
    {C : Set (P n)} (hC : IsCompact C) (hinput : X.input ⊆ C)
    (hPLp : MemLp P₀ 2 (volume.restrict (X.Ω₁ ×ˢ X.Ω₂)))
    {D : Set (P n)} (hCD : C ⊆ D) (hF : WeakSrc L₁ L₂ src D F) :
    ∃ F' : P n → ℂ, WeakSrc L₁ L₂ src X.output F' ∧
      F' =ᵐ[volume.restrict (X.output ∩ X.input)] F := by
  obtain ⟨K, hK⟩ := crossExtension (L₁ := L₁) (L₂ := L₂) X.Ω₁ X.Ω₂ X.S₁ X.S₂ X.O₁ X.O₂
    (Inhom.admissible_subset h₁ hU₁) (Inhom.admissible_subset h₂ hU₂)
    X.open₁ X.open₂ X.bd₁ X.bd₂ X.conn₁ X.conn₂
    X.sOpen₁ X.sOpen₂ X.oOpen₁ X.oOpen₂ X.sSub₁ X.sSub₂ X.oSub₁ X.oSub₂
    σ₁ σ₂ hσ₁ hσ₂ hσ hI₁ hI₂
  have hinputSub : X.input ⊆ X.Ω₁ ×ˢ X.Ω₂ :=
    union_subset (prod_mono subset_rfl X.sSub₂) (prod_mono X.sSub₁ subset_rfl)
  have hsub := weakSrc_sub h₁ h₂ (hinputSub.trans hsep)
    (weakSrc_mono hF (hinput.trans hCD)) (weakSrc_mono hP hinputSub)
  have hfLp := (hF.1 C hCD hC).mono_measure (Measure.restrict_mono hinput le_rfl)
  have hpLp := hPLp.mono_measure (Measure.restrict_mono hinputSub le_rfl)
  have hp := hfLp.sub hpLp
  have hbound : eLpNorm (F - P₀) 2 (volume.restrict X.input) ≤
      ENNReal.ofReal (eLpNorm (F - P₀) 2 (volume.restrict X.input)).toReal := by
    rw [ENNReal.ofReal_toReal hp.eLpNorm_ne_top]
  obtain ⟨Q, hQ, -, hQeq⟩ := hK (F - P₀) _ ENNReal.toReal_nonneg hsub hbound
  have hOsub : X.output ⊆ X.Ω₁ ×ˢ X.Ω₂ := prod_mono X.oSub₁ X.oSub₂
  refine ⟨P₀ + Q, weakSrc_add h₁ h₂ (hOsub.trans hsep) (weakSrc_mono hP hOsub) hQ, ?_⟩
  filter_upwards [hQeq] with p hp
  simp [hp]

end CrossPlan
end LocalCalderon.Thm21.Geom.C8
