module

public import Proof.LocalCalderon.Thm21Defs
public import TauCeti.Analysis.Sobolev.Wkp.InteriorMorrey
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open Set MeasureTheory TopologicalSpace TauCeti TauCeti.MeasureTheory
open scoped ENNReal

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The value and first derivative of a real (W^{2,p}) function have a uniform
bound on compact subsets when (p>n). The constant works for every function. -/
theorem norm_first_jet_le_wkp (hn : 0 < n) (hp : (n : ℝ≥0∞) < p)
    {Ω : Opens (E n)} {K : Set (E n)} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C > (0 : ℝ), ∀ (u : Wkp (volume : Measure (E n)) Ω p 2), ∀ x ∈ K,
      ‖preciseRepresentative volume (Wkp.value 2 u) x‖ +
        ‖fderiv ℝ (preciseRepresentative volume (Wkp.value 2 u)) x‖ ≤ C * ‖u‖ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial (E n) := inferInstance
  have hp' : (Module.finrank ℝ (E n) : ℝ≥0∞) < p := by
    rwa [finrank_euclideanSpace_fin]
  obtain ⟨D, hD, hval⟩ := W1p.exists_forall_norm_preciseRepresentative_le_of_isCompact
    (mu := volume) hp' hK hKΩ
  refine ⟨D + D * Real.sqrt 2, by positivity, fun u x hx => ?_⟩
  have hv : ‖preciseRepresentative volume (Wkp.value 2 u) x‖ ≤ D * ‖u‖ := by
    rw [Wkp.value_succ 1, Wkp.value_one]
    exact (hval (Wkp.lowerOrder 1 u) x hx).trans
      (mul_le_mul_of_nonneg_left (Wkp.norm_lowerOrder_le 1 u) hD.le)
  have hd : ‖fderiv ℝ (preciseRepresentative volume (Wkp.value 2 u)) x‖ ≤ D * Real.sqrt 2 * ‖u‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    rw [Wkp.fderiv_preciseRepresentative_apply hp' u v (hKΩ hx)]
    have hnL := Wkp.norm_lineDerivL_apply_le (mu := volume) (Omega := Ω) (p := p) v
    calc
      _ ≤ D * ‖Wkp.lineDerivL v 1 u‖ := by
        rw [Wkp.value_one]
        exact hval (Wkp.lineDerivL v 1 u) x hx
      _ ≤ D * (Real.sqrt 2 * ‖v‖ * ‖u‖) := mul_le_mul_of_nonneg_left (hnL 1 u) hD.le
      _ = _ := by ring
  rw [add_mul]
  exact add_le_add hv hd

end LocalCalderon.Thm21.GB
