module

public import Proof.LocalCalderon.InteriorH2Energy
import Mathlib

/-! Mollifier family and `L²` convergence of the data of the mollified equation. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.IH
open MeasureTheory Set Filter Topology
open scoped ContDiff Convolution ComplexConjugate ENNReal

variable {n : ℕ}

/-- A bump of outer radius `δ/(j+2)`, inner radius half of that. -/
def bumpSeq (δ : ℝ) (hδ : 0 < δ) (j : ℕ) : ContDiffBump (0 : E n) where
  rIn := δ / (2 * (j + 2))
  rOut := δ / (j + 2)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have : (0 : ℝ) < j + 2 := by positivity
    rw [div_lt_div_iff₀ (by positivity) this]; nlinarith

theorem bumpSeq_rOut (δ : ℝ) (hδ : 0 < δ) (j : ℕ) : (bumpSeq (n := n) δ hδ j).rOut = δ / (j + 2) := rfl

theorem bumpSeq_ratio (δ : ℝ) (hδ : 0 < δ) (j : ℕ) :
    (bumpSeq (n := n) δ hδ j).rOut / (bumpSeq (n := n) δ hδ j).rIn = 2 := by
  simp only [bumpSeq]
  have : (0 : ℝ) < j + 2 := by positivity
  field_simp

theorem bumpSeq_tendsto (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun j : ℕ => (bumpSeq (n := n) δ hδ j).rOut) atTop (𝓝 0) := by
  simp only [bumpSeq_rOut]
  have h : Tendsto (fun j : ℕ => (j : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  simpa using (tendsto_const_nhds (x := δ)).div_atTop h

theorem bumpSeq_rOut_le (δ : ℝ) (hδ : 0 < δ) (j : ℕ) : (bumpSeq (n := n) δ hδ j).rOut ≤ δ := by
  rw [bumpSeq_rOut]
  have : (1 : ℝ) ≤ j + 2 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  calc δ / (j + 2) ≤ δ / 1 := by gcongr
    _ = δ := div_one δ

/-- Mollifier kernel number `j`. -/
abbrev kern (δ : ℝ) (hδ : 0 < δ) (j : ℕ) : E n → ℝ := (bumpSeq δ hδ j).normed volume

theorem kern_smooth (δ : ℝ) (hδ : 0 < δ) (j : ℕ) : ContDiff ℝ ∞ (kern (n := n) δ hδ j) :=
  (bumpSeq δ hδ j).contDiff_normed

theorem kern_compact (δ : ℝ) (hδ : 0 < δ) (j : ℕ) : HasCompactSupport (kern (n := n) δ hδ j) :=
  (bumpSeq δ hδ j).hasCompactSupport_normed

theorem tendsto_mol {δ : ℝ} (hδ : 0 < δ) {g : E n → ℂ} (hg : MemLp g 2 volume) :
    Tendsto (fun j => eLpNorm (mol (kern δ hδ j) g - g) 2 volume) atTop (𝓝 0) :=
  TauCeti.tendsto_eLpNorm_normed_convolution_sub (by norm_num) (bumpSeq_tendsto δ hδ) hg

theorem tendsto_cm {m : E n → Matrix (Fin n) (Fin n) ℝ} (hm : MCoef m) {δ : ℝ} (hδ : 0 < δ)
    {v : E n → ℂ} (hv : MemLp v 2 volume) (i k : Fin n) :
    Tendsto (fun j => eLpNorm (cm m (kern δ hδ j) v i k -
      fun x => ((d1 (fun z => m z i k) k x : ℝ) : ℂ) * v x) 2 volume) atTop (𝓝 0) := by
  set a : E n → ℂ →L[ℝ] ℂ := fun y => (m y i k) • ContinuousLinearMap.id ℝ ℂ with ha
  have hsm : ContDiff ℝ ∞ a := (hm.smooth i k).smul contDiff_const
  have hc : HasCompactSupport a := (hm.compact i k).comp_left (g := fun t : ℝ => t • ContinuousLinearMap.id ℝ ℂ) (by ext z; simp)
  obtain ⟨K, hK⟩ := hsm.lipschitzWith_of_hasCompactSupport hc (by simp)
  have := TauCeti.tendsto_eLpNorm_mollifierCommutator_sub (μ := volume) (p := 2) (by norm_num)
    (hsm.of_le (by exact_mod_cast le_top)) hK (bumpSeq_tendsto δ hδ) (bumpSeq_ratio δ hδ) hv (axis k)
  refine this.congr fun j => ?_
  congr 1
  funext x
  rw [Pi.sub_apply, TauCeti.mollifierCommutator_apply]
  have hd : DifferentiableAt ℝ (fun z => m z i k) x := (hm.smooth i k).differentiable (by simp) x
  simp only [Pi.sub_apply, cm, d1, a]
  have h2 := (hd.hasFDerivAt.smul_const (ContinuousLinearMap.id ℝ ℂ)).fderiv
  have e1 : (fun y => (m y i k • ContinuousLinearMap.id ℝ ℂ) (v y)) = fun y => (m y i k : ℂ) * v y := by
    funext y; simp [Complex.real_smul]
  rw [h2, e1]
  simp [Complex.real_smul]

end LocalCalderon.Thm21.IH
