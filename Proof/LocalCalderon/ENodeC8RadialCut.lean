module

public import Proof.LocalCalderon.ENodeC8Radial
public import Proof.LocalCalderon.PropGermC2
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.C8
open Set Filter Topology _root_.Metric Matrix
open scoped ContDiff
open LocalCalderon LocalCalderon.Thm21 MT
variable {n : ℕ}

theorem radiusSq_band_compact {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    (a : E n) {r s : ℝ} (hs : 0 ≤ s) :
    IsCompact {x | radiusSq G (x - a) ∈ Icc r s} := by
  obtain ⟨R, hR, hlow⟩ := posdef_lower hG
  let rad := Real.sqrt ((n : ℝ) * R * s)
  have hc : Continuous (fun x : E n => radiusSq G (x - a)) :=
    (radiusSq_smooth G).continuous.comp (continuous_id.sub continuous_const)
  refine (isCompact_closedBall a rad).of_isClosed_subset (isClosed_Icc.preimage hc) ?_
  intro x hx
  have hquad : qd G (fun i => (x-a) i) ≤ s := hx.2
  have hl := (hlow (fun i => (x-a) i)).trans (mul_le_mul_of_nonneg_left hquad hR.le)
  have hnorm := (norm_sq_le_coord (x-a)).trans (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n))
  rw [mem_closedBall, dist_eq_norm]
  exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (by simpa only [mul_assoc] using hnorm)

set_option maxHeartbeats 750000 in
/-- Cut-off and weight on a concentric annulus. Radii are expressed as squared
radii in the reference metric. -/
theorem radial_cut_data {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    (a : E n) {a₀ a₁ a₂ b c₁ c₂ c : ℝ}
    (h0 : 0 < a₀) (h01 : a₀ < a₁) (h12 : a₁ < a₂) (h2b : a₂ < b)
    (hb1 : b < c₁) (h12c : c₁ < c₂) (h2c : c₂ < c) :
    ∃ ψ χ : E n → ℝ, ∃ K Sc : Set (E n),
      PG.CutData (fun _ => G) ψ χ
        {x | radiusSq G (x - a) < c} K Sc
        {x | radiusSq G (x - a) ∈ Ioo a₁ b}
        {x | radiusSq G (x - a) < a₂} c₁⁻¹ b⁻¹ a₀⁻¹ := by
  let q := fun x : E n => radiusSq G (x - a)
  let K := {x | q x ∈ Icc a₀ c₂}
  let Sc := {x | q x ∈ Icc a₀ a₁}
  let Ω := {x | q x < c}
  let O := {x | q x ∈ Ioo a₁ b}
  let S := {x | q x < a₂}
  have hb := (h0.trans h01).trans (h12.trans h2b)
  have hc₁ := hb.trans hb1
  have hc₂ := hc₁.trans h12c
  have hq : ContDiff ℝ ∞ q := (radiusSq_smooth G).comp (contDiff_id.sub contDiff_const)
  have hK : IsCompact K := radiusSq_band_compact hG a hc₂.le
  have hSc : IsCompact Sc := radiusSq_band_compact hG a (h0.trans h01).le
  have qpos : IsOpen {x | 0 < q x} := isOpen_lt continuous_const hq.continuous
  have hqi : ContDiffOn ℝ ∞ (fun x => (q x)⁻¹) {x | 0 < q x} :=
    hq.contDiffOn.inv fun _ hx => ne_of_gt hx
  obtain ⟨ψ, hψ, -, -, -, hψeq⟩ := hqi.exists_contDiff_eventuallyEq_on_isCompact hK qpos
    (fun x hx => h0.trans_le hx.1)
  obtain ⟨η, hη, -, hηone, -, hηsupp⟩ :=
    (isCompact_Icc : IsCompact (Icc a₁ c₁)).exists_contDiff_cutoff_eventuallyEq_one
      (U := Ioo a₀ c₂) isOpen_Ioo
      (fun _ ht => ⟨h01.trans_le ht.1, ht.2.trans_lt h12c⟩)
  let χ := η ∘ q
  have hχ : ContDiff ℝ ∞ χ := hη.comp hq
  have hχK : tsupport χ ⊆ K := by
    unfold tsupport
    refine closure_minimal ?_ (isClosed_Icc.preimage hq.continuous)
    intro x hx
    obtain ⟨hxl, hxu⟩ := hηsupp (subset_tsupport η (show q x ∈ Function.support η from hx))
    exact ⟨hxl.le, hxu.le⟩
  have hOS : O ⊆ K := fun x hx => ⟨h01.le.trans hx.1.le, hx.2.le.trans (hb1.le.trans h12c.le)⟩
  have hOone : ∀ x ∈ O, χ x = 1 := fun x hx =>
    (hηone (q x) ⟨hx.1.le, hx.2.le.trans hb1.le⟩).self_of_nhds
  have hOopen : IsOpen O := isOpen_Ioo.preimage hq.continuous
  have hSopen : IsOpen S := isOpen_lt hq.continuous continuous_const
  refine ⟨ψ, χ, K, Sc, ⟨hψ, hχ, hK, fun x hx => hx.2.trans_lt h2c, hχK, ?_,
    hOopen, fun x hx => hx.2.trans (hb1.trans (h12c.trans h2c)), hSc, hSopen, ?_, ?_,
    (inv_lt_inv₀ hc₁ hb).2 hb1, (inv_lt_inv₀ hb h0).2 ((h01.trans h12).trans h2b),
    hOone, ?_, ?_, ?_⟩⟩
  · intro x hx
    exact strictAt_radialInv_translate hG (h0.trans_le hx.1) hψ (hψeq x hx)
  · intro x hx
    exact hx.trans (h2b.trans (hb1.trans (h12c.trans h2c)))
  · intro x hx
    exact hx.2.trans_lt h12
  · intro x hx
    rw [(hψeq x (hOS hx)).self_of_nhds]
    exact ((inv_lt_inv₀ hb ((h0.trans h01).trans hx.1)).2 hx.2).le
  · intro x hx
    rw [(hψeq x hx).self_of_nhds]
    exact inv_anti₀ h0 hx.1
  · intro x hx hScx hval
    rw [(hψeq x hx).self_of_nhds] at hval
    have hlow : a₁ ≤ q x := by
      by_contra! hn
      exact hScx ⟨hx.1, hn.le⟩
    have hhigh : q x < c₁ := by
      by_contra! hh
      exact (not_le_of_gt hval) (inv_anti₀ hc₁ hh)
    have he0 : η =ᶠ[𝓝 (q x)] (fun _ => 1) := hηone (q x) ⟨hlow,hhigh.le⟩
    have hev : χ =ᶠ[𝓝 x] (fun _ => 1) :=
      he0.comp_tendsto hq.continuous.continuousAt
    exact ⟨hev.fderiv_eq.trans (by simp), hev.fderiv.fderiv_eq.trans (by simp)⟩

end LocalCalderon.Thm21.Geom.C8
