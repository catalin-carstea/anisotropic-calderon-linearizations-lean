module

public import Proof.LocalCalderon.CollarF1EnergyWeights
import Proof.LocalCalderon.CollarF2Omega
import Proof.LocalCalderon.CollarD5IndexGap
import Proof.LocalCalderon.CollarD5Phase
import Proof.LocalCalderon.CollarD4ShortDist
import Proof.LocalCalderon.CollarD4Comp
import Proof.LocalCalderon.CollarBridge2
import Proof.LocalCalderon.CutRegRadius
import Proof.LocalCalderon.ENodeGlueDistance
import Mathlib

public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Energy

open LocalCalderon.Thm21 Set Filter MeasureTheory
open scoped ENNReal ContDiff Topology
variable {n : ℕ}

/-- Open short off-diagonal collar on which the multiplier fields are smooth. -/
@[expose] def energyIntegrationDomain (C : Collar n) (m : ℕ) (s : ℝ) : Set (P n) :=
  (energyOuter C m s : Set (P n)) ∩ {p | p.1 ≠ p.2}

theorem isOpen_energyIntegrationDomain (C : Collar n) (m : ℕ) (s : ℝ) :
    IsOpen (energyIntegrationDomain C m s) :=
  (energyOuter C m s).isOpen.inter (isOpen_ne_fun continuous_fst continuous_snd)

theorem energy_domain_geometry (K : ℕ → ℝ) (hn : 2 ≤ n) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n, C.Bounded K →
      let U := energyIntegrationDomain C m s
      IsOpen (C.Ωs m s) ∧
        closure (C.Ωs m s) ∩ (energyOuter C m s : Set (P n)) ⊆ U ∧
        ∀ p ∈ U, (p ∈ C.Ωs m s ↔ 1 < C.ell m s p) ∧ p ∈ C.Near m s ∧
          p.1 ∈ C.Ωc ∧ p.2 ∈ C.Ωc ∧ 0 < C.ell m s p ∧ ContDiffAt ℝ ∞ (C.ell m s) p := by
  obtain ⟨ma, ha⟩ := fixed_collar_weight_bounds (n := n) K hn
  obtain ⟨mo, ho⟩ := Trace.energy_domain_isOpen (n := n) K
  obtain ⟨ms, hshort⟩ := short_dist (n := n) K (1 / 2) (by norm_num)
  obtain ⟨mp, hmin⟩ := exists_minimizing_adm_near (n := n) K
  obtain ⟨md, hdiff⟩ := ell_contDiffAt_near (n := n) K
  refine ⟨ma + mo + ms + mp + md, fun m hm s hs C hC => ?_⟩
  obtain ⟨W, B, D, _, _, hD, hw⟩ := ha m (by omega) s hs C hC
  have hnear {p : P n} (hy : p.2 ∈ C.Y) (hne : p.1 ≠ p.2)
      (hed : C.ed p.1 p.2 < ENNReal.ofReal (4 * C.z m s p.2)) : p ∈ C.Near m s := by
    have hz : 0 < C.z m s p.2 :=
      Real.rpow_pos_of_pos (BG.Collar_r_pos (m := m) C hs.1 p.2) _
    exact ⟨hy, hne, hed.le.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩
  have hsep (p : P n) (hp : p ∈ C.Ωs m s) : ENNReal.ofReal ((1 + D)⁻¹) ≤ C.ed p.1 p.2 := by
    have hy := interior_subset hp.1
    have hne : p.1 ≠ p.2 := by
      intro he
      have hz : C.ell m s p = 0 := by
        rw [Collar.ell, cdist, he, BG.cedist_self _ (CutReg.Y_sub_Ωc C hy)]
        simp
      linarith [hp.2.2.1]
    have hsh := (abs_le.mp (hshort m (by omega) s hs C hC p
      (hnear hy hne hp.2.2.2))).2
    have hr := BG.Collar_r_pos (m := m) C hs.1 p.2
    have hDpos : 0 < C.d p.1 p.2 := by
      by_contra! h
      have := div_nonpos_of_nonpos_of_nonneg h hr.le
      linarith [hp.2.2.1]
    have hi := (hw p hp).2.2.2.2
    rw [abs_of_pos (inv_pos.mpr hDpos)] at hi
    have hlow : (1 + D)⁻¹ ≤ C.d p.1 p.2 := by
      have hh := inv_anti₀ (inv_pos.mpr hDpos) (hi.trans (by linarith : D ≤ 1 + D))
      rwa [inv_inv] at hh
    have hfin : C.ed p.1 p.2 ≠ ⊤ := ne_top_of_lt (hp.2.2.2.trans_le le_top)
    have he : ENNReal.ofReal (C.d p.1 p.2) = C.ed p.1 p.2 := ENNReal.ofReal_toReal hfin
    rw [← he]
    exact ENNReal.ofReal_le_ofReal hlow
  refine ⟨ho m (by omega) s hs C hC, ?_, ?_⟩
  · rintro p ⟨hpcl, hpout⟩
    refine ⟨hpout, ?_⟩
    intro he
    have hy := CutReg.Y_sub_Ωc C (interior_subset hpout.1)
    have hed : C.ed p.1 p.2 < ENNReal.ofReal ((1 + D)⁻¹) := by
      change cedist C.g C.Ω p.1 p.2 < _
      rw [he, BG.cedist_self _ (C.Ωc_sub hy)]
      exact ENNReal.ofReal_pos.mpr (by positivity)
    have hN := (C.enode_ed_isOpen_lt (ENNReal.ofReal ((1 + D)⁻¹))).mem_nhds hed
    obtain ⟨q, hqd, hq⟩ := mem_closure_iff_nhds.1 hpcl _ hN
    exact (not_lt_of_ge (hsep q hq)) hqd
  · rintro p ⟨⟨hy, hed⟩, hne⟩
    have hp := hnear (interior_subset hy) hne hed
    obtain ⟨c, hc, _, _, hL, _⟩ := hmin m (by omega) s hs C hC p hp
    have hx : p.1 ∈ C.Ωc := hc.2.2.1 ▸ hc.2.2.2 1 ⟨by norm_num, le_rfl⟩
    have hyc := CutReg.Y_sub_Ωc C (interior_subset hy)
    refine ⟨⟨fun h => h.2.2.1, fun h => ⟨hy, C.Ωc_sub hx, h, hed⟩⟩,
      hp, hx, hyc, hL, hdiff m (by omega) s hs C hC p hp⟩

end LocalCalderon.Thm21.Geom.Energy
