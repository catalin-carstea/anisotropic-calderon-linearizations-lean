module
public import Proof.LocalCalderon.CollarDefs
import Proof.LocalCalderon.CollarBG
import Proof.LocalCalderon.CollarBridge2
import Proof.LocalCalderon.CollarD4Short
import Proof.LocalCalderon.CollarD4Scale
import Proof.LocalCalderon.ENodeGlueDistance
import Proof.LocalCalderon.CutRegRadius
import Mathlib.Tactic

public section
namespace LocalCalderon.Thm21.Geom.Trace
open Set Filter MeasureTheory ENNReal LocalCalderon.Thm21
open scoped Topology

/-- The actual product-energy region is open once the short distance
regularity applies throughout it. -/
theorem energy_domain_isOpen {n : ℕ} (K : ℕ → ℝ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ (C : Collar n), C.Bounded K →
      IsOpen (C.Ωs m s) := by
  obtain ⟨ε, hε, _, hell⟩ := D4Local.ell_jets_local (n := n) K
  obtain ⟨m₀, hm₀⟩ := D4Local.near_scaled_small (n := n) K ε hε
  refine ⟨max (D4Local.m1 K) m₀, fun m hm s hs C hC => ?_⟩
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have hy := interior_subset hp.1
  have hsnd : {q : P n | q.2 ∈ interior C.Y} ∈ 𝓝 p :=
    (isOpen_interior.preimage continuous_snd).mem_nhds hp.1
  have hfst : {q : P n | q.1 ∈ C.Ω} ∈ 𝓝 p :=
    (C.Ω.isOpen.preimage continuous_fst).mem_nhds hp.2.1
  have hne : p.1 ≠ p.2 := by
    intro heq
    have hzero : C.ell m s p = 0 := by
      rw [Collar.ell, cdist, heq, BG.cedist_self _ (CutReg.Y_sub_Ωc C hy)]
      simp
    linarith [hp.2.2.1]
  have hzpos : 0 < C.z m s p.2 := Real.rpow_pos_of_pos (BG.Collar_r_pos C hs.1 p.2) _
  have hnear : p ∈ C.Near m s := ⟨hy, hne, hp.2.2.2.le.trans
    (ENNReal.ofReal_le_ofReal (by linarith))⟩
  have hℓ := (hell C hC m ((le_max_left _ _).trans hm) s hs p.1 p.2 hy hne
    (hm₀ m ((le_max_right _ _).trans hm) s hs C hC p hnear)).2.1
  have hℓat : ContinuousAt (C.ell m s) p := hℓ.continuousAt
  have hxℓ : {q : P n | 1 < C.ell m s q} ∈ 𝓝 p :=
    hℓat.preimage_mem_nhds (Ioi_mem_nhds hp.2.2.1)
  obtain ⟨a, ha, haz⟩ := exists_between hp.2.2.2
  have hed : {q : P n | C.ed q.1 q.2 < a} ∈ 𝓝 p :=
    (C.enode_ed_isOpen_lt a).mem_nhds ha
  have hz : ContinuousOn (C.z m s) C.Y :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 18)).continuousOn.comp
      (C.enode_r_continuousOn m s) (mapsTo_univ _ _)
  have hzpt : ContinuousAt (fun q : P n => ENNReal.ofReal (4 * C.z m s q.2)) p := by
    have hY : C.Y ∈ 𝓝 p.2 := Filter.mem_of_superset (isOpen_interior.mem_nhds hp.1)
      interior_subset
    exact continuous_ofReal.continuousAt.comp
      (((hz p.2 hy).continuousAt hY).const_mul 4 |>.comp continuous_snd.continuousAt)
  have hza : {q : P n | a < ENNReal.ofReal (4 * C.z m s q.2)} ∈ 𝓝 p :=
    hzpt.preimage_mem_nhds (Ioi_mem_nhds haz)
  filter_upwards [hsnd, hfst, hxℓ, hed, hza] with q hq1 hq2 hq3 hq4 hq5
  exact ⟨hq1, hq2, hq3, hq4.trans hq5⟩

end LocalCalderon.Thm21.Geom.Trace
#print axioms LocalCalderon.Thm21.Geom.Trace.energy_domain_isOpen
