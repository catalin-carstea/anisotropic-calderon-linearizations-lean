module
public import Proof.LocalCalderon.CollarF2EnergyCutoff
import Proof.LocalCalderon.CollarF2Omega
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import Proof.LocalCalderon.CollarF2Radius
import Proof.LocalCalderon.CollarD4Dist
import Proof.LocalCalderon.CollarD4Comp
import Proof.LocalCalderon.CollarBridge2
import Proof.LocalCalderon.CutRegRadius
import Proof.LocalCalderon.ENodeE1Cut
import Proof.LocalCalderon.ENodeGlueDistance
import Mathlib.Tactic

public section
namespace LocalCalderon.Thm21.Geom.Trace
open Set Filter MeasureTheory ENNReal LocalCalderon.Thm21
open scoped Topology ContDiff

/-- The real multiplier used to localize the kernel in the product energy
estimate. Its support is taken relative to the energy domain. -/
@[expose] noncomputable def energyMultiplier {n : ℕ} (C : Collar n) (m : ℕ) (s : ℝ)
    (p : P n) : ℝ := C.χ p.2 * energyRadialCutoff C m s p

/-- A compact set inside the tube contains the relative support of the energy
multiplier, including its possible nonzero trace at the inner level. -/
theorem energy_multiplier_compact {n : ℕ} (K : ℕ → ℝ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ (C : Collar n), C.Bounded K →
      ∃ Q : Set (P n), IsCompact Q ∧ Q ⊆ C.Tube m s ∧
        (∀ p ∈ Q, p.2 ∈ tsupport C.χ ∧ p.1 ≠ p.2 ∧
          C.ed p.1 p.2 < ENNReal.ofReal (4 * C.z m s p.2)) ∧
        ∀ p ∈ C.Ωs m s, p ∉ Q → energyMultiplier C m s p = 0 := by
  by_cases hK : 0 < K 0
  · let ρ : ℝ := (K 0)⁻¹ / 4
    have hρ : 0 < ρ := by dsimp [ρ]; positivity
    obtain ⟨m₁, hsmall⟩ := radius_small (n := n) (ρ ^ 18) (by positivity)
    obtain ⟨m₂, hcmp⟩ := D4Local.short_dist_local (n := n) K (1 / 4) (by norm_num)
    refine ⟨max m₁ m₂, fun m hm s hs C hC => ?_⟩
    obtain ⟨Kc, hKc, hKΩ, hfar⟩ := E12.e12_far C
    let Yχ := tsupport C.χ
    have hYχ : Yχ ⊆ C.Y := C.χ_supp.trans interior_subset
    have hYχc : IsCompact Yχ := C.Y_compact.of_isClosed_subset (isClosed_tsupport _) hYχ
    let S : Set (P n) := Kc ×ˢ Yχ
    let R : Set (P n) := {p | ENNReal.ofReal (3 * C.r m s p.2 / 4) ≤ C.ed p.1 p.2 ∧
      C.ed p.1 p.2 ≤ ENNReal.ofReal (2 * C.z m s p.2)}
    have hS : IsCompact S := hKc.prod hYχc
    have hd : ContinuousOn (fun p : P n => C.ed p.1 p.2) S := fun p hp =>
      (C.enode_ed_continuousAt (hKΩ hp.1) (C.Y_sub_Ω (hYχ hp.2))).continuousWithinAt
    have hr : ContinuousOn (fun p : P n => C.r m s p.2) S :=
      (C.enode_r_continuousOn m s).comp continuousOn_snd (fun p hp => hYχ hp.2)
    have hz : ContinuousOn (fun p : P n => C.z m s p.2) S :=
      hr.rpow_const (fun p _ => Or.inl (BG.Collar_r_pos C hs.1 p.2).ne')
    let Z : Set (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞) := {v | v.2.1 ≤ v.1 ∧ v.1 ≤ v.2.2}
    have hZ : IsClosed Z := (isClosed_le continuous_snd.fst continuous_fst).inter
      (isClosed_le continuous_fst continuous_snd.snd)
    have hcont := hd.prodMk ((ENNReal.continuous_ofReal.comp_continuousOn
      ((hr.const_mul 3).div_const 4)).prodMk
      (ENNReal.continuous_ofReal.comp_continuousOn (hz.const_mul 2)))
    have hclosed : IsClosed (S ∩ R) := hcont.preimage_isClosed_of_isClosed hS.isClosed hZ
    have hR (y : E n) (hy : y ∈ C.Y) : 2 * C.z m s y < 2 * C.R := by
      have h := Real.rpow_lt_rpow (BG.Collar_r_pos C hs.1 y (m := m)).le
        (hsmall m ((le_max_left _ _).trans hm) s hs C y hy) (by norm_num : 0 < (1 / 18 : ℝ))
      have he : (ρ ^ 18) ^ (1 / 18 : ℝ) = ρ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le]
        norm_num
      rw [he] at h
      change C.z m s y < (K 0)⁻¹ / 4 at h
      linarith [hC.2.2.2.2.2.2.2.2.2.2.1, C.R_pos]
    refine ⟨S ∩ R, hS.of_isClosed_subset hclosed inter_subset_left, ?_, ?_, ?_⟩
    · intro p hp
      have hrp := BG.Collar_r_pos C hs.1 p.2 (m := m)
      have hlo : min (C.dstar m) (2 * C.r m s p.2 / 3) < 3 * C.r m s p.2 / 4 := by
        exact (min_le_right _ _).trans_lt (by linarith)
      exact ⟨C.χ_supp hp.1.2, hKΩ hp.1.1,
        ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hlo).trans_le hp.2.1,
        hp.2.2.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith [C.R_pos])).2
          (hR p.2 (hYχ hp.1.2)))⟩
    · intro p hp
      have hrp := BG.Collar_r_pos C hs.1 p.2 (m := m)
      have hzp : 0 < C.z m s p.2 := Real.rpow_pos_of_pos hrp _
      refine ⟨hp.1.2, ?_, hp.2.2.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
        (by positivity)).2 (by linarith))⟩
      intro he
      have hh := hp.2.1
      rw [he, C.enode_ed_self (C.Y_sub_Ω (hYχ hp.1.2))] at hh
      exact (not_le_of_gt (ENNReal.ofReal_pos.2 (by positivity))) hh
    · intro p hp hout
      by_contra hn
      have hy : p.2 ∈ Yχ := subset_tsupport _ (fun h => hn (by simp [energyMultiplier, h]))
      have hrp := BG.Collar_r_pos C hs.1 p.2 (m := m)
      have hzp : 0 < C.z m s p.2 := Real.rpow_pos_of_pos hrp _
      have hne : p.1 ≠ p.2 := by
        intro he
        have hzero : C.ell m s p = 0 := by
          rw [Collar.ell, cdist, he, BG.cedist_self _ (CutReg.Y_sub_Ωc C (hYχ hy))]
          simp
        linarith [hp.2.2.1]
      have hf := (hp.2.2.2.trans ENNReal.ofReal_lt_top).ne
      have hnear : C.ed p.1 p.2 ≤ ENNReal.ofReal (10 * C.z m s p.2) :=
        hp.2.2.2.le.trans (ENNReal.ofReal_le_ofReal (by linarith))
      have hell := (abs_le.mp (hcmp m ((le_max_right _ _).trans hm) s hs C hC
        p.1 p.2 (hYχ hy) hne hnear)).2
      have hlo : 3 * C.r m s p.2 / 4 ≤ C.d p.1 p.2 := by
        have hdiv : 3 / 4 ≤ C.d p.1 p.2 / C.r m s p.2 := by linarith [hp.2.2.1]
        have h := (le_div_iff₀ hrp).1 hdiv
        linarith
      have hhi : C.d p.1 p.2 ≤ 2 * C.z m s p.2 := by
        by_contra! h
        have hz := energyCutoff_zero ((le_div_iff₀ hzp).2 h.le)
        exact hn (by simp [energyMultiplier, energyRadialCutoff, hz])
      have hhi' := (ENNReal.le_ofReal_iff_toReal_le hf (by positivity)).2 hhi
      have hx := hfar p.2 (hYχ hy) p.1
        (hhi'.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith [C.R_pos])).2 (hR p.2 (hYχ hy))))
      exact hout ⟨⟨hx, hy⟩, (ENNReal.ofReal_le_iff_le_toReal hf).2 hlo, hhi'⟩
  · exact ⟨0, fun _ _ _ _ C hC => (hK (D4Local.K0_pos C hC)).elim⟩


/-- A smooth ambient extension of the exact cutoff, agreeing as a germ
throughout the energy region and near the compact relative support. -/
theorem energy_multiplier_extend {n : ℕ} (K : ℕ → ℝ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ (C : Collar n), C.Bounded K →
      ∀ O : Set (P n), IsOpen O → C.Tube m s ⊆ O →
      ∃ (Q : Set (P n)) (φ : P n → ℝ), IsCompact Q ∧ Q ⊆ C.Tube m s ∧
        Q ⊆ {p | p.2 ∈ interior C.Y ∧ C.ed p.1 p.2 < ENNReal.ofReal (4 * C.z m s p.2)} ∧
        ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ O ∧
        (∀ p ∈ C.Ωs m s, p ∉ Q → φ p = 0) ∧
        (∀ p ∈ C.Ωs m s, φ =ᶠ[𝓝 p] energyMultiplier C m s) := by
  obtain ⟨m₁, hQ⟩ := energy_multiplier_compact (n := n) K
  obtain ⟨m₂, _, _, hsmooth⟩ := energyRadialCutoff_jets (n := n) K
  obtain ⟨m₃, hopen⟩ := energy_domain_isOpen (n := n) K
  refine ⟨max (max m₁ m₂) m₃, fun m hm s hs C hC O hO hTO => ?_⟩
  have hm' := (le_max_left (max m₁ m₂) m₃).trans hm
  obtain ⟨Q, hQc, hQT, hQd, hout⟩ := hQ m ((le_max_left _ _).trans hm') s hs C hC
  let U := O ∩ {p : P n | p.2 ∈ interior C.Y ∧ p.1 ≠ p.2 ∧
    C.ed p.1 p.2 < ENNReal.ofReal (4 * C.z m s p.2)}
  have hrad : ContinuousOn (C.z m s) C.Y :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 18)).continuousOn.comp
      (C.enode_r_continuousOn m s) (mapsTo_univ _ _)
  have hU : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    rintro p ⟨hpO, hpY, hpne, hpd⟩
    have hY : C.Y ∈ 𝓝 p.2 := Filter.mem_of_superset (isOpen_interior.mem_nhds hpY)
      interior_subset
    have hz : ContinuousAt (fun q : P n => ENNReal.ofReal (4 * C.z m s q.2)) p :=
      continuous_ofReal.continuousAt.comp
        (((hrad p.2 (interior_subset hpY)).continuousAt hY).const_mul 4 |>.comp
          continuous_snd.continuousAt)
    obtain ⟨a, ha, haz⟩ := exists_between hpd
    filter_upwards [hO.mem_nhds hpO, (isOpen_interior.preimage continuous_snd).mem_nhds hpY,
      (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hpne,
      (C.enode_ed_isOpen_lt a).mem_nhds ha, hz.preimage_mem_nhds (Ioi_mem_nhds haz)]
      with q hqO hqY hqne hqd hqz
    exact ⟨hqO, hqY, hqne, hqd.trans hqz⟩
  have hQU : Q ⊆ U := fun p hp => ⟨hTO (hQT hp), C.χ_supp (hQd p hp).1,
    (hQd p hp).2.1, (hQd p hp).2.2⟩
  have hmU : ContDiffOn ℝ ∞ (energyMultiplier C m s) U := by
    intro p hp
    exact (((C.χ_smooth.contDiffAt (x := p.2)).comp p contDiffAt_snd).mul
      (hsmooth m ((le_max_right _ _).trans hm') s hs C hC p hp.2.1 hp.2.2.1 hp.2.2.2).1)
      |>.contDiffWithinAt
  obtain ⟨η, hη, _, hηQ, hηc, hηU⟩ :=
    hQc.exists_contDiff_cutoff_eventuallyEq_one hU hQU
  let φ : P n → ℝ := fun p => η p * energyMultiplier C m s p
  have hφsupp : tsupport φ ⊆ tsupport η := by
    apply closure_mono
    intro p hp hzero
    apply hp
    simp [φ, show η p = 0 from hzero]
  have hφ : ContDiff ℝ ∞ φ := contDiff_iff_contDiffAt.2 fun p => by
    by_cases hp : p ∈ tsupport η
    · exact hη.contDiffAt.mul (hmU.contDiffAt (hU.mem_nhds (hηU hp)))
    · have he : φ =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hp] with q hq
        simp [φ, show η q = 0 from hq]
      exact contDiffAt_const.congr_of_eventuallyEq he
  have hφc : HasCompactSupport φ :=
    hηc.of_isClosed_subset (isClosed_tsupport _) hφsupp
  have houtφ (p : P n) (hp : p ∈ C.Ωs m s) (hpQ : p ∉ Q) : φ p = 0 := by
    simp [φ, hout p hp hpQ]
  have hΩ := hopen m ((le_max_right _ _).trans hm) s hs C hC
  refine ⟨Q, φ, hQc, hQT, fun p hp => ⟨C.χ_supp (hQd p hp).1, (hQd p hp).2.2⟩,
    hφ, hφc, hφsupp.trans (hηU.trans inter_subset_left), houtφ, fun p hp => ?_⟩
  by_cases hpQ : p ∈ Q
  · filter_upwards [hηQ p hpQ] with q hq
    simp [φ, show η q = 1 from hq]
  · filter_upwards [(hΩ.inter hQc.isClosed.isOpen_compl).mem_nhds
        (show p ∈ C.Ωs m s ∩ Qᶜ from ⟨hp, hpQ⟩)] with q hq
    exact (houtφ q hq.1 hq.2).trans (hout q hq.1 hq.2).symm

end LocalCalderon.Thm21.Geom.Trace
#print axioms LocalCalderon.Thm21.Geom.Trace.energy_multiplier_compact
#print axioms LocalCalderon.Thm21.Geom.Trace.energy_multiplier_extend
