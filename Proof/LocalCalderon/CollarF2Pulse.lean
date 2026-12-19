module

public import Proof.LocalCalderon.ENodeDefs
import Proof.LocalCalderon.CollarF2CutoffJets
import Proof.LocalCalderon.CollarF2CutoffWeight
import Proof.LocalCalderon.CutReg
import Proof.LocalCalderon.CollarD4Comp
import Proof.LocalCalderon.CollarF2Radius
import Proof.LocalCalderon.CutRegRadius
import Proof.LocalCalderon.ENodeE1Cut
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic

public section
namespace LocalCalderon.Thm21.Geom.Trace
open Set Filter MeasureTheory ENNReal LocalCalderon.Thm21
open scoped ContDiff Topology
variable {n : ℕ}

/-- A smooth radial profile for the transition test, identically one on the
commutator band. -/
theorem exists_transition_profile :
    ∃ ξ : ℝ → ℝ, ContDiff ℝ ∞ ξ ∧ (∀ t, ξ t ∈ Icc 0 1) ∧
      (∀ t ∈ Icc 1 2, ξ t = 1) ∧ tsupport ξ ⊆ Ioo (3 / 4 : ℝ) (5 / 2) := by
  obtain ⟨ξ, hξ, hr, hone, -, hsupp⟩ :=
    (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_contDiff_cutoff_eventuallyEq_one
      (U := Ioo (3 / 4 : ℝ) (5 / 2)) isOpen_Ioo
      (fun t ht => ⟨(by norm_num : (3 / 4 : ℝ) < 1).trans_le ht.1,
        ht.2.trans_lt (by norm_num)⟩)
  exact ⟨ξ, hξ, fun t => hr ⟨t, rfl⟩, fun t ht => (hone t ht).self_of_nhds, hsupp⟩

/-- The fixed annulus test cutoff on product coordinates. The middle radius
weight is a positive power expression in the inner radius. -/
@[expose] noncomputable def transitionPulse (C : Collar n) (m : ℕ) (s : ℝ) (ξ : ℝ → ℝ) (q : ℝ)
    (p : P n) : ℝ :=
  C.χ p.2 * C.r m s p.2 ^ q * ξ (C.d p.1 p.2 / C.z m s p.2)

private theorem transition_center_bound (K : ℕ → ℝ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ (C : Collar n), C.Bounded K →
      ∀ y ∈ C.Y, 3 * C.z m s y < 2 * C.R := by
  by_cases hK : 0 < K 0
  · let a := (K 0)⁻¹ / 3
    have ha : 0 < a := by positivity
    obtain ⟨m₀, hm₀⟩ := radius_small (n := n) (a ^ 18) (by positivity)
    refine ⟨m₀, fun m hm s hs C hC y hy => ?_⟩
    have hR := hC.2.2.2.2.2.2.2.2.2.2.1
    have h := Real.rpow_lt_rpow (BG.Collar_r_pos C (m := m) hs.1 y).le
      (hm₀ m hm s hs C y hy) (by norm_num : 0 < (1 / 18 : ℝ))
    have he : (a ^ 18) ^ (1 / 18 : ℝ) = a := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
      norm_num
    rw [he] at h
    change C.z m s y < (K 0)⁻¹ / 3 at h
    linarith [C.R_pos]
  · exact ⟨0, fun _ _ _ _ C hC => (hK (D4Local.K0_pos C hC)).elim⟩

/-- The pulse has compact support strictly inside the middle annulus. -/
theorem transitionPulse_support (C : Collar n) (m : ℕ) (s : ℝ) (hs : 0 < s)
    {ξ : ℝ → ℝ} (hξ : tsupport ξ ⊆ Ioo (3 / 4 : ℝ) (5 / 2)) (q : ℝ)
    (hsmall : ∀ y ∈ C.Y, 3 * C.z m s y < 2 * C.R) :
    HasCompactSupport (transitionPulse C m s ξ q) ∧
      tsupport (transitionPulse C m s ξ q) ⊆ C.midP m s ∧
      tsupport (transitionPulse C m s ξ q) ⊆ {p | p.2 ∈ interior C.Y ∧ p.1 ∈ C.Ω} := by
  obtain ⟨Kc, hKc, hKΩ, hfar⟩ := E12.e12_far C
  let Yχ := tsupport C.χ
  have hYχ : Yχ ⊆ C.Y := C.χ_supp.trans interior_subset
  have hYχc : IsCompact Yχ := C.Y_compact.of_isClosed_subset (isClosed_tsupport _) hYχ
  let S : Set (P n) := Kc ×ˢ Yχ
  let R : Set (P n) := {p | ENNReal.ofReal (3 / 4 * C.z m s p.2) ≤ C.ed p.1 p.2 ∧
    C.ed p.1 p.2 ≤ ENNReal.ofReal (5 / 2 * C.z m s p.2)}
  have hS : IsCompact S := hKc.prod hYχc
  have hd : ContinuousOn (fun p : P n => C.ed p.1 p.2) S := fun p hp =>
    (C.enode_ed_continuousAt (hKΩ hp.1) (C.Y_sub_Ω (hYχ hp.2))).continuousWithinAt
  have hz : ContinuousOn (fun p : P n => C.z m s p.2) S := by
    have hr : ContinuousOn (fun p : P n => C.r m s p.2) S :=
      (C.enode_r_continuousOn m s).comp continuousOn_snd (fun p hp => hYχ hp.2)
    exact hr.rpow_const (fun p _ => Or.inl (BG.Collar_r_pos C hs p.2).ne')
  let Z : Set (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞) := {v | v.2.1 ≤ v.1 ∧ v.1 ≤ v.2.2}
  have hZ : IsClosed Z := (isClosed_le continuous_snd.fst continuous_fst).inter
    (isClosed_le continuous_fst continuous_snd.snd)
  have hcont := hd.prodMk ((ENNReal.continuous_ofReal.comp_continuousOn
    (continuousOn_const.mul hz : ContinuousOn (fun p => (3 / 4 : ℝ) * C.z m s p.2) S)).prodMk
    (ENNReal.continuous_ofReal.comp_continuousOn
    (continuousOn_const.mul hz : ContinuousOn (fun p => (5 / 2 : ℝ) * C.z m s p.2) S)))
  have hclosed : IsClosed (S ∩ R) := hcont.preimage_isClosed_of_isClosed hS.isClosed hZ
  have hsupp : Function.support (transitionPulse C m s ξ q) ⊆ S ∩ R := by
    intro p hp
    have hnon : transitionPulse C m s ξ q p ≠ 0 := hp
    have hy : p.2 ∈ Yχ := subset_tsupport _ (fun h => hnon (by simp [transitionPulse, h]))
    have hpξ := hξ (subset_tsupport ξ (show ξ (C.d p.1 p.2 / C.z m s p.2) ≠ 0 from
      fun h => hnon (by simp [transitionPulse, h])))
    have hz₀ : 0 < C.z m s p.2 := Real.rpow_pos_of_pos (BG.Collar_r_pos C hs p.2) _
    have hlo := (lt_div_iff₀ hz₀).1 hpξ.1
    have hhi := (div_lt_iff₀ hz₀).1 hpξ.2
    have hdx : 0 < C.d p.1 p.2 := (by positivity : 0 < 3 / 4 * C.z m s p.2).trans hlo
    have hfin : C.ed p.1 p.2 ≠ (∞ : ℝ≥0∞) := by
      intro he
      change 0 < (C.ed p.1 p.2).toReal at hdx
      simp [he] at hdx
    have hupper : C.ed p.1 p.2 < ENNReal.ofReal (2 * C.R) :=
      (ENNReal.lt_ofReal_iff_toReal_lt hfin).2 (by
        change C.d p.1 p.2 < 2 * C.R
        linarith [hsmall p.2 (hYχ hy)])
    exact ⟨⟨hfar p.2 (hYχ hy) p.1 hupper, hy⟩,
      (ENNReal.ofReal_le_iff_le_toReal hfin).2 hlo.le,
      (ENNReal.le_ofReal_iff_toReal_le hfin (by positivity)).2 hhi.le⟩
  have ht : tsupport (transitionPulse C m s ξ q) ⊆ S ∩ R := closure_minimal hsupp hclosed
  refine ⟨(hS.of_isClosed_subset (isClosed_tsupport _) (ht.trans inter_subset_left)), ?_, ?_⟩
  · intro p hp
    obtain ⟨⟨_, hy⟩, hlo, hhi⟩ := ht hp
    have hz₀ : 0 < C.z m s p.2 := Real.rpow_pos_of_pos (BG.Collar_r_pos C hs p.2) _
    exact ⟨hYχ hy, ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)).trans_le hlo,
      hhi.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))⟩
  · exact fun p hp => ⟨C.χ_supp (ht hp).1.2, hKΩ (ht hp).1.1⟩


/-- Global smoothness and the split derivative bound for the actual compact
transition test. The term differentiating the center cutoff remains explicit. -/
theorem transitionPulse_regular (K : ℕ → ℝ) {ξ : ℝ → ℝ}
    (hξ : ContDiff ℝ ∞ ξ) (hξr : ∀ t, ξ t ∈ Icc 0 1)
    (hξs : tsupport ξ ⊆ Ioo (3 / 4 : ℝ) (5 / 2))
    {M : ℝ} (hM : ∀ j ≤ 1, ∀ t, ‖iteratedFDeriv ℝ j ξ t‖ ≤ M) (q : ℝ) :
    ∃ m₀ : ℕ, ∃ L ≥ 0, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1,
      ∀ C : Collar n, C.Bounded K →
        ContDiff ℝ ∞ (transitionPulse C m s ξ q) ∧
        HasCompactSupport (transitionPulse C m s ξ q) ∧
        tsupport (transitionPulse C m s ξ q) ⊆ C.midP m s ∧
        ∀ p : P n, ‖fderiv ℝ (transitionPulse C m s ξ q) p‖ ≤
          L * (C.χ p.2 * C.r m s p.2 ^ q / C.z m s p.2) +
            C.r m s p.2 ^ q * ‖fderiv ℝ (fun p : P n => C.χ p.2) p‖ := by
  obtain ⟨mc, hmc⟩ := transition_center_bound (n := n) K
  obtain ⟨mj, B, hmj⟩ := transition_cutoff_jets (n := n) K 1 hξ hM
  obtain ⟨mw, hmw⟩ := sqrt_weight_derivative (n := n) K q
  let L := |q| * |K 1| + max B 0
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨max mc (max mj mw), L, hL, fun m hm s hs C hC => ?_⟩
  have hj := (le_max_left mj mw).trans ((le_max_right mc _).trans hm)
  have hw := (le_max_right mj mw).trans ((le_max_right mc _).trans hm)
  obtain ⟨hcomp, hmid, hcoord⟩ := transitionPulse_support C m s hs.1 hξs q
    (hmc m ((le_max_left _ _).trans hm) s hs C hC)
  have hr (y : E n) : 0 < C.r m s y := BG.Collar_r_pos C hs.1 y
  have hz (y : E n) : 0 < C.z m s y := Real.rpow_pos_of_pos (hr y) _
  have hrad : ContDiffOn ℝ ∞ (fun y => C.r m s y ^ q) C.Ωc :=
    (CutReg.r_contDiffOn C (m := m) hs.1).rpow contDiffOn_const (fun y _ => (hr y).ne')
  have hlocal (p : P n) (hp : p ∈ tsupport (transitionPulse C m s ξ q)) :
      ContDiffAt ℝ ∞ (transitionPulse C m s ξ q) p ∧
      ‖fderiv ℝ (transitionPulse C m s ξ q) p‖ ≤
        L * (C.χ p.2 * C.r m s p.2 ^ q / C.z m s p.2) +
          C.r m s p.2 ^ q * ‖fderiv ℝ (fun p : P n => C.χ p.2) p‖ := by
    have hpY := (hcoord hp).1
    have hyc := CutReg.Y_sub_Ωc C (interior_subset hpY)
    have hχ := (C.χ_smooth.contDiffAt (x := p.2)).comp p contDiffAt_snd
    have ha := (hrad.contDiffAt (C.Ωc.isOpen.mem_nhds hyc)).comp p contDiffAt_snd
    obtain ⟨hθ, hθj⟩ := hmj m hj s hs C hC p hpY (hmid hp).2.1.le (hmid hp).2.2.le
    refine ⟨(hχ.mul ha).mul hθ, ?_⟩
    have hθb : ‖fderiv ℝ (fun p : P n => ξ (C.d p.1 p.2 / C.z m s p.2)) p‖ ≤
        max B 0 / C.z m s p.2 := by
      rw [norm_iteratedFDeriv_one] at hθj
      have h := hθj.trans (mul_le_mul_of_nonneg_right (le_max_left B 0)
        (zpow_nonneg (hz p.2).le _))
      simpa only [div_eq_mul_inv, Int.natCast_one, zpow_neg_one] using h
    have hab := CutReg.norm_iteratedFDeriv_snd_le C.Ωc.isOpen hrad (x := p.1) hyc 1
    rw [Prod.mk.eta, norm_iteratedFDeriv_one, norm_iteratedFDeriv_one] at hab
    exact weighted_cutoff_derivative (hχ.differentiableAt (by simp))
      (ha.differentiableAt (by simp)) (hθ.differentiableAt (by simp)) (C.χ_range _).1
      (Real.rpow_nonneg (hr _).le _) (hξr _).1 (hξr _).2
      (hab.trans (hmw m hw s hs C hC p.2 (interior_subset hpY))) hθb
  refine ⟨contDiff_iff_contDiffAt.2 fun p => ?_, hcomp, hmid, fun p => ?_⟩
  · by_cases hp : p ∈ tsupport (transitionPulse C m s ξ q)
    · exact (hlocal p hp).1
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 hp)
  · by_cases hp : p ∈ tsupport (transitionPulse C m s ξ q)
    · exact (hlocal p hp).2
    · rw [(notMem_tsupport_iff_eventuallyEq.1 hp).fderiv_eq, fderiv_zero, Pi.zero_apply, norm_zero]
      have hχ := (C.χ_range p.2).1
      have hp' := Real.rpow_nonneg (hr p.2).le q
      have hz' := hz p.2
      positivity

end LocalCalderon.Thm21.Geom.Trace
#print axioms LocalCalderon.Thm21.Geom.Trace.exists_transition_profile
#print axioms LocalCalderon.Thm21.Geom.Trace.transitionPulse_support

#print axioms LocalCalderon.Thm21.Geom.Trace.transitionPulse_regular
