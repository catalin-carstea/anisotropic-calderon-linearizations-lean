module

public import Proof.LocalCalderon.CollarDefs
import Proof.LocalCalderon.CollarF2CutoffWeight
import Proof.LocalCalderon.CollarF2Radius
import Proof.LocalCalderon.CutReg
import Proof.LocalCalderon.ENodeGlueDistance
import Proof.LocalCalderon.ENodeE1Cut
import Mathlib.Tactic

public section
namespace LocalCalderon.Thm21.Geom.Trace
open Set Filter MeasureTheory ENNReal LocalCalderon.Thm21
open scoped ContDiff Topology
variable {n : ℕ}

/-- Derivatives of a transition profile on the closed middle annulus. -/
theorem transition_cutoff_jets (K : ℕ → ℝ) (k : ℕ) {ξ : ℝ → ℝ}
    (hξ : ContDiff ℝ ∞ ξ) {M : ℝ} (hM : ∀ j ≤ k, ∀ u, ‖iteratedFDeriv ℝ j ξ u‖ ≤ M) :
    ∃ m₀ : ℕ, ∃ B : ℝ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1,
      ∀ C : Collar n, C.Bounded K → ∀ p : P n, p.2 ∈ interior C.Y →
        ENNReal.ofReal (C.z m s p.2 / 2) ≤ C.ed p.1 p.2 →
        C.ed p.1 p.2 ≤ ENNReal.ofReal (3 * C.z m s p.2) →
        ContDiffAt ℝ ∞ (fun q : P n => ξ (C.d q.1 q.2 / C.z m s q.2)) p ∧
        ‖iteratedFDeriv ℝ k (fun q : P n => ξ (C.d q.1 q.2 / C.z m s q.2)) p‖ ≤
          B * C.z m s p.2 ^ (-(k : ℤ)) := by
  obtain ⟨ρ, Cdist, hρ, hdist⟩ := CutReg.dist_regime (n := n) K
  obtain ⟨mr, hmr⟩ := radius_small (n := n) (ρ ^ 18) (by positivity)
  obtain ⟨mj, A, hA, hjets⟩ := transition_radius_jets (n := n) K k
  let D := ∑ j ∈ Finset.range (k + 1), |Cdist j| * 2 ^ j
  have hD : 0 ≤ D := Finset.sum_nonneg fun j _ => by positivity
  refine ⟨max mr mj, CutReg.fdbConst k M D A, fun m hm s hs C hC p hy hlo hhi => ?_⟩
  let z := C.z m s p.2
  have hr := BG.Collar_r_pos C (m := m) hs.1 p.2
  have hz : 0 < z := Real.rpow_pos_of_pos hr _
  have hzy : p.2 ∈ C.Y := interior_subset hy
  have hzρ : z ≤ ρ := by
    have h := Real.rpow_lt_rpow hr.le (hmr m ((le_max_left _ _).trans hm) s hs C p.2 hzy)
      (by norm_num : 0 < (1 / 18 : ℝ))
    have he : (ρ ^ 18) ^ (1 / 18 : ℝ) = ρ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le]
      norm_num
    rw [he] at h
    exact h.le
  have hpne : p.1 ≠ p.2 := by
    intro he
    rw [he, C.enode_ed_self (C.Y_sub_Ω hzy)] at hlo
    exact (not_le_of_gt (ENNReal.ofReal_pos.2 (half_pos hz))) hlo
  have hf : C.ed p.1 p.2 ≠ (∞ : ℝ≥0∞) := (hhi.trans_lt ENNReal.ofReal_lt_top).ne
  have hNear : ‖p.1 - p.2‖ ≤ CutReg.EC n K * z := by
    by_contra! h
    have hfar := CutReg.ed_lower C hC h
    have hcontra := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 3 * z)).1 (hfar.trans hhi)
    linarith
  obtain ⟨hd, -, hdj⟩ := hdist C hC p.2 hy z hz hzρ p.1 hpne hNear
  have hd' : ContDiffAt ℝ ∞ (fun q : P n => C.d q.1 q.2) p := by
    simpa only [Prod.mk.eta] using hd
  have hlod : z / 2 ≤ C.d p.1 p.2 := (ENNReal.ofReal_le_iff_le_toReal hf).1 hlo
  have hhid : C.d p.1 p.2 ≤ 3 * z := ENNReal.toReal_le_of_le_ofReal (by positivity) hhi
  have hzs : ContDiffOn ℝ ∞ (C.z m s) C.Ωc := by
    unfold Collar.z
    exact (CutReg.r_contDiffOn C (m := m) hs.1).rpow contDiffOn_const
      (fun x _ => (BG.Collar_r_pos C (m := m) hs.1 x).ne')
  have hyc := CutReg.Y_sub_Ωc C hzy
  have hzp : ContDiffAt ℝ ∞ (fun q : P n => C.z m s q.2) p :=
    (hzs.contDiffAt (C.Ωc.isOpen.mem_nhds hyc)).comp p contDiffAt_snd
  refine ⟨hξ.contDiffAt.comp p (hd'.div hzp hz.ne'), ?_⟩
  have hdₖ : ContDiffAt ℝ (k : ℕ∞ω) (fun q : P n => C.d q.1 q.2) p :=
    hd'.of_le (by exact_mod_cast le_top)
  have hzₖ : ContDiffAt ℝ (k : ℕ∞ω) (fun q : P n => C.z m s q.2) p :=
    hzp.of_le (by exact_mod_cast le_top)
  obtain ⟨V, hV, hVo, hpV⟩ := mem_nhds_iff.1
    ((hdₖ.eventually (by simp)).and (hzₖ.eventually (by simp)))
  have hdV : ContDiffOn ℝ k (fun q : P n => C.d q.1 q.2) V :=
    fun q hq => (hV hq).1.contDiffWithinAt
  have hRV : ContDiffOn ℝ k (fun q : P n => C.z m s q.2) V :=
    fun q hq => (hV hq).2.contDiffWithinAt
  have hRpos (q : P n) : 0 < C.z m s q.2 := Real.rpow_pos_of_pos (BG.Collar_r_pos C hs.1 q.2) _
  refine CutReg.fdb_cut k hξ hM hD hA.le hVo hpV hdV hRV
    (fun q _ => hRpos q) hz rfl ?_ ?_ ?_
  · rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ C.d p.1 p.2 from ENNReal.toReal_nonneg)]
    exact hhid
  · intro j hj hjk
    have h1 := hdj j hj
    have hd0 : 0 < C.d p.1 p.2 := (half_pos hz).trans_le hlod
    have hj' : (1 - (j : ℤ)) = -((j - 1 : ℕ) : ℤ) := by omega
    have h2 : C.d p.1 p.2 ^ (1 - (j : ℤ)) ≤ (z / 2) ^ (1 - (j : ℤ)) := by
      simp only [hj', zpow_neg, zpow_natCast]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (half_pos hz).le hlod _)
    have h3 : (z / 2) ^ (1 - (j : ℤ)) ≤ z ^ (1 - (j : ℤ)) * 2 ^ j := by
      rw [div_zpow]
      simp only [hj', zpow_neg, zpow_natCast, div_inv_eq_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hsum : |Cdist j| * 2 ^ j ≤ D :=
      Finset.single_le_sum (f := fun i => |Cdist i| * 2 ^ i) (fun i _ => by positivity)
        (Finset.mem_range.2 (by omega))
    calc
      _ ≤ Cdist j * C.d p.1 p.2 ^ (1 - (j : ℤ)) := by simpa only [Prod.mk.eta] using h1
      _ ≤ |Cdist j| * C.d p.1 p.2 ^ (1 - (j : ℤ)) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |Cdist j| * (z ^ (1 - (j : ℤ)) * 2 ^ j) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) (abs_nonneg _)
      _ = (|Cdist j| * 2 ^ j) * z ^ (1 - (j : ℤ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum (by positivity)
  · intro j hj hjk
    have h := CutReg.norm_iteratedFDeriv_snd_le C.Ωc.isOpen hzs (x := p.1) hyc j
    rw [Prod.mk.eta] at h
    exact h.trans (hjets m ((le_max_right _ _).trans hm) s hs C hC p.2 hzy j hj hjk)

end LocalCalderon.Thm21.Geom.Trace
#print axioms LocalCalderon.Thm21.Geom.Trace.transition_cutoff_jets
